module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Commuting Normal Form Matrix Subrings, Cyclic Vectors, and Invariant Subspaces

This module constructs the block-triangular matrix subrings underlying the Ayadi–Marzougui
simultaneous normal forms for commuting matrix families over rings, fields, `ℂ`, and `ℝ`, together
with their canonical cyclic vectors, determinant and unit criteria, and invariant subspaces. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Matrix.constDiagLowerTriangularSubring`: `T_m(R)` of `m × m` lower-triangular
  matrices with constant diagonal.
* `PaperLib.Matrix.rotMat`, `PaperLib.Matrix.rotMatRingHom`, `PaperLib.Matrix.rotMatRingEquiv`,
  `PaperLib.Matrix.complexRotationSubring`: `2 × 2` rotation-dilation matrices `[[α, -β], [β, α]]`
  and `ℂ ≃+* complexRotationSubring`.
* `PaperLib.Matrix.twoMulEquiv`, `PaperLib.Matrix.twoByTwoBlock`,
  `PaperLib.Matrix.complexToRealBlockHom`, `PaperLib.Matrix.complexToRealVec`,
  `PaperLib.Matrix.realComplexBlockSubring`: block realification `M_m(ℂ) →+* M_{2m}(ℝ)` and
  `B_m(ℝ)`.
* `PaperLib.Matrix.blockDiagIndexEquiv`, `PaperLib.Matrix.blockDiagListHom`,
  `PaperLib.Matrix.ayadiMarzouguiComplexSubring`, `PaperLib.Matrix.realBlockDiagIndexEquiv`,
  `PaperLib.Matrix.ayadiMarzouguiRealHom`, `PaperLib.Matrix.realAppendEquiv`,
  `PaperLib.Matrix.ayadiMarzouguiRealSubring`, `PaperLib.Matrix.ayadiMarzouguiComplexVec`,
  `PaperLib.Matrix.ayadiMarzouguiRealVec`: partitioned block-diagonal subrings and cyclic vectors.
* `PaperLib.Matrix.ayadiMarzouguiComplexLine`, `PaperLib.Matrix.ayadiMarzouguiRealLine`,
  `PaperLib.Matrix.ayadiMarzouguiRealPlane`: canonical one- and two-dimensional invariant subspaces.

## Main results

* `PaperLib.Matrix.mem_constDiagLowerTriangularSubring`,
  `PaperLib.Matrix.mulVec_zero_apply_zero_of_mem_constDiagLowerTriangularSubring`,
  `PaperLib.Matrix.mulVec_last_of_mem_constDiagLowerTriangularSubring`,
  `PaperLib.Matrix.det_of_mem_constDiagLowerTriangularSubring`,
  `PaperLib.Matrix.isUnit_of_mem_constDiagLowerTriangularSubring`,
  `PaperLib.Matrix.isUnit_iff_of_mem_constDiagLowerTriangularSubring`,
  `PaperLib.Matrix.exists_not_commute_constDiagLowerTriangularSubring`: API and `m ≥ 3`
  noncommutativity for `T_m(R)`.
* `PaperLib.Matrix.det_rotMat`, `PaperLib.Matrix.rotMat_add`, `PaperLib.Matrix.rotMat_mul`,
  `PaperLib.Matrix.rotMatRingHom_injective`, `PaperLib.Matrix.rotMatRingEquiv_apply`,
  `PaperLib.Matrix.mem_complexRotationSubring`, `PaperLib.Matrix.complexRotationSubring_mul_comm`,
  `PaperLib.Matrix.isUnit_rotMat_iff`: `2 × 2` rotation-dilation algebra and unit criterion.
* `PaperLib.Matrix.complexToRealBlockHom_injective`,
  `PaperLib.Matrix.complexToRealBlockHom_mulVec`,
  `PaperLib.Matrix.mem_realComplexBlockSubring_iff`,
  `PaperLib.Matrix.isUnit_of_mem_realComplexBlockSubring`,
  `PaperLib.Matrix.mulVec_lastEven_of_mem_realComplexBlockSubring`,
  `PaperLib.Matrix.mulVec_lastOdd_of_mem_realComplexBlockSubring`: block realification API.
* `PaperLib.Matrix.blockDiagListHom_append`, `PaperLib.Matrix.ayadiMarzouguiRealHom_append`,
  `PaperLib.Matrix.isUnit_of_mem_ayadiMarzouguiComplexSubring_mulVec_eq`,
  `PaperLib.Matrix.isUnit_of_mem_ayadiMarzouguiRealSubring_mulVec_eq`,
  `PaperLib.Matrix.mulVec_firstBlockLast_of_mem_ayadiMarzouguiComplexSubring`,
  `PaperLib.Matrix.mulVec_mem_ayadiMarzouguiComplexLine`,
  `PaperLib.Matrix.mulVec_firstRealBlockLast_of_mem_ayadiMarzouguiRealSubring`,
  `PaperLib.Matrix.mulVec_mem_ayadiMarzouguiRealLine`,
  `PaperLib.Matrix.mulVec_firstComplexBlockLastEven_of_mem_ayadiMarzouguiRealSubring`,
  `PaperLib.Matrix.mulVec_firstComplexBlockLastOdd_of_mem_ayadiMarzouguiRealSubring`,
  `PaperLib.Matrix.mulVec_mem_ayadiMarzouguiRealPlane`: concatenation, cyclic invertibility, and
  invariant subspaces.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  ISBN 978-0-521-54823-6, DOI `10.1017/cbo9781139020411`.
* F. R. Gantmacher, *The Theory of Matrices*, Chelsea Publishing Company, 1959 (repr. 1984).
* S. Roman, *Advanced Linear Algebra*, Springer, 2007, DOI `10.1007/978-0-387-72831-5`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Constant-diagonal lower-triangular subring `T_m(R)` -/

section ConstDiagLowerTriangular

/-- The subring `T_m(R)` of `m × m` lower-triangular matrices over `R` with constant diagonal. -/
def constDiagLowerTriangularSubring (m : ℕ) (R : Type*) [Ring R] :
    Subring (Matrix (Fin m) (Fin m) R) where
  carrier := {M | (∀ i j : Fin m, i < j → M i j = 0) ∧ ∀ i j : Fin m, M i i = M j j}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  one_mem' := ⟨fun _ _ hij ↦ one_apply_ne hij.ne, fun _ _ ↦ by simp⟩
  add_mem' hA hB := ⟨fun i j hij ↦ by simp [hA.1 i j hij, hB.1 i j hij],
    fun i j ↦ by simp [hA.2 i j, hB.2 i j]⟩
  neg_mem' hA := ⟨fun i j hij ↦ by simp [hA.1 i j hij], fun i j ↦ by simp [hA.2 i j]⟩
  mul_mem' {A B} hA hB := by
    have hAtri : A.IsLowerTriangular := fun _ _ hij ↦ hA.1 _ _ hij
    have hBtri : B.IsLowerTriangular := fun _ _ hij ↦ hB.1 _ _ hij
    refine ⟨fun _ _ hij ↦ (hAtri.mul hBtri) hij, fun i j ↦ ?_⟩
    rw [mul_apply_diag_of_isLowerTriangular hAtri hBtri,
      mul_apply_diag_of_isLowerTriangular hAtri hBtri, hA.2 i j, hB.2 i j]

/-- Definitional carrier of `PaperLib.Matrix.constDiagLowerTriangularSubring`. -/
theorem constDiagLowerTriangularSubring_def (m : ℕ) (R : Type*) [Ring R] :
    (constDiagLowerTriangularSubring m R : Set (Matrix (Fin m) (Fin m) R)) =
      {M | (∀ i j : Fin m, i < j → M i j = 0) ∧ ∀ i j : Fin m, M i i = M j j} := by
  unfold constDiagLowerTriangularSubring; rfl

/-- Membership characterization for `PaperLib.Matrix.constDiagLowerTriangularSubring`. -/
@[grind =]
theorem mem_constDiagLowerTriangularSubring {m : ℕ} {R : Type*} [Ring R]
    {M : Matrix (Fin m) (Fin m) R} : M ∈ constDiagLowerTriangularSubring m R ↔
      (∀ i j : Fin m, i < j → M i j = 0) ∧ ∀ i j : Fin m, M i i = M j j := by
  rw [← SetLike.mem_coe, constDiagLowerTriangularSubring_def]; rfl

/-- For `hm : 0 < m` and `M ∈ constDiagLowerTriangularSubring m R`, `(M *ᵥ x)_0 = M_{0,0} * x_0`. -/
theorem mulVec_apply_zero_of_mem_constDiagLowerTriangularSubring {m : ℕ} {R : Type*} [Ring R]
    {M : Matrix (Fin m) (Fin m) R} (hm : 0 < m) (hM : M ∈ constDiagLowerTriangularSubring m R)
    (x : Fin m → R) : M.mulVec x ⟨0, hm⟩ = M ⟨0, hm⟩ ⟨0, hm⟩ * x ⟨0, hm⟩ := by
  rw [mem_constDiagLowerTriangularSubring] at hM; rw [mulVec_apply_eq_sum, Finset.sum_eq_single ⟨0,
    hm⟩]
  · exact fun j _ hj ↦ by
      rw [hM.1 _ _ (Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h))), zero_mul]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- Evaluating `M.mulVec e_0` at `0` recovers the common diagonal entry `M ⟨0, hm⟩ ⟨0, hm⟩`. -/
theorem mulVec_zero_apply_zero_of_mem_constDiagLowerTriangularSubring {m : ℕ} {R : Type*} [Ring R]
    {M : Matrix (Fin m) (Fin m) R} (hm : 0 < m) (hM : M ∈ constDiagLowerTriangularSubring m R) :
    M.mulVec (Pi.single ⟨0, hm⟩ 1) ⟨0, hm⟩ = M ⟨0, hm⟩ ⟨0, hm⟩ := by
  rw [mulVec_apply_zero_of_mem_constDiagLowerTriangularSubring hm hM, Pi.single_eq_same, mul_one]

/-- Every `M ∈ constDiagLowerTriangularSubring m R` (`0 < m`) scales `e_{m - 1}` by `M_{0, 0}`. -/
theorem mulVec_last_of_mem_constDiagLowerTriangularSubring {m : ℕ} {R : Type*} [Ring R]
    {M : Matrix (Fin m) (Fin m) R} (hm : 0 < m) (hM : M ∈ constDiagLowerTriangularSubring m R) :
    M.mulVec (Pi.single ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ 1) =
      M ⟨0, hm⟩ ⟨0, hm⟩ • Pi.single ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ 1 := by
  rw [mem_constDiagLowerTriangularSubring] at hM; let last : Fin m :=
    ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  ext i; simp only [mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = last
  · subst hi; rw [Pi.single_eq_same, mul_one, hM.2 last ⟨0, hm⟩]
  · have hlt : i < last := Fin.lt_def.mpr (by
      have := i.isLt; have : i.1 ≠ m - 1 := fun h ↦ hi (Fin.ext h); dsimp [last]; omega)
    rw [hM.1 i last hlt, Pi.single_eq_of_ne hi, mul_zero]

/-- Over a commutative ring `R`, `M.det = M ⟨0, hm⟩ ⟨0, hm⟩ ^ m` for `M ∈ T_m(R)` (`0 < m`). -/
theorem det_of_mem_constDiagLowerTriangularSubring {m : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin m) (Fin m) R} (hm : 0 < m) (hM : M ∈ constDiagLowerTriangularSubring m R) :
    M.det = M ⟨0, hm⟩ ⟨0, hm⟩ ^ m := by
  rw [mem_constDiagLowerTriangularSubring] at hM
  rw [det_of_isLowerTriangular M (fun _ _ hij ↦ hM.1 _ _ hij)]
  exact (Finset.prod_congr rfl fun i _ ↦ hM.2 i ⟨0, hm⟩).trans (by simp)

/-- Over a field `K`, `M ∈ constDiagLowerTriangularSubring m K` (`0 < m`) with `M_{0,0} ≠ 0` is a
unit. -/
theorem isUnit_of_mem_constDiagLowerTriangularSubring {m : ℕ} {K : Type*} [Field K]
    {M : Matrix (Fin m) (Fin m) K} (hm : 0 < m) (hM : M ∈ constDiagLowerTriangularSubring m K)
    (h0 : M ⟨0, hm⟩ ⟨0, hm⟩ ≠ 0) : IsUnit M := by
  rw [isUnit_iff_isUnit_det, det_of_mem_constDiagLowerTriangularSubring hm hM, isUnit_iff_ne_zero]
  exact pow_ne_zero m h0

/-- Over a field `K`, `M ∈ constDiagLowerTriangularSubring m K` (`0 < m`) is a unit if and only
if `M ⟨0, hm⟩ ⟨0, hm⟩ ≠ 0`. -/
theorem isUnit_iff_of_mem_constDiagLowerTriangularSubring {m : ℕ} {K : Type*} [Field K]
    {M : Matrix (Fin m) (Fin m) K} (hm : 0 < m)
    (hM : M ∈ constDiagLowerTriangularSubring m K) :
    IsUnit M ↔ M ⟨0, hm⟩ ⟨0, hm⟩ ≠ 0 := by
  rw [isUnit_iff_isUnit_det, det_of_mem_constDiagLowerTriangularSubring hm hM, isUnit_iff_ne_zero]
  exact ⟨fun h h0 ↦ h (by rw [h0, zero_pow hm.ne']), pow_ne_zero m⟩

/-- For `3 ≤ m` and a nontrivial ring `R`, `constDiagLowerTriangularSubring m R` is
noncommutative. -/
theorem exists_not_commute_constDiagLowerTriangularSubring {m : ℕ} {R : Type*} [Ring R]
    [Nontrivial R] (hm : 3 ≤ m) :
    ∃ A ∈ constDiagLowerTriangularSubring m R,
      ∃ B ∈ constDiagLowerTriangularSubring m R, A * B ≠ B * A := by
  let A : Matrix (Fin m) (Fin m) R := _root_.Matrix.single ⟨1, by omega⟩ ⟨0, by omega⟩ 1
  let B : Matrix (Fin m) (Fin m) R := _root_.Matrix.single ⟨2, by omega⟩ ⟨1, by omega⟩ 1
  have hmem {p q : Fin m} (hpq : q < p) :
      _root_.Matrix.single p q (1 : R) ∈ constDiagLowerTriangularSubring m R :=
    mem_constDiagLowerTriangularSubring.mpr
      ⟨fun i j hij ↦ by
         have hne : ¬(p = i ∧ q = j) := fun ⟨hi, hj⟩ ↦ not_lt_of_gt hpq (hi ▸ hj ▸ hij)
         simp [hne],
       fun i j ↦ by
         have hi : ¬(p = i ∧ q = i) := fun ⟨h1, h2⟩ ↦ hpq.ne' (h1.trans h2.symm)
         have hj : ¬(p = j ∧ q = j) := fun ⟨h1, h2⟩ ↦ hpq.ne' (h1.trans h2.symm)
         simp [hi, hj]⟩
  refine ⟨A, hmem (Fin.lt_def.mpr Nat.zero_lt_one), B, hmem (Fin.lt_def.mpr Nat.one_lt_two),
    fun heq ↦ ?_⟩
  have h20 := congr($heq ⟨2, by omega⟩ ⟨0, by omega⟩)
  have hAB : (A * B) ⟨2, by omega⟩ ⟨0, by omega⟩ = 0 := by
    rw [_root_.Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by
      have hA2k : A ⟨2, by omega⟩ k = 0 := by
        simp [A, show (⟨1, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ from
          fun h ↦ by have := congrArg Fin.val h; simp at this]
      rw [hA2k, zero_mul]
  have hBA : (B * A) ⟨2, by omega⟩ ⟨0, by omega⟩ = 1 := by
    dsimp only [A, B]; rw [single_mul_single_same, one_mul, single_apply_same]
  rw [hAB, hBA] at h20; exact zero_ne_one h20

end ConstDiagLowerTriangular

/-! ### 2. Real `2 × 2` rotation-dilation matrices and `complexRotationSubring` -/

section ComplexRotationSubring

/-- The real `2 × 2` rotation-dilation matrix `[[α, -β], [β, α]]`. -/
noncomputable def rotMat (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  _root_.Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then α else -β) else (if j = 0 then β else α)

/-- Definitional unfolding of `PaperLib.Matrix.rotMat`. -/
theorem rotMat_def (α β : ℝ) :
    rotMat α β = _root_.Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then α else -β) else (if j = 0 then β else α) := by
  unfold rotMat; rfl

/-- Entrywise evaluation of `PaperLib.Matrix.rotMat`. -/
theorem rotMat_apply (α β : ℝ) (i j : Fin 2) :
    rotMat α β i j = if i = 0 then (if j = 0 then α else -β) else (if j = 0 then β else α) := by
  unfold rotMat; rfl

/-- `(0, 0)` entry of `rotMat α β`. -/
@[simp, grind =] theorem rotMat_zero_zero (α β : ℝ) : rotMat α β 0 0 = α := by
  rw [rotMat_apply]; rfl

/-- `(0, 1)` entry of `rotMat α β`. -/
@[simp, grind =] theorem rotMat_zero_one (α β : ℝ) : rotMat α β 0 1 = -β := by
  rw [rotMat_apply]; rfl

/-- `(1, 0)` entry of `rotMat α β`. -/
@[simp, grind =] theorem rotMat_one_zero (α β : ℝ) : rotMat α β 1 0 = β := by rw [rotMat_apply]; rfl

/-- `(1, 1)` entry of `rotMat α β`. -/
@[simp, grind =] theorem rotMat_one_one (α β : ℝ) : rotMat α β 1 1 = α := by rw [rotMat_apply]; rfl

/-- Equality of `2 × 2` rotation-dilation matrices reduces to parameter equality. -/
@[grind =]
theorem rotMat_eq_iff {α₁ β₁ α₂ β₂ : ℝ} :
    rotMat α₁ β₁ = rotMat α₂ β₂ ↔ α₁ = α₂ ∧ β₁ = β₂ :=
  ⟨fun h ↦ ⟨by simpa using congr($h 0 0), by simpa using congr($h 1 0)⟩,
    fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩

/-- `rotMat 0 0` is the zero `2 × 2` matrix. -/
@[simp, grind =]
theorem rotMat_zero : rotMat 0 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `rotMat 1 0` is the identity `2 × 2` matrix. -/
@[simp, grind =]
theorem rotMat_one : rotMat 1 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Determinant of `rotMat α β`: `(rotMat α β).det = α ^ 2 + β ^ 2`. -/
@[simp, grind =]
theorem det_rotMat (α β : ℝ) : (rotMat α β).det = α ^ 2 + β ^ 2 := by rw [det_fin_two]; simp; ring

/-- Addition of `2 × 2` rotation-dilation matrices adds parameters componentwise. -/
theorem rotMat_add (α₁ β₁ α₂ β₂ : ℝ) :
    rotMat (α₁ + α₂) (β₁ + β₂) = rotMat α₁ β₁ + rotMat α₂ β₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]

/-- Multiplication of `2 × 2` rotation-dilation matrices mirrors complex multiplication. -/
theorem rotMat_mul (α₁ β₁ α₂ β₂ : ℝ) :
    rotMat α₁ β₁ * rotMat α₂ β₂ = rotMat (α₁ * α₂ - β₁ * β₂) (α₁ * β₂ + β₁ * α₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [_root_.Matrix.mul_apply, Fin.sum_univ_two]; ring)

/-- The injective ring homomorphism `ℂ →+* Matrix (Fin 2) (Fin 2) ℝ` sending `z` to
`rotMat z.re z.im`. -/
noncomputable def rotMatRingHom : ℂ →+* Matrix (Fin 2) (Fin 2) ℝ where
  toFun z := rotMat z.re z.im
  map_one' := by simp
  map_zero' := by simp
  map_add' _ _ := by simp [rotMat_add]
  map_mul' _ _ := by simp [rotMat_mul]

/-- Evaluation of `PaperLib.Matrix.rotMatRingHom`. -/
@[grind =]
theorem rotMatRingHom_apply (z : ℂ) : rotMatRingHom z = rotMat z.re z.im := by
  unfold rotMatRingHom; rfl

/-- `PaperLib.Matrix.rotMatRingHom` is injective. -/
theorem rotMatRingHom_injective : Function.Injective rotMatRingHom := fun _ _ h ↦ by
  rw [rotMatRingHom_apply, rotMatRingHom_apply, rotMat_eq_iff] at h; exact Complex.ext h.1 h.2

/-- The commutative subring `S ≤ Matrix (Fin 2) (Fin 2) ℝ` of `2 × 2` rotation-dilation matrices. -/
noncomputable def complexRotationSubring : Subring (Matrix (Fin 2) (Fin 2) ℝ) := rotMatRingHom.range

/-- Definitional unfolding of `PaperLib.Matrix.complexRotationSubring`. -/
theorem complexRotationSubring_def : complexRotationSubring = rotMatRingHom.range := by
  unfold complexRotationSubring; rfl

/-- The canonical ring isomorphism `ℂ ≃+* complexRotationSubring`. -/
noncomputable def rotMatRingEquiv : ℂ ≃+* complexRotationSubring :=
  RingEquiv.ofBijective rotMatRingHom.rangeRestrict
    ⟨fun _ _ h ↦ rotMatRingHom_injective (congrArg Subtype.val h),
      rotMatRingHom.rangeRestrict_surjective⟩

/-- Coercion of `PaperLib.Matrix.rotMatRingEquiv z` to `Matrix (Fin 2) (Fin 2) ℝ`. -/
@[grind =]
theorem rotMatRingEquiv_apply (z : ℂ) :
    (rotMatRingEquiv z : Matrix (Fin 2) (Fin 2) ℝ) = rotMat z.re z.im := by
  unfold rotMatRingEquiv; rfl

/-- Membership in `PaperLib.Matrix.complexRotationSubring` as `∃ α β, M = rotMat α β`. -/
@[grind =]
theorem mem_complexRotationSubring {M : Matrix (Fin 2) (Fin 2) ℝ} :
    M ∈ complexRotationSubring ↔ ∃ α β : ℝ, M = rotMat α β := by
  rw [complexRotationSubring_def, RingHom.mem_range]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z.re, z.im, hz.symm⟩, fun ⟨α, β, hM⟩ ↦ ⟨⟨α, β⟩, hM.symm⟩⟩

/-- Entrywise characterization of membership in `PaperLib.Matrix.complexRotationSubring`. -/
theorem mem_complexRotationSubring_iff_entries {M : Matrix (Fin 2) (Fin 2) ℝ} :
    M ∈ complexRotationSubring ↔ M 1 1 = M 0 0 ∧ M 0 1 = -M 1 0 := by
  rw [mem_complexRotationSubring]
  refine ⟨fun ⟨α, β, h⟩ ↦ by subst h; simp, fun ⟨h11, h01⟩ ↦ ⟨M 0 0, M 1 0, ?_⟩⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [h11, h01]

/-- `PaperLib.Matrix.complexRotationSubring` is commutative under matrix multiplication. -/
theorem complexRotationSubring_mul_comm {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A ∈ complexRotationSubring) (hB : B ∈ complexRotationSubring) : A * B = B * A := by
  obtain ⟨α₁, β₁, rfl⟩ := mem_complexRotationSubring.mp hA
  obtain ⟨α₂, β₂, rfl⟩ := mem_complexRotationSubring.mp hB
  rw [rotMat_mul, rotMat_mul, rotMat_eq_iff]; exact ⟨by ring, by ring⟩

/-- `rotMat α β` is a unit in `Matrix (Fin 2) (Fin 2) ℝ` if and only if `α ≠ 0 ∨ β ≠ 0`. -/
@[grind =]
theorem isUnit_rotMat_iff (α β : ℝ) : IsUnit (rotMat α β) ↔ α ≠ 0 ∨ β ≠ 0 := by
  rw [isUnit_iff_isUnit_det, det_rotMat, isUnit_iff_ne_zero]
  refine ⟨fun h ↦ by by_contra! h0; exact h (by simp [h0.1, h0.2]), fun h h0 ↦ ?_⟩
  rcases h with hα | hβ <;> [exact hα (by nlinarith); exact hβ (by nlinarith)]

end ComplexRotationSubring

/-! ### 3. Block realification `M_m(ℂ) →+* M_{2m}(ℝ)` and `realComplexBlockSubring` -/

section RealComplexBlockSubring

/-- The lexicographic equivalence `Fin m × Fin 2 ≃ Fin (2 * m)` sending `(i, j)` to `2 * i + j`. -/
@[expose] def twoMulEquiv (m : ℕ) : Fin m × Fin 2 ≃ Fin (2 * m) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by have := p.1.isLt; have := p.2.isLt; omega⟩
  invFun k := (⟨k.1 / 2, by have := k.isLt; omega⟩, ⟨k.1 % 2, by omega⟩)
  left_inv := fun ⟨i, j⟩ ↦ by ext <;> dsimp <;> have := i.isLt <;> have := j.isLt <;> omega
  right_inv k := by ext; dsimp; omega

/-- Definitional unfolding of `PaperLib.Matrix.twoMulEquiv`. -/
theorem twoMulEquiv_def (m : ℕ) (p : Fin m × Fin 2) :
    twoMulEquiv m p = ⟨2 * p.1.1 + p.2.1, by have := p.1.isLt; have := p.2.isLt; omega⟩ := rfl

/-- Underlying natural value of `twoMulEquiv m p`. -/
@[simp, grind =]
theorem twoMulEquiv_apply_val (m : ℕ) (p : Fin m × Fin 2) :
    (twoMulEquiv m p : ℕ) = 2 * p.1.1 + p.2.1 := rfl

/-- Evaluation of `twoMulEquiv m` on `(i, 0)`. -/
@[grind =]
theorem twoMulEquiv_mk_zero (m : ℕ) (i : Fin m) :
    twoMulEquiv m (i, 0) = ⟨2 * i.1, by have := i.isLt; omega⟩ := rfl

/-- Evaluation of `twoMulEquiv m` on `(i, 1)`. -/
@[grind =]
theorem twoMulEquiv_mk_one (m : ℕ) (i : Fin m) :
    twoMulEquiv m (i, 1) = ⟨2 * i.1 + 1, by have := i.isLt; omega⟩ := rfl

/-- Extract the `(i, j)` block of size `2 × 2` from a `2m × 2m` matrix via `twoMulEquiv m`. -/
def twoByTwoBlock {m : ℕ} {R : Type*} (B : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (i j : Fin m) : Matrix (Fin 2) (Fin 2) R :=
  _root_.Matrix.of fun a b ↦ B (twoMulEquiv m (i, a)) (twoMulEquiv m (j, b))

/-- Definitional unfolding of `PaperLib.Matrix.twoByTwoBlock`. -/
theorem twoByTwoBlock_def {m : ℕ} {R : Type*} (B : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (i j : Fin m) : twoByTwoBlock B i j =
      _root_.Matrix.of fun a b ↦ B (twoMulEquiv m (i, a)) (twoMulEquiv m (j, b)) := by
  unfold twoByTwoBlock; rfl

/-- Entrywise evaluation of `twoByTwoBlock B i j`. -/
@[simp, grind =]
theorem twoByTwoBlock_apply {m : ℕ} {R : Type*} (B : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (i j : Fin m) (a b : Fin 2) :
    twoByTwoBlock B i j a b = B (twoMulEquiv m (i, a)) (twoMulEquiv m (j, b)) := by
  rw [twoByTwoBlock_def]; rfl

/-- Two `2m × 2m` matrices are equal if all of their `2 × 2` blocks agree. -/
theorem ext_twoByTwoBlock {m : ℕ} {R : Type*} {B₁ B₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (h : ∀ i j : Fin m, twoByTwoBlock B₁ i j = twoByTwoBlock B₂ i j) : B₁ = B₂ := by
  ext r s; obtain ⟨⟨i, a⟩, rfl⟩ := (twoMulEquiv m).surjective r
  obtain ⟨⟨j, b⟩, rfl⟩ := (twoMulEquiv m).surjective s
  simpa [twoByTwoBlock_apply] using congr($(h i j) a b)

/-- The ring homomorphism `M_m(ℂ) →+* M_{2m}(ℝ)` replacing each entry `A i j` with
`rotMat (A i j).re (A i j).im`. -/
noncomputable def complexToRealBlockHom (m : ℕ) :
    Matrix (Fin m) (Fin m) ℂ →+* Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  (reindexRingEquiv ℝ (twoMulEquiv m)).toRingHom.comp
    ((compRingEquiv (Fin m) (Fin 2) ℝ).toRingHom.comp rotMatRingHom.mapMatrix)

/-- Definitional unfolding of `PaperLib.Matrix.complexToRealBlockHom`. -/
theorem complexToRealBlockHom_def (m : ℕ) : complexToRealBlockHom m =
    (reindexRingEquiv ℝ (twoMulEquiv m)).toRingHom.comp
      ((compRingEquiv (Fin m) (Fin 2) ℝ).toRingHom.comp rotMatRingHom.mapMatrix) := by
  unfold complexToRealBlockHom; rfl

/-- Entrywise evaluation of `PaperLib.Matrix.complexToRealBlockHom` in `twoMulEquiv`
coordinates. -/
@[simp, grind =]
theorem complexToRealBlockHom_apply (m : ℕ) (A : Matrix (Fin m) (Fin m) ℂ)
    (i j : Fin m) (a b : Fin 2) :
    complexToRealBlockHom m A (twoMulEquiv m (i, a)) (twoMulEquiv m (j, b)) =
      rotMat (A i j).re (A i j).im a b := by
  rw [complexToRealBlockHom_def]
  let p := (twoMulEquiv m).symm (twoMulEquiv m (i, a))
  let q := (twoMulEquiv m).symm (twoMulEquiv m (j, b))
  change rotMat (A p.1 q.1).re (A p.1 q.1).im p.2 q.2 = _; simp [p, q]

/-- The `(i, j)` `2 × 2` block of `complexToRealBlockHom m A` is `rotMat (A i j).re (A i j).im`. -/
@[simp, grind =]
theorem twoByTwoBlock_complexToRealBlockHom (m : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    twoByTwoBlock (complexToRealBlockHom m A) i j = rotMat (A i j).re (A i j).im := by
  ext a b; exact complexToRealBlockHom_apply m A i j a b

/-- `PaperLib.Matrix.complexToRealBlockHom m` is injective. -/
theorem complexToRealBlockHom_injective (m : ℕ) :
    Function.Injective (complexToRealBlockHom m) := fun A₁ A₂ h ↦ by
  ext i j
  have hblk := congr(twoByTwoBlock $h i j)
  rw [twoByTwoBlock_complexToRealBlockHom, twoByTwoBlock_complexToRealBlockHom, rotMat_eq_iff]
    at hblk
  exact Complex.ext hblk.1 hblk.2

/-- The `ℝ`-linear equivalence `(Fin m → ℂ) ≃ₗ[ℝ] (Fin (2 * m) → ℝ)` along `twoMulEquiv m`. -/
noncomputable def complexToRealVec (m : ℕ) : (Fin m → ℂ) ≃ₗ[ℝ] (Fin (2 * m) → ℝ) where
  toFun z r := if ((twoMulEquiv m).symm r).2 = 0 then (z ((twoMulEquiv m).symm r).1).re
    else (z ((twoMulEquiv m).symm r).1).im
  map_add' _ _ := by ext; dsimp; split_ifs <;> simp
  map_smul' _ _ := by ext; dsimp; split_ifs <;> simp
  invFun v i := ⟨v (twoMulEquiv m (i, 0)), v (twoMulEquiv m (i, 1))⟩
  left_inv z := by
    ext i; refine Complex.ext ?_ ?_ <;> (dsimp only; rw [(twoMulEquiv m).symm_apply_apply]; simp)
  right_inv v := by
    ext r; obtain ⟨⟨i, a⟩, rfl⟩ := (twoMulEquiv m).surjective r
    dsimp only; rw [(twoMulEquiv m).symm_apply_apply]; fin_cases a <;> simp

/-- Definitional unfolding of `PaperLib.Matrix.complexToRealVec`. -/
theorem complexToRealVec_def (m : ℕ) (z : Fin m → ℂ) (r : Fin (2 * m)) :
    complexToRealVec m z r =
      if ((twoMulEquiv m).symm r).2 = 0 then (z ((twoMulEquiv m).symm r).1).re
      else (z ((twoMulEquiv m).symm r).1).im := by unfold complexToRealVec; rfl

/-- Even-coordinate evaluation of `PaperLib.Matrix.complexToRealVec`. -/
@[simp, grind =]
theorem complexToRealVec_twoMulEquiv_zero (m : ℕ) (z : Fin m → ℂ) (i : Fin m) :
    complexToRealVec m z (twoMulEquiv m (i, 0)) = (z i).re := by
  rw [complexToRealVec_def, (twoMulEquiv m).symm_apply_apply]; rfl

/-- Odd-coordinate evaluation of `PaperLib.Matrix.complexToRealVec`. -/
@[simp, grind =]
theorem complexToRealVec_twoMulEquiv_one (m : ℕ) (z : Fin m → ℂ) (i : Fin m) :
    complexToRealVec m z (twoMulEquiv m (i, 1)) = (z i).im := by
  rw [complexToRealVec_def, (twoMulEquiv m).symm_apply_apply]; simp

/-- `PaperLib.Matrix.complexToRealBlockHom m` intertwines `mulVec` along
`PaperLib.Matrix.complexToRealVec m`. -/
theorem complexToRealBlockHom_mulVec (m : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) (z : Fin m → ℂ) :
    (complexToRealBlockHom m A).mulVec (complexToRealVec m z) =
      complexToRealVec m (A.mulVec z) := by
  ext r; obtain ⟨⟨i, a⟩, rfl⟩ := (twoMulEquiv m).surjective r
  rw [mulVec_apply_eq_sum, ← (twoMulEquiv m).sum_comp]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases a <;>
    (simp only [Fin.zero_eta, Fin.mk_one, complexToRealBlockHom_apply, rotMat_zero_zero,
      rotMat_zero_one, rotMat_one_zero, rotMat_one_one, complexToRealVec_twoMulEquiv_zero,
      complexToRealVec_twoMulEquiv_one, mulVec_apply_eq_sum, Complex.re_sum, Complex.mul_re,
      Complex.im_sum, Complex.mul_im];
     exact Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- The real-complex block-lower-triangular subring `B_m(ℝ)`, image of `T_m(ℂ)` under
`complexToRealBlockHom m`. -/
noncomputable def realComplexBlockSubring (m : ℕ) :
    Subring (Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :=
  (constDiagLowerTriangularSubring m ℂ).map (complexToRealBlockHom m)

/-- Definitional unfolding of `PaperLib.Matrix.realComplexBlockSubring`. -/
theorem realComplexBlockSubring_def (m : ℕ) :
    realComplexBlockSubring m =
      (constDiagLowerTriangularSubring m ℂ).map (complexToRealBlockHom m) := by
  unfold realComplexBlockSubring; rfl

/-- Image-membership characterization of `PaperLib.Matrix.realComplexBlockSubring`. -/
theorem mem_realComplexBlockSubring {m : ℕ} {B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} :
    B ∈ realComplexBlockSubring m ↔
      ∃ A ∈ constDiagLowerTriangularSubring m ℂ, complexToRealBlockHom m A = B := by
  rw [realComplexBlockSubring_def, Subring.mem_map]

/-- Direct characterization of `PaperLib.Matrix.realComplexBlockSubring m` via `2 × 2` blocks. -/
theorem mem_realComplexBlockSubring_iff {m : ℕ} {B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} :
    B ∈ realComplexBlockSubring m ↔
      (∀ i j : Fin m, twoByTwoBlock B i j ∈ complexRotationSubring) ∧
      (∀ i j : Fin m, i < j → twoByTwoBlock B i j = 0) ∧
      (∀ i j : Fin m, twoByTwoBlock B i i = twoByTwoBlock B j j) := by
  rw [mem_realComplexBlockSubring]; refine ⟨?_, fun ⟨hrot, htri, hdiag⟩ ↦ ?_⟩
  · rintro ⟨A, hA, rfl⟩; rw [mem_constDiagLowerTriangularSubring] at hA
    exact ⟨fun i j ↦ mem_complexRotationSubring.mpr ⟨(A i j).re, (A i j).im,
        twoByTwoBlock_complexToRealBlockHom m A i j⟩,
      fun i j hij ↦ by simp [twoByTwoBlock_complexToRealBlockHom, hA.1 i j hij],
      fun i j ↦ by simp [twoByTwoBlock_complexToRealBlockHom, hA.2 i j]⟩
  · let A : Matrix (Fin m) (Fin m) ℂ :=
      _root_.Matrix.of fun i j ↦ ⟨twoByTwoBlock B i j 0 0, twoByTwoBlock B i j 1 0⟩
    refine ⟨A, mem_constDiagLowerTriangularSubring.mpr
      ⟨fun i j hij ↦ Complex.ext (by simpa [A] using congr($(htri i j hij) 0 0))
        (by simpa [A] using congr($(htri i j hij) 1 0)),
       fun i j ↦ Complex.ext (by simpa [A] using congr($(hdiag i j) 0 0))
        (by simpa [A] using congr($(hdiag i j) 1 0))⟩, ext_twoByTwoBlock fun i j ↦ ?_⟩
    obtain ⟨α, β, hblk⟩ := mem_complexRotationSubring.mp (hrot i j)
    rw [twoByTwoBlock_complexToRealBlockHom, hblk, rotMat_eq_iff]
    exact ⟨by simpa [A] using congr($hblk 0 0), by simpa [A] using congr($hblk 1 0)⟩

/-- For `hm : 0 < m`, `B ∈ realComplexBlockSubring m` with nonzero `(0, 0)` block is a unit. -/
theorem isUnit_of_mem_realComplexBlockSubring {m : ℕ}
    {B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} (hm : 0 < m) (hB : B ∈ realComplexBlockSubring m)
    (h0 : twoByTwoBlock B ⟨0, hm⟩ ⟨0, hm⟩ ≠ 0) : IsUnit B := by
  obtain ⟨A, hA, rfl⟩ := mem_realComplexBlockSubring.mp hB
  exact (isUnit_of_mem_constDiagLowerTriangularSubring hm hA fun hz ↦
    h0 (by simp [twoByTwoBlock_complexToRealBlockHom, hz])).map (complexToRealBlockHom m)

/-- For `hm : 0 < m` and `B ∈ realComplexBlockSubring m`, `(B *ᵥ v)_0` depends only on `B^{[0,0]}`
and `(v 0, v 1)`. -/
theorem mulVec_apply_zero_of_mem_realComplexBlockSubring {m : ℕ}
    {B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} (hm : 0 < m)
    (hB : B ∈ realComplexBlockSubring m) (v : Fin (2 * m) → ℝ) :
    B.mulVec v ⟨0, by omega⟩ =
      twoByTwoBlock B ⟨0, hm⟩ ⟨0, hm⟩ 0 0 * v ⟨0, by omega⟩ +
      twoByTwoBlock B ⟨0, hm⟩ ⟨0, hm⟩ 0 1 * v ⟨1, by omega⟩ := by
  obtain ⟨_, htri, _⟩ := mem_realComplexBlockSubring_iff.mp hB
  rw [show (⟨0, by omega⟩ : Fin (2 * m)) = twoMulEquiv m (⟨0, hm⟩, 0) from by ext; simp,
    show (⟨1, by omega⟩ : Fin (2 * m)) = twoMulEquiv m (⟨0, hm⟩, 1) from by ext; simp,
    mulVec_apply_eq_sum, ← (twoMulEquiv m).sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single ⟨0, hm⟩]
  · simp [Fin.sum_univ_two, twoByTwoBlock_apply]
  · intro j _ hj
    have hlt : (⟨0, hm⟩ : Fin m) < j := Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h))
    exact Finset.sum_eq_zero fun b _ ↦ by
      rw [show B (twoMulEquiv m (⟨0, hm⟩, 0)) (twoMulEquiv m (j, b)) = 0 from by
        simpa [twoByTwoBlock_apply] using congr($(htri ⟨0, hm⟩ j hlt) 0 b), zero_mul]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

private lemma mulVec_lastBlock_of_mem_realComplexBlockSubring {m : ℕ}
    {B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} (hm : 0 < m)
    (hB : B ∈ realComplexBlockSubring m) (b : Fin 2) :
    B.mulVec (Pi.single (twoMulEquiv m (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, b)) 1) =
      (twoByTwoBlock B ⟨0, hm⟩ ⟨0, hm⟩ 0 b) •
        (Pi.single ⟨2 * m - 2, by omega⟩ (1 : ℝ) : Fin (2 * m) → ℝ) +
      (twoByTwoBlock B ⟨0, hm⟩ ⟨0, hm⟩ 1 b) •
        (Pi.single ⟨2 * m - 1, by omega⟩ (1 : ℝ) : Fin (2 * m) → ℝ) := by
  obtain ⟨_, htri, hdiag⟩ := mem_realComplexBlockSubring_iff.mp hB
  let last : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  rw [show (⟨2 * m - 2, by omega⟩ : Fin (2 * m)) =
    twoMulEquiv m (last, 0) from by ext; simp [last]; omega,
    show (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) =
      twoMulEquiv m (last, 1) from by ext; simp [last]; omega]
  ext r; obtain ⟨⟨i, a⟩, rfl⟩ := (twoMulEquiv m).surjective r
  simp only [mulVec_single_one, col_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = last
  · subst hi; have hblk := hdiag last ⟨0, hm⟩
    fin_cases a <;> simp [Pi.single_eq_same] <;> simpa [twoByTwoBlock_apply,
      last] using congr($hblk _ b)
  · have hlt : i < last := Fin.lt_def.mpr (by
      have := i.isLt; have : i.1 ≠ m - 1 := fun h ↦ hi (Fin.ext h); dsimp [last]; omega)
    have hne (d : Fin 2) : twoMulEquiv m (i, a) ≠ twoMulEquiv m (last, d) := fun h ↦
      hi (congrArg Prod.fst ((twoMulEquiv m).injective h))
    rw [show B (twoMulEquiv m (i, a)) (twoMulEquiv m (last, b)) = 0 from by
        simpa [twoByTwoBlock_apply] using congr($(htri i last hlt) a b),
      Pi.single_eq_of_ne (hne 0), Pi.single_eq_of_ne (hne 1), mul_zero, mul_zero, add_zero]

/-- Action of `B ∈ realComplexBlockSubring m` (`0 < m`) on `e_{2m - 2}` via `B.mulVec e_0`. -/
theorem mulVec_lastEven_of_mem_realComplexBlockSubring {m : ℕ}
    {B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} (hm : 0 < m) (hB : B ∈ realComplexBlockSubring m) :
    B.mulVec (Pi.single ⟨2 * m - 2, by omega⟩ 1) =
      (B.mulVec (Pi.single ⟨0, by omega⟩ 1) ⟨0, by omega⟩) • Pi.single ⟨2 * m - 2, by omega⟩ 1 +
      (B.mulVec (Pi.single ⟨0, by omega⟩ 1) ⟨1, by omega⟩) • Pi.single ⟨2 * m - 1, by omega⟩ 1 := by
  have he : (⟨2 * m - 2, by omega⟩ : Fin (2 * m)) =
      twoMulEquiv m (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, 0) := by ext; simp; omega
  rw [he, mulVec_lastBlock_of_mem_realComplexBlockSubring hm hB 0, ← he,
    show (⟨0, by omega⟩ : Fin (2 * m)) = twoMulEquiv m (⟨0, hm⟩, 0) from by ext; simp,
    show (⟨1, by omega⟩ : Fin (2 * m)) = twoMulEquiv m (⟨0, hm⟩, 1) from by ext; simp]
  simp [col_apply]

/-- Action of `B ∈ realComplexBlockSubring m` (`0 < m`) on `e_{2m - 1}` via `B.mulVec e_0`. -/
theorem mulVec_lastOdd_of_mem_realComplexBlockSubring {m : ℕ}
    {B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} (hm : 0 < m) (hB : B ∈ realComplexBlockSubring m) :
    B.mulVec (Pi.single ⟨2 * m - 1, by omega⟩ 1) =
      -(B.mulVec (Pi.single ⟨0, by omega⟩ 1) ⟨1, by omega⟩) • Pi.single ⟨2 * m - 2, by omega⟩ 1 +
      (B.mulVec (Pi.single ⟨0, by omega⟩ 1) ⟨0, by omega⟩) • Pi.single ⟨2 * m - 1, by omega⟩ 1 := by
  obtain ⟨hrot, _, _⟩ := mem_realComplexBlockSubring_iff.mp hB
  obtain ⟨h11, h01_eq⟩ := mem_complexRotationSubring_iff_entries.mp (hrot ⟨0, hm⟩ ⟨0, hm⟩)
  have ho : (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) =
      twoMulEquiv m (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, 1) := by ext; simp; omega
  rw [ho, mulVec_lastBlock_of_mem_realComplexBlockSubring hm hB 1, ← ho, h01_eq, h11,
    show (⟨0, by omega⟩ : Fin (2 * m)) = twoMulEquiv m (⟨0, hm⟩, 0) from by ext; simp,
    show (⟨1, by omega⟩ : Fin (2 * m)) = twoMulEquiv m (⟨0, hm⟩, 1) from by ext; simp]
  simp [col_apply]

end RealComplexBlockSubring

/-! ### 4. Partitioned block-diagonal normal form subrings and cyclic vectors -/

section PartitionedNormalForms

/-- The order-preserving equivalence `((k : Fin η.length) × Fin η[k]) ≃ Fin η.sum`. -/
@[expose] def blockDiagIndexEquiv (η : List ℕ) : ((k : Fin η.length) × Fin η[k]) ≃ Fin η.sum :=
  finSigmaFinEquiv.trans (finCongr (by simp))

/-- Definitional unfolding of `PaperLib.Matrix.blockDiagIndexEquiv`. -/
theorem blockDiagIndexEquiv_def (η : List ℕ) :
    blockDiagIndexEquiv η = finSigmaFinEquiv.trans (finCongr (by simp)) := rfl

/-- Underlying natural value of `blockDiagIndexEquiv η p`. -/
@[simp, grind =]
theorem blockDiagIndexEquiv_apply_val (η : List ℕ) (p : (k : Fin η.length) × Fin η[k]) :
    (blockDiagIndexEquiv η p : ℕ) = (∑ a : Fin p.1, η[Fin.castLE p.1.2.le a]) + p.2 := by
  simp [blockDiagIndexEquiv]

/-- On the initial block `0`, `blockDiagIndexEquiv η` preserves the local coordinate. -/
@[grind =]
theorem blockDiagIndexEquiv_zero_val {η : List ℕ} (hlen : 0 < η.length) (i : Fin η[0]) :
    (blockDiagIndexEquiv η ⟨⟨0, hlen⟩, i⟩ : ℕ) = i.1 := by simp [blockDiagIndexEquiv]

/-- Ring homomorphism assembling square blocks indexed by `η` into an `η.sum × η.sum` matrix. -/
def blockDiagListHom {R : Type*} [Ring R] (η : List ℕ) :
    (∀ k : Fin η.length, Matrix (Fin η[k]) (Fin η[k]) R) →+* Matrix (Fin η.sum) (Fin η.sum) R :=
  (reindexRingEquiv R (blockDiagIndexEquiv η)).toRingHom.comp
    (blockDiagonal'RingHom (fun k : Fin η.length ↦ Fin η[k]) R)

/-- Definitional unfolding of `PaperLib.Matrix.blockDiagListHom`. -/
theorem blockDiagListHom_def {R : Type*} [Ring R] (η : List ℕ) : blockDiagListHom (R := R) η =
    (reindexRingEquiv R (blockDiagIndexEquiv η)).toRingHom.comp
      (blockDiagonal'RingHom (fun k : Fin η.length ↦ Fin η[k]) R) := by
  unfold blockDiagListHom; rfl

/-- Diagonal block evaluation of `PaperLib.Matrix.blockDiagListHom`. -/
@[simp, grind =]
theorem blockDiagListHom_apply_eq {R : Type*} [Ring R] (η : List ℕ)
    (blocks : ∀ k : Fin η.length, Matrix (Fin η[k]) (Fin η[k]) R)
    (k : Fin η.length) (i j : Fin η[k]) :
    blockDiagListHom η blocks (blockDiagIndexEquiv η ⟨k, i⟩) (blockDiagIndexEquiv η ⟨k, j⟩) =
      blocks k i j := by rw [blockDiagListHom_def]; simp

/-- Off-diagonal block vanishing of `PaperLib.Matrix.blockDiagListHom`. -/
theorem blockDiagListHom_apply_ne {R : Type*} [Ring R] (η : List ℕ)
    (blocks : ∀ k : Fin η.length, Matrix (Fin η[k]) (Fin η[k]) R)
    {k k' : Fin η.length} (i : Fin η[k]) (j : Fin η[k']) (h : k ≠ k') :
    blockDiagListHom η blocks (blockDiagIndexEquiv η ⟨k, i⟩) (blockDiagIndexEquiv η ⟨k', j⟩) =
      0 := by rw [blockDiagListHom_def]; simp [blockDiagonal'_apply_ne blocks i j h]

/-- Blockwise evaluation of `(blockDiagListHom η blocks).mulVec v`. -/
@[simp, grind =]
theorem blockDiagListHom_mulVec_apply {R : Type*} [Ring R] (η : List ℕ)
    (blocks : ∀ k : Fin η.length, Matrix (Fin η[k]) (Fin η[k]) R)
    (v : Fin η.sum → R) (k : Fin η.length) (i : Fin η[k]) :
    (blockDiagListHom η blocks).mulVec v (blockDiagIndexEquiv η ⟨k, i⟩) =
      (blocks k).mulVec (fun j ↦ v (blockDiagIndexEquiv η ⟨k, j⟩)) i := by
  rw [mulVec_apply_eq_sum, ← (blockDiagIndexEquiv η).sum_comp, Fintype.sum_sigma,
    Finset.sum_eq_single k]
  · simp [mulVec_apply_eq_sum]
  · exact fun k' _ hk' ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [blockDiagListHom_apply_ne η blocks i j hk'.symm, zero_mul]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- The Ayadi–Marzougui partitioned block-diagonal subring `K_η(K)` of `η.sum × η.sum` matrices
with diagonal blocks in `constDiagLowerTriangularSubring η[k] K`. -/
def ayadiMarzouguiComplexSubring (K : Type*) [Ring K] (η : List ℕ) :
    Subring (Matrix (Fin η.sum) (Fin η.sum) K) :=
  (⨅ k : Fin η.length, (constDiagLowerTriangularSubring η[k] K).comap
    (Pi.evalRingHom (fun k : Fin η.length ↦ Matrix (Fin η[k]) (Fin η[k]) K) k)).map
    (blockDiagListHom η)

/-- Definitional unfolding of `PaperLib.Matrix.ayadiMarzouguiComplexSubring`. -/
theorem ayadiMarzouguiComplexSubring_def (K : Type*) [Ring K] (η : List ℕ) :
    ayadiMarzouguiComplexSubring K η = (⨅ k : Fin η.length, (constDiagLowerTriangularSubring
      η[k] K).comap (Pi.evalRingHom (fun k : Fin η.length ↦ Matrix (Fin η[k]) (Fin η[k]) K)
        k)).map (blockDiagListHom η) := by unfold ayadiMarzouguiComplexSubring; rfl

/-- Membership characterization for `PaperLib.Matrix.ayadiMarzouguiComplexSubring`. -/
@[grind =]
theorem mem_ayadiMarzouguiComplexSubring {K : Type*} [Ring K] {η : List ℕ}
    {B : Matrix (Fin η.sum) (Fin η.sum) K} :
    B ∈ ayadiMarzouguiComplexSubring K η ↔
      ∃ (blocks : ∀ k : Fin η.length,
          Matrix (Fin (@GetElem.getElem (List ℕ) (Fin η.length) ℕ _ _ η k k.isLt))
            (Fin (@GetElem.getElem (List ℕ) (Fin η.length) ℕ _ _ η k k.isLt)) K),
        (∀ k : Fin η.length, blocks k ∈ constDiagLowerTriangularSubring
          (@GetElem.getElem (List ℕ) (Fin η.length) ℕ _ _ η k k.isLt) K) ∧
          blockDiagListHom η blocks = B := by
  simp only [ayadiMarzouguiComplexSubring_def, Subring.mem_map, Subring.mem_iInf,
    Subring.mem_comap, Pi.evalRingHom_apply]

/-- Equivalence `((j : Fin η₂.length) × Fin (2 * η₂[j])) ≃ Fin (2 * η₂.sum)`. -/
@[expose] def realBlockDiagIndexEquiv (η₂ : List ℕ) :
    ((j : Fin η₂.length) × Fin (2 * η₂[j])) ≃ Fin (2 * η₂.sum) :=
  finSigmaFinEquiv.trans (finCongr (by rw [← Finset.mul_sum]; simp))

/-- Definitional unfolding of `PaperLib.Matrix.realBlockDiagIndexEquiv`. -/
theorem realBlockDiagIndexEquiv_def (η₂ : List ℕ) : realBlockDiagIndexEquiv η₂ =
    finSigmaFinEquiv.trans (finCongr (by rw [← Finset.mul_sum]; simp)) := rfl

/-- On block `0`, `realBlockDiagIndexEquiv η₂` preserves the local coordinate. -/
@[simp, grind =]
theorem realBlockDiagIndexEquiv_zero_val {η₂ : List ℕ} (hlen : 0 < η₂.length)
    (c : Fin (2 * η₂[0])) :
    (realBlockDiagIndexEquiv η₂ ⟨⟨0, hlen⟩, c⟩ : ℕ) = c.1 := by simp [realBlockDiagIndexEquiv]

/-- Ring homomorphism assembling real blocks `(A_i)` (`η₁`) and `(C_j)` (`2 * η₂`) into an
`(η₁.sum + 2 * η₂.sum)`-square block-diagonal matrix. -/
noncomputable def ayadiMarzouguiRealHom (η₁ η₂ : List ℕ) :
    (∀ i : Fin η₁.length, Matrix (Fin η₁[i]) (Fin η₁[i]) ℝ) ×
      (∀ j : Fin η₂.length, Matrix (Fin (2 * η₂[j])) (Fin (2 * η₂[j])) ℝ) →+*
      Matrix (Fin (η₁.sum + 2 * η₂.sum)) (Fin (η₁.sum + 2 * η₂.sum)) ℝ :=
  ((reindexRingEquiv ℝ finSumFinEquiv).toRingHom.comp
    { toFun := fun p ↦ fromBlocks p.1 0 0 p.2
      map_one' := fromBlocks_one, map_zero' := fromBlocks_zero
      map_add' := fun _ _ ↦ by simp [fromBlocks_add]
      map_mul' := fun _ _ ↦ by simp [fromBlocks_multiply] }).comp
    (RingHom.prodMap (blockDiagListHom η₁)
      ((reindexRingEquiv ℝ (realBlockDiagIndexEquiv η₂)).toRingHom.comp
        (blockDiagonal'RingHom (fun j : Fin η₂.length ↦ Fin (2 * η₂[j])) ℝ)))

/-- Definitional unfolding of `PaperLib.Matrix.ayadiMarzouguiRealHom`. -/
theorem ayadiMarzouguiRealHom_def (η₁ η₂ : List ℕ)
    (p : (∀ i : Fin η₁.length, Matrix (Fin η₁[i]) (Fin η₁[i]) ℝ) ×
      (∀ j : Fin η₂.length, Matrix (Fin (2 * η₂[j])) (Fin (2 * η₂[j])) ℝ)) :
    ayadiMarzouguiRealHom η₁ η₂ p = reindex finSumFinEquiv finSumFinEquiv (fromBlocks
      (blockDiagListHom η₁ p.1) 0 0 (reindex (realBlockDiagIndexEquiv η₂)
        (realBlockDiagIndexEquiv η₂) (blockDiagonal' p.2))) := by
  unfold ayadiMarzouguiRealHom; rfl

/-- Evaluation of `ayadiMarzouguiRealHom.mulVec` on the `η₁` block coordinates. -/
@[simp, grind =]
theorem ayadiMarzouguiRealHom_mulVec_castAdd (η₁ η₂ : List ℕ)
    (blocks₁ : ∀ i : Fin η₁.length, Matrix (Fin η₁[i]) (Fin η₁[i]) ℝ)
    (blocks₂ : ∀ j : Fin η₂.length, Matrix (Fin (2 * η₂[j])) (Fin (2 * η₂[j])) ℝ)
    (v : Fin (η₁.sum + 2 * η₂.sum) → ℝ) (i : Fin η₁.length) (a : Fin η₁[i]) :
    (ayadiMarzouguiRealHom η₁ η₂ (blocks₁, blocks₂)).mulVec v
        (Fin.castAdd (2 * η₂.sum) (blockDiagIndexEquiv η₁ ⟨i, a⟩)) =
      (blocks₁ i).mulVec
        (fun b ↦ v (Fin.castAdd (2 * η₂.sum) (blockDiagIndexEquiv η₁ ⟨i, b⟩))) a := by
  rw [ayadiMarzouguiRealHom_def, mulVec_apply_eq_sum, ← finSumFinEquiv.sum_comp,
    Fintype.sum_sum_type]
  simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
    finSumFinEquiv_symm_apply_castAdd, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    finSumFinEquiv_apply_left]
  rw [show (∑ x : Fin (2 * η₂.sum), (0 : Matrix (Fin η₁.sum) (Fin (2 * η₂.sum)) ℝ)
      (blockDiagIndexEquiv η₁ ⟨i, a⟩) x * v (finSumFinEquiv (Sum.inr x))) = 0 from
      Finset.sum_eq_zero fun _ _ ↦ by simp, add_zero, ← mulVec_apply_eq_sum,
    blockDiagListHom_mulVec_apply]

/-- Evaluation of `ayadiMarzouguiRealHom.mulVec` on the `2 * η₂` block coordinates. -/
@[simp, grind =]
theorem ayadiMarzouguiRealHom_mulVec_natAdd (η₁ η₂ : List ℕ)
    (blocks₁ : ∀ i : Fin η₁.length, Matrix (Fin η₁[i]) (Fin η₁[i]) ℝ)
    (blocks₂ : ∀ j : Fin η₂.length, Matrix (Fin (2 * η₂[j])) (Fin (2 * η₂[j])) ℝ)
    (v : Fin (η₁.sum + 2 * η₂.sum) → ℝ) (j : Fin η₂.length) (c : Fin (2 * η₂[j])) :
    (ayadiMarzouguiRealHom η₁ η₂ (blocks₁, blocks₂)).mulVec v
        (Fin.natAdd η₁.sum (realBlockDiagIndexEquiv η₂ ⟨j, c⟩)) =
      (blocks₂ j).mulVec
        (fun d ↦ v (Fin.natAdd η₁.sum (realBlockDiagIndexEquiv η₂ ⟨j, d⟩))) c := by
  rw [ayadiMarzouguiRealHom_def, mulVec_apply_eq_sum, ← finSumFinEquiv.sum_comp,
    Fintype.sum_sum_type]
  simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    finSumFinEquiv_apply_right]
  rw [show (∑ x : Fin η₁.sum, (0 : Matrix (Fin (2 * η₂.sum)) (Fin η₁.sum) ℝ)
      (realBlockDiagIndexEquiv η₂ ⟨j, c⟩) x * v (finSumFinEquiv (Sum.inl x))) = 0 from
      Finset.sum_eq_zero fun _ _ ↦ by simp, zero_add,
    ← (realBlockDiagIndexEquiv η₂).sum_comp, Fintype.sum_sigma, Finset.sum_eq_single j]
  · simp [mulVec_apply_eq_sum]
  · exact fun j' _ hj' ↦ Finset.sum_eq_zero fun d _ ↦ by
      simp [blockDiagonal'_apply_ne blocks₂ c d hj'.symm]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- The real Ayadi–Marzougui normal form subring `K_{η₁, η₂}(ℝ)` with `η₁`-blocks in `T_m(ℝ)` and
`η₂`-blocks in `B_m(ℝ)`. -/
noncomputable def ayadiMarzouguiRealSubring (η₁ η₂ : List ℕ) :
    Subring (Matrix (Fin (η₁.sum + 2 * η₂.sum)) (Fin (η₁.sum + 2 * η₂.sum)) ℝ) :=
  ((⨅ i : Fin η₁.length, (constDiagLowerTriangularSubring η₁[i] ℝ).comap
      (Pi.evalRingHom (fun i : Fin η₁.length ↦ Matrix (Fin η₁[i]) (Fin η₁[i]) ℝ) i)).prod
    (⨅ j : Fin η₂.length, (realComplexBlockSubring η₂[j]).comap
      (Pi.evalRingHom (fun j : Fin η₂.length ↦ Matrix (Fin (2 * η₂[j])) (Fin (2 * η₂[j])) ℝ)
        j))).map (ayadiMarzouguiRealHom η₁ η₂)

/-- Definitional unfolding of `PaperLib.Matrix.ayadiMarzouguiRealSubring`. -/
theorem ayadiMarzouguiRealSubring_def (η₁ η₂ : List ℕ) :
    ayadiMarzouguiRealSubring η₁ η₂ =
      ((⨅ i : Fin η₁.length, (constDiagLowerTriangularSubring η₁[i] ℝ).comap
          (Pi.evalRingHom (fun i : Fin η₁.length ↦ Matrix (Fin η₁[i]) (Fin η₁[i]) ℝ) i)).prod
        (⨅ j : Fin η₂.length, (realComplexBlockSubring η₂[j]).comap
          (Pi.evalRingHom (fun j : Fin η₂.length ↦ Matrix (Fin (2 * η₂[j])) (Fin (2 * η₂[j])) ℝ)
            j))).map (ayadiMarzouguiRealHom η₁ η₂) := by
  unfold ayadiMarzouguiRealSubring; rfl

/-- Membership characterization for `PaperLib.Matrix.ayadiMarzouguiRealSubring`. -/
@[grind =]
theorem mem_ayadiMarzouguiRealSubring {η₁ η₂ : List ℕ}
    {B : Matrix (Fin (η₁.sum + 2 * η₂.sum)) (Fin (η₁.sum + 2 * η₂.sum)) ℝ} :
    B ∈ ayadiMarzouguiRealSubring η₁ η₂ ↔
      ∃ (blocks₁ : ∀ i : Fin η₁.length,
          Matrix (Fin (@GetElem.getElem (List ℕ) (Fin η₁.length) ℕ _ _ η₁ i i.isLt))
            (Fin (@GetElem.getElem (List ℕ) (Fin η₁.length) ℕ _ _ η₁ i i.isLt)) ℝ)
        (blocks₂ : ∀ j : Fin η₂.length,
          Matrix (Fin (2 * @GetElem.getElem (List ℕ) (Fin η₂.length) ℕ _ _ η₂ j j.isLt))
            (Fin (2 * @GetElem.getElem (List ℕ) (Fin η₂.length) ℕ _ _ η₂ j j.isLt)) ℝ),
        (∀ i : Fin η₁.length, blocks₁ i ∈ constDiagLowerTriangularSubring
          (@GetElem.getElem (List ℕ) (Fin η₁.length) ℕ _ _ η₁ i i.isLt) ℝ) ∧
        (∀ j : Fin η₂.length, blocks₂ j ∈ realComplexBlockSubring
          (@GetElem.getElem (List ℕ) (Fin η₂.length) ℕ _ _ η₂ j j.isLt)) ∧
        ayadiMarzouguiRealHom η₁ η₂ (blocks₁, blocks₂) = B := by
  simp only [ayadiMarzouguiRealSubring_def, Subring.mem_map, Subring.mem_prod, Subring.mem_iInf,
    Subring.mem_comap, Pi.evalRingHom_apply, Prod.exists, and_assoc]

private lemma blockDiagListHom_eq_reindex {R : Type*} [Ring R] (η : List ℕ)
    (b : ∀ k : Fin η.length, Matrix (Fin η[k]) (Fin η[k]) R) :
    blockDiagListHom η b =
      reindex (blockDiagIndexEquiv η) (blockDiagIndexEquiv η) (blockDiagonal' b) := by
  rw [blockDiagListHom_def]; rfl

private lemma blockDiagSigma_append {R : Type*} [Ring R] (f : ℕ → ℕ)
    (sumf : List ℕ → ℕ) (hsum : ∀ l : List ℕ, (∑ k : Fin l.length, f l[k]) = sumf l)
    (P : ∀ n : ℕ, Matrix (Fin (f n)) (Fin (f n)) R → Prop)
    (hP : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) {M : Matrix (Fin (f n₁)) (Fin (f n₁)) R},
      P n₁ M → P n₂ (reindex (finCongr (congrArg f h)) (finCongr (congrArg f h)) M))
    (η₁ η₂ : List ℕ) (hApp : sumf η₁ + sumf η₂ = sumf (η₁ ++ η₂))
    (b₁ : ∀ k : Fin η₁.length, Matrix (Fin (f η₁[k])) (Fin (f η₁[k])) R) (hb₁ : ∀ k, P η₁[k] (b₁ k))
    (b₂ : ∀ k : Fin η₂.length, Matrix (Fin (f η₂[k])) (Fin (f η₂[k])) R)
    (hb₂ : ∀ k, P η₂[k] (b₂ k)) :
    let e (l : List ℕ) : ((k : Fin l.length) × Fin (f l[k])) ≃ Fin (sumf l) :=
      finSigmaFinEquiv.trans (finCongr (hsum l))
    let eSum : Fin (sumf η₁) ⊕ Fin (sumf η₂) ≃ Fin (sumf (η₁ ++ η₂)) :=
      finSumFinEquiv.trans (finCongr hApp)
    ∃ blocks : ∀ k : Fin (η₁ ++ η₂).length,
        Matrix (Fin (f (η₁ ++ η₂)[k])) (Fin (f (η₁ ++ η₂)[k])) R,
      (∀ k, P (η₁ ++ η₂)[k] (blocks k)) ∧
      reindex (e (η₁ ++ η₂)) (e (η₁ ++ η₂)) (blockDiagonal' blocks) =
        reindex eSum eSum (fromBlocks (reindex (e η₁) (e η₁) (blockDiagonal' b₁)) 0 0
          (reindex (e η₂) (e η₂) (blockDiagonal' b₂))) := by
  intro e eSum
  let blocks (k : Fin (η₁ ++ η₂).length) :
      Matrix (Fin (f (η₁ ++ η₂)[k])) (Fin (f (η₁ ++ η₂)[k])) R :=
    if h : k.1 < η₁.length then
      reindex (finCongr (congrArg f (List.getElem_append_left h).symm))
        (finCongr (congrArg f (List.getElem_append_left h).symm)) (b₁ ⟨k.1, h⟩)
    else
      reindex (finCongr (congrArg f (List.getElem_append_right (Nat.le_of_not_lt h)).symm))
        (finCongr (congrArg f (List.getElem_append_right (Nat.le_of_not_lt h)).symm))
        (b₂ ⟨k.1 - η₁.length, by have := k.isLt; simp only [List.length_append] at this; omega⟩)
  have hmap_lt (k : Fin (η₁ ++ η₂).length) (h : k.1 < η₁.length) (i : Fin (f (η₁ ++ η₂)[k])) :
      e (η₁ ++ η₂) ⟨k, i⟩ = eSum (Sum.inl (e η₁
        ⟨⟨k.1, h⟩, finCongr (congrArg f (List.getElem_append_left h)) i⟩)) := by
    ext; simp only [e, eSum, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
      finSigmaFinEquiv_apply, finSumFinEquiv_apply_left, Fin.val_castAdd]
    congr 1; exact Finset.sum_congr rfl fun a _ ↦
      congrArg f (List.getElem_append_left (lt_trans a.isLt h))
  have hmap_ge (k : Fin (η₁ ++ η₂).length) (h : ¬ k.1 < η₁.length) (i : Fin (f (η₁ ++ η₂)[k])) :
      let k₂ : Fin η₂.length :=
        ⟨k.1 - η₁.length, by have := k.isLt; simp only [List.length_append] at this; omega⟩
      e (η₁ ++ η₂) ⟨k, i⟩ = eSum (Sum.inr (e η₂ ⟨k₂,
        finCongr (congrArg f (List.getElem_append_right (Nat.le_of_not_lt h))) i⟩)) := by
    intro k₂
    ext; simp only [e, eSum, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
      finSigmaFinEquiv_apply, finSumFinEquiv_apply_right, Fin.val_natAdd]
    have hk_eq : k.1 = η₁.length + k₂.1 := by dsimp [k₂]; omega
    have hbij : (∑ a : Fin k.1, f (η₁ ++ η₂)[Fin.castLE k.isLt.le a]) =
        ∑ a : Fin (η₁.length + k₂.1), f (η₁ ++ η₂)[(Fin.castLE
          (by have := k₂.isLt; simp only [List.length_append]; omega) a :
            Fin (η₁ ++ η₂).length)] :=
      Finset.sum_bij (fun a _ ↦ ⟨a.1, hk_eq ▸ a.isLt⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj heq))
        (fun b _ ↦ ⟨⟨b.1, hk_eq.symm ▸ b.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        fun _ _ ↦ rfl
    rw [hbij, Fin.sum_univ_add, ← hsum η₁, add_assoc]
    congr 1
    · exact Finset.sum_congr rfl fun a _ ↦ congrArg f (List.getElem_append_left a.isLt)
    · congr 1; exact Finset.sum_congr rfl fun b _ ↦ by
        simp [List.getElem_append_right (Nat.le_add_right η₁.length b.1)]
  refine ⟨blocks, fun k ↦ ?_, ?_⟩
  · dsimp only [blocks]; split_ifs with h
    · exact hP (List.getElem_append_left h).symm (hb₁ ⟨k.1, h⟩)
    · exact hP (List.getElem_append_right (Nat.le_of_not_lt h)).symm (hb₂ ⟨k.1 - η₁.length, _⟩)
  · ext r s; obtain ⟨⟨k, i⟩, rfl⟩ := (e (η₁ ++ η₂)).surjective r
    obtain ⟨⟨k', j⟩, rfl⟩ := (e (η₁ ++ η₂)).surjective s
    simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    by_cases hk : k.1 < η₁.length <;> by_cases hk' : k'.1 < η₁.length
    · rw [hmap_lt k hk i, hmap_lt k' hk' j]
      simp only [Equiv.symm_apply_apply, fromBlocks_apply₁₁, submatrix_apply]
      by_cases heq : k = k'
      · subst heq; simp [blocks, hk]
      · rw [blockDiagonal'_apply_ne _ _ _ heq,
          blockDiagonal'_apply_ne b₁ _ _ fun h ↦ heq (Fin.ext (by simpa using congrArg Fin.val h))]
    · rw [hmap_lt k hk i, hmap_ge k' hk' j]; simp only [Equiv.symm_apply_apply, fromBlocks_apply₁₂]
      exact blockDiagonal'_apply_ne _ _ _ fun h ↦ by omega
    · rw [hmap_ge k hk i, hmap_lt k' hk' j]; simp only [Equiv.symm_apply_apply, fromBlocks_apply₂₁]
      exact blockDiagonal'_apply_ne _ _ _ fun h ↦ by omega
    · rw [hmap_ge k hk i, hmap_ge k' hk' j]
      simp only [Equiv.symm_apply_apply, fromBlocks_apply₂₂, submatrix_apply]
      by_cases heq : k = k'
      · subst heq; simp [blocks, hk]
      · rw [blockDiagonal'_apply_ne _ _ _ heq, blockDiagonal'_apply_ne b₂ _ _
          fun h ↦ heq (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]

/-- Concatenating two matrices in `ayadiMarzouguiComplexSubring` stays in
`ayadiMarzouguiComplexSubring R (η₁ ++ η₂)`. -/
theorem blockDiagListHom_append {R : Type*} [Ring R] (η₁ η₂ : List ℕ)
    (M₁ : Matrix (Fin η₁.sum) (Fin η₁.sum) R) (hM₁ : M₁ ∈ ayadiMarzouguiComplexSubring R η₁)
    (M₂ : Matrix (Fin η₂.sum) (Fin η₂.sum) R) (hM₂ : M₂ ∈ ayadiMarzouguiComplexSubring R η₂) :
    reindex (finSumFinEquiv.trans (finCongr List.sum_append.symm))
        (finSumFinEquiv.trans (finCongr List.sum_append.symm)) (fromBlocks M₁ 0 0 M₂) ∈
      ayadiMarzouguiComplexSubring R (η₁ ++ η₂) := by
  obtain ⟨b₁, hb₁, rfl⟩ := mem_ayadiMarzouguiComplexSubring.mp hM₁
  obtain ⟨b₂, hb₂, rfl⟩ := mem_ayadiMarzouguiComplexSubring.mp hM₂
  obtain ⟨blocks, hblocks, hEq⟩ := blockDiagSigma_append id List.sum (fun l ↦ by simp)
    (fun n M ↦ M ∈ constDiagLowerTriangularSubring n R)
    (fun {n₁ _} h _ hM ↦ by subst h; simpa using hM) η₁ η₂ List.sum_append.symm b₁ hb₁ b₂ hb₂
  refine mem_ayadiMarzouguiComplexSubring.mpr ⟨blocks, hblocks, ?_⟩
  rw [blockDiagListHom_eq_reindex, blockDiagListHom_eq_reindex, blockDiagListHom_eq_reindex]
  exact hEq

/-- Coordinate equivalence interleaving the real and complex blocks of two partitioned real normal
forms into `(η₁₁ ++ η₁₂, η₂₁ ++ η₂₂)`. -/
@[expose] def realAppendEquiv (η₁₁ η₂₁ η₁₂ η₂₂ : List ℕ) :
    Fin (η₁₁.sum + 2 * η₂₁.sum) ⊕ Fin (η₁₂.sum + 2 * η₂₂.sum) ≃
      Fin ((η₁₁ ++ η₁₂).sum + 2 * (η₂₁ ++ η₂₂).sum) :=
  ((finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)).trans
    ((finSumFinEquiv.trans (finCongr List.sum_append.symm)).sumCongr (finSumFinEquiv.trans
      (finCongr (by rw [List.sum_append, Nat.mul_add] :
        2 * η₂₁.sum + 2 * η₂₂.sum = 2 * (η₂₁ ++ η₂₂).sum))) |>.trans finSumFinEquiv)

/-- Definitional unfolding of `PaperLib.Matrix.realAppendEquiv`. -/
theorem realAppendEquiv_def (η₁₁ η₂₁ η₁₂ η₂₂ : List ℕ) :
    realAppendEquiv η₁₁ η₂₁ η₁₂ η₂₂ =
      ((finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)).trans
        ((finSumFinEquiv.trans (finCongr List.sum_append.symm)).sumCongr (finSumFinEquiv.trans
          (finCongr (by rw [List.sum_append, Nat.mul_add] :
            2 * η₂₁.sum + 2 * η₂₂.sum = 2 * (η₂₁ ++ η₂₂).sum))) |>.trans finSumFinEquiv) := rfl

/-- Concatenating two matrices in `ayadiMarzouguiRealSubring` along `realAppendEquiv` stays in
`ayadiMarzouguiRealSubring (η₁₁ ++ η₁₂) (η₂₁ ++ η₂₂)`. -/
theorem ayadiMarzouguiRealHom_append (η₁₁ η₂₁ η₁₂ η₂₂ : List ℕ)
    (M₁ : Matrix (Fin (η₁₁.sum + 2 * η₂₁.sum)) (Fin (η₁₁.sum + 2 * η₂₁.sum)) ℝ)
    (hM₁ : M₁ ∈ ayadiMarzouguiRealSubring η₁₁ η₂₁)
    (M₂ : Matrix (Fin (η₁₂.sum + 2 * η₂₂.sum)) (Fin (η₁₂.sum + 2 * η₂₂.sum)) ℝ)
    (hM₂ : M₂ ∈ ayadiMarzouguiRealSubring η₁₂ η₂₂) :
    reindex (realAppendEquiv η₁₁ η₂₁ η₁₂ η₂₂) (realAppendEquiv η₁₁ η₂₁ η₁₂ η₂₂)
        (fromBlocks M₁ 0 0 M₂) ∈ ayadiMarzouguiRealSubring (η₁₁ ++ η₁₂) (η₂₁ ++ η₂₂) := by
  obtain ⟨a₁, c₁, ha₁, hc₁, rfl⟩ := mem_ayadiMarzouguiRealSubring.mp hM₁
  obtain ⟨a₂, c₂, ha₂, hc₂, rfl⟩ := mem_ayadiMarzouguiRealSubring.mp hM₂
  obtain ⟨blocks₁, hblocks₁, hEq₁⟩ := blockDiagSigma_append id List.sum (fun l ↦ by simp)
    (fun n M ↦ M ∈ constDiagLowerTriangularSubring n ℝ)
    (fun {n₁ _} h _ hM ↦ by subst h; simpa using hM) η₁₁ η₁₂ List.sum_append.symm a₁ ha₁ a₂ ha₂
  obtain ⟨blocks₂, hblocks₂, hEq₂⟩ := blockDiagSigma_append (2 * ·) (fun l ↦ 2 * l.sum)
    (fun l ↦ by rw [← Finset.mul_sum]; simp) (fun n M ↦ M ∈ realComplexBlockSubring n)
    (fun {n₁ _} h _ hM ↦ by subst h; simpa using hM)
    η₂₁ η₂₂ (by rw [List.sum_append, Nat.mul_add]) c₁ hc₁ c₂ hc₂
  refine mem_ayadiMarzouguiRealSubring.mpr ⟨blocks₁, blocks₂, hblocks₁, hblocks₂, ?_⟩
  rw [ayadiMarzouguiRealHom_def, blockDiagListHom_eq_reindex, ayadiMarzouguiRealHom_def,
    ayadiMarzouguiRealHom_def, blockDiagListHom_eq_reindex, blockDiagListHom_eq_reindex]
  simp only [blockDiagIndexEquiv_def, realBlockDiagIndexEquiv_def] at hEq₁ hEq₂ ⊢; rw [hEq₁, hEq₂]
  let E : (Fin η₁₁.sum ⊕ Fin (2 * η₂₁.sum)) ⊕ (Fin η₁₂.sum ⊕ Fin (2 * η₂₂.sum)) ≃
      Fin ((η₁₁ ++ η₁₂).sum + 2 * (η₂₁ ++ η₂₂).sum) :=
    (finSumFinEquiv.sumCongr finSumFinEquiv).trans (realAppendEquiv η₁₁ η₂₁ η₁₂ η₂₂)
  ext r s; obtain ⟨(a | c) | (b | d), rfl⟩ := E.surjective r <;>
    obtain ⟨(a' | c') | (b' | d'), rfl⟩ := E.surjective s <;> simp [E, realAppendEquiv_def]

/-- Canonical cyclic vector `u_η : Fin η.sum → K` (`1` at index `0` of each block, `0` else). -/
def ayadiMarzouguiComplexVec (K : Type*) [Zero K] [One K] (η : List ℕ) : Fin η.sum → K :=
  fun r ↦ if ((blockDiagIndexEquiv η).symm r).2.1 = 0 then 1 else 0

/-- Definitional unfolding of `PaperLib.Matrix.ayadiMarzouguiComplexVec`. -/
theorem ayadiMarzouguiComplexVec_def (K : Type*) [Zero K] [One K] (η : List ℕ) (r : Fin η.sum) :
    ayadiMarzouguiComplexVec K η r = if ((blockDiagIndexEquiv η).symm r).2.1 = 0 then 1 else 0 := by
  unfold ayadiMarzouguiComplexVec; rfl

/-- Blockwise evaluation of `PaperLib.Matrix.ayadiMarzouguiComplexVec`. -/
@[simp, grind =]
theorem ayadiMarzouguiComplexVec_blockDiagIndexEquiv (K : Type*) [Zero K] [One K] (η : List ℕ)
    (k : Fin η.length) (i : Fin η[k]) :
    ayadiMarzouguiComplexVec K η (blockDiagIndexEquiv η ⟨k, i⟩) =
      if i.1 = 0 then 1 else 0 := by
  rw [ayadiMarzouguiComplexVec_def, (blockDiagIndexEquiv η).symm_apply_apply]

/-- Canonical real cyclic vector `u_{η₁, η₂}` (`1` at index `0` of each block, `0` else). -/
def ayadiMarzouguiRealVec (η₁ η₂ : List ℕ) : Fin (η₁.sum + 2 * η₂.sum) → ℝ :=
  Fin.addCases (ayadiMarzouguiComplexVec ℝ η₁)
    (fun r ↦ if ((realBlockDiagIndexEquiv η₂).symm r).2.1 = 0 then 1 else 0)

/-- Definitional unfolding of `PaperLib.Matrix.ayadiMarzouguiRealVec`. -/
theorem ayadiMarzouguiRealVec_def (η₁ η₂ : List ℕ) :
    ayadiMarzouguiRealVec η₁ η₂ = Fin.addCases (ayadiMarzouguiComplexVec ℝ η₁)
      (fun r ↦ if ((realBlockDiagIndexEquiv η₂).symm r).2.1 = 0 then 1 else 0) := by
  unfold ayadiMarzouguiRealVec; rfl

/-- Evaluation of `PaperLib.Matrix.ayadiMarzouguiRealVec` on the `η₁` block coordinates. -/
@[simp, grind =]
theorem ayadiMarzouguiRealVec_castAdd (η₁ η₂ : List ℕ) (r : Fin η₁.sum) :
    ayadiMarzouguiRealVec η₁ η₂ (Fin.castAdd (2 * η₂.sum) r) = ayadiMarzouguiComplexVec ℝ η₁ r := by
  simp [ayadiMarzouguiRealVec_def]

/-- Evaluation of `PaperLib.Matrix.ayadiMarzouguiRealVec` on the `2 * η₂` block coordinates. -/
@[simp, grind =]
theorem ayadiMarzouguiRealVec_natAdd (η₁ η₂ : List ℕ) (j : Fin η₂.length) (c : Fin (2 * η₂[j])) :
    ayadiMarzouguiRealVec η₁ η₂ (Fin.natAdd η₁.sum (realBlockDiagIndexEquiv η₂ ⟨j, c⟩)) =
      if c.1 = 0 then 1 else 0 := by
  rw [ayadiMarzouguiRealVec_def]; dsimp only; rw [Fin.addCases_right,
    (realBlockDiagIndexEquiv η₂).symm_apply_apply]

/-! ### 5. Cyclic-equation invertibility, invariant subspaces, and witnesses -/

/-- Over a field `K`, if `∀ m ∈ η, 0 < m`, `B ∈ ayadiMarzouguiComplexSubring K η`, and
`B.mulVec x = ayadiMarzouguiComplexVec K η`, then `IsUnit B`. -/
theorem isUnit_of_mem_ayadiMarzouguiComplexSubring_mulVec_eq {K : Type*} [Field K]
    {η : List ℕ} (hpos : ∀ m ∈ η, 0 < m)
    {B : Matrix (Fin η.sum) (Fin η.sum) K} (hB : B ∈ ayadiMarzouguiComplexSubring K η)
    {x : Fin η.sum → K} (hx : B.mulVec x = ayadiMarzouguiComplexVec K η) : IsUnit B := by
  obtain ⟨blocks, hblocks, rfl⟩ := mem_ayadiMarzouguiComplexSubring.mp hB
  refine (Pi.isUnit_iff.mpr fun k ↦ ?_).map (blockDiagListHom η)
  have hm : 0 < η[k] := hpos η[k] (List.getElem_mem _)
  refine isUnit_of_mem_constDiagLowerTriangularSubring hm (hblocks k) fun hzero ↦ ?_
  have heval := congrFun hx (blockDiagIndexEquiv η ⟨k, ⟨0, hm⟩⟩)
  rw [blockDiagListHom_mulVec_apply,
    mulVec_apply_zero_of_mem_constDiagLowerTriangularSubring hm (hblocks k), hzero, zero_mul,
    ayadiMarzouguiComplexVec_blockDiagIndexEquiv] at heval
  exact zero_ne_one heval

/-- If `∀ m ∈ η₁, 0 < m`, `∀ m ∈ η₂, 0 < m`, `B ∈ ayadiMarzouguiRealSubring η₁ η₂`, and
`B.mulVec x = ayadiMarzouguiRealVec η₁ η₂`, then `IsUnit B`. -/
theorem isUnit_of_mem_ayadiMarzouguiRealSubring_mulVec_eq
    {η₁ η₂ : List ℕ} (hpos₁ : ∀ m ∈ η₁, 0 < m) (hpos₂ : ∀ m ∈ η₂, 0 < m)
    {B : Matrix (Fin (η₁.sum + 2 * η₂.sum)) (Fin (η₁.sum + 2 * η₂.sum)) ℝ}
    (hB : B ∈ ayadiMarzouguiRealSubring η₁ η₂)
    {x : Fin (η₁.sum + 2 * η₂.sum) → ℝ} (hx : B.mulVec x = ayadiMarzouguiRealVec η₁ η₂) :
    IsUnit B := by
  obtain ⟨blocks₁, blocks₂, hblocks₁, hblocks₂, rfl⟩ := mem_ayadiMarzouguiRealSubring.mp hB
  refine (Prod.isUnit_iff.mpr ⟨Pi.isUnit_iff.mpr fun i ↦ ?_,
      Pi.isUnit_iff.mpr fun j ↦ ?_⟩).map (ayadiMarzouguiRealHom η₁ η₂)
  · have hm : 0 < η₁[i] := hpos₁ η₁[i] (List.getElem_mem _)
    refine isUnit_of_mem_constDiagLowerTriangularSubring hm (hblocks₁ i) fun hzero ↦ ?_
    dsimp only at hzero
    have heval := congrFun hx (Fin.castAdd (2 * η₂.sum) (blockDiagIndexEquiv η₁ ⟨i, ⟨0, hm⟩⟩))
    rw [ayadiMarzouguiRealHom_mulVec_castAdd,
      mulVec_apply_zero_of_mem_constDiagLowerTriangularSubring hm (hblocks₁ i), hzero, zero_mul,
      ayadiMarzouguiRealVec_castAdd, ayadiMarzouguiComplexVec_blockDiagIndexEquiv] at heval
    exact zero_ne_one heval
  · have hm : 0 < η₂[j] := hpos₂ η₂[j] (List.getElem_mem _)
    refine isUnit_of_mem_realComplexBlockSubring hm (hblocks₂ j) fun hzero ↦ ?_
    have heval := congrFun hx (Fin.natAdd η₁.sum (realBlockDiagIndexEquiv η₂ ⟨j, ⟨0, by omega⟩⟩))
    rw [ayadiMarzouguiRealHom_mulVec_natAdd,
      mulVec_apply_zero_of_mem_realComplexBlockSubring hm (hblocks₂ j), hzero,
      ayadiMarzouguiRealVec_natAdd] at heval
    simp at heval

private lemma single_comp_injective {α β R : Type*} [DecidableEq α] [DecidableEq β] [Zero R]
    {f : α → β} (hf : Function.Injective f) (a : α) (r : R) :
    (fun x ↦ (Pi.single (f a) r : β → R) (f x)) = Pi.single a r := by
  ext x; by_cases hx : x = a
  · subst hx; simp
  · rw [Pi.single_eq_of_ne (fun h ↦ hx (hf h)), Pi.single_eq_of_ne hx]

private lemma single_span_ne_top {N : ℕ} {R : Type*} [Ring R] [Nontrivial R]
    (hN : 2 ≤ N) (idx : Fin N) :
    Submodule.span R ({Pi.single idx (1 : R)} : Set (Fin N → R)) ≠ ⊤ := fun htop ↦ by
  let c : Fin N := ⟨if idx.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hc : c ≠ idx := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [c] at hv; split_ifs at hv <;> omega
  obtain ⟨_, hr⟩ := Submodule.mem_span_singleton.mp
    (htop.symm ▸ Submodule.mem_top : (Pi.single c (1 : R) : Fin N → R) ∈ _)
  have hval := congrFun hr c; simp [Pi.single_eq_of_ne hc] at hval

private lemma pair_span_ne_top {N : ℕ} {R : Type*} [Ring R] [Nontrivial R]
    (hN : 3 ≤ N) (idx₁ idx₂ : Fin N) (hsucc : idx₂.1 = idx₁.1 + 1) :
    Submodule.span R ({Pi.single idx₁ (1 : R), Pi.single idx₂ (1 : R)} : Set (Fin N → R)) ≠ ⊤ :=
  fun htop ↦ by
  let c : Fin N := ⟨if idx₁.1 = 0 then 2 else 0, by split_ifs <;> omega⟩
  have hc₁ : c ≠ idx₁ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [c] at hv; split_ifs at hv <;> omega
  have hc₂ : c ≠ idx₂ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [c] at hv; split_ifs at hv <;> omega
  obtain ⟨_, _, hab⟩ := Submodule.mem_span_pair.mp
    (htop.symm ▸ Submodule.mem_top : (Pi.single c (1 : R) : Fin N → R) ∈ _)
  have hval := congrFun hab c; simp [Pi.single_eq_of_ne hc₁, Pi.single_eq_of_ne hc₂] at hval

/-- For `η ≠ []` with positive parts, `B ∈ ayadiMarzouguiComplexSubring K η` scales `e_{η[0] - 1}`
by `(B.mulVec (ayadiMarzouguiComplexVec K η))_0`. -/
theorem mulVec_firstBlockLast_of_mem_ayadiMarzouguiComplexSubring {K : Type*} [Ring K]
    {η : List ℕ} (hne : η ≠ []) (hpos : ∀ m ∈ η, 0 < m)
    {B : Matrix (Fin η.sum) (Fin η.sum) K} (hB : B ∈ ayadiMarzouguiComplexSubring K η) :
    B.mulVec (Pi.single ⟨η.head hne - 1,
        lt_of_lt_of_le (Nat.sub_lt (hpos _ (List.head_mem hne)) zero_lt_one)
          (List.le_sum_of_mem (List.head_mem hne))⟩ 1) =
      (B.mulVec (ayadiMarzouguiComplexVec K η)
        ⟨0, lt_of_lt_of_le (hpos _ (List.head_mem hne))
          (List.le_sum_of_mem (List.head_mem hne))⟩) •
        Pi.single ⟨η.head hne - 1,
          lt_of_lt_of_le (Nat.sub_lt (hpos _ (List.head_mem hne)) zero_lt_one)
            (List.le_sum_of_mem (List.head_mem hne))⟩ 1 := by
  obtain ⟨blocks, hblocks, rfl⟩ := mem_ayadiMarzouguiComplexSubring.mp hB
  let k₀ : Fin η.length := ⟨0, List.length_pos_iff.mpr hne⟩
  have hm₀ : 0 < η[k₀] := hpos _ (List.getElem_mem _)
  let last₀ : Fin η[k₀] := ⟨η[k₀] - 1, Nat.sub_lt hm₀ zero_lt_one⟩
  have h0_lt : 0 < η.sum := lt_of_lt_of_le (hpos _ (List.head_mem hne))
    (List.le_sum_of_mem (List.head_mem hne))
  have hcyc : (blockDiagListHom η blocks).mulVec (ayadiMarzouguiComplexVec K η) ⟨0, h0_lt⟩ =
      blocks k₀ ⟨0, hm₀⟩ ⟨0, hm₀⟩ := by
    rw [show (⟨0, h0_lt⟩ : Fin η.sum) = blockDiagIndexEquiv η ⟨k₀, ⟨0, hm₀⟩⟩ from by ext; simp [k₀],
      blockDiagListHom_mulVec_apply,
      mulVec_apply_zero_of_mem_constDiagLowerTriangularSubring hm₀ (hblocks k₀),
      ayadiMarzouguiComplexVec_blockDiagIndexEquiv]; simp
  rw [hcyc, show (⟨η.head hne - 1, _⟩ : Fin η.sum) = blockDiagIndexEquiv η ⟨k₀, last₀⟩ from by
    ext; simp [k₀, last₀, blockDiagIndexEquiv, List.head_eq_getElem hne]]
  ext r; obtain ⟨⟨k, i⟩, rfl⟩ :=
    (blockDiagIndexEquiv η).surjective r; rw [blockDiagListHom_mulVec_apply]
  by_cases hk : k = k₀
  · subst hk
    have hs := single_comp_injective (fun a b h ↦ eq_of_heq (Sigma.mk.inj_iff.mp
      ((blockDiagIndexEquiv η).injective h)).2) last₀ (1 : K)
    rw [hs, mulVec_last_of_mem_constDiagLowerTriangularSubring hm₀ (hblocks k₀),
      Pi.smul_apply, Pi.smul_apply, congrFun hs i]
  · have hne_k (j : Fin η[k]) : blockDiagIndexEquiv η ⟨k, j⟩ ≠ blockDiagIndexEquiv η ⟨k₀, last₀⟩ :=
      fun h ↦ hk (Sigma.mk.inj_iff.mp ((blockDiagIndexEquiv η).injective h)).1
    rw [show (fun j : Fin η[k] ↦ (Pi.single (blockDiagIndexEquiv η ⟨k₀, last₀⟩) (1 : K) :
        Fin η.sum → K) (blockDiagIndexEquiv η ⟨k, j⟩)) = 0 from
        funext fun j ↦ Pi.single_eq_of_ne (hne_k j) _,
      mulVec_zero, Pi.zero_apply, Pi.smul_apply, Pi.single_eq_of_ne (hne_k i), smul_zero]

/-- The canonical invariant line `K · e_{η[0] - 1}` for `ayadiMarzouguiComplexSubring K η`. -/
def ayadiMarzouguiComplexLine (K : Type*) [CommRing K] {η : List ℕ}
    (hne : η ≠ []) (hpos : ∀ m ∈ η, 0 < m) : Submodule K (Fin η.sum → K) :=
  Submodule.span K ({Pi.single ⟨η.head hne - 1,
    lt_of_lt_of_le (Nat.sub_lt (hpos _ (List.head_mem hne)) zero_lt_one)
      (List.le_sum_of_mem (List.head_mem hne))⟩ (1 : K)} : Set (Fin η.sum → K))

/-- Definitional unfolding of `PaperLib.Matrix.ayadiMarzouguiComplexLine`. -/
theorem ayadiMarzouguiComplexLine_def (K : Type*) [CommRing K] {η : List ℕ}
    (hne : η ≠ []) (hpos : ∀ m ∈ η, 0 < m) :
    ayadiMarzouguiComplexLine K hne hpos =
      Submodule.span K {Pi.single ⟨η.head hne - 1,
        lt_of_lt_of_le (Nat.sub_lt (hpos _ (List.head_mem hne)) zero_lt_one)
          (List.le_sum_of_mem (List.head_mem hne))⟩ (1 : K)} := by
  unfold ayadiMarzouguiComplexLine; rfl

/-- `ayadiMarzouguiComplexLine K hne hpos` is invariant under `ayadiMarzouguiComplexSubring K η`. -/
theorem mulVec_mem_ayadiMarzouguiComplexLine {K : Type*} [CommRing K] {η : List ℕ}
    (hne : η ≠ []) (hpos : ∀ m ∈ η, 0 < m)
    {B : Matrix (Fin η.sum) (Fin η.sum) K} (hB : B ∈ ayadiMarzouguiComplexSubring K η)
    {v : Fin η.sum → K} (hv : v ∈ ayadiMarzouguiComplexLine K hne hpos) :
    B.mulVec v ∈ ayadiMarzouguiComplexLine K hne hpos := by
  rw [ayadiMarzouguiComplexLine_def, Submodule.mem_span_singleton] at hv ⊢; obtain ⟨c, rfl⟩ := hv
  rw [mulVec_smul, mulVec_firstBlockLast_of_mem_ayadiMarzouguiComplexSubring hne hpos hB, smul_smul]
  exact ⟨_, rfl⟩

/-- `ayadiMarzouguiComplexLine K hne hpos` is nonzero and proper whenever `2 ≤ η.sum`. -/
theorem ayadiMarzouguiComplexLine_nontrivial {K : Type*} [CommRing K] [Nontrivial K] {η : List ℕ}
    (hne : η ≠ []) (hpos : ∀ m ∈ η, 0 < m) (hsum : 2 ≤ η.sum) :
    ayadiMarzouguiComplexLine K hne hpos ≠ ⊥ ∧ ayadiMarzouguiComplexLine K hne hpos ≠ ⊤ := by
  let idx : Fin η.sum := ⟨η.head hne - 1, lt_of_lt_of_le
    (Nat.sub_lt (hpos _ (List.head_mem hne)) zero_lt_one) (List.le_sum_of_mem (List.head_mem hne))⟩
  refine ⟨fun hbot ↦ ?_, single_span_ne_top hsum idx⟩
  have hmem : (Pi.single idx (1 : K) : Fin η.sum → K) ∈ ayadiMarzouguiComplexLine K hne hpos :=
    Submodule.subset_span rfl
  rw [hbot, Submodule.mem_bot] at hmem; simpa using congrFun hmem idx

/-- For `η₁ ≠ []` with positive parts, `B ∈ ayadiMarzouguiRealSubring η₁ η₂` scales `e_{η₁[0] - 1}`
by `(B.mulVec (ayadiMarzouguiRealVec η₁ η₂))_0`. -/
theorem mulVec_firstRealBlockLast_of_mem_ayadiMarzouguiRealSubring
    {η₁ η₂ : List ℕ} (hne₁ : η₁ ≠ []) (hpos₁ : ∀ m ∈ η₁, 0 < m)
    {B : Matrix (Fin (η₁.sum + 2 * η₂.sum)) (Fin (η₁.sum + 2 * η₂.sum)) ℝ}
    (hB : B ∈ ayadiMarzouguiRealSubring η₁ η₂) :
    B.mulVec (Pi.single ⟨η₁.head hne₁ - 1, lt_of_lt_of_le (lt_of_lt_of_le
        (Nat.sub_lt (hpos₁ _ (List.head_mem hne₁)) zero_lt_one)
        (List.le_sum_of_mem (List.head_mem hne₁))) (Nat.le_add_right _ _)⟩ 1) =
      (B.mulVec (ayadiMarzouguiRealVec η₁ η₂) ⟨0, lt_of_lt_of_le (lt_of_lt_of_le
        (hpos₁ _ (List.head_mem hne₁)) (List.le_sum_of_mem (List.head_mem hne₁)))
        (Nat.le_add_right _ _)⟩) •
        Pi.single ⟨η₁.head hne₁ - 1, lt_of_lt_of_le (lt_of_lt_of_le
          (Nat.sub_lt (hpos₁ _ (List.head_mem hne₁)) zero_lt_one)
          (List.le_sum_of_mem (List.head_mem hne₁))) (Nat.le_add_right _ _)⟩ 1 := by
  obtain ⟨blocks₁, blocks₂, hblocks₁, _, rfl⟩ := mem_ayadiMarzouguiRealSubring.mp hB
  have hc := mulVec_firstBlockLast_of_mem_ayadiMarzouguiComplexSubring hne₁ hpos₁
    (mem_ayadiMarzouguiComplexSubring.mpr ⟨blocks₁, hblocks₁, rfl⟩)
  have hinj : Function.Injective (Fin.castAdd (2 * η₂.sum) : Fin η₁.sum → _) :=
    fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
  have h0_lt : 0 < η₁.sum := lt_of_lt_of_le (hpos₁ _ (List.head_mem hne₁))
    (List.le_sum_of_mem (List.head_mem hne₁))
  have hcyc : (ayadiMarzouguiRealHom η₁ η₂ (blocks₁, blocks₂)).mulVec
      (ayadiMarzouguiRealVec η₁ η₂) ⟨0, lt_of_lt_of_le h0_lt (Nat.le_add_right _ _)⟩ =
      (blockDiagListHom η₁ blocks₁).mulVec (ayadiMarzouguiComplexVec ℝ η₁) ⟨0, h0_lt⟩ := by
    obtain ⟨⟨i, a⟩, hi0⟩ := (blockDiagIndexEquiv η₁).surjective ⟨0, h0_lt⟩
    rw [show (⟨0, lt_of_lt_of_le h0_lt (Nat.le_add_right _ _)⟩ : Fin _) =
        Fin.castAdd (2 * η₂.sum) (blockDiagIndexEquiv η₁ ⟨i, a⟩) from by
      ext; simpa using (congrArg Fin.val hi0).symm,
      ayadiMarzouguiRealHom_mulVec_castAdd, ← hi0, blockDiagListHom_mulVec_apply]; simp
  let idxL : Fin η₁.sum := ⟨η₁.head hne₁ - 1, lt_of_lt_of_le
    (Nat.sub_lt (hpos₁ _ (List.head_mem hne₁)) zero_lt_one)
    (List.le_sum_of_mem (List.head_mem hne₁))⟩
  rw [hcyc, show (⟨η₁.head hne₁ - 1, _⟩ : Fin _) = Fin.castAdd (2 * η₂.sum) idxL from rfl]
  ext r; obtain ⟨r₁ | r₂, rfl⟩ := finSumFinEquiv.surjective r
  · obtain ⟨⟨i, a⟩, rfl⟩ := (blockDiagIndexEquiv η₁).surjective r₁
    simp only [finSumFinEquiv_apply_left, ayadiMarzouguiRealHom_mulVec_castAdd, Pi.smul_apply]
    have hs := single_comp_injective hinj idxL (1 : ℝ)
    rw [show (fun b : Fin η₁[i] ↦ (Pi.single (Fin.castAdd (2 * η₂.sum) idxL) (1 : ℝ) :
        Fin _ → ℝ) (Fin.castAdd (2 * η₂.sum) (blockDiagIndexEquiv η₁ ⟨i, b⟩))) =
        fun b ↦ (Pi.single idxL (1 : ℝ) : Fin _ → ℝ) (blockDiagIndexEquiv η₁ ⟨i, b⟩) from
      funext fun b ↦ congrFun hs _, ← blockDiagListHom_mulVec_apply, hc, Pi.smul_apply,
        congrFun hs _]
  · obtain ⟨⟨j, c⟩, rfl⟩ := (realBlockDiagIndexEquiv η₂).surjective r₂
    simp only [finSumFinEquiv_apply_right, ayadiMarzouguiRealHom_mulVec_natAdd, Pi.smul_apply]
    have hne (d : Fin (2 * η₂[j])) :
        Fin.natAdd η₁.sum (realBlockDiagIndexEquiv η₂ ⟨j, d⟩) ≠ Fin.castAdd (2 * η₂.sum) idxL :=
      fun h ↦ by have hv := congrArg Fin.val h; simp at hv; have := idxL.isLt; omega
    rw [show (fun d : Fin (2 * η₂[j]) ↦ (Pi.single (Fin.castAdd (2 * η₂.sum) idxL) (1 : ℝ) :
        Fin _ → ℝ) (Fin.natAdd η₁.sum (realBlockDiagIndexEquiv η₂ ⟨j, d⟩))) = 0 from
        funext fun d ↦ Pi.single_eq_of_ne (hne d) _,
      mulVec_zero, Pi.zero_apply, Pi.single_eq_of_ne (hne c), smul_zero]

/-- The canonical invariant line `ℝ · e_{η₁[0] - 1}` for `ayadiMarzouguiRealSubring η₁ η₂`. -/
noncomputable def ayadiMarzouguiRealLine {η₁ : List ℕ} (η₂ : List ℕ)
    (hne₁ : η₁ ≠ []) (hpos₁ : ∀ m ∈ η₁, 0 < m) : Submodule ℝ (Fin (η₁.sum + 2 * η₂.sum) → ℝ) :=
  Submodule.span ℝ {Pi.single ⟨η₁.head hne₁ - 1, lt_of_lt_of_le (lt_of_lt_of_le
    (Nat.sub_lt (hpos₁ _ (List.head_mem hne₁)) zero_lt_one)
    (List.le_sum_of_mem (List.head_mem hne₁))) (Nat.le_add_right _ _)⟩ (1 : ℝ)}

/-- Definitional unfolding of `PaperLib.Matrix.ayadiMarzouguiRealLine`. -/
theorem ayadiMarzouguiRealLine_def {η₁ : List ℕ} (η₂ : List ℕ)
    (hne₁ : η₁ ≠ []) (hpos₁ : ∀ m ∈ η₁, 0 < m) :
    ayadiMarzouguiRealLine η₂ hne₁ hpos₁ =
      Submodule.span ℝ {Pi.single ⟨η₁.head hne₁ - 1,
        lt_of_lt_of_le (lt_of_lt_of_le (Nat.sub_lt (hpos₁ _ (List.head_mem hne₁)) zero_lt_one)
          (List.le_sum_of_mem (List.head_mem hne₁))) (Nat.le_add_right _ _)⟩ (1 : ℝ)} := by
  unfold ayadiMarzouguiRealLine; rfl

/-- `ayadiMarzouguiRealLine η₂ hne₁ hpos₁` is invariant under `ayadiMarzouguiRealSubring η₁ η₂`. -/
theorem mulVec_mem_ayadiMarzouguiRealLine {η₁ η₂ : List ℕ}
    (hne₁ : η₁ ≠ []) (hpos₁ : ∀ m ∈ η₁, 0 < m)
    {B : Matrix (Fin (η₁.sum + 2 * η₂.sum)) (Fin (η₁.sum + 2 * η₂.sum)) ℝ}
    (hB : B ∈ ayadiMarzouguiRealSubring η₁ η₂)
    {v : Fin (η₁.sum + 2 * η₂.sum) → ℝ} (hv : v ∈ ayadiMarzouguiRealLine η₂ hne₁ hpos₁) :
    B.mulVec v ∈ ayadiMarzouguiRealLine η₂ hne₁ hpos₁ := by
  rw [ayadiMarzouguiRealLine_def, Submodule.mem_span_singleton] at hv ⊢; obtain ⟨c, rfl⟩ := hv
  rw [mulVec_smul, mulVec_firstRealBlockLast_of_mem_ayadiMarzouguiRealSubring hne₁ hpos₁ hB,
    smul_smul]
  exact ⟨_, rfl⟩

/-- `ayadiMarzouguiRealLine η₂ hne₁ hpos₁` is nonzero and proper for `2 ≤ η₁.sum + 2 * η₂.sum`. -/
theorem ayadiMarzouguiRealLine_nontrivial {η₁ η₂ : List ℕ}
    (hne₁ : η₁ ≠ []) (hpos₁ : ∀ m ∈ η₁, 0 < m) (hsum : 2 ≤ η₁.sum + 2 * η₂.sum) :
    ayadiMarzouguiRealLine η₂ hne₁ hpos₁ ≠ ⊥ ∧ ayadiMarzouguiRealLine η₂ hne₁ hpos₁ ≠ ⊤ := by
  let idx : Fin (η₁.sum + 2 * η₂.sum) := ⟨η₁.head hne₁ - 1, lt_of_lt_of_le (lt_of_lt_of_le
    (Nat.sub_lt (hpos₁ _ (List.head_mem hne₁)) zero_lt_one)
    (List.le_sum_of_mem (List.head_mem hne₁))) (Nat.le_add_right _ _)⟩
  refine ⟨fun hbot ↦ ?_, single_span_ne_top hsum idx⟩
  have hmem : (Pi.single idx (1 : ℝ) : Fin _ → ℝ) ∈ ayadiMarzouguiRealLine η₂ hne₁ hpos₁ :=
    Submodule.subset_span rfl
  rw [hbot, Submodule.mem_bot] at hmem; simpa using congrFun hmem idx

private lemma firstComplexBlock_last_both {η₂ : List ℕ} (hne₂ : η₂ ≠ [])
    (hpos₂ : ∀ m ∈ η₂, 0 < m)
    {B : Matrix (Fin ([].sum + 2 * η₂.sum)) (Fin ([].sum + 2 * η₂.sum)) ℝ}
    (hB : B ∈ ayadiMarzouguiRealSubring [] η₂) :
    let h := hpos₂ _ (List.head_mem hne₂)
    let hl := List.le_sum_of_mem (List.head_mem hne₂)
    (B.mulVec (Pi.single ⟨2 * η₂.head hne₂ - 2, by omega⟩ 1) =
      (B.mulVec (ayadiMarzouguiRealVec [] η₂) ⟨0, by omega⟩) •
        Pi.single ⟨2 * η₂.head hne₂ - 2, by omega⟩ 1 +
      (B.mulVec (ayadiMarzouguiRealVec [] η₂) ⟨1, by omega⟩) •
        Pi.single ⟨2 * η₂.head hne₂ - 1, by omega⟩ 1) ∧
    (B.mulVec (Pi.single ⟨2 * η₂.head hne₂ - 1, by omega⟩ 1) =
      -(B.mulVec (ayadiMarzouguiRealVec [] η₂) ⟨1, by omega⟩) •
        Pi.single ⟨2 * η₂.head hne₂ - 2, by omega⟩ 1 +
      (B.mulVec (ayadiMarzouguiRealVec [] η₂) ⟨0, by omega⟩) •
        Pi.single ⟨2 * η₂.head hne₂ - 1, by omega⟩ 1) := by
  obtain ⟨blocks₁, blocks₂, _, hblocks₂, rfl⟩ := mem_ayadiMarzouguiRealSubring.mp hB
  have hlen : 0 < η₂.length := List.length_pos_iff.mpr hne₂
  let j₀ : Fin η₂.length := ⟨0, hlen⟩
  have hm₀ : 0 < η₂[j₀] := hpos₂ _ (List.getElem_mem _)
  have hhead : η₂.head hne₂ = η₂[j₀] := List.head_eq_getElem hne₂
  let emb (d : Fin (2 * η₂[j₀])) : Fin ([].sum + 2 * η₂.sum) :=
    Fin.natAdd [].sum (realBlockDiagIndexEquiv η₂ ⟨j₀, d⟩)
  have hinj : Function.Injective emb := fun x y h ↦ eq_of_heq (Sigma.mk.inj_iff.mp
    ((realBlockDiagIndexEquiv η₂).injective (Fin.ext (by simpa [emb] using congrArg Fin.val h)))).2
  have hcyc (d : Fin (2 * η₂[j₀])) : (ayadiMarzouguiRealHom [] η₂ (blocks₁, blocks₂)).mulVec
      (ayadiMarzouguiRealVec [] η₂) (emb d) =
      (blocks₂ j₀).mulVec (Pi.single ⟨0, Nat.zero_lt_of_lt d.isLt⟩ 1) d := by
    rw [ayadiMarzouguiRealHom_mulVec_natAdd]; congr 1; ext e
    rw [ayadiMarzouguiRealVec_natAdd]; split_ifs with he
    · rw [show e = ⟨0, Nat.zero_lt_of_lt d.isLt⟩ from Fin.ext he, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (fun h ↦ he (congrArg Fin.val h))]
  have htr (k k₀ k₁ : Fin (2 * η₂[j₀])) (a b : ℝ)
      (hblk : (blocks₂ j₀).mulVec (Pi.single k (1 : ℝ)) = a • Pi.single k₀ 1 + b • Pi.single k₁ 1) :
      (ayadiMarzouguiRealHom [] η₂ (blocks₁, blocks₂)).mulVec (Pi.single (emb k) 1) =
        a • Pi.single (emb k₀) 1 + b • Pi.single (emb k₁) 1 := by
    ext r; obtain ⟨x | r₂, rfl⟩ := finSumFinEquiv.surjective r
    · exact Fin.elim0 x
    · obtain ⟨⟨j, c⟩, rfl⟩ := (realBlockDiagIndexEquiv η₂).surjective r₂
      simp only [finSumFinEquiv_apply_right, ayadiMarzouguiRealHom_mulVec_natAdd, Pi.add_apply,
        Pi.smul_apply]
      by_cases hj : j = j₀
      · subst hj; rw [single_comp_injective hinj k 1, hblk, Pi.add_apply, Pi.smul_apply,
          Pi.smul_apply, congrFun (single_comp_injective hinj k₀ 1) c,
          congrFun (single_comp_injective hinj k₁ 1) c]
      · have hne (m d : _) : Fin.natAdd [].sum (realBlockDiagIndexEquiv η₂ ⟨j, d⟩) ≠ emb m :=
          fun h ↦ hj (Sigma.mk.inj_iff.mp ((realBlockDiagIndexEquiv η₂).injective
            (Fin.ext (by simpa [emb] using congrArg Fin.val h)))).1
        rw [show (fun d ↦ (Pi.single (emb k) (1 : ℝ) : Fin _ → ℝ)
            (Fin.natAdd [].sum (realBlockDiagIndexEquiv η₂ ⟨j, d⟩))) = 0 from
            funext fun d ↦ Pi.single_eq_of_ne (hne k d) _,
          mulVec_zero, Pi.zero_apply, Pi.single_eq_of_ne (hne k₀ c),
          Pi.single_eq_of_ne (hne k₁ c), smul_zero, smul_zero, add_zero]
  have hemb (m : ℕ) (hm : m < 2 * η₂[j₀]) (hmN : m < [].sum + 2 * η₂.sum) :
      (⟨m, hmN⟩ : Fin ([].sum + 2 * η₂.sum)) = emb ⟨m, hm⟩ := by ext; simp [emb, j₀]
  have hle : η₂[j₀] ≤ η₂.sum := List.le_sum_of_mem (List.getElem_mem _)
  have hfix (k : Fin (2 * η₂[j₀])) (a b : ℝ)
      (hblk : (blocks₂ j₀).mulVec (Pi.single k (1 : ℝ)) =
        a • Pi.single ⟨2 * η₂[j₀] - 2, by omega⟩ 1 + b • Pi.single ⟨2 * η₂[j₀] - 1, by omega⟩ 1) :
      (ayadiMarzouguiRealHom [] η₂ (blocks₁, blocks₂)).mulVec
          (Pi.single ⟨k.1, by have := k.isLt; omega⟩ 1) =
        a • Pi.single ⟨2 * η₂[j₀] - 2, by omega⟩ 1 +
          b • Pi.single ⟨2 * η₂[j₀] - 1, by omega⟩ 1 := by
    have h := htr k ⟨2 * η₂[j₀] - 2, by omega⟩ ⟨2 * η₂[j₀] - 1, by omega⟩ a b hblk
    rwa [← hemb (2 * η₂[j₀] - 2) (by omega) _, ← hemb (2 * η₂[j₀] - 1) (by omega) _,
      ← hemb k.1 k.isLt _] at h
  refine ⟨?_, ?_⟩
  · have h := hfix ⟨2 * η₂[j₀] - 2, by omega⟩ _ _
      (by simpa only [hhead] using mulVec_lastEven_of_mem_realComplexBlockSubring hm₀ (hblocks₂ j₀))
    rw [← hcyc ⟨0, by omega⟩, ← hcyc ⟨1, by omega⟩, ← hemb 0 (by omega) _,
      ← hemb 1 (by omega) _] at h; simpa only [hhead] using h
  · have h := hfix ⟨2 * η₂[j₀] - 1, by omega⟩ _ _
      (by simpa only [hhead] using mulVec_lastOdd_of_mem_realComplexBlockSubring hm₀ (hblocks₂ j₀))
    rw [← hcyc ⟨0, by omega⟩, ← hcyc ⟨1, by omega⟩, ← hemb 0 (by omega) _,
      ← hemb 1 (by omega) _] at h; simpa only [hhead] using h

/-- When `η₁ = []` and `η₂ ≠ []` has positive parts, `B ∈ ayadiMarzouguiRealSubring η₁ η₂` acts on
`e_{2 * η₂[0] - 2}` via the first two coordinates of `B.mulVec (ayadiMarzouguiRealVec η₁ η₂)`. -/
theorem mulVec_firstComplexBlockLastEven_of_mem_ayadiMarzouguiRealSubring
    {η₁ η₂ : List ℕ} (h₁ : η₁ = []) (hne₂ : η₂ ≠ []) (hpos₂ : ∀ m ∈ η₂, 0 < m)
    {B : Matrix (Fin (η₁.sum + 2 * η₂.sum)) (Fin (η₁.sum + 2 * η₂.sum)) ℝ}
    (hB : B ∈ ayadiMarzouguiRealSubring η₁ η₂) :
    B.mulVec (Pi.single ⟨2 * η₂.head hne₂ - 2, by
        have := hpos₂ _ (List.head_mem hne₂); have := List.le_sum_of_mem (List.head_mem hne₂)
        omega⟩ 1) =
      (B.mulVec (ayadiMarzouguiRealVec η₁ η₂) ⟨0, by
        have := hpos₂ _ (List.head_mem hne₂); have := List.le_sum_of_mem (List.head_mem hne₂)
        omega⟩) • Pi.single ⟨2 * η₂.head hne₂ - 2, by
          have := hpos₂ _ (List.head_mem hne₂); have := List.le_sum_of_mem (List.head_mem hne₂)
          omega⟩ 1 +
      (B.mulVec (ayadiMarzouguiRealVec η₁ η₂) ⟨1, by
        have := hpos₂ _ (List.head_mem hne₂); have := List.le_sum_of_mem (List.head_mem hne₂)
        omega⟩) • Pi.single ⟨2 * η₂.head hne₂ - 1, by
          have := hpos₂ _ (List.head_mem hne₂); have := List.le_sum_of_mem (List.head_mem hne₂)
          omega⟩ 1 := by
  subst h₁; exact (firstComplexBlock_last_both hne₂ hpos₂ hB).1

/-- When `η₁ = []` and `η₂ ≠ []` has positive parts, `B ∈ ayadiMarzouguiRealSubring η₁ η₂` acts on
`e_{2 * η₂[0] - 1}` via the first two coordinates of `B.mulVec (ayadiMarzouguiRealVec η₁ η₂)`. -/
theorem mulVec_firstComplexBlockLastOdd_of_mem_ayadiMarzouguiRealSubring
    {η₁ η₂ : List ℕ} (h₁ : η₁ = []) (hne₂ : η₂ ≠ []) (hpos₂ : ∀ m ∈ η₂, 0 < m)
    {B : Matrix (Fin (η₁.sum + 2 * η₂.sum)) (Fin (η₁.sum + 2 * η₂.sum)) ℝ}
    (hB : B ∈ ayadiMarzouguiRealSubring η₁ η₂) :
    B.mulVec (Pi.single ⟨2 * η₂.head hne₂ - 1, by
        have := hpos₂ _ (List.head_mem hne₂); have := List.le_sum_of_mem (List.head_mem hne₂)
        omega⟩ 1) =
      -(B.mulVec (ayadiMarzouguiRealVec η₁ η₂) ⟨1, by
        have := hpos₂ _ (List.head_mem hne₂); have := List.le_sum_of_mem (List.head_mem hne₂)
        omega⟩) • Pi.single ⟨2 * η₂.head hne₂ - 2, by
          have := hpos₂ _ (List.head_mem hne₂); have := List.le_sum_of_mem (List.head_mem hne₂)
          omega⟩ 1 +
      (B.mulVec (ayadiMarzouguiRealVec η₁ η₂) ⟨0, by
        have := hpos₂ _ (List.head_mem hne₂); have := List.le_sum_of_mem (List.head_mem hne₂)
        omega⟩) • Pi.single ⟨2 * η₂.head hne₂ - 1, by
          have := hpos₂ _ (List.head_mem hne₂); have := List.le_sum_of_mem (List.head_mem hne₂)
          omega⟩ 1 := by
  subst h₁; exact (firstComplexBlock_last_both hne₂ hpos₂ hB).2

/-- The canonical invariant plane `ℝ · e_{2 * η₂[0] - 2} ⊕ ℝ · e_{2 * η₂[0] - 1}` for
`ayadiMarzouguiRealSubring [] η₂` (`η₂ ≠ []` with positive parts). -/
noncomputable def ayadiMarzouguiRealPlane {η₂ : List ℕ}
    (hne₂ : η₂ ≠ []) (hpos₂ : ∀ m ∈ η₂, 0 < m) : Submodule ℝ (Fin ([].sum + 2 * η₂.sum) → ℝ) :=
  Submodule.span ℝ
    {Pi.single ⟨2 * η₂.head hne₂ - 2, by
        have := hpos₂ _ (List.head_mem hne₂); have := List.le_sum_of_mem (List.head_mem hne₂)
        omega⟩ (1 : ℝ),
      Pi.single ⟨2 * η₂.head hne₂ - 1, by
        have := hpos₂ _ (List.head_mem hne₂); have := List.le_sum_of_mem (List.head_mem hne₂)
        omega⟩ (1 : ℝ)}

/-- Definitional unfolding of `PaperLib.Matrix.ayadiMarzouguiRealPlane`. -/
theorem ayadiMarzouguiRealPlane_def {η₂ : List ℕ} (hne₂ : η₂ ≠ []) (hpos₂ : ∀ m ∈ η₂, 0 < m) :
    ayadiMarzouguiRealPlane hne₂ hpos₂ = Submodule.span ℝ
      ({Pi.single ⟨2 * η₂.head hne₂ - 2, by
          have := hpos₂ _ (List.head_mem hne₂); have := List.le_sum_of_mem (List.head_mem hne₂)
          omega⟩ (1 : ℝ),
        Pi.single ⟨2 * η₂.head hne₂ - 1, by
          have := hpos₂ _ (List.head_mem hne₂); have := List.le_sum_of_mem (List.head_mem hne₂)
          omega⟩ (1 : ℝ)} : Set _) := by
  unfold ayadiMarzouguiRealPlane; rfl

/-- `ayadiMarzouguiRealPlane hne₂ hpos₂` is invariant under `ayadiMarzouguiRealSubring [] η₂`. -/
theorem mulVec_mem_ayadiMarzouguiRealPlane {η₂ : List ℕ}
    (hne₂ : η₂ ≠ []) (hpos₂ : ∀ m ∈ η₂, 0 < m)
    {B : Matrix (Fin ([].sum + 2 * η₂.sum)) (Fin ([].sum + 2 * η₂.sum)) ℝ}
    (hB : B ∈ ayadiMarzouguiRealSubring [] η₂)
    {v : Fin ([].sum + 2 * η₂.sum) → ℝ} (hv : v ∈ ayadiMarzouguiRealPlane hne₂ hpos₂) :
    B.mulVec v ∈ ayadiMarzouguiRealPlane hne₂ hpos₂ := by
  rw [ayadiMarzouguiRealPlane_def, Submodule.mem_span_pair] at hv; obtain ⟨a, b, rfl⟩ := hv
  rw [mulVec_add, mulVec_smul, mulVec_smul,
    mulVec_firstComplexBlockLastEven_of_mem_ayadiMarzouguiRealSubring rfl hne₂ hpos₂ hB,
    mulVec_firstComplexBlockLastOdd_of_mem_ayadiMarzouguiRealSubring rfl hne₂ hpos₂ hB]
  have hev : (Pi.single ⟨2 * η₂.head hne₂ - 2, _⟩ (1 : ℝ) : Fin _ → ℝ) ∈
      ayadiMarzouguiRealPlane hne₂ hpos₂ := Submodule.subset_span (Set.mem_insert _ _)
  have hod : (Pi.single ⟨2 * η₂.head hne₂ - 1, _⟩ (1 : ℝ) : Fin _ → ℝ) ∈
      ayadiMarzouguiRealPlane hne₂ hpos₂ :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.add_mem _
      (Submodule.smul_mem _ _ hev) (Submodule.smul_mem _ _ hod)))
    (Submodule.smul_mem _ b (Submodule.add_mem _
      (Submodule.smul_mem _ _ hev) (Submodule.smul_mem _ _ hod)))

/-- `ayadiMarzouguiRealPlane hne₂ hpos₂` is nonzero and proper for `3 ≤ [].sum + 2 * η₂.sum`. -/
theorem ayadiMarzouguiRealPlane_nontrivial {η₂ : List ℕ}
    (hne₂ : η₂ ≠ []) (hpos₂ : ∀ m ∈ η₂, 0 < m) (hsum : 3 ≤ [].sum + 2 * η₂.sum) :
    ayadiMarzouguiRealPlane hne₂ hpos₂ ≠ ⊥ ∧ ayadiMarzouguiRealPlane hne₂ hpos₂ ≠ ⊤ := by
  have hm₀ : 0 < η₂.head hne₂ := hpos₂ _ (List.head_mem hne₂)
  have hle : η₂.head hne₂ ≤ η₂.sum := List.le_sum_of_mem (List.head_mem hne₂)
  let idx₁ : Fin ([].sum + 2 * η₂.sum) := ⟨2 * η₂.head hne₂ - 2, by omega⟩
  refine ⟨fun hbot ↦ ?_, pair_span_ne_top hsum idx₁ ⟨2 * η₂.head hne₂ - 1, by omega⟩
    (by dsimp [idx₁]; omega)⟩
  have hmem : (Pi.single idx₁ (1 : ℝ) : Fin _ → ℝ) ∈ ayadiMarzouguiRealPlane hne₂ hpos₂ :=
    Submodule.subset_span (Set.mem_insert _ _)
  rw [hbot, Submodule.mem_bot] at hmem
  have h1 := congrFun hmem idx₁; rw [Pi.single_eq_same, Pi.zero_apply] at h1; exact one_ne_zero h1

private theorem constDiagLowerTriangularSubring_two_int_witness :
    (_root_.Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (3 : ℤ) else 0) else (if j = 0 then 5 else 3)) ∈
        constDiagLowerTriangularSubring 2 ℤ ∧
    (diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℤ).IsLowerTriangular ∧
    (diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℤ) ∉ constDiagLowerTriangularSubring 2 ℤ := by
  rw [mem_constDiagLowerTriangularSubring, mem_constDiagLowerTriangularSubring]
  refine ⟨⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl⟩,
    blockTriangular_diagonal _, fun h ↦ by have hdiag := h.2 0 1; simp at hdiag⟩

private theorem realComplexBlockSubring_two_witness :
    (∃ B : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ,
      B ∈ realComplexBlockSubring 2 ∧ IsUnit B ∧ twoByTwoBlock B 1 0 ≠ 0) ∧
    (1 + single (0 : Fin (2 * 2)) 2 (1 : ℝ)) ∉ realComplexBlockSubring 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    _root_.Matrix.of fun i j ↦ if i = j then ⟨2, 1⟩ else if i = 1 ∧ j = 0 then 1 else 0
  have hA : A ∈ constDiagLowerTriangularSubring 2 ℂ := mem_constDiagLowerTriangularSubring.mpr
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢,
     fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A]⟩
  have hblk (i j : Fin 2) (h : twoByTwoBlock (complexToRealBlockHom 2 A) i j = 0) :
      (A i j).re = 0 := by
    have h00 := congr($h 0 0); rw [twoByTwoBlock_complexToRealBlockHom] at h00; simpa using h00
  refine ⟨⟨complexToRealBlockHom 2 A, mem_realComplexBlockSubring.mpr ⟨A, hA, rfl⟩,
    isUnit_of_mem_realComplexBlockSubring (by decide) (mem_realComplexBlockSubring.mpr ⟨A, hA, rfl⟩)
      fun h0 ↦ by simpa [A] using hblk 0 0 h0, fun h0 ↦ by simpa [A] using hblk 1 0 h0⟩,
    fun hmem ↦ ?_⟩
  obtain ⟨_, htri, _⟩ := mem_realComplexBlockSubring_iff.mp hmem
  have h01 := congr($(htri 0 1 (by decide)) 0 0); simp [twoByTwoBlock_apply, twoMulEquiv] at h01

private theorem ayadiMarzouguiRealSubring_witness :
    (∃ B : Matrix (Fin ([1].sum + 2 * [1].sum)) (Fin ([1].sum + 2 * [1].sum)) ℝ,
      B ∈ ayadiMarzouguiRealSubring [1] [1] ∧ IsUnit B) ∧
    (single (Fin.castAdd (2 * [1].sum) ⟨0, by simp⟩) (Fin.natAdd [1].sum ⟨0, by simp⟩) (1 : ℝ)) ∉
      ayadiMarzouguiRealSubring [1] [1] := by
  refine ⟨⟨1, one_mem _, isUnit_one⟩, fun hbad ↦ ?_⟩
  obtain ⟨_, _, _, _, heq⟩ := mem_ayadiMarzouguiRealSubring.mp hbad
  have h01 := congr($heq (Fin.castAdd (2 * [1].sum) ⟨0, by simp⟩)
    (Fin.natAdd [1].sum ⟨0, by simp⟩))
  rw [ayadiMarzouguiRealHom_def] at h01
  simp only [reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂, single_apply_same] at h01
  exact zero_ne_one h01

end PartitionedNormalForms

end PaperLib.Matrix
