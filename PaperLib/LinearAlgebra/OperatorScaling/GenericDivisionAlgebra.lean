/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.NoncommMatrix.DivisionRingRank
public import PaperLib.LinearAlgebra.OperatorScaling.CommutativeRank
public import Mathlib.Data.Matrix.Block
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Noncommutative Rational Expressions, Amitsur's Universal Free Skew Field, and Linearization

Syntactic noncommutative rational expressions, partial matrix evaluation across algebraically closed
extensions, Amitsur's universal free skew field via cyclic generic division subrings, Hua's
identity, and computable affine matrix-pencil formula linearization:
- `NoncommRatExpr`: syntactic rational expressions (`const`, `var`, `neg`, `add`, `mul`, `inv`)
  with gate count `formulaSize`, constant predicate `AllConsts`, subexpression list `subexprs`,
  partial matrix evaluation `evalMatrix`, invertibility domain `InDomain`, generic non-degeneracy
  `IsNonDegenerate`, and universal matrix vanishing `IsRatIdentity`.
- `FreeSkewField`: Amitsur's universal free skew field `F ⧏ X ⧐` constructed as the quotient of
  non-degenerate rational expressions modulo agreement on common matrix domains over
  `AlgebraicClosure F`, equipped with `DivisionRing`, `Algebra F`, and `CharZero` instances,
  faithful embedding `FreeAlgebra.toFreeSkewField`, rational identity characterization
  `NoncommRatExpr.toFreeSkewField_eq_zero_iff_isRatIdentity`, and `FreeSkewField.hua_identity`.
- `NoncommRatExpr.linearize` and `evalLinearBlock`: computable block-gadget linearization of size
  `s ≤ 2 * r.formulaSize` (`≤ 2 * r.formulaSize + 2`) with degree-`≤ 1` entries over `{0, 1, -1}`
  and formula constants, recovering matrix evaluations and `FreeSkewField` elements via the top
  right `(0, s - 1)` entry of the inverse.

## Main declarations

- `NoncommRatExpr`, `formulaSize`, `one_le_formulaSize`, `AllConsts`, `evalMatrix`,
  `evalMatrix_inv_eq_some_iff`, `evalMatrix_inv_of_isUnit`, `InDomain`.
-/

@[expose] public section

/-- Syntactic noncommutative rational expressions over scalar type `R` and variable set `X`,
built from constants, variables, negation, addition, multiplication, and formal inversion. -/
inductive NoncommRatExpr (R X : Type*) : Type _
  | const (c : R) : NoncommRatExpr R X
  | var (x : X) : NoncommRatExpr R X
  | neg (r : NoncommRatExpr R X) : NoncommRatExpr R X
  | add (r₁ r₂ : NoncommRatExpr R X) : NoncommRatExpr R X
  | mul (r₁ r₂ : NoncommRatExpr R X) : NoncommRatExpr R X
  | inv (r : NoncommRatExpr R X) : NoncommRatExpr R X
  deriving DecidableEq

namespace NoncommRatExpr

/-- Gate size of a noncommutative rational expression (`≥ 1`). -/
@[simp] def formulaSize {R X : Type*} : NoncommRatExpr R X → ℕ
  | const _ => 1 | var _ => 1 | neg r => r.formulaSize + 1
  | add r₁ r₂ => r₁.formulaSize + r₂.formulaSize + 1
  | mul r₁ r₂ => r₁.formulaSize + r₂.formulaSize + 1
  | inv r => r.formulaSize + 1

/-- Definitional expansion of `NoncommRatExpr.formulaSize`. -/
theorem formulaSize_def {R X : Type*} (r : NoncommRatExpr R X) :
    r.formulaSize = match r with
      | const _ => 1 | var _ => 1 | neg s => s.formulaSize + 1
      | add s₁ s₂ => s₁.formulaSize + s₂.formulaSize + 1
      | mul s₁ s₂ => s₁.formulaSize + s₂.formulaSize + 1
      | inv s => s.formulaSize + 1 := by cases r <;> rfl

/-- Every rational expression has positive `formulaSize`. -/
theorem one_le_formulaSize {R X : Type*} (r : NoncommRatExpr R X) : 1 ≤ r.formulaSize := by
  cases r <;> simp

/-- Predicate asserting that every scalar leaf constant in `r` satisfies `P`. -/
@[simp] def AllConsts {R X : Type*} (P : R → Prop) : NoncommRatExpr R X → Prop
  | const c => P c | var _ => True | neg r => r.AllConsts P
  | add r₁ r₂ => r₁.AllConsts P ∧ r₂.AllConsts P
  | mul r₁ r₂ => r₁.AllConsts P ∧ r₂.AllConsts P
  | inv r => r.AllConsts P

/-- Definitional expansion of `NoncommRatExpr.AllConsts`. -/
theorem allConsts_def {R X : Type*} (P : R → Prop) (r : NoncommRatExpr R X) :
    r.AllConsts P ↔ match r with
      | const c => P c | var _ => True | neg s => s.AllConsts P
      | add s₁ s₂ => s₁.AllConsts P ∧ s₂.AllConsts P
      | mul s₁ s₂ => s₁.AllConsts P ∧ s₂.AllConsts P
      | inv s => s.AllConsts P := by cases r <;> rfl

/-- Partial matrix evaluation of `r : NoncommRatExpr F X` on `B : X → Matrix (Fin d) (Fin d) K`,
returning `some M⁻¹` at `inv r` precisely when `r` evaluates to `some M` with `IsUnit M.det`. -/
@[simp] noncomputable def evalMatrix {F X : Type*} [Field F] (K : Type*) [Field K] [Algebra F K]
    {d : ℕ} (B : X → Matrix (Fin d) (Fin d) K) :
    NoncommRatExpr F X → Option (Matrix (Fin d) (Fin d) K)
  | const c => some (algebraMap F K c • (1 : Matrix (Fin d) (Fin d) K))
  | var x => some (B x)
  | neg r => (r.evalMatrix K B).map Neg.neg
  | add r₁ r₂ => match r₁.evalMatrix K B, r₂.evalMatrix K B with
    | some M₁, some M₂ => some (M₁ + M₂) | _, _ => none
  | mul r₁ r₂ => match r₁.evalMatrix K B, r₂.evalMatrix K B with
    | some M₁, some M₂ => some (M₁ * M₂) | _, _ => none
  | inv r => (r.evalMatrix K B).bind fun M ↦
    @ite _ (IsUnit M.det) (Classical.propDecidable _) (some M⁻¹) none

/-- Definitional expansion of `NoncommRatExpr.evalMatrix`. -/
theorem evalMatrix_def {F X : Type*} [Field F] (K : Type*) [Field K] [Algebra F K]
    {d : ℕ} (B : X → Matrix (Fin d) (Fin d) K) (r : NoncommRatExpr F X) :
    r.evalMatrix K B = match r with
      | const c => some (algebraMap F K c • (1 : Matrix (Fin d) (Fin d) K))
      | var x => some (B x) | neg s => (s.evalMatrix K B).map Neg.neg
      | add s₁ s₂ => match s₁.evalMatrix K B, s₂.evalMatrix K B with
        | some M₁, some M₂ => some (M₁ + M₂) | _, _ => none
      | mul s₁ s₂ => match s₁.evalMatrix K B, s₂.evalMatrix K B with
        | some M₁, some M₂ => some (M₁ * M₂) | _, _ => none
      | inv s => (s.evalMatrix K B).bind fun M ↦
        @ite _ (IsUnit M.det) (Classical.propDecidable _) (some M⁻¹) none := by cases r <;> rfl

/-- Characterization of `evalMatrix` at a formal inverse `inv r`. -/
theorem evalMatrix_inv_eq_some_iff {F X : Type*} [Field F] (K : Type*) [Field K] [Algebra F K]
    {d : ℕ} (B : X → Matrix (Fin d) (Fin d) K) (r : NoncommRatExpr F X)
    (N : Matrix (Fin d) (Fin d) K) :
    (inv r).evalMatrix K B = some N ↔ ∃ M, r.evalMatrix K B = some M ∧ IsUnit M.det ∧ M⁻¹ = N := by
  rw [evalMatrix]; cases h : r.evalMatrix K B with
  | none => dsimp only [Option.bind]; simp
  | some M =>
    dsimp only [Option.bind]; by_cases hu : IsUnit M.det
    · rw [ite_eq_left hu]; refine ⟨fun hN ↦ ⟨M, rfl, hu, Option.some.inj hN⟩, ?_⟩
      rintro ⟨M', hM', _, hinv⟩; cases Option.some.inj hM'; rw [hinv]
    · rw [ite_eq_right hu]; constructor
      · intro hN; cases hN
      · rintro ⟨M', hM', hu', _⟩; rw [← Option.some.inj hM'] at hu'; exact (hu hu').elim

theorem evalMatrix_inv_of_isUnit {F X : Type*} [Field F] (K : Type*) [Field K] [Algebra F K]
    {d : ℕ} {B : X → Matrix (Fin d) (Fin d) K} {r : NoncommRatExpr F X}
    {M : Matrix (Fin d) (Fin d) K} (hr : r.evalMatrix K B = some M) (hu : IsUnit M.det) :
    (inv r).evalMatrix K B = some M⁻¹ :=
  (evalMatrix_inv_eq_some_iff K B r M⁻¹).mpr ⟨M, hr, hu, rfl⟩

/-- Domain predicate `InDomain K B r`: `r.evalMatrix K B` succeeds (`isSome`). -/
def InDomain {F X : Type*} [Field F] (K : Type*) [Field K] [Algebra F K]
    {d : ℕ} (B : X → Matrix (Fin d) (Fin d) K) (r : NoncommRatExpr F X) : Prop :=
  (r.evalMatrix K B).isSome

/-- Definitional expansion of `NoncommRatExpr.InDomain`. -/
theorem inDomain_def {F X : Type*} [Field F] (K : Type*) [Field K] [Algebra F K]
    {d : ℕ} (B : X → Matrix (Fin d) (Fin d) K) (r : NoncommRatExpr F X) :
    r.InDomain K B ↔ (r.evalMatrix K B).isSome := Iff.rfl

/-- Non-degeneracy of a rational expression: defined at some matrix tuple in dimension `d ≥ 1`
over `AlgebraicClosure F`. -/
def IsNonDegenerate {F X : Type*} [Field F] (r : NoncommRatExpr F X) : Prop :=
  ∃ d ≥ 1, ∃ B : X → Matrix (Fin d) (Fin d) (AlgebraicClosure F), r.InDomain (AlgebraicClosure F) B

/-- Definitional expansion of `NoncommRatExpr.IsNonDegenerate`. -/
theorem isNonDegenerate_def {F X : Type*} [Field F] (r : NoncommRatExpr F X) :
    r.IsNonDegenerate ↔
      ∃ d ≥ 1, ∃ B : X → Matrix (Fin d) (Fin d) (AlgebraicClosure F),
        r.InDomain (AlgebraicClosure F) B := Iff.rfl

/-- Rational identity predicate: `r` evaluates to `0` at every domain point across all matrix sizes
`d ≥ 1` over `AlgebraicClosure F`. -/
def IsRatIdentity {F X : Type*} [Field F] (r : NoncommRatExpr F X) : Prop :=
  ∀ d ≥ 1, ∀ B : X → Matrix (Fin d) (Fin d) (AlgebraicClosure F),
    ∀ M, r.evalMatrix (AlgebraicClosure F) B = some M → M = 0

/-- Definitional expansion of `NoncommRatExpr.IsRatIdentity`. -/
theorem isRatIdentity_def {F X : Type*} [Field F] (r : NoncommRatExpr F X) :
    r.IsRatIdentity ↔ ∀ d ≥ 1, ∀ B : X → Matrix (Fin d) (Fin d) (AlgebraicClosure F),
      ∀ M, r.evalMatrix (AlgebraicClosure F) B = some M → M = 0 := Iff.rfl

/-! ### Block-diagonal amplification and generic cyclic division subring bridge -/

section GenericDivisionBridge

private def diagRepeat {d N : ℕ} {K : Type*} [Zero K] (k : ℕ) (e : Fin d × Fin k ≃ Fin N)
    (A : Matrix (Fin d) (Fin d) K) : Matrix (Fin N) (Fin N) K :=
  Matrix.reindex e e (Matrix.blockDiagonal fun _ : Fin k ↦ A)

private lemma diagRepeat_inj {d N k : ℕ} {K : Type*} [Zero K] (hk : 1 ≤ k)
    (e : Fin d × Fin k ≃ Fin N) {A₁ A₂ : Matrix (Fin d) (Fin d) K}
    (h : diagRepeat k e A₁ = diagRepeat k e A₂) : A₁ = A₂ := by
  ext i j; simpa [diagRepeat, Matrix.blockDiagonal_apply] using
    congrArg (fun M ↦ M (e (i, ⟨0, hk⟩)) (e (j, ⟨0, hk⟩))) h

private lemma diagRepeat_one {d N k : ℕ} {K : Type*} [Semiring K] (e : Fin d × Fin k ≃ Fin N) :
    diagRepeat k e (1 : Matrix (Fin d) (Fin d) K) = 1 := by
  ext u v; obtain ⟨⟨i₁, j₁⟩, rfl⟩ := e.surjective u; obtain ⟨⟨i₂, j₂⟩, rfl⟩ := e.surjective v
  by_cases hj : j₁ = j₂ <;> by_cases hi : i₁ = i₂ <;>
    simp [diagRepeat, Matrix.blockDiagonal_apply, Matrix.one_apply, Prod.mk.injEq, hi, hj]

private lemma diagRepeat_smul {d N k : ℕ} {K : Type*} [Semiring K] (e : Fin d × Fin k ≃ Fin N)
    (α : K) (A : Matrix (Fin d) (Fin d) K) :
    diagRepeat k e (α • A) = α • diagRepeat k e A := by
  ext u v; obtain ⟨⟨i₁, j₁⟩, rfl⟩ := e.surjective u; obtain ⟨⟨i₂, j₂⟩, rfl⟩ := e.surjective v
  by_cases hj : j₁ = j₂ <;> simp [diagRepeat, Matrix.blockDiagonal_apply, hj]

private lemma diagRepeat_mul {d N k : ℕ} {K : Type*} [Semiring K]
    (e : Fin d × Fin k ≃ Fin N) (A₁ A₂ : Matrix (Fin d) (Fin d) K) :
    diagRepeat k e (A₁ * A₂) = diagRepeat k e A₁ * diagRepeat k e A₂ := by
  simp [diagRepeat, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]

private lemma evalMatrix_diagRepeat {F X : Type*} [Field F] (K : Type*) [Field K] [Algebra F K]
    {d N k : ℕ} (hk : 1 ≤ k) (e : Fin d × Fin k ≃ Fin N)
    (B : X → Matrix (Fin d) (Fin d) K) (r : NoncommRatExpr F X) :
    r.evalMatrix K (fun x ↦ diagRepeat k e (B x)) = (r.evalMatrix K B).map (diagRepeat k e) := by
  induction r with
  | const c => rw [evalMatrix, evalMatrix, Option.map_some, diagRepeat_smul, diagRepeat_one]
  | var _ => rfl
  | neg r ih =>
    rw [evalMatrix, evalMatrix, ih]
    cases r.evalMatrix K B with
    | none => rfl
    | some M => simp only [Option.map_some]; rw [← neg_one_smul K M, diagRepeat_smul, neg_one_smul]
  | add r₁ r₂ ih1 ih2 =>
    rw [evalMatrix, evalMatrix, ih1, ih2]
    cases r₁.evalMatrix K B <;> cases r₂.evalMatrix K B <;> simp only [Option.map]
    congr 1; ext u v; obtain ⟨⟨i₁, j₁⟩, rfl⟩ := e.surjective u
    obtain ⟨⟨i₂, j₂⟩, rfl⟩ := e.surjective v
    by_cases hj : j₁ = j₂ <;> simp [diagRepeat, Matrix.blockDiagonal_apply, hj]
  | mul r₁ r₂ ih1 ih2 =>
    rw [evalMatrix, evalMatrix, ih1, ih2]
    cases r₁.evalMatrix K B <;> cases r₂.evalMatrix K B <;> simp [diagRepeat_mul]
  | inv r ih =>
    rw [evalMatrix, evalMatrix, ih]; cases h : r.evalMatrix K B with
    | none => rfl
    | some M =>
      dsimp only [Option.map, Option.bind]
      have hdet : IsUnit (diagRepeat k e M).det ↔ IsUnit M.det := by
        rw [diagRepeat, Matrix.det_reindex_self, Matrix.det_blockDiagonal, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, isUnit_iff_ne_zero, isUnit_iff_ne_zero, ne_eq,
          pow_eq_zero_iff (by omega : k ≠ 0)]
      by_cases hu : IsUnit M.det
      · rw [ite_eq_left (hdet.mpr hu), ite_eq_left hu]; congr 1; apply Matrix.inv_eq_right_inv
        rw [← diagRepeat_mul, Matrix.mul_nonsing_inv M hu, diagRepeat_one]
      · rw [ite_eq_right fun h' ↦ hu (hdet.mp h'), ite_eq_right hu]

private lemma charZero_algebraicClosure (F : Type*) [Field F] [CharZero F] :
    CharZero (AlgebraicClosure F) :=
  (RingHom.charZero_iff (algebraMap F (AlgebraicClosure F)).injective).mp inferInstance

private lemma exists_isPrimitiveRoot_algClosed (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    {d : ℕ} (hd : 1 ≤ d) : ∃ ζ : K, IsPrimitiveRoot ζ d := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic d K)
    (Polynomial.degree_cyclotomic_pos d K hd).ne'
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff_charZero hd).mp hζ⟩

private def cyclicBasisMat {K : Type*} [CommRing K] {d : ℕ} (ζ : K)
    (a b : Fin d) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun i j ↦ if j = i + b then ζ ^ ((i : ℕ) * (a : ℕ)) else 0

private lemma cyclicBasisMat_zero_zero {K : Type*} [CommRing K] {d : ℕ} [NeZero d] (ζ : K) :
    cyclicBasisMat ζ (0 : Fin d) (0 : Fin d) = 1 := by
  ext i j; by_cases hij : j = i
  · subst hij; simp [cyclicBasisMat]
  · simp [cyclicBasisMat, hij, Ne.symm hij]

private lemma pow_fin_add_mul {K : Type*} [CommRing K] {d : ℕ} {ζ : K}
    (hζ : ζ ^ d = 1) (i b a : Fin d) :
    ζ ^ (((i + b : Fin d) : ℕ) * (a : ℕ)) = ζ ^ ((i : ℕ) * (a : ℕ)) * ζ ^ ((b : ℕ) * (a : ℕ)) := by
  have hζa : (ζ ^ (a : ℕ)) ^ d = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  calc ζ ^ (((i + b : Fin d) : ℕ) * (a : ℕ))
      = (ζ ^ (a : ℕ)) ^ (((i : ℕ) + (b : ℕ)) % d) := by rw [Fin.val_add, ← pow_mul, mul_comm]
    _ = (ζ ^ (a : ℕ)) ^ (d * (((i : ℕ) + (b : ℕ)) / d)) *
          (ζ ^ (a : ℕ)) ^ (((i : ℕ) + (b : ℕ)) % d) := by rw [pow_mul, hζa, one_pow, one_mul]
    _ = (ζ ^ (a : ℕ)) ^ ((i : ℕ) + (b : ℕ)) := by rw [← pow_add, Nat.div_add_mod]
    _ = _ := by rw [pow_add, ← pow_mul, ← pow_mul, mul_comm (a : ℕ), mul_comm (a : ℕ)]

private lemma cyclicBasisMat_mul {K : Type*} [CommRing K] {d : ℕ} [NeZero d] {ζ : K}
    (hζ : IsPrimitiveRoot ζ d) (a₁ b₁ a₂ b₂ : Fin d) :
    cyclicBasisMat ζ a₁ b₁ * cyclicBasisMat ζ a₂ b₂ =
      ζ ^ ((b₁ : ℕ) * (a₂ : ℕ)) • cyclicBasisMat ζ (a₁ + a₂) (b₁ + b₂) := by
  ext i k; simp only [Matrix.mul_apply, cyclicBasisMat, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single (i + b₁)]
  · simp only [↓reduceIte, add_assoc]; by_cases hk : k = i + (b₁ + b₂)
    · simp only [hk, ↓reduceIte]; rw [pow_fin_add_mul hζ.pow_eq_one i b₁ a₂]
      have hζi : (ζ ^ (i : ℕ)) ^ d = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      have hpow_a : ζ ^ ((i : ℕ) * ((a₁ + a₂ : Fin d) : ℕ)) =
          ζ ^ ((i : ℕ) * (a₁ : ℕ)) * ζ ^ ((i : ℕ) * (a₂ : ℕ)) := by
        calc ζ ^ ((i : ℕ) * ((a₁ + a₂ : Fin d) : ℕ))
            = (ζ ^ (i : ℕ)) ^ (((a₁ : ℕ) + (a₂ : ℕ)) % d) := by rw [Fin.val_add, pow_mul]
          _ = (ζ ^ (i : ℕ)) ^ (d * (((a₁ : ℕ) + (a₂ : ℕ)) / d)) *
                (ζ ^ (i : ℕ)) ^ (((a₁ : ℕ) + (a₂ : ℕ)) % d) := by
                rw [pow_mul, hζi, one_pow, one_mul]
          _ = (ζ ^ (i : ℕ)) ^ ((a₁ : ℕ) + (a₂ : ℕ)) := by rw [← pow_add, Nat.div_add_mod]
          _ = _ := by rw [pow_add, pow_mul, pow_mul]
      rw [hpow_a]; ring
    · simp [hk]
  · intro j _ hj; simp [hj]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma exists_coeff_cyclicBasisMat {K : Type*} [Field K] [CharZero K] {d : ℕ} [NeZero d]
    {ζ : K} (hζ : IsPrimitiveRoot ζ d) (M : Matrix (Fin d) (Fin d) K) :
    ∃ c : Fin d → Fin d → K, ∑ a : Fin d, ∑ b : Fin d, c a b • cyclicBasisMat ζ a b = M := by
  have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero (NeZero.ne d)
  refine ⟨fun a b ↦ (d : K)⁻¹ * ∑ k : Fin d, M k (k + b) * (ζ⁻¹) ^ ((k : ℕ) * (a : ℕ)), ?_⟩
  ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, cyclicBasisMat, Matrix.of_apply,
    smul_eq_mul]
  have hsum_b : ∀ a : Fin d,
      (∑ b : Fin d, ((d : K)⁻¹ * ∑ k : Fin d, M k (k + b) * (ζ⁻¹) ^ ((k : ℕ) * (a : ℕ))) *
        if j = i + b then ζ ^ ((i : ℕ) * (a : ℕ)) else 0) =
      (d : K)⁻¹ * ∑ k : Fin d, M k (k + (j - i)) *
        ((ζ⁻¹) ^ (k : ℕ) * ζ ^ (i : ℕ)) ^ (a : ℕ) := fun a ↦ by
    rw [Finset.sum_eq_single (j - i)]
    · rw [ite_eq_left (add_sub_cancel i j).symm, mul_assoc, Finset.sum_mul]
      exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_assoc, mul_pow, ← pow_mul, ← pow_mul])
    · intro b _ hb; simp [show j ≠ i + b from fun h ↦ hb (by rw [h, add_sub_cancel_left])]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hsum_b, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hgeom : ∀ k : Fin d,
      (∑ a : Fin d, ((ζ⁻¹) ^ (k : ℕ) * ζ ^ (i : ℕ)) ^ (a : ℕ)) =
        if k = i then (d : K) else 0 := fun k ↦ by
    by_cases hki : k = i
    · subst hki; rw [ite_eq_left rfl]; simp [inv_pow, inv_mul_cancel₀ (pow_ne_zero (k : ℕ) hζ_ne)]
    · set μ : K := (ζ⁻¹) ^ (k : ℕ) * ζ ^ (i : ℕ)
      have hμ_ne : μ ≠ 1 := fun h1 ↦ hki <| Fin.ext <| (hζ.pow_inj i.isLt k.isLt ?_).symm
      · have hμ_pow : μ ^ d = 1 := by
          dsimp only [μ]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (k : ℕ), mul_comm (i : ℕ),
            pow_mul, pow_mul, inv_pow, hζ.pow_eq_one, inv_one, one_pow, one_pow, one_mul]
        rw [Fin.sum_univ_eq_sum_range (fun a ↦ μ ^ a) d, ite_eq_right hki]
        have hmul0 : (μ - 1) * ∑ a ∈ Finset.range d, μ ^ a = 0 := by
          rw [mul_comm, geom_sum_mul, hμ_pow, sub_self]
        exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hμ_ne)
      · calc ζ ^ (i : ℕ) = ζ ^ (k : ℕ) * μ := by
              dsimp only [μ]; rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hζ_ne, one_pow, one_mul]
          _ = ζ ^ (k : ℕ) := by rw [h1, mul_one]
  have hinner : (∑ k : Fin d, ∑ x : Fin d, M k (k + (j - i)) *
      ((ζ⁻¹) ^ (k : ℕ) * ζ ^ (i : ℕ)) ^ (x : ℕ)) = M i j * (d : K) := by
    calc _ = ∑ k : Fin d, M k (k + (j - i)) * (if k = i then (d : K) else 0) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum, hgeom k]
      _ = M i (i + (j - i)) * (d : K) := by
          rw [Finset.sum_eq_single i]; · simp
          · intro k _ hk; simp [hk]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
      _ = M i j * (d : K) := by rw [add_sub_cancel]
  rw [hinner, mul_comm (M i j), ← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul]

private abbrev GenVar (X : Type*) (d : ℕ) : Type _ := (X × Fin d × Fin d) ⊕ Fin 2
private abbrev GenPoly (K X : Type*) [CommRing K] (d : ℕ) : Type _ := MvPolynomial (GenVar X d) K
private abbrev GenField (K X : Type*) [CommRing K] (d : ℕ) : Type _ := FractionRing (GenPoly K X d)

private def IsDCentral {K X : Type*} [CommRing K] (d : ℕ) (p : GenPoly K X d) : Prop :=
  ∀ m ∈ p.support, d ∣ m (Sum.inr 0) ∧ d ∣ m (Sum.inr 1)

private lemma isDCentral_zero {K X : Type*} [CommRing K] (d : ℕ) :
    IsDCentral d (0 : GenPoly K X d) := fun _ hm ↦ by simp at hm

private lemma isDCentral_C {K X : Type*} [CommRing K] (d : ℕ) (c : K) :
    IsDCentral d (MvPolynomial.C c : GenPoly K X d) := by
  classical
  intro m hm; have hm0 : m = 0 := by
    by_contra hne
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, ite_eq_right (Ne.symm hne)] at hm
    exact hm rfl
  subst hm0; simp

private lemma isDCentral_one {K X : Type*} [CommRing K] (d : ℕ) :
    IsDCentral d (1 : GenPoly K X d) := isDCentral_C d 1

private lemma isDCentral_X_inl {K X : Type*} [CommRing K] (d : ℕ) (idx : X × Fin d × Fin d) :
    IsDCentral d (MvPolynomial.X (Sum.inl idx) : GenPoly K X d) := by
  classical
  intro m hm; rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hm
  split_ifs at hm with heq; · subst heq; simp
  · exact absurd rfl hm

private lemma isDCentral_X_inr_pow {K X : Type*} [CommRing K] (d : ℕ) (i : Fin 2) (q : ℕ) :
    IsDCentral d ((MvPolynomial.X (Sum.inr i) : GenPoly K X d) ^ (d * q)) := by
  classical
  intro m hm
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.mem_support_iff,
    MvPolynomial.coeff_monomial] at hm
  split_ifs at hm with heq
  · subst heq; constructor <;> simp [Finsupp.single_apply] <;> split_ifs <;> simp
  · exact absurd rfl hm

private lemma isDCentral_add {K X : Type*} [CommRing K] {d : ℕ} {p q : GenPoly K X d}
    (hp : IsDCentral d p) (hq : IsDCentral d q) : IsDCentral d (p + q) := by
  classical
  exact fun m hm ↦ (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (hp m) (hq m)

private lemma isDCentral_neg {K X : Type*} [CommRing K] {d : ℕ} {p : GenPoly K X d}
    (hp : IsDCentral d p) : IsDCentral d (-p) :=
  fun m hm ↦ hp m (by rwa [MvPolynomial.support_neg] at hm)

private lemma isDCentral_mul {K X : Type*} [CommRing K] {d : ℕ} {p q : GenPoly K X d}
    (hp : IsDCentral d p) (hq : IsDCentral d q) : IsDCentral d (p * q) := by
  classical
  intro m hm; obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hm)
  exact ⟨Nat.dvd_add (hp m₁ hm₁).1 (hq m₂ hm₂).1, Nat.dvd_add (hp m₁ hm₁).2 (hq m₂ hm₂).2⟩

private noncomputable def centralSubfield (K X : Type*) [Field K] (d : ℕ) :
    Subfield (GenField K X d) where
  carrier := { z | ∃ num den : GenPoly K X d,
    IsDCentral d num ∧ IsDCentral d den ∧ den ≠ 0 ∧ z = algebraMap _ _ num / algebraMap _ _ den }
  zero_mem' := ⟨0, 1, isDCentral_zero d, isDCentral_one d, one_ne_zero, by simp⟩
  one_mem' := ⟨1, 1, isDCentral_one d, isDCentral_one d, one_ne_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨n₁, d₁, hn₁, hd₁, hd₁0, rfl⟩ ⟨n₂, d₂, hn₂, hd₂, hd₂0, rfl⟩
    have hd₁L := (map_ne_zero_iff _ (IsFractionRing.injective (GenPoly K X d)
      (GenField K X d))).mpr hd₁0
    have hd₂L := (map_ne_zero_iff _ (IsFractionRing.injective (GenPoly K X d)
      (GenField K X d))).mpr hd₂0
    refine ⟨n₁ * d₂ + d₁ * n₂, d₁ * d₂,
      isDCentral_add (isDCentral_mul hn₁ hd₂) (isDCentral_mul hd₁ hn₂),
      isDCentral_mul hd₁ hd₂, mul_ne_zero hd₁0 hd₂0, ?_⟩
    rw [div_add_div _ _ hd₁L hd₂L]; simp [map_add, map_mul]
  neg_mem' := fun ⟨n₁, d₁, hn₁, hd₁, hd₁0, h⟩ ↦
    ⟨-n₁, d₁, isDCentral_neg hn₁, hd₁, hd₁0, by rw [h]; simp [neg_div]⟩
  mul_mem' := fun ⟨n₁, d₁, hn₁, hd₁, hd₁0, h₁⟩ ⟨n₂, d₂, hn₂, hd₂, hd₂0, h₂⟩ ↦
    ⟨n₁ * n₂, d₁ * d₂, isDCentral_mul hn₁ hn₂, isDCentral_mul hd₁ hd₂,
      mul_ne_zero hd₁0 hd₂0, by rw [h₁, h₂]; simp [div_mul_div_comm]⟩
  inv_mem' := by
    rintro _ ⟨n₁, d₁, hn₁, hd₁, hd₁0, rfl⟩; by_cases hn0 : n₁ = 0
    · subst hn0; exact ⟨0, 1, isDCentral_zero d, isDCentral_one d, one_ne_zero, by simp⟩
    · exact ⟨d₁, n₁, hd₁, hn₁, hn0, by rw [inv_div]⟩

private lemma poly_mem_centralSubfield {K X : Type*} [Field K] {d : ℕ} {p : GenPoly K X d}
    (hp : IsDCentral d p) :
    algebraMap (GenPoly K X d) (GenField K X d) p ∈ centralSubfield K X d :=
  ⟨p, 1, hp, isDCentral_one d, one_ne_zero, by simp⟩

private noncomputable def genBasisPolyMat {K X : Type*} [CommRing K] {d : ℕ} (ζ : K)
    (a b : Fin d) : Matrix (Fin d) (Fin d) (GenPoly K X d) :=
  ((MvPolynomial.X (Sum.inr 0) : GenPoly K X d) ^ (a : ℕ) *
    (MvPolynomial.X (Sum.inr 1) : GenPoly K X d) ^ (b : ℕ)) •
    (cyclicBasisMat ζ a b).map MvPolynomial.C

private noncomputable def genBasisFieldMat {K X : Type*} [Field K] {d : ℕ} (ζ : K)
    (a b : Fin d) : Matrix (Fin d) (Fin d) (GenField K X d) :=
  (genBasisPolyMat (X := X) ζ a b).map (algebraMap (GenPoly K X d) (GenField K X d))

private lemma genBasisFieldMat_zero_zero {K X : Type*} [Field K] {d : ℕ} [NeZero d] (ζ : K) :
    genBasisFieldMat (X := X) ζ (0 : Fin d) (0 : Fin d) = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  dsimp only [genBasisFieldMat, genBasisPolyMat]; rw [cyclicBasisMat_zero_zero]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private noncomputable def genVarPolyMat {K X : Type*} [CommRing K] {d : ℕ} (ζ : K)
    (x : X) : Matrix (Fin d) (Fin d) (GenPoly K X d) :=
  ∑ a : Fin d, ∑ b : Fin d,
    (MvPolynomial.X (Sum.inl (x, a, b)) : GenPoly K X d) • genBasisPolyMat ζ a b

private noncomputable def genStructPoly {K X : Type*} [CommRing K] {d : ℕ} (ζ : K)
    (p q : Fin d × Fin d) : GenPoly K X d :=
  MvPolynomial.C (ζ ^ ((p.2 : ℕ) * (q.1 : ℕ))) *
    (MvPolynomial.X (Sum.inr 0)) ^ (d * (((p.1 : ℕ) + (q.1 : ℕ)) / d)) *
    (MvPolynomial.X (Sum.inr 1)) ^ (d * (((p.2 : ℕ) + (q.2 : ℕ)) / d))

private lemma isDCentral_genStructPoly {K X : Type*} [CommRing K] {d : ℕ} (ζ : K)
    (p q : Fin d × Fin d) : IsDCentral d (genStructPoly (X := X) ζ p q) :=
  isDCentral_mul (isDCentral_mul (isDCentral_C d _) (isDCentral_X_inr_pow d 0 _))
    (isDCentral_X_inr_pow d 1 _)

private lemma genBasisPolyMat_mul {K X : Type*} [CommRing K] {d : ℕ} [NeZero d] {ζ : K}
    (hζ : IsPrimitiveRoot ζ d) (p q : Fin d × Fin d) :
    genBasisPolyMat (X := X) ζ p.1 p.2 * genBasisPolyMat (X := X) ζ q.1 q.2 =
      genStructPoly (X := X) ζ p q • genBasisPolyMat ζ (p.1 + q.1) (p.2 + q.2) := by
  dsimp only [genBasisPolyMat, genStructPoly]
  rw [smul_mul_smul_comm, ← Matrix.map_mul, cyclicBasisMat_mul hζ]; refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.smul_apply, Matrix.map_apply, map_mul, map_pow, smul_eq_mul]
  set s : GenPoly K X d := MvPolynomial.X (Sum.inr 0)
  set t : GenPoly K X d := MvPolynomial.X (Sum.inr 1)
  have hs : s ^ (p.1 : ℕ) * s ^ (q.1 : ℕ) =
      s ^ (d * (((p.1 : ℕ) + (q.1 : ℕ)) / d)) * s ^ ((p.1 + q.1 : Fin d) : ℕ) := by
    rw [← pow_add, ← pow_add, Fin.val_add, Nat.div_add_mod]
  have ht : t ^ (p.2 : ℕ) * t ^ (q.2 : ℕ) =
      t ^ (d * (((p.2 : ℕ) + (q.2 : ℕ)) / d)) * t ^ ((p.2 + q.2 : Fin d) : ℕ) := by
    rw [← pow_add, ← pow_add, Fin.val_add, Nat.div_add_mod]
  calc (s ^ (p.1 : ℕ) * t ^ (p.2 : ℕ) * (s ^ (q.1 : ℕ) * t ^ (q.2 : ℕ))) *
        (MvPolynomial.C ζ ^ ((p.2 : ℕ) * (q.1 : ℕ)) *
          MvPolynomial.C (cyclicBasisMat ζ (p.1 + q.1) (p.2 + q.2) i j))
      = MvPolynomial.C ζ ^ ((p.2 : ℕ) * (q.1 : ℕ)) *
          (s ^ (p.1 : ℕ) * s ^ (q.1 : ℕ)) * (t ^ (p.2 : ℕ) * t ^ (q.2 : ℕ)) *
          MvPolynomial.C (cyclicBasisMat ζ (p.1 + q.1) (p.2 + q.2) i j) := by ring
    _ = _ := by rw [hs, ht]; ring

private noncomputable def wtSlice {K X : Type*} [CommRing K] {d : ℕ} (M w : ℕ)
    (h : GenPoly K X d) : GenPoly K X d :=
  ∑ m ∈ h.support,
    if M * m (Sum.inr 0) + m (Sum.inr 1) = w then MvPolynomial.monomial m (h.coeff m) else 0

private lemma coeff_wtSlice {K X : Type*} [CommRing K] {d : ℕ} (M w : ℕ)
    (h : GenPoly K X d) (m : GenVar X d →₀ ℕ) :
    (wtSlice M w h).coeff m =
      if M * m (Sum.inr 0) + m (Sum.inr 1) = w then h.coeff m else 0 := by
  classical
  dsimp only [wtSlice]; rw [MvPolynomial.coeff_sum]; by_cases hm : m ∈ h.support
  · rw [Finset.sum_eq_single m]
    · by_cases hw : M * m (Sum.inr 0) + m (Sum.inr 1) = w <;> simp [hw]
    · intro n _ hnm; by_cases hw : M * n (Sum.inr 0) + n (Sum.inr 1) = w <;>
        simp [hw, MvPolynomial.coeff_monomial, hnm]
    · intro habs; exact absurd hm habs
  · rw [MvPolynomial.mem_support_iff, not_not] at hm; rw [Finset.sum_eq_zero]; · simp [hm]
    · intro n hn
      have hnm : n ≠ m := fun heq ↦ by subst heq; exact (MvPolynomial.mem_support_iff.mp hn) hm
      by_cases hw : M * n (Sum.inr 0) + n (Sum.inr 1) = w <;>
        simp [hw, MvPolynomial.coeff_monomial, hnm]

private lemma wtSlice_eq_zero_of_lt {K X : Type*} [CommRing K] {d : ℕ} {M w : ℕ}
    {h : GenPoly K X d} (hlt : ∀ m ∈ h.support, M * m (Sum.inr 0) + m (Sum.inr 1) < w) :
    wtSlice M w h = 0 :=
  MvPolynomial.ext _ _ fun m ↦ by
    rw [coeff_wtSlice]
    change (if M * m (Sum.inr 0) + m (Sum.inr 1) = w then h.coeff m else 0) = 0
    by_cases hm : m ∈ h.support
    · rw [ite_eq_right (hlt m hm).ne]
    · rw [MvPolynomial.mem_support_iff, not_not] at hm; simp [hm]

private lemma wtSlice_sum {ι K X : Type*} [CommRing K] {d : ℕ} (M w : ℕ)
    (s : Finset ι) (f : ι → GenPoly K X d) :
    wtSlice M w (∑ i ∈ s, f i) = ∑ i ∈ s, wtSlice M w (f i) :=
  MvPolynomial.ext _ _ fun m ↦ by
    simp only [coeff_wtSlice, MvPolynomial.coeff_sum]
    by_cases hw : M * m (Sum.inr 0) + m (Sum.inr 1) = w <;> simp [hw]

private lemma wtSlice_C_mul {K X : Type*} [CommRing K] {d : ℕ} (M w : ℕ)
    (c : K) (h : GenPoly K X d) :
    wtSlice M w (MvPolynomial.C c * h) = MvPolynomial.C c * wtSlice M w h :=
  MvPolynomial.ext _ _ fun m ↦ by
    simp only [coeff_wtSlice, MvPolynomial.coeff_C_mul]
    by_cases hw : M * m (Sum.inr 0) + m (Sum.inr 1) = w <;> simp [hw]

private lemma wtSlice_mul_top {K X : Type*} [CommRing K] {d : ℕ} {M w₁ w₂ : ℕ}
    {h₁ h₂ : GenPoly K X d}
    (hle₁ : ∀ m ∈ h₁.support, M * m (Sum.inr 0) + m (Sum.inr 1) ≤ w₁)
    (hle₂ : ∀ m ∈ h₂.support, M * m (Sum.inr 0) + m (Sum.inr 1) ≤ w₂) :
    wtSlice M (w₁ + w₂) (h₁ * h₂) = wtSlice M w₁ h₁ * wtSlice M w₂ h₂ := by
  classical
  refine MvPolynomial.ext _ _ fun m ↦ ?_
  rw [coeff_wtSlice, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  by_cases hw : M * m (Sum.inr 0) + m (Sum.inr 1) = w₁ + w₂
  · rw [ite_eq_left hw]; apply Finset.sum_congr rfl; rintro ⟨m₁, m₂⟩ hmem
    have hadd : m₁ + m₂ = m := Finset.mem_antidiagonal.mp hmem
    simp only [coeff_wtSlice]
    by_cases hc₁ : h₁.coeff m₁ = 0; · simp [hc₁]
    by_cases hc₂ : h₂.coeff m₂ = 0; · simp [hc₂]
    have hb₁ := hle₁ m₁ (MvPolynomial.mem_support_iff.mpr hc₁)
    have hb₂ := hle₂ m₂ (MvPolynomial.mem_support_iff.mpr hc₂)
    have htot : (M * m₁ (Sum.inr 0) + m₁ (Sum.inr 1)) +
        (M * m₂ (Sum.inr 0) + m₂ (Sum.inr 1)) = w₁ + w₂ := by
      rw [← hw, ← hadd, Finsupp.add_apply, Finsupp.add_apply]; ring
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  · rw [ite_eq_right hw, eq_comm]; apply Finset.sum_eq_zero; rintro ⟨m₁, m₂⟩ hmem
    have hadd : m₁ + m₂ = m := Finset.mem_antidiagonal.mp hmem
    simp only [coeff_wtSlice]
    by_cases hw₁ : M * m₁ (Sum.inr 0) + m₁ (Sum.inr 1) = w₁
    · by_cases hw₂ : M * m₂ (Sum.inr 0) + m₂ (Sum.inr 1) = w₂
      · exfalso; apply hw; rw [← hadd, Finsupp.add_apply, Finsupp.add_apply]
        calc M * (m₁ (Sum.inr 0) + m₂ (Sum.inr 0)) + (m₁ (Sum.inr 1) + m₂ (Sum.inr 1))
            = (M * m₁ (Sum.inr 0) + m₁ (Sum.inr 1)) +
                (M * m₂ (Sum.inr 0) + m₂ (Sum.inr 1)) := by ring
          _ = w₁ + w₂ := by rw [hw₁, hw₂]
      · simp [hw₂]
    · simp [hw₁]

private lemma shifted_support_mod {K X : Type*} [CommRing K] {d : ℕ}
    {c : GenPoly K X d} (hc : IsDCentral d c) (p : Fin d × Fin d) {m : GenVar X d →₀ ℕ}
    (hm : m ∈ (c * (MvPolynomial.X (Sum.inr 0)) ^ (p.1 : ℕ) *
      (MvPolynomial.X (Sum.inr 1)) ^ (p.2 : ℕ)).support) :
    m (Sum.inr 0) % d = (p.1 : ℕ) ∧ m (Sum.inr 1) % d = (p.2 : ℕ) ∧
      m (Sum.inr 1) ≤ (c * (MvPolynomial.X (Sum.inr 0)) ^ (p.1 : ℕ) *
        (MvPolynomial.X (Sum.inr 1)) ^ (p.2 : ℕ)).totalDegree := by
  classical
  have hdeg : m (Sum.inr 1) ≤ (c * (MvPolynomial.X (Sum.inr 0)) ^ (p.1 : ℕ) *
      (MvPolynomial.X (Sum.inr 1)) ^ (p.2 : ℕ)).totalDegree := by
    refine le_trans ?_ (MvPolynomial.le_totalDegree hm)
    by_cases h0 : m (Sum.inr 1) = 0; · rw [h0]; exact Nat.zero_le _
    · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0)
  obtain ⟨m₁₂, hm₁₂, m₃, hm₃, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm₁₂)
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.mem_support_iff,
    MvPolynomial.coeff_monomial] at hm₂ hm₃
  have eq₂ : m₂ = Finsupp.single (Sum.inr 0) (p.1 : ℕ) := by
    by_contra hne; rw [ite_eq_right (Ne.symm hne)] at hm₂; exact hm₂ rfl
  have eq₃ : m₃ = Finsupp.single (Sum.inr 1) (p.2 : ℕ) := by
    by_contra hne; rw [ite_eq_right (Ne.symm hne)] at hm₃; exact hm₃ rfl
  subst eq₂; subst eq₃; obtain ⟨⟨k₀, hk₀⟩, ⟨k₁, hk₁⟩⟩ := hc m₁ hm₁
  exact ⟨by simp [Finsupp.add_apply, hk₀, Nat.mod_eq_of_lt p.1.isLt],
    by simp [Finsupp.add_apply, hk₁, Nat.mod_eq_of_lt p.2.isLt], hdeg⟩

private lemma nat_pair_eq_of_wt_eq {M a₁ b₁ a₂ b₂ : ℕ} (hb₁ : b₁ < M) (hb₂ : b₂ < M)
    (heq : M * a₁ + b₁ = M * a₂ + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hM : 0 < M := by omega
  have ha : a₁ = a₂ := by
    calc a₁ = (M * a₁ + b₁) / M := by
          rw [Nat.mul_add_div hM, Nat.div_eq_zero_iff.mpr (Or.inr hb₁), add_zero]
      _ = (M * a₂ + b₂) / M := by rw [heq]
      _ = a₂ := by rw [Nat.mul_add_div hM, Nat.div_eq_zero_iff.mpr (Or.inr hb₂), add_zero]
  subst ha; exact ⟨rfl, by omega⟩

private lemma exists_unique_max_wt {K X : Type*} [Field K] {d M : ℕ}
    {c : Fin d × Fin d → GenPoly K X d} (hc : ∀ p, IsDCentral d (c p)) (hne : ∃ p, c p ≠ 0)
    (hM : ∀ p, (c p * (MvPolynomial.X (Sum.inr 0)) ^ (p.1 : ℕ) *
      (MvPolynomial.X (Sum.inr 1)) ^ (p.2 : ℕ)).totalDegree < M) :
    let f := fun p : Fin d × Fin d ↦
      c p * (MvPolynomial.X (Sum.inr 0)) ^ (p.1 : ℕ) * (MvPolynomial.X (Sum.inr 1)) ^ (p.2 : ℕ)
    ∃ (p₀ : Fin d × Fin d) (w₀ : ℕ),
      (∀ p, ∀ m ∈ (f p).support, M * m (Sum.inr 0) + m (Sum.inr 1) ≤ w₀) ∧
      (∀ p ≠ p₀, ∀ m ∈ (f p).support, M * m (Sum.inr 0) + m (Sum.inr 1) < w₀) ∧
      wtSlice M w₀ (f p₀) ≠ 0 := by
  classical
  intro f; let wt : (GenVar X d →₀ ℕ) → ℕ := fun m ↦ M * m (Sum.inr 0) + m (Sum.inr 1)
  obtain ⟨p_init, hp_init⟩ := hne
  have hf_ne : f p_init ≠ 0 := mul_ne_zero
    (mul_ne_zero hp_init (pow_ne_zero _ (MvPolynomial.X_ne_zero _)))
    (pow_ne_zero _ (MvPolynomial.X_ne_zero _))
  obtain ⟨m_init, hm_init⟩ := MvPolynomial.support_nonempty.mpr hf_ne
  let S := Finset.univ.biUnion fun p ↦ (f p).support
  have hS : (S.image wt).Nonempty := ⟨wt m_init, Finset.mem_image.mpr
    ⟨m_init, Finset.mem_biUnion.mpr ⟨p_init, Finset.mem_univ _, hm_init⟩, rfl⟩⟩
  set w₀ := (S.image wt).max' hS
  obtain ⟨m₀, hm₀_S, hm₀_wt⟩ := Finset.mem_image.mp (Finset.max'_mem (S.image wt) hS)
  obtain ⟨p₀, _, hm₀⟩ := Finset.mem_biUnion.mp hm₀_S
  have hle : ∀ p, ∀ m ∈ (f p).support, wt m ≤ w₀ := fun p m hm ↦ Finset.le_max' _ _
    (Finset.mem_image.mpr ⟨m, Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hm⟩, rfl⟩)
  refine ⟨p₀, w₀, hle, fun p hp m hm ↦ lt_of_le_of_ne (hle p m hm) fun heq ↦ hp ?_, fun h0 ↦ ?_⟩
  · obtain ⟨hm_a, hm_b, hm_d⟩ := shifted_support_mod (hc p) p hm
    obtain ⟨hm₀_a, hm₀_b, hm₀_d⟩ := shifted_support_mod (hc p₀) p₀ hm₀
    obtain ⟨he0, he1⟩ := nat_pair_eq_of_wt_eq (lt_of_le_of_lt hm_d (hM p))
      (lt_of_le_of_lt hm₀_d (hM p₀)) (heq.trans hm₀_wt.symm)
    exact Prod.ext (Fin.ext (by rw [← hm_a, he0, hm₀_a])) (Fin.ext (by rw [← hm_b, he1, hm₀_b]))
  · have hc0 := congrArg (fun q : GenPoly K X d ↦ q.coeff m₀) h0
    change (wtSlice M w₀ (f p₀)).coeff m₀ = 0 at hc0
    rw [coeff_wtSlice, ite_eq_left hm₀_wt] at hc0; exact (MvPolynomial.mem_support_iff.mp hm₀) hc0

private noncomputable def mulCoordPoly {K X : Type*} [CommRing K] {d : ℕ} (ζ : K)
    (c₁ c₂ : Fin d × Fin d → GenPoly K X d) (r : Fin d × Fin d) : GenPoly K X d :=
  ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
    if p + q = r then c₁ p * c₂ q * genStructPoly ζ p q else 0

private lemma mulCoordPoly_shift {K X : Type*} [CommRing K] {d : ℕ} (ζ : K)
    (c₁ c₂ : Fin d × Fin d → GenPoly K X d) (r : Fin d × Fin d) :
    mulCoordPoly ζ c₁ c₂ r * (MvPolynomial.X (Sum.inr 0)) ^ (r.1 : ℕ) *
        (MvPolynomial.X (Sum.inr 1)) ^ (r.2 : ℕ) =
      ∑ x : (Fin d × Fin d) × (Fin d × Fin d),
        if x.1 + x.2 = r then MvPolynomial.C (ζ ^ ((x.1.2 : ℕ) * (x.2.1 : ℕ))) *
          ((c₁ x.1 * (MvPolynomial.X (Sum.inr 0)) ^ (x.1.1 : ℕ) *
              (MvPolynomial.X (Sum.inr 1)) ^ (x.1.2 : ℕ)) *
            (c₂ x.2 * (MvPolynomial.X (Sum.inr 0)) ^ (x.2.1 : ℕ) *
              (MvPolynomial.X (Sum.inr 1)) ^ (x.2.2 : ℕ)))
        else 0 := by
  dsimp only [mulCoordPoly, genStructPoly]
  rw [← Fintype.sum_prod_type', Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl; rintro ⟨p, q⟩ _; by_cases hpq : p + q = r
  · subst hpq; simp only [↓reduceIte, Prod.fst_add, Prod.snd_add]
    set s : GenPoly K X d := MvPolynomial.X (Sum.inr 0)
    set t : GenPoly K X d := MvPolynomial.X (Sum.inr 1)
    have hs : s ^ (d * (((p.1 : ℕ) + (q.1 : ℕ)) / d)) * s ^ ((p.1 + q.1 : Fin d) : ℕ) =
        s ^ (p.1 : ℕ) * s ^ (q.1 : ℕ) := by rw [← pow_add, ← pow_add, Fin.val_add, Nat.div_add_mod]
    have ht : t ^ (d * (((p.2 : ℕ) + (q.2 : ℕ)) / d)) * t ^ ((p.2 + q.2 : Fin d) : ℕ) =
        t ^ (p.2 : ℕ) * t ^ (q.2 : ℕ) := by rw [← pow_add, ← pow_add, Fin.val_add, Nat.div_add_mod]
    calc c₁ p * c₂ q * (MvPolynomial.C (ζ ^ ((p.2 : ℕ) * (q.1 : ℕ))) *
            s ^ (d * (((p.1 : ℕ) + (q.1 : ℕ)) / d)) * t ^ (d * (((p.2 : ℕ) + (q.2 : ℕ)) / d))) *
          s ^ ((p.1 + q.1 : Fin d) : ℕ) * t ^ ((p.2 + q.2 : Fin d) : ℕ)
        = MvPolynomial.C (ζ ^ ((p.2 : ℕ) * (q.1 : ℕ))) * c₁ p * c₂ q *
            (s ^ (d * (((p.1 : ℕ) + (q.1 : ℕ)) / d)) * s ^ ((p.1 + q.1 : Fin d) : ℕ)) *
            (t ^ (d * (((p.2 : ℕ) + (q.2 : ℕ)) / d)) * t ^ ((p.2 + q.2 : Fin d) : ℕ)) := by ring
      _ = _ := by rw [hs, ht]; ring
  · simp [hpq]

private lemma exists_mulCoordPoly_ne_zero {K X : Type*} [Field K] {d : ℕ} [NeZero d] {ζ : K}
    (hζ : IsPrimitiveRoot ζ d) {c₁ c₂ : Fin d × Fin d → GenPoly K X d}
    (hc₁ : ∀ p, IsDCentral d (c₁ p)) (hc₂ : ∀ q, IsDCentral d (c₂ q))
    (hne₁ : ∃ p, c₁ p ≠ 0) (hne₂ : ∃ q, c₂ q ≠ 0) :
    ∃ r, mulCoordPoly ζ c₁ c₂ r ≠ 0 := by
  classical
  let f : Fin d × Fin d → GenPoly K X d := fun p ↦
    c₁ p * (MvPolynomial.X (Sum.inr 0)) ^ (p.1 : ℕ) * (MvPolynomial.X (Sum.inr 1)) ^ (p.2 : ℕ)
  let g : Fin d × Fin d → GenPoly K X d := fun q ↦
    c₂ q * (MvPolynomial.X (Sum.inr 0)) ^ (q.1 : ℕ) * (MvPolynomial.X (Sum.inr 1)) ^ (q.2 : ℕ)
  let M : ℕ := (∑ p, (f p).totalDegree) + (∑ q, (g q).totalDegree) + 1
  have hMf : ∀ p, (f p).totalDegree < M := fun p ↦ lt_of_le_of_lt
    (Finset.single_le_sum (f := fun p' ↦ (f p').totalDegree) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ p)) (by dsimp [M]; omega)
  have hMg : ∀ q, (g q).totalDegree < M := fun q ↦ lt_of_le_of_lt
    (Finset.single_le_sum (f := fun q' ↦ (g q').totalDegree) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ q)) (by dsimp [M]; omega)
  obtain ⟨p₁, w₁, hf_le, hf_lt, hslice₁⟩ := exists_unique_max_wt hc₁ hne₁ hMf
  obtain ⟨p₂, w₂, hg_le, hg_lt, hslice₂⟩ := exists_unique_max_wt hc₂ hne₂ hMg
  refine ⟨p₁ + p₂, fun h0 ↦ ?_⟩
  have hshift0 : mulCoordPoly ζ c₁ c₂ (p₁ + p₂) *
      (MvPolynomial.X (Sum.inr 0)) ^ ((p₁ + p₂).1 : ℕ) *
      (MvPolynomial.X (Sum.inr 1)) ^ ((p₁ + p₂).2 : ℕ) = 0 := by simp [h0]
  rw [mulCoordPoly_shift] at hshift0
  have hws := congrArg (wtSlice M (w₁ + w₂)) hshift0
  rw [wtSlice_sum, wtSlice_eq_zero_of_lt (by intro m hm; simp at hm),
    Finset.sum_eq_single (p₁, p₂)] at hws
  · simp only [↓reduceIte] at hws
    rw [wtSlice_C_mul, wtSlice_mul_top (hf_le p₁) (hg_le p₂), ← mul_assoc] at hws
    have hζ_ne : (MvPolynomial.C (ζ ^ ((p₁.2 : ℕ) * (p₂.1 : ℕ))) : GenPoly K X d) ≠ 0 :=
      MvPolynomial.C_ne_zero.mpr (pow_ne_zero _ (hζ.ne_zero (NeZero.ne d)))
    exact mul_ne_zero (mul_ne_zero hζ_ne hslice₁) hslice₂ hws
  · rintro ⟨p, q⟩ _ hpq_ne; by_cases hsum : p + q = p₁ + p₂
    · simp only [hsum, ↓reduceIte, wtSlice_C_mul]
      have hprod_lt : ∀ m ∈ (f p * g q).support, M * m (Sum.inr 0) + m (Sum.inr 1) < w₁ + w₂ :=
        fun m hm ↦ by
          obtain ⟨ma, hma, mb, hmb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
          rw [show M * (ma + mb) (Sum.inr 0) + (ma + mb) (Sum.inr 1) =
              (M * ma (Sum.inr 0) + ma (Sum.inr 1)) + (M * mb (Sum.inr 0) + mb (Sum.inr 1)) by
            simp only [Finsupp.add_apply]; ring]
          by_cases hp : p = p₁
          · subst hp; exact Nat.add_lt_add_of_le_of_lt (hf_le p ma hma)
              (hg_lt q (fun hq ↦ hpq_ne (Prod.ext rfl hq)) mb hmb)
          · exact Nat.add_lt_add_of_lt_of_le (hf_lt p hp ma hma) (hg_le q mb hmb)
      rw [wtSlice_eq_zero_of_lt hprod_lt, mul_zero]
    · simp only [hsum, ↓reduceIte]; exact wtSlice_eq_zero_of_lt (by intro m hm; simp at hm)
  · intro habs; exact absurd (Finset.mem_univ _) habs

private noncomputable def linCombGen {K X : Type*} [Field K] {d : ℕ} (ζ : K)
    (c : Fin d × Fin d → centralSubfield K X d) : Matrix (Fin d) (Fin d) (GenField K X d) :=
  ∑ p : Fin d × Fin d, (c p : GenField K X d) • genBasisFieldMat ζ p.1 p.2

private noncomputable def mulLeftGenCoords {K X : Type*} [Field K] {d : ℕ} (ζ : K)
    (c₁ : Fin d × Fin d → centralSubfield K X d) :
    (Fin d × Fin d → centralSubfield K X d) →ₗ[centralSubfield K X d]
      (Fin d × Fin d → centralSubfield K X d) where
  toFun c₂ r := ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
    if p + q = r then c₁ p * c₂ q * ⟨algebraMap _ _ (genStructPoly ζ p q),
      poly_mem_centralSubfield (isDCentral_genStructPoly ζ p q)⟩ else 0
  map_add' x y := funext fun r ↦ by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> ring
  map_smul' s x := funext fun r ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> ring

private lemma linCombGen_mul {K X : Type*} [Field K] {d : ℕ} [NeZero d] {ζ : K}
    (hζ : IsPrimitiveRoot ζ d) (c₁ c₂ : Fin d × Fin d → centralSubfield K X d) :
    linCombGen ζ (mulLeftGenCoords ζ c₁ c₂) = linCombGen ζ c₁ * linCombGen ζ c₂ := by
  dsimp only [linCombGen, mulLeftGenCoords, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have hterm : ∀ p q : Fin d × Fin d,
      ((c₁ p : GenField K X d) • genBasisFieldMat (X := X) ζ p.1 p.2) *
        ((c₂ q : GenField K X d) • genBasisFieldMat (X := X) ζ q.1 q.2) =
      ((c₁ p : GenField K X d) * (c₂ q : GenField K X d) *
        algebraMap (GenPoly K X d) (GenField K X d) (genStructPoly (X := X) ζ p q)) •
        genBasisFieldMat (X := X) ζ (p.1 + q.1) (p.2 + q.2) := fun p q ↦ by
    rw [smul_mul_smul_comm]; dsimp only [genBasisFieldMat]
    rw [← Matrix.map_mul, genBasisPolyMat_mul hζ]; exact Matrix.ext fun i j ↦ by simp [mul_assoc]
  simp_rw [hterm]; refine Matrix.ext fun i j ↦ ?_
  have hcoe_sum : ∀ r : Fin d × Fin d,
      ((∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
          if p + q = r then c₁ p * c₂ q * ⟨algebraMap (GenPoly K X d) (GenField K X d)
            (genStructPoly (X := X) ζ p q),
            poly_mem_centralSubfield (isDCentral_genStructPoly ζ p q)⟩
          else 0 : centralSubfield K X d) : GenField K X d) =
        ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
          if p + q = r then (c₁ p : GenField K X d) * (c₂ q : GenField K X d) *
            algebraMap (GenPoly K X d) (GenField K X d) (genStructPoly (X := X) ζ p q)
          else 0 := fun r ↦ by
    change (centralSubfield K X d).subtype _ = _; simp only [map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> rfl
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hcoe_sum]; simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p _
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro q _
  rw [Finset.sum_eq_single (p + q)]
  · simp
  · intro r _ hr; simp [Ne.symm hr]
  · intro habs; exact absurd (Finset.mem_univ _) habs

private lemma clear_central_denoms {K X : Type*} [Field K] {d : ℕ}
    (c : Fin d × Fin d → centralSubfield K X d) :
    ∃ (D : GenPoly K X d) (num : Fin d × Fin d → GenPoly K X d),
      D ≠ 0 ∧ IsDCentral d D ∧ (∀ p, IsDCentral d (num p)) ∧
      ∀ p, algebraMap (GenPoly K X d) (GenField K X d) D * (c p : GenField K X d) =
        algebraMap (GenPoly K X d) (GenField K X d) (num p) := by
  classical
  choose np dp hnp hdp hdp0 heq using fun p ↦ (c p).2
  let D : GenPoly K X d := ∏ q : Fin d × Fin d, dp q
  have hprod_c : ∀ s : Finset (Fin d × Fin d), IsDCentral d (∏ q ∈ s, dp q) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using isDCentral_one d
    | insert q s hq ih => rw [Finset.prod_insert hq]; exact isDCentral_mul (hdp q) ih
  refine ⟨D, fun p ↦ np p * ∏ q ∈ Finset.univ.erase p, dp q,
    Finset.prod_ne_zero_iff.mpr fun q _ ↦ hdp0 q, hprod_c _,
    fun p ↦ isDCentral_mul (hnp p) (hprod_c _), fun p ↦ ?_⟩
  have hprod : D = dp p * ∏ q ∈ Finset.univ.erase p, dp q :=
    (Finset.mul_prod_erase Finset.univ dp (Finset.mem_univ p)).symm
  have hdpL := (map_ne_zero_iff (algebraMap (GenPoly K X d) (GenField K X d))
    (IsFractionRing.injective _ _)).mpr (hdp0 p)
  rw [heq p, hprod, map_mul, map_mul]
  calc (algebraMap _ _ (dp p) * algebraMap _ _ (∏ q ∈ Finset.univ.erase p, dp q)) *
        (algebraMap _ _ (np p) / algebraMap _ _ (dp p))
      = (algebraMap _ _ (dp p) * (algebraMap _ _ (np p) / algebraMap _ _ (dp p))) *
          algebraMap _ _ (∏ q ∈ Finset.univ.erase p, dp q) := by ring
    _ = _ := by rw [mul_div_cancel₀ _ hdpL]

private def MemGenDivAlg {K X : Type*} [Field K] {d : ℕ} (ζ : K)
    (Y : Matrix (Fin d) (Fin d) (GenField K X d)) : Prop :=
  ∃ c : Fin d × Fin d → centralSubfield K X d, Y = linCombGen ζ c

private lemma isUnit_and_inv_memGenDivAlg {K X : Type*} [Field K] {d : ℕ} [NeZero d] {ζ : K}
    (hζ : IsPrimitiveRoot ζ d) {Y : Matrix (Fin d) (Fin d) (GenField K X d)}
    (hY : MemGenDivAlg ζ Y) (hne : Y ≠ 0) :
    IsUnit Y.det ∧ MemGenDivAlg ζ Y⁻¹ := by
  obtain ⟨c₁, rfl⟩ := hY
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hne (by subst h0; simp [linCombGen])
  have hinj : Function.Injective (mulLeftGenCoords ζ c₁) := by
    rw [injective_iff_map_eq_zero]; intro c₂ h0; by_contra hc₂_ne
    obtain ⟨D₁, num₁, hD₁0, _, hnum₁_c, hD₁_eq⟩ := clear_central_denoms c₁
    obtain ⟨D₂, num₂, hD₂0, _, hnum₂_c, hD₂_eq⟩ := clear_central_denoms c₂
    have hD₁L := (map_ne_zero_iff (algebraMap (GenPoly K X d) (GenField K X d))
      (IsFractionRing.injective _ _)).mpr hD₁0
    have hD₂L := (map_ne_zero_iff (algebraMap (GenPoly K X d) (GenField K X d))
      (IsFractionRing.injective _ _)).mpr hD₂0
    have hex₁ : ∃ p, num₁ p ≠ 0 := by
      by_contra hall; push Not at hall; apply hc₁_ne; ext p
      have h := hD₁_eq p; rw [hall p, map_zero] at h; exact (mul_eq_zero.mp h).resolve_left hD₁L
    have hex₂ : ∃ q, num₂ q ≠ 0 := by
      by_contra hall; push Not at hall; apply hc₂_ne; ext q
      have h := hD₂_eq q; rw [hall q, map_zero] at h; exact (mul_eq_zero.mp h).resolve_left hD₂L
    obtain ⟨r, hr_ne⟩ := exists_mulCoordPoly_ne_zero hζ hnum₁_c hnum₂_c hex₁ hex₂
    apply hr_ne; apply IsFractionRing.injective (GenPoly K X d) (GenField K X d); rw [map_zero]
    have hr0 : (centralSubfield K X d).subtype (mulLeftGenCoords ζ c₁ c₂ r) = 0 := by
      rw [h0]; rfl
    have hmul0 : algebraMap (GenPoly K X d) (GenField K X d) D₁ *
        algebraMap (GenPoly K X d) (GenField K X d) D₂ *
        (centralSubfield K X d).subtype (mulLeftGenCoords ζ c₁ c₂ r) = 0 := by rw [hr0, mul_zero]
    rw [← hmul0]; dsimp only [mulLeftGenCoords, LinearMap.coe_mk, AddHom.coe_mk, mulCoordPoly]
    simp only [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro q _
    by_cases hpq : p + q = r
    · simp only [hpq, ↓reduceIte, map_mul]
      change algebraMap _ _ (num₁ p) * algebraMap _ _ (num₂ q) *
          algebraMap _ _ (genStructPoly (X := X) ζ p q) =
        algebraMap _ _ D₁ * algebraMap _ _ D₂ *
          ((c₁ p : GenField K X d) * (c₂ q : GenField K X d) *
            algebraMap _ _ (genStructPoly (X := X) ζ p q))
      rw [← hD₁_eq p, ← hD₂_eq q]; ring
    · simp [hpq]
  let oneC : Fin d × Fin d → centralSubfield K X d := fun p ↦ if p = (0, 0) then 1 else 0
  have hone : linCombGen ζ oneC = 1 := by
    dsimp only [linCombGen, oneC]; rw [Finset.sum_eq_single (0, 0)]
    · simp [genBasisFieldMat_zero_zero]
    · intro p _ hp; simp [hp]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  obtain ⟨c₂, hc₂⟩ := (mulLeftGenCoords ζ c₁).surjective_of_injective hinj oneC
  have hprod : linCombGen ζ c₁ * linCombGen ζ c₂ = 1 := by rw [← linCombGen_mul hζ, hc₂, hone]
  have hd1 := congrArg Matrix.det hprod; rw [Matrix.det_mul, Matrix.det_one] at hd1
  exact ⟨isUnit_iff_ne_zero.mpr fun h0 ↦ by rw [h0, zero_mul] at hd1; exact zero_ne_one hd1,
    ⟨c₂, Matrix.inv_eq_right_inv hprod⟩⟩

private lemma evalMatrix_memGenDivAlg {F X : Type*} [Field F] (K : Type*) [Field K] [Algebra F K]
    {d : ℕ} [NeZero d] {ζ : K} (hζ : IsPrimitiveRoot ζ d) (r : NoncommRatExpr F X)
    {Y : Matrix (Fin d) (Fin d) (GenField K X d)}
    (heval : r.evalMatrix (GenField K X d)
      (fun x ↦ (genVarPolyMat ζ x).map (algebraMap (GenPoly K X d) (GenField K X d))) = some Y) :
    MemGenDivAlg ζ Y := by
  induction r generalizing Y with
  | const α =>
    rw [evalMatrix, Option.some.injEq] at heval; subst heval
    have halg : algebraMap F (GenField K X d) α =
        algebraMap (GenPoly K X d) (GenField K X d) (MvPolynomial.C (algebraMap F K α)) :=
      IsScalarTower.algebraMap_apply F (GenPoly K X d) (GenField K X d) α
    refine ⟨fun p ↦ if p = (0, 0) then ⟨algebraMap F (GenField K X d) α,
      halg ▸ poly_mem_centralSubfield (isDCentral_C d _)⟩ else 0, ?_⟩
    dsimp only [linCombGen]; rw [Finset.sum_eq_single (0, 0)]
    · simp [genBasisFieldMat_zero_zero]
    · intro p _ hp; simp [hp]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  | var x =>
    rw [evalMatrix, Option.some.injEq] at heval; subst heval
    refine ⟨fun p ↦ ⟨algebraMap _ _ (MvPolynomial.X (Sum.inl (x, p.1, p.2))),
      poly_mem_centralSubfield (isDCentral_X_inl d _)⟩, ?_⟩
    dsimp only [genVarPolyMat, linCombGen, genBasisFieldMat]; rw [Fintype.sum_prod_type]
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, map_sum, map_mul,
      smul_eq_mul]
  | neg r ih =>
    rw [evalMatrix, Option.map_eq_some_iff] at heval
    obtain ⟨M, hM, rfl⟩ := heval; obtain ⟨c, rfl⟩ := ih hM
    exact ⟨-c, by simp [linCombGen, Finset.sum_neg_distrib]⟩
  | add r₁ r₂ ih1 ih2 =>
    rw [evalMatrix] at heval
    cases h1 : r₁.evalMatrix (GenField K X d) _ <;>
      cases h2 : r₂.evalMatrix (GenField K X d) _ <;>
        rw [h1, h2] at heval <;> simp only [Option.some.injEq, reduceCtorEq] at heval
    subst heval; obtain ⟨c₁, rfl⟩ := ih1 h1; obtain ⟨c₂, rfl⟩ := ih2 h2
    exact ⟨c₁ + c₂, by simp [linCombGen, add_smul, Finset.sum_add_distrib]⟩
  | mul r₁ r₂ ih1 ih2 =>
    rw [evalMatrix] at heval
    cases h1 : r₁.evalMatrix (GenField K X d) _ <;>
      cases h2 : r₂.evalMatrix (GenField K X d) _ <;>
        rw [h1, h2] at heval <;> simp only [Option.some.injEq, reduceCtorEq] at heval
    subst heval; obtain ⟨c₁, rfl⟩ := ih1 h1; obtain ⟨c₂, rfl⟩ := ih2 h2
    exact ⟨mulLeftGenCoords ζ c₁ c₂, (linCombGen_mul hζ c₁ c₂).symm⟩
  | inv r ih =>
    obtain ⟨M, hM, hu, rfl⟩ := (evalMatrix_inv_eq_some_iff _ _ _ _).mp heval
    have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
    exact (isUnit_and_inv_memGenDivAlg hζ (ih hM)
      (fun h0 ↦ not_isUnit_zero (by rwa [h0, Matrix.det_zero] at hu))).2

private noncomputable def evalPolyFrac {F X σ : Type*} [Field F] {K : Type*} [Field K] [Algebra F K]
    {d : ℕ} (G : X → Matrix (Fin d) (Fin d) (MvPolynomial σ K)) :
    NoncommRatExpr F X →
      Matrix (Fin d) (Fin d) (MvPolynomial σ K) × MvPolynomial σ K × MvPolynomial σ K
  | const c => ((MvPolynomial.C (algebraMap F K c) : MvPolynomial σ K) • 1, 1, 1)
  | var x => (G x, 1, 1)
  | neg r => let t := evalPolyFrac G r; (-t.1, t.2.1, t.2.2)
  | add r₁ r₂ =>
    let t₁ := evalPolyFrac G r₁; let t₂ := evalPolyFrac G r₂
    (t₂.2.1 • t₁.1 + t₁.2.1 • t₂.1, t₁.2.1 * t₂.2.1, t₁.2.2 * t₂.2.2)
  | mul r₁ r₂ =>
    let t₁ := evalPolyFrac G r₁; let t₂ := evalPolyFrac G r₂
    (t₁.1 * t₂.1, t₁.2.1 * t₂.2.1, t₁.2.2 * t₂.2.2)
  | inv r =>
    let t := evalPolyFrac G r; (t.2.1 • t.1.adjugate, t.1.det, t.2.2 * t.1.det)

private lemma evalPolyFrac_spec {F X σ : Type*} [Field F] {K E : Type*} [Field K] [Algebra F K]
    [Field E] [Algebra F E] {d : ℕ} (G : X → Matrix (Fin d) (Fin d) (MvPolynomial σ K))
    (φ : MvPolynomial σ K →+* E)
    (hφ : ∀ c : F, φ (MvPolynomial.C (algebraMap F K c)) = algebraMap F E c)
    (r : NoncommRatExpr F X) :
    let t := evalPolyFrac G r
    (φ t.2.2 ≠ 0 → φ t.2.1 ≠ 0) ∧
    ((r.evalMatrix E fun x ↦ (G x).map φ).isSome ↔ φ t.2.2 ≠ 0) ∧
    (∀ _ : φ t.2.2 ≠ 0,
      r.evalMatrix E (fun x ↦ (G x).map φ) = some ((φ t.2.1)⁻¹ • t.1.map φ)) := by
  induction r with
  | const c =>
    dsimp only [evalPolyFrac]; refine ⟨fun _ ↦ by simp, by simp, fun _ ↦ ?_⟩
    rw [evalMatrix, Option.some.injEq]
    exact Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [hij, hφ c]
  | var x => dsimp only [evalPolyFrac]; exact ⟨fun _ ↦ by simp, by simp, fun _ ↦ by simp⟩
  | neg r ih =>
    obtain ⟨hd, hdom, hev⟩ := ih; dsimp only [evalPolyFrac]
    refine ⟨hd, by simpa using hdom, fun hc ↦ ?_⟩
    rw [evalMatrix, hev hc, Option.map_some, Option.some.injEq]; exact Matrix.ext fun _ _ ↦ by simp
  | add r₁ r₂ ih1 ih2 =>
    obtain ⟨hd₁, hdom₁, hev₁⟩ := ih1; obtain ⟨hd₂, hdom₂, hev₂⟩ := ih2
    dsimp only [evalPolyFrac]; refine ⟨fun hc ↦ ?_, ?_, fun hc ↦ ?_⟩
    · rw [map_mul] at hc ⊢
      exact mul_ne_zero (hd₁ (left_ne_zero_of_mul hc)) (hd₂ (right_ne_zero_of_mul hc))
    · rw [map_mul, mul_ne_zero_iff, ← hdom₁, ← hdom₂, evalMatrix]
      cases r₁.evalMatrix E _ <;> cases r₂.evalMatrix E _ <;> simp
    · rw [map_mul] at hc; have hc₁ := left_ne_zero_of_mul hc; have hc₂ := right_ne_zero_of_mul hc
      have hv₁ := hd₁ hc₁; have hv₂ := hd₂ hc₂
      rw [evalMatrix, hev₁ hc₁, hev₂ hc₂, Option.some.injEq]; refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, map_mul, map_add,
        smul_eq_mul, mul_inv]; field_simp [hv₁, hv₂]
  | mul r₁ r₂ ih1 ih2 =>
    obtain ⟨hd₁, hdom₁, hev₁⟩ := ih1; obtain ⟨hd₂, hdom₂, hev₂⟩ := ih2
    dsimp only [evalPolyFrac]; refine ⟨fun hc ↦ ?_, ?_, fun hc ↦ ?_⟩
    · rw [map_mul] at hc ⊢
      exact mul_ne_zero (hd₁ (left_ne_zero_of_mul hc)) (hd₂ (right_ne_zero_of_mul hc))
    · rw [map_mul, mul_ne_zero_iff, ← hdom₁, ← hdom₂, evalMatrix]
      cases r₁.evalMatrix E _ <;> cases r₂.evalMatrix E _ <;> simp
    · rw [map_mul] at hc; have hc₁ := left_ne_zero_of_mul hc; have hc₂ := right_ne_zero_of_mul hc
      rw [evalMatrix, hev₁ hc₁, hev₂ hc₂, Option.some.injEq, smul_mul_smul_comm]
      exact Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc, mul_comm]
  | inv r ih =>
    obtain ⟨hd, hdom, hev⟩ := ih; dsimp only [evalPolyFrac]
    have hmap_det : ((evalPolyFrac G r).1.map φ).det = φ (evalPolyFrac G r).1.det :=
      (RingHom.map_det φ (evalPolyFrac G r).1).symm
    refine ⟨fun hc ↦ right_ne_zero_of_mul (by rwa [map_mul] at hc), ?_, fun hc ↦ ?_⟩
    · rw [map_mul, mul_ne_zero_iff, ← hdom, evalMatrix]
      cases hr : r.evalMatrix E (fun x ↦ (G x).map φ) with
      | none => simp
      | some M =>
        have hc₀ : φ (evalPolyFrac G r).2.2 ≠ 0 := hdom.mp (by simp [hr])
        have hM : M = (φ (evalPolyFrac G r).2.1)⁻¹ • (evalPolyFrac G r).1.map φ :=
          Option.some.inj (hr.symm.trans (hev hc₀))
        have hdet : IsUnit M.det ↔ φ (evalPolyFrac G r).1.det ≠ 0 := by
          rw [hM, Matrix.det_smul, Fintype.card_fin, hmap_det, isUnit_iff_ne_zero]
          exact ⟨right_ne_zero_of_mul, mul_ne_zero (pow_ne_zero _ (inv_ne_zero (hd hc₀)))⟩
        dsimp only [Option.bind]; by_cases hu : IsUnit M.det
        · rw [ite_eq_left hu]; simp [hdet.mp hu]
        · rw [ite_eq_right hu]; simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
          rintro ⟨_, h⟩; exact hu (hdet.mpr h)
    · rw [map_mul] at hc; have hc₀ := left_ne_zero_of_mul hc; have hdet := right_ne_zero_of_mul hc
      have hv := hd hc₀; have hnv : ((evalPolyFrac G r).1.map φ).det ≠ 0 := by rwa [hmap_det]
      have hu : IsUnit ((φ (evalPolyFrac G r).2.1)⁻¹ • (evalPolyFrac G r).1.map φ).det := by
        rw [Matrix.det_smul, Fintype.card_fin, isUnit_iff_ne_zero]
        exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hv)) hnv
      rw [evalMatrix_inv_of_isUnit E (hev hc₀) hu, Option.some.injEq]
      apply Matrix.inv_eq_right_inv
      have hmap_adj : (evalPolyFrac G r).1.adjugate.map φ = ((evalPolyFrac G r).1.map φ).adjugate :=
        RingHom.map_adjugate φ (evalPolyFrac G r).1
      have hadj : ((evalPolyFrac G r).2.1 • (evalPolyFrac G r).1.adjugate).map φ =
          φ (evalPolyFrac G r).2.1 • ((evalPolyFrac G r).1.map φ).adjugate := by
        rw [← hmap_adj]; exact Matrix.ext fun i j ↦ by simp
      rw [hadj]
      calc ((φ (evalPolyFrac G r).2.1)⁻¹ • (evalPolyFrac G r).1.map φ) *
            ((φ (evalPolyFrac G r).1.det)⁻¹ •
              (φ (evalPolyFrac G r).2.1 • ((evalPolyFrac G r).1.map φ).adjugate))
          = ((φ (evalPolyFrac G r).2.1)⁻¹ * φ (evalPolyFrac G r).2.1 *
              (φ (evalPolyFrac G r).1.det)⁻¹) •
              ((evalPolyFrac G r).1.map φ * ((evalPolyFrac G r).1.map φ).adjugate) := by
            rw [smul_smul, smul_mul_smul_comm]; congr 1; ring
        _ = 1 := by
            rw [Matrix.mul_adjugate, hmap_det, smul_smul, inv_mul_cancel₀ hv, one_mul,
              inv_mul_cancel₀ hdet, one_smul]

private lemma exists_spec_point {K X : Type*} [Field K] [CharZero K] {d : ℕ} [NeZero d] {ζ : K}
    (hζ : IsPrimitiveRoot ζ d) (B : X → Matrix (Fin d) (Fin d) K) :
    ∃ v : GenVar X d → K, ∀ x : X, (genVarPolyMat ζ x).map (MvPolynomial.eval v) = B x := by
  choose c hc using fun x ↦ exists_coeff_cyclicBasisMat hζ (B x)
  refine ⟨Sum.elim (fun p ↦ c p.1 p.2.1 p.2.2) (fun _ ↦ 1), fun x ↦ ?_⟩
  rw [← hc x]; dsimp only [genVarPolyMat, genBasisPolyMat]
  exact Matrix.ext fun i j ↦ by simp [Matrix.sum_apply]

private lemma evalPolyFrac_cond_ne_zero {F X : Type*} [Field F] [CharZero F]
    {d D k : ℕ} [NeZero D] (hk : 1 ≤ k) (e : Fin d × Fin k ≃ Fin D)
    {ζ : AlgebraicClosure F} (hζ : IsPrimitiveRoot ζ D)
    {B : X → Matrix (Fin d) (Fin d) (AlgebraicClosure F)} {r : NoncommRatExpr F X}
    (hdom : r.InDomain (AlgebraicClosure F) B) :
    (evalPolyFrac (genVarPolyMat (X := X) (d := D) ζ) r).2.2 ≠ 0 ∧
      (evalPolyFrac (genVarPolyMat (X := X) (d := D) ζ) r).2.1 ≠ 0 := by
  let instCZ : CharZero (AlgebraicClosure F) := charZero_algebraicClosure F
  obtain ⟨v, hv⟩ := exists_spec_point hζ (fun x ↦ diagRepeat k e (B x))
  obtain ⟨hd, hiff, _⟩ := evalPolyFrac_spec (genVarPolyMat (X := X) (d := D) ζ)
    (MvPolynomial.eval v) (fun _ : F ↦ by simp) r
  have hdom' : (r.evalMatrix (AlgebraicClosure F)
      (fun x ↦ (genVarPolyMat (d := D) ζ x).map (MvPolynomial.eval v))).isSome = true := by
    rw [funext hv, evalMatrix_diagRepeat _ hk, Option.isSome_map]
    rw [inDomain_def] at hdom; exact hdom
  have hcv := hiff.mp hdom'
  exact ⟨fun h0 ↦ hcv (by simp [h0]), fun h0 ↦ (hd hcv) (by simp [h0])⟩

end GenericDivisionBridge

/-- Constant expressions are non-degenerate. -/
theorem isNonDegenerate_const {F X : Type*} [Field F] (c : F) :
    (const c : NoncommRatExpr F X).IsNonDegenerate := ⟨1, le_rfl, fun _ ↦ 0, by simp [InDomain]⟩

/-- Variable expressions are non-degenerate. -/
theorem isNonDegenerate_var {F X : Type*} [Field F] (x : X) :
    (var x : NoncommRatExpr F X).IsNonDegenerate := ⟨1, le_rfl, fun _ ↦ 0, by simp [InDomain]⟩

/-- Negation preserves non-degeneracy. -/
theorem IsNonDegenerate.neg {F X : Type*} [Field F] {r : NoncommRatExpr F X}
    (hr : r.IsNonDegenerate) : (NoncommRatExpr.neg r).IsNonDegenerate := by
  obtain ⟨d, hd, B, hB⟩ := hr; exact ⟨d, hd, B, by simpa [InDomain] using hB⟩

/-- Addition of two non-degenerate expressions is non-degenerate via Zariski intersection on a
common matrix blow-up. -/
theorem IsNonDegenerate.add {F X : Type*} [Field F] [CharZero F]
    {r₁ r₂ : NoncommRatExpr F X} (h₁ : r₁.IsNonDegenerate) (h₂ : r₂.IsNonDegenerate) :
    (NoncommRatExpr.add r₁ r₂).IsNonDegenerate := by
  let instCZ : CharZero (AlgebraicClosure F) := charZero_algebraicClosure F
  obtain ⟨d₁, hd₁, B₁, hdom₁⟩ := h₁; obtain ⟨d₂, hd₂, B₂, hdom₂⟩ := h₂
  let D := d₁ * d₂; have hD : 1 ≤ D := Nat.mul_le_mul hd₁ hd₂; let instNZ : NeZero D := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_algClosed (AlgebraicClosure F) hD
  have hc₁ := (evalPolyFrac_cond_ne_zero hd₂ finProdFinEquiv hζ hdom₁).1
  have hc₂ :=
    (evalPolyFrac_cond_ne_zero hd₁ ((Equiv.prodComm _ _).trans finProdFinEquiv) hζ hdom₂).1
  obtain ⟨a, _, _, _, ha_ne⟩ :=
    MvPolynomial.exists_nat_eval_ne_zero_le_totalDegree (mul_ne_zero hc₁ hc₂)
  let w : GenVar X D → AlgebraicClosure F := fun i ↦ (a i : AlgebraicClosure F)
  obtain ⟨_, hiff, _⟩ := evalPolyFrac_spec (genVarPolyMat (X := X) (d := D) ζ)
    (MvPolynomial.eval w) (fun _ : F ↦ by simp) (NoncommRatExpr.add r₁ r₂)
  exact ⟨D, hD, fun x ↦ (genVarPolyMat (d := D) ζ x).map (MvPolynomial.eval w), hiff.mpr ha_ne⟩

/-- Multiplication of two non-degenerate expressions is non-degenerate. -/
theorem IsNonDegenerate.mul {F X : Type*} [Field F] [CharZero F]
    {r₁ r₂ : NoncommRatExpr F X} (h₁ : r₁.IsNonDegenerate) (h₂ : r₂.IsNonDegenerate) :
    (NoncommRatExpr.mul r₁ r₂).IsNonDegenerate := by
  obtain ⟨d, hd, B, hdom⟩ := h₁.add h₂; refine ⟨d, hd, B, ?_⟩
  rw [inDomain_def, evalMatrix] at hdom; rw [inDomain_def, evalMatrix]
  cases ha : r₁.evalMatrix (AlgebraicClosure F) B <;>
    cases hb : r₂.evalMatrix (AlgebraicClosure F) B <;> simp_all

/-- Any rational expression that is not a rational identity has a non-degenerate formal inverse,
via invertibility in the cyclic generic division algebra. -/
theorem isNonDegenerate_inv_of_not_isRatIdentity {F X : Type*} [Field F] [CharZero F]
    {r : NoncommRatExpr F X} (hnot : ¬ r.IsRatIdentity) :
    (inv r).IsNonDegenerate := by
  let instCZ : CharZero (AlgebraicClosure F) := charZero_algebraicClosure F
  rw [isRatIdentity_def] at hnot; push Not at hnot
  obtain ⟨d, hd, B, M, heval, hM_ne⟩ := hnot; let instNZ : NeZero d := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_algClosed (AlgebraicClosure F) hd
  obtain ⟨v, hv⟩ := exists_spec_point hζ B
  set P := GenPoly (AlgebraicClosure F) X d; set L := GenField (AlgebraicClosure F) X d
  let G := genVarPolyMat (X := X) (d := d) ζ
  obtain ⟨_, hiff_v, hev_v⟩ := evalPolyFrac_spec G (MvPolynomial.eval v) (fun _ : F ↦ by simp) r
  have heval_v : r.evalMatrix (AlgebraicClosure F)
      (fun x ↦ (G x).map (MvPolynomial.eval v)) = some M := by rwa [funext hv]
  have hcv : MvPolynomial.eval v (evalPolyFrac G r).2.2 ≠ 0 := hiff_v.mp (by simp [heval_v])
  have hcL : algebraMap P L (evalPolyFrac G r).2.2 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective P L)).mpr fun h ↦ hcv (by simp [h])
  obtain ⟨hdL, _, hev_L⟩ := evalPolyFrac_spec G (algebraMap P L)
    (fun c ↦ (IsScalarTower.algebraMap_apply F P L c).symm) r
  have hgen := hev_L hcL
  have hnum_ne : (evalPolyFrac G r).1 ≠ 0 := fun hn0 ↦
    hM_ne <| by simpa [hn0] using Option.some.inj (heval_v.symm.trans (hev_v hcv))
  have hY_ne : (algebraMap P L (evalPolyFrac G r).2.1)⁻¹ •
      (evalPolyFrac G r).1.map (algebraMap P L) ≠ 0 := by
    intro hY0; apply hnum_ne; refine Matrix.ext fun i j ↦ IsFractionRing.injective P L ?_
    have hij := congrArg (fun N ↦ N i j) hY0
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.zero_apply, smul_eq_mul,
      mul_eq_zero, inv_eq_zero] at hij
    simpa using hij.resolve_left (hdL hcL)
  have huY := (isUnit_and_inv_memGenDivAlg hζ
    (evalMatrix_memGenDivAlg (AlgebraicClosure F) hζ r hgen) hY_ne).1
  obtain ⟨_, hiff_invL, _⟩ := evalPolyFrac_spec G (algebraMap P L)
    (fun c ↦ (IsScalarTower.algebraMap_apply F P L c).symm) (inv r)
  have hcinvL := hiff_invL.mp (by rw [evalMatrix_inv_of_isUnit L hgen huY]; rfl)
  obtain ⟨a, _, _, _, ha_ne⟩ := MvPolynomial.exists_nat_eval_ne_zero_le_totalDegree
    (fun h : (evalPolyFrac G (inv r)).2.2 = 0 ↦ hcinvL (by rw [h, map_zero]))
  let w : GenVar X d → AlgebraicClosure F := fun i ↦ (a i : AlgebraicClosure F)
  obtain ⟨_, hiff_w, _⟩ := evalPolyFrac_spec G (MvPolynomial.eval w) (fun _ : F ↦ by simp) (inv r)
  exact ⟨d, hd, fun x ↦ (G x).map (MvPolynomial.eval w), hiff_w.mpr ha_ne⟩

/-- Transitivity of agreement on common matrix domains for non-degenerate rational expressions. -/
theorem amitsur_rel_trans {F X : Type*} [Field F] [CharZero F]
    {r₁ r₂ r₃ : { r : NoncommRatExpr F X // r.IsNonDegenerate }}
    (h₁₂ : ∀ d ≥ 1, ∀ B : X → Matrix (Fin d) (Fin d) (AlgebraicClosure F), ∀ M₁ M₂,
      r₁.1.evalMatrix (AlgebraicClosure F) B = some M₁ →
      r₂.1.evalMatrix (AlgebraicClosure F) B = some M₂ → M₁ = M₂)
    (h₂₃ : ∀ d ≥ 1, ∀ B : X → Matrix (Fin d) (Fin d) (AlgebraicClosure F), ∀ M₂ M₃,
      r₂.1.evalMatrix (AlgebraicClosure F) B = some M₂ →
      r₃.1.evalMatrix (AlgebraicClosure F) B = some M₃ → M₂ = M₃) :
    ∀ d ≥ 1, ∀ B : X → Matrix (Fin d) (Fin d) (AlgebraicClosure F), ∀ M₁ M₃,
      r₁.1.evalMatrix (AlgebraicClosure F) B = some M₁ →
      r₃.1.evalMatrix (AlgebraicClosure F) B = some M₃ → M₁ = M₃ := by
  let instCZ : CharZero (AlgebraicClosure F) := charZero_algebraicClosure F
  intro d hd B M₁ M₃ hev₁ hev₃; obtain ⟨d₂, hd₂, B₂, hdom₂⟩ := r₂.2
  let D := d * d₂; have hD : 1 ≤ D := Nat.mul_le_mul hd hd₂; let instNZ : NeZero D := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_algClosed (AlgebraicClosure F) hD
  let G := genVarPolyMat (X := X) (d := D) ζ
  let e₁ : Fin d × Fin d₂ ≃ Fin D := finProdFinEquiv
  let e₂ : Fin d₂ × Fin d ≃ Fin D := (Equiv.prodComm _ _).trans finProdFinEquiv
  obtain ⟨v, hv⟩ := exists_spec_point hζ (fun x ↦ diagRepeat d₂ e₁ (B x))
  set t₁ := evalPolyFrac G r₁.1; set t₂ := evalPolyFrac G r₂.1; set t₃ := evalPolyFrac G r₃.1
  obtain ⟨hd₁_v, hiff₁_v, hev₁_f⟩ := evalPolyFrac_spec G (MvPolynomial.eval v)
    (fun _ : F ↦ by simp) r₁.1
  obtain ⟨hd₃_v, hiff₃_v, hev₃_f⟩ := evalPolyFrac_spec G (MvPolynomial.eval v)
    (fun _ : F ↦ by simp) r₃.1
  have hev₁_v : r₁.1.evalMatrix (AlgebraicClosure F)
      (fun x ↦ (G x).map (MvPolynomial.eval v)) = some (diagRepeat d₂ e₁ M₁) := by
    rw [funext hv, evalMatrix_diagRepeat _ hd₂, hev₁, Option.map_some]
  have hev₃_v : r₃.1.evalMatrix (AlgebraicClosure F)
      (fun x ↦ (G x).map (MvPolynomial.eval v)) = some (diagRepeat d₂ e₁ M₃) := by
    rw [funext hv, evalMatrix_diagRepeat _ hd₂, hev₃, Option.map_some]
  have hc₁_v : MvPolynomial.eval v t₁.2.2 ≠ 0 := hiff₁_v.mp (by simp [hev₁_v])
  have hc₃_v : MvPolynomial.eval v t₃.2.2 ≠ 0 := hiff₃_v.mp (by simp [hev₃_v])
  have hc₁0 : t₁.2.2 ≠ 0 := fun h ↦ hc₁_v (by simp [h])
  have hc₃0 : t₃.2.2 ≠ 0 := fun h ↦ hc₃_v (by simp [h])
  obtain ⟨hc₂0, hd₂0⟩ := evalPolyFrac_cond_ne_zero hd e₂ hζ hdom₂
  have hcross_rel : ∀ (ra rb : NoncommRatExpr F X),
      (evalPolyFrac G ra).2.2 ≠ 0 → (evalPolyFrac G rb).2.2 ≠ 0 →
      (∀ Bw : X → Matrix (Fin D) (Fin D) (AlgebraicClosure F), ∀ Ma Mb,
        ra.evalMatrix (AlgebraicClosure F) Bw = some Ma →
        rb.evalMatrix (AlgebraicClosure F) Bw = some Mb → Ma = Mb) →
      (evalPolyFrac G rb).2.1 • (evalPolyFrac G ra).1 =
        (evalPolyFrac G ra).2.1 • (evalPolyFrac G rb).1 := by
    intro ra rb hca hcb hrel; refine Matrix.ext fun i j ↦ ?_; by_contra hne_ij
    have hp_ne : ((evalPolyFrac G ra).2.2 * (evalPolyFrac G rb).2.2) *
        ((evalPolyFrac G rb).2.1 • (evalPolyFrac G ra).1 -
          (evalPolyFrac G ra).2.1 • (evalPolyFrac G rb).1) i j ≠ 0 :=
      mul_ne_zero (mul_ne_zero hca hcb) (sub_ne_zero.mpr hne_ij)
    obtain ⟨a, _, _, _, ha_ne⟩ := MvPolynomial.exists_nat_eval_ne_zero_le_totalDegree hp_ne
    let w : GenVar X D → AlgebraicClosure F := fun idx ↦ (a idx : AlgebraicClosure F)
    rw [map_mul, map_mul] at ha_ne
    have hwa := left_ne_zero_of_mul (left_ne_zero_of_mul ha_ne)
    have hwb := right_ne_zero_of_mul (left_ne_zero_of_mul ha_ne)
    obtain ⟨hda_w, _, heva_w⟩ := evalPolyFrac_spec G (MvPolynomial.eval w) (fun _ : F ↦ by simp) ra
    obtain ⟨hdb_w, _, hevb_w⟩ := evalPolyFrac_spec G (MvPolynomial.eval w) (fun _ : F ↦ by simp) rb
    have hmat := congrArg (fun N ↦ N i j) (hrel _ _ _ (heva_w hwa) (hevb_w hwb))
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hmat
    apply right_ne_zero_of_mul ha_ne
    simp only [Matrix.sub_apply, Matrix.smul_apply, map_sub, map_mul, smul_eq_mul, sub_eq_zero]
    have hda_ne := hda_w hwa; have hdb_ne := hdb_w hwb
    calc MvPolynomial.eval w (evalPolyFrac G rb).2.1 *
          MvPolynomial.eval w ((evalPolyFrac G ra).1 i j)
        = MvPolynomial.eval w (evalPolyFrac G rb).2.1 *
            (MvPolynomial.eval w (evalPolyFrac G ra).2.1 *
              ((MvPolynomial.eval w (evalPolyFrac G ra).2.1)⁻¹ *
                MvPolynomial.eval w ((evalPolyFrac G ra).1 i j))) := by
          rw [mul_inv_cancel_left₀ hda_ne]
      _ = MvPolynomial.eval w (evalPolyFrac G rb).2.1 *
            (MvPolynomial.eval w (evalPolyFrac G ra).2.1 *
              ((MvPolynomial.eval w (evalPolyFrac G rb).2.1)⁻¹ *
                MvPolynomial.eval w ((evalPolyFrac G rb).1 i j))) := by rw [hmat]
      _ = MvPolynomial.eval w (evalPolyFrac G ra).2.1 *
            (MvPolynomial.eval w (evalPolyFrac G rb).2.1 *
              ((MvPolynomial.eval w (evalPolyFrac G rb).2.1)⁻¹ *
                MvPolynomial.eval w ((evalPolyFrac G rb).1 i j))) := by ring
      _ = MvPolynomial.eval w (evalPolyFrac G ra).2.1 *
            MvPolynomial.eval w ((evalPolyFrac G rb).1 i j) := by
          rw [mul_inv_cancel_left₀ hdb_ne]
  have h12_p := hcross_rel r₁.1 r₂.1 hc₁0 hc₂0 (h₁₂ D hD)
  have h23_p := hcross_rel r₂.1 r₃.1 hc₂0 hc₃0 (h₂₃ D hD)
  have h13_p : t₃.2.1 • t₁.1 = t₁.2.1 • t₃.1 := by
    refine Matrix.ext fun i j ↦ mul_left_cancel₀ hd₂0 ?_
    have hij12 := congrArg (fun N ↦ N i j) h12_p; have hij23 := congrArg (fun N ↦ N i j) h23_p
    simp only [Matrix.smul_apply, smul_eq_mul] at hij12 hij23 ⊢
    calc t₂.2.1 * (t₃.2.1 * t₁.1 i j) = t₃.2.1 * (t₂.2.1 * t₁.1 i j) := by ring
      _ = t₃.2.1 * (t₁.2.1 * t₂.1 i j) := by rw [hij12]
      _ = t₁.2.1 * (t₃.2.1 * t₂.1 i j) := by ring
      _ = t₁.2.1 * (t₂.2.1 * t₃.1 i j) := by rw [hij23]
      _ = t₂.2.1 * (t₁.2.1 * t₃.1 i j) := by ring
  apply diagRepeat_inj hd₂ e₁
  rw [Option.some.inj (hev₁_v.symm.trans (hev₁_f hc₁_v)),
    Option.some.inj (hev₃_v.symm.trans (hev₃_f hc₃_v))]
  refine Matrix.ext fun i j ↦ ?_
  have hij := congrArg (fun N ↦ MvPolynomial.eval v (N i j)) h13_p
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul] at hij
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  have hd₁_ne : MvPolynomial.eval v t₁.2.1 ≠ 0 := hd₁_v hc₁_v
  have hd₃_ne : MvPolynomial.eval v t₃.2.1 ≠ 0 := hd₃_v hc₃_v
  apply mul_left_cancel₀ hd₁_ne; apply mul_left_cancel₀ hd₃_ne
  calc MvPolynomial.eval v t₃.2.1 *
        (MvPolynomial.eval v t₁.2.1 *
          ((MvPolynomial.eval v t₁.2.1)⁻¹ * MvPolynomial.eval v (t₁.1 i j)))
      = MvPolynomial.eval v t₃.2.1 * MvPolynomial.eval v (t₁.1 i j) := by
        rw [mul_inv_cancel_left₀ hd₁_ne]
    _ = MvPolynomial.eval v t₁.2.1 * MvPolynomial.eval v (t₃.1 i j) := hij
    _ = MvPolynomial.eval v t₁.2.1 *
        (MvPolynomial.eval v t₃.2.1 *
          ((MvPolynomial.eval v t₃.2.1)⁻¹ * MvPolynomial.eval v (t₃.1 i j))) := by
        rw [mul_inv_cancel_left₀ hd₃_ne]
    _ = MvPolynomial.eval v t₃.2.1 *
        (MvPolynomial.eval v t₁.2.1 *
          ((MvPolynomial.eval v t₃.2.1)⁻¹ * MvPolynomial.eval v (t₃.1 i j))) := by ring


section GenericDivisionSubringBridge

private noncomputable def genDivSubring (K X : Type*) [Field K] (d : ℕ) [NeZero d] {ζ : K}
    (hζ : IsPrimitiveRoot ζ d) : Subring (Matrix (Fin d) (Fin d) (GenField K X d)) where
  carrier := { Y | MemGenDivAlg ζ Y }
  zero_mem' := ⟨0, by simp [linCombGen]⟩
  one_mem' := ⟨fun p ↦ if p = (0, 0) then 1 else 0, by
    dsimp only [linCombGen]; rw [Finset.sum_eq_single (0, 0)]
    · simp [genBasisFieldMat_zero_zero]
    · intro p _ hp; simp [hp]
    · intro habs; exact absurd (Finset.mem_univ _) habs⟩
  add_mem' := by
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, by simp [linCombGen, add_smul, Finset.sum_add_distrib]⟩
  neg_mem' := by
    rintro _ ⟨c, rfl⟩; exact ⟨-c, by simp [linCombGen, Finset.sum_neg_distrib]⟩
  mul_mem' := by
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨mulLeftGenCoords ζ c₁ c₂, (linCombGen_mul hζ c₁ c₂).symm⟩

private lemma isUnit_genDivSubring {K X : Type*} [Field K] {d : ℕ} [NeZero d] {ζ : K}
    (hζ : IsPrimitiveRoot ζ d) {y : genDivSubring K X d hζ} (hy : y ≠ 0) :
    IsUnit y ∧ ((Ring.inverse y : genDivSubring K X d hζ) :
      Matrix (Fin d) (Fin d) (GenField K X d)) = y.1⁻¹ := by
  have hy1 : y.1 ≠ 0 := fun h0 ↦ hy (Subtype.ext h0)
  obtain ⟨hdet, hmem_inv⟩ := isUnit_and_inv_memGenDivAlg hζ y.2 hy1
  let y_inv : genDivSubring K X d hζ := ⟨y.1⁻¹, hmem_inv⟩
  let u : (genDivSubring K X d hζ)ˣ :=
    ⟨y, y_inv, Subtype.ext (Matrix.mul_nonsing_inv y.1 hdet),
      Subtype.ext (Matrix.nonsing_inv_mul y.1 hdet)⟩
  have hu : (u : genDivSubring K X d hζ) = y := rfl
  refine ⟨⟨u, rfl⟩, ?_⟩
  rw [← hu, Ring.inverse_unit]; rfl

private noncomputable instance instDivRingGenDivSubring (K X : Type*) [Field K] (d : ℕ) [NeZero d]
    {ζ : K} (hζ : IsPrimitiveRoot ζ d) : DivisionRing (genDivSubring K X d hζ) :=
  { (inferInstance : Ring (genDivSubring K X d hζ)) with
    inv := Ring.inverse
    exists_pair_ne := ⟨0, 1, fun h01 ↦ zero_ne_one
      (congrArg (fun M : genDivSubring K X d hζ ↦ M.1 ⟨0, NeZero.pos d⟩ ⟨0, NeZero.pos d⟩) h01)⟩
    mul_inv_cancel := fun a ha ↦ Ring.mul_inverse_cancel a (isUnit_genDivSubring hζ ha).1
    inv_zero := Ring.inverse_zero _
    nnqsmul := _
    nnqsmul_def := fun _ _ ↦ rfl
    qsmul := _
    qsmul_def := fun _ _ ↦ rfl }

private lemma lift_map_genPoly {F X : Type*} [Field F] {K E : Type*} [Field K] [Algebra F K]
    [CommRing E] [Algebra F E] {d : ℕ}
    (G : X → Matrix (Fin d) (Fin d) (MvPolynomial (GenVar X d) K))
    (φ : MvPolynomial (GenVar X d) K →+* E)
    (hφ : ∀ c : F, φ (MvPolynomial.C (algebraMap F K c)) = algebraMap F E c)
    (p : FreeAlgebra F X) :
    (FreeAlgebra.lift F G p).map φ = FreeAlgebra.lift F (fun x ↦ (G x).map φ) p := by
  let mapAlg : Matrix (Fin d) (Fin d) (MvPolynomial (GenVar X d) K) →ₐ[F]
      Matrix (Fin d) (Fin d) E :=
    { toRingHom := RingHom.mapMatrix φ
      commutes' := fun c ↦ by
        refine Matrix.ext fun i j ↦ ?_
        by_cases hij : i = j <;> simp [Matrix.algebraMap_eq_diagonal, hij, hφ c] }
  have hcomp : mapAlg.comp (FreeAlgebra.lift F G) = FreeAlgebra.lift F (fun x ↦ (G x).map φ) := by
    apply FreeAlgebra.hom_ext; ext x i j; simp [mapAlg]
  exact congrFun (congrArg DFunLike.coe hcomp) p

private lemma rank_ge_iff_submatrix_det {m n K : Type*} [Finite m] [Fintype n] [Field K]
    {A : Matrix m n K} {k : ℕ} :
    k ≤ A.rank ↔ ∃ (r : Fin k → m) (c : Fin k → n), (A.submatrix r c).det ≠ 0 := by
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨fun ⟨r, c, h⟩ ↦ ⟨r, c, h⟩, fun ⟨r, c, h⟩ ↦ ?_⟩
  have hr : Function.Injective r := fun i j hij ↦ by
    by_contra hne; exact h (Matrix.det_zero_of_row_eq hne (by ext q; simp [hij]))
  have hc : Function.Injective c := fun i j hij ↦ by
    by_contra hne; exact h (Matrix.det_zero_of_column_eq hne (by intro p; simp [hij]))
  exact ⟨⟨r, hr⟩, ⟨c, hc⟩, h⟩

/-- **Generic Cyclic Division Algebra Specialization Bridge**: for any characteristic-zero field
`F`, variable set `X`,
and size `1 ≤ d`, setting `K = AlgebraicClosure F`, there exist an extension field `L` of `K`,
generic matrices `G : X → Matrix (Fin d) (Fin d) L`, a division ring `D`, and an injective ring
homomorphism `embed : D →+* Matrix (Fin d) (Fin d) L` whose image contains all evaluations of
`NoncommRatExpr F X` at `G`, reflects nonzero elements to non-identities, and dominates all
`K`-matrix block ranks. -/
theorem exists_generic_divRing_eval.{u, v, w₁, w₂} {F : Type u} {X : Type v} [Field F] [CharZero F]
    {d : ℕ} (hd : 1 ≤ d) :
    ∃ (L : Type (max v u)) (_ : Field L) (_ : Algebra F L) (_ : Algebra (AlgebraicClosure F) L)
      (G : X → Matrix (Fin d) (Fin d) L) (D : Type (max v u)) (_ : DivisionRing D)
      (embed : D →+* Matrix (Fin d) (Fin d) L),
      Function.Injective embed ∧
      (∀ (r : NoncommRatExpr F X) (Y : Matrix (Fin d) (Fin d) L),
        r.evalMatrix L G = some Y → ∃ y : D, embed y = Y) ∧
      (∀ (r : NoncommRatExpr F X) (y : D),
        r.evalMatrix L G = some (embed y) → y ≠ 0 →
          ¬ r.IsRatIdentity ∧ (inv r).evalMatrix L G = some (embed y⁻¹)) ∧
      (∀ {m : Type w₁} {n : Type w₂} [Finite m] [Fintype n] (M : Matrix m n (FreeAlgebra F X))
        (B : X → Matrix (Fin d) (Fin d) (AlgebraicClosure F)),
        (Matrix.of fun (ki : Fin d × m) (lj : Fin d × n) ↦
            FreeAlgebra.lift F B (M ki.2 lj.2) ki.1 lj.1).rank ≤
          (Matrix.of fun (ki : Fin d × m) (lj : Fin d × n) ↦
            FreeAlgebra.lift F G (M ki.2 lj.2) ki.1 lj.1).rank) := by
  let instCZ : CharZero (AlgebraicClosure F) := charZero_algebraicClosure F
  let K := AlgebraicClosure F
  let instNZ : NeZero d := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_algClosed K hd
  let L := GenField K X d
  let ι_alg : GenPoly K X d →+* L := algebraMap (GenPoly K X d) L
  let G : X → Matrix (Fin d) (Fin d) L := fun x ↦ (genVarPolyMat (X := X) (d := d) ζ x).map ι_alg
  let embed : genDivSubring K X d hζ →+* Matrix (Fin d) (Fin d) L :=
    (genDivSubring K X d hζ).subtype
  refine ⟨L, inferInstance, inferInstance, inferInstance, G, genDivSubring K X d hζ,
    inferInstance, embed,
    Subtype.val_injective,
    fun r Y hev ↦ ⟨⟨Y, evalMatrix_memGenDivAlg K hζ r hev⟩, rfl⟩, ?_, ?_⟩
  · intro r y hev hy
    have hy1 : y.1 ≠ 0 := fun h0 ↦ hy (Subtype.ext h0)
    have hdet : IsUnit y.1.det := (isUnit_and_inv_memGenDivAlg hζ y.2 hy1).1
    have hinv_ev : (inv r).evalMatrix L G = some (embed y⁻¹) := by
      rw [evalMatrix, hev]; dsimp only [Option.bind, embed, Subring.subtype_apply]
      rw [ite_eq_left hdet, Option.some.injEq]
      exact ((isUnit_genDivSubring hζ hy).2).symm
    refine ⟨fun hid ↦ ?_, hinv_ev⟩
    have hcomm_L : ∀ c : F, ι_alg (MvPolynomial.C (algebraMap F K c)) = algebraMap F L c :=
      fun c ↦ (IsScalarTower.algebraMap_apply F (GenPoly K X d) L c).symm
    obtain ⟨_, hdom_L, hev_L⟩ := evalPolyFrac_spec (genVarPolyMat (X := X) (d := d) ζ)
      ι_alg hcomm_L r
    set t := evalPolyFrac (genVarPolyMat (X := X) (d := d) ζ) r
    have hc_L : ι_alg t.2.2 ≠ 0 := hdom_L.mp (by rw [hev]; rfl)
    have hy_eq : y.1 = (ι_alg t.2.1)⁻¹ • t.1.map ι_alg :=
      Option.some.inj (hev.symm.trans (hev_L hc_L))
    have ht1_ne : ∃ a b : Fin d, t.1 a b ≠ 0 := by
      by_contra hall; push Not at hall; apply hy1; rw [hy_eq]
      ext a b; simp [hall a b]
    obtain ⟨a, b, hab_ne⟩ := ht1_ne
    have hprod_ne : t.2.2 * t.1 a b ≠ 0 :=
      mul_ne_zero (fun h0 ↦ hc_L (by rw [h0, map_zero])) hab_ne
    obtain ⟨u, _, _, _, hu_ne⟩ := MvPolynomial.exists_nat_eval_ne_zero_le_totalDegree hprod_ne
    let w : GenVar X d → K := fun z ↦ (u z : K)
    have hw_prod : MvPolynomial.eval w (t.2.2 * t.1 a b) ≠ 0 := hu_ne
    rw [map_mul] at hw_prod
    have hw_c : MvPolynomial.eval w t.2.2 ≠ 0 := left_ne_zero_of_mul hw_prod
    have hw_ab : MvPolynomial.eval w (t.1 a b) ≠ 0 := right_ne_zero_of_mul hw_prod
    obtain ⟨hd_w, _, hev_w⟩ := evalPolyFrac_spec (genVarPolyMat (X := X) (d := d) ζ)
      (MvPolynomial.eval w)
      (fun c ↦ by simp) r
    have hzero := hid d hd
      (fun x ↦ (genVarPolyMat (X := X) (d := d) ζ x).map (MvPolynomial.eval w)) _ (hev_w hw_c)
    have hentry := congrArg (fun M ↦ M a b) hzero
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.zero_apply] at hentry
    exact mul_ne_zero (inv_ne_zero (hd_w hw_c)) hw_ab hentry
  · intro m n _ _ M B
    classical
    obtain ⟨v, hv⟩ := exists_spec_point hζ B
    let P_mat : Matrix (Fin d × m) (Fin d × n) (GenPoly K X d) := Matrix.of fun ki lj ↦
      FreeAlgebra.lift F (genVarPolyMat (X := X) (d := d) ζ) (M ki.2 lj.2) ki.1 lj.1
    have hB_eq : (Matrix.of fun (ki : Fin d × m) (lj : Fin d × n) ↦
        FreeAlgebra.lift F B (M ki.2 lj.2) ki.1 lj.1) = P_mat.map (MvPolynomial.eval v) := by
      refine Matrix.ext fun ki lj ↦ ?_
      have hl := lift_map_genPoly (genVarPolyMat (X := X) (d := d) ζ)
        (MvPolynomial.eval v)
        (fun _ ↦ by simp) (M ki.2 lj.2)
      rw [funext hv] at hl
      simpa [P_mat] using (congrArg (fun N ↦ N ki.1 lj.1) hl).symm
    have hG_eq : (Matrix.of fun (ki : Fin d × m) (lj : Fin d × n) ↦
        FreeAlgebra.lift F G (M ki.2 lj.2) ki.1 lj.1) = P_mat.map ι_alg := by
      refine Matrix.ext fun ki lj ↦ ?_
      have hl := lift_map_genPoly (genVarPolyMat (X := X) (d := d) ζ) ι_alg
        (fun c ↦ (IsScalarTower.algebraMap_apply F (GenPoly K X d) L c).symm) (M ki.2 lj.2)
      simpa [P_mat, G] using (congrArg (fun N ↦ N ki.1 lj.1) hl).symm
    rw [hB_eq, hG_eq]
    obtain ⟨rF, cF, hdet_v⟩ :=
      (rank_ge_iff_submatrix_det (A := P_mat.map (MvPolynomial.eval v))).mp
        le_rfl
    refine rank_ge_iff_submatrix_det.mpr ⟨rF, cF, ?_⟩
    have hdet_poly : (P_mat.submatrix rF cF).det ≠ 0 := fun h0 ↦ hdet_v <| by
      change (((P_mat.submatrix rF cF).map (MvPolynomial.eval v)).det) = 0
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
    change (((P_mat.submatrix rF cF).map ι_alg).det) ≠ 0
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact fun h0 ↦ hdet_poly
      (IsFractionRing.injective (GenPoly K X d) L (h0.trans (map_zero _).symm))

end GenericDivisionSubringBridge

end NoncommRatExpr
