module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.Poly
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Interval Krawczyk Operator, Existence–Uniqueness, and Smooth Implicit Branches

This module develops the general and parameterized interval Krawczyk theory built on
`IntervalArithmetic.Basic`, `IntervalArithmetic.Box`, and `IntervalArithmetic.Poly`:

1. **Box/matrix utilities and operator norm bounds**: point embeddings `pureBox` and `pureMat`,
   `boxSet`/`boxInterior` convexity and closedness, `Sum.elim` coordinate-splitting bridges,
   row-sum $\ell_\infty$ operator-norm bounds `norm_mulVec_le_of_rowSum` and
   `opNorm_mulVecLin_le`, and diagonal-dominance nonsingularity
   `isUnit_of_one_sub_rowSum_lt_one`.
2. **Interval Krawczyk operator**: `krawczykBox`, parameterized `krawczykOp`, inclusion isotonicity
   `krawczykBox_mono`, residual containment `krawczykBox_mem`, rowwise contraction extraction
   `abs_neg_mulVec_add_mul_rowNorm_le_krawczyk` / `rowNorm_le_of_krawczyk`, invertibility
   `isUnit_of_krawczyk`, and box-scaling equivalence `krawczyk_le_smul_iff`.
3. **Existence–uniqueness and smooth implicit branches**:
   - Square Krawczyk theorem `krawczyk_square_existsUnique` via contraction mapping on `boxSet J`;
   - Parameterized Krawczyk theorem `krawczyk_existsUnique` over split coordinates `ι₁ ⊕ ι₂`;
   - Regularity of the Krawczyk implicit branch `krawczyk_contDiffOn_implicitBranch`
     (`ContinuousOn` on `boxSet I` and `ContDiffOn ℝ n` on `boxInterior I`);
   - Polynomial specializations `krawczyk_poly_existsUnique` and
     `krawczyk_poly_contDiffOn_implicitBranch`.

## Main declarations

- `IntervalArithmetic.pureBox`, `IntervalArithmetic.pureMat`, `IntervalArithmetic.krawczykBox`,
  `IntervalArithmetic.krawczykOp`, `IntervalArithmetic.krawczykBox_mono`,
  `IntervalArithmetic.krawczykBox_mem`, `IntervalArithmetic.rowNorm_le_of_krawczyk`,
  `IntervalArithmetic.isUnit_of_krawczyk`, `IntervalArithmetic.krawczyk_le_smul_iff`.
- `IntervalArithmetic.krawczyk_square_existsUnique`, `IntervalArithmetic.krawczyk_existsUnique`,
  `IntervalArithmetic.krawczyk_contDiffOn_implicitBranch`,
  `IntervalArithmetic.krawczyk_poly_existsUnique`,
  `IntervalArithmetic.krawczyk_poly_contDiffOn_implicitBranch`.
-/

public section

namespace IntervalArithmetic

open scoped BigOperators ContDiff Matrix Topology

/-! ### 1. Pure Matrix/Box Embeddings, Split Coordinates, and Operator Bounds -/

section Helpers

variable {ι ι₁ ι₂ κ α : Type*}

/-- Point-interval box embedding `i ↦ [y i, y i]`. -/
@[expose]
def pureBox [Preorder α] (y : ι → α) : ι → NonemptyInterval α :=
  fun i ↦ NonemptyInterval.pure (y i)

@[simp, grind =]
lemma pureBox_apply [Preorder α] (y : ι → α) (i : ι) :
    pureBox y i = NonemptyInterval.pure (y i) := rfl

lemma boxMem_pureBox [Preorder α] (y : ι → α) : boxMem y (pureBox y) := fun i ↦
  NonemptyInterval.mem_pure_self (y i)

/-- Point-interval matrix embedding `(i, j) ↦ [A i j, A i j]`. -/
@[expose]
def pureMat [Preorder α] (A : Matrix κ ι α) : Matrix κ ι (NonemptyInterval α) :=
  Matrix.of fun i j ↦ NonemptyInterval.pure (A i j)

@[simp, grind =]
lemma pureMat_apply [Preorder α] (A : Matrix κ ι α) (i : κ) (j : ι) :
    pureMat A i j = NonemptyInterval.pure (A i j) := rfl

lemma boxMem_sumElim_iff [Preorder α] {x : ι₁ → α} {y : ι₂ → α}
    {B₁ : ι₁ → NonemptyInterval α} {B₂ : ι₂ → NonemptyInterval α} :
    boxMem (Sum.elim x y) (Sum.elim B₁ B₂) ↔ boxMem x B₁ ∧ boxMem y B₂ := by
  constructor
  · intro h
    exact ⟨fun i ↦ by simpa using h (Sum.inl i), fun j ↦ by simpa using h (Sum.inr j)⟩
  · rintro ⟨hx, hy⟩ (i | j)
    · simpa using hx i
    · simpa using hy j

lemma centeredBox_sub_pureBox [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    (c : ι → α) (r : α) (hr : 0 ≤ r) :
    centeredBox c r hr - pureBox c = centeredBox (fun _ ↦ 0) r hr := by
  funext i
  ext <;> simp [sub_eq_add_neg]

lemma mul_centeredInterval_zero [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    (I : NonemptyInterval α) {r : α} (hr : 0 ≤ r) :
    mul I (centeredInterval 0 r hr) =
      centeredInterval 0 (intervalNorm I * r) (mul_nonneg (intervalNorm_nonneg I) hr) := by
  have hnegmax : ∀ x y : α, -max x y = min (-x) (-y) := fun x y ↦ by
    rcases le_total x y with h | h <;> simp [h]
  have ha : |I.fst| * r = max (I.fst * (-r)) (I.fst * r) := by
    rw [abs_eq_max_neg, max_mul_of_nonneg _ _ hr]
    simp [mul_neg, max_comm]
  have hb : |I.snd| * r = max (I.snd * (-r)) (I.snd * r) := by
    rw [abs_eq_max_neg, max_mul_of_nonneg _ _ hr]
    simp [mul_neg, max_comm]
  have ha' : -(|I.fst| * r) = min (I.fst * (-r)) (I.fst * r) := by
    have := congrArg Neg.neg ha
    rw [hnegmax] at this
    simpa [mul_neg, min_comm] using this
  have hb' : -(|I.snd| * r) = min (I.snd * (-r)) (I.snd * r) := by
    have := congrArg Neg.neg hb
    rw [hnegmax] at this
    simpa [mul_neg, min_comm] using this
  rw [NonemptyInterval.ext_iff, Prod.ext_iff]
  refine ⟨?_, ?_⟩
  · simp only [mul_fst, centeredInterval_fst, centeredInterval_snd, zero_sub, zero_add]
    rw [← ha', ← hb', intervalNorm_def, max_mul_of_nonneg _ _ hr, hnegmax]
  · simp only [mul_snd, centeredInterval_fst, centeredInterval_snd, zero_sub, zero_add]
    rw [← ha, ← hb, intervalNorm_def, max_mul_of_nonneg _ _ hr]

lemma intervalNorm_add_centered_ge [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    (U : NonemptyInterval α) {R u : α} (hR : 0 ≤ R) (hu : u ∈ U) :
    |u| + R ≤ intervalNorm (U + centeredInterval 0 R hR) := by
  rw [NonemptyInterval.mem_def] at hu
  let V := U + centeredInterval 0 R hR
  have hfst_mem : U.fst - R ∈ V := by
    have hmem : V.fst ∈ V := NonemptyInterval.mem_def.mpr ⟨le_rfl, V.fst_le_snd⟩
    simpa [V, sub_eq_add_neg] using hmem
  have hsnd_mem : U.snd + R ∈ V := by
    have hmem : V.snd ∈ V := NonemptyInterval.mem_def.mpr ⟨V.fst_le_snd, le_rfl⟩
    simpa [V] using hmem
  have hf := abs_le.mp (abs_le_intervalNorm_of_mem hfst_mem)
  have hs := abs_le.mp (abs_le_intervalNorm_of_mem hsnd_mem)
  rcases le_total 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0]
    linarith [hs.2, hu.2]
  · rw [abs_of_nonpos hu0]
    linarith [hf.1, hu.1]

lemma sum_centeredInterval_zero [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {s : Finset ι} (g : ι → α) (hg : ∀ i, 0 ≤ g i) :
    ∑ i ∈ s, centeredInterval (0 : α) (g i) (hg i) =
      centeredInterval 0 (∑ i ∈ s, g i) (Finset.sum_nonneg fun i _ ↦ hg i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext <;> simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, NonemptyInterval.ext_iff, Prod.ext_iff]
    refine ⟨?_, ?_⟩
    · simp only [NonemptyInterval.fst_add, centeredInterval_fst, Finset.sum_insert ha]
      ring
    · simp only [NonemptyInterval.snd_add, centeredInterval_snd, Finset.sum_insert ha]
      ring

lemma intervalMatMulVec_centeredBox_zero [Fintype ι]
    (M : Matrix κ ι (NonemptyInterval ℝ)) {r : ℝ} (hr : 0 ≤ r) (i : κ) :
    intervalMatMulVec M (centeredBox (fun _ ↦ 0) r hr) i =
      centeredInterval 0 ((∑ j : ι, intervalNorm (M i j)) * r)
        (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ intervalNorm_nonneg _) hr) := by
  rw [intervalMatMulVec_def]
  have hterm : ∀ j : ι, mul (M i j) (centeredBox (fun _ : ι ↦ (0 : ℝ)) r hr j) =
      centeredInterval 0 (intervalNorm (M i j) * r)
        (mul_nonneg (intervalNorm_nonneg _) hr) := fun j ↦
    mul_centeredInterval_zero (M i j) hr
  simp_rw [hterm]
  rw [sum_centeredInterval_zero (fun j ↦ intervalNorm (M i j) * r)
    (fun j ↦ mul_nonneg (intervalNorm_nonneg _) hr)]
  congr 1
  rw [Finset.sum_mul]

lemma isClosed_boxSet (B : ι → NonemptyInterval ℝ) :
    IsClosed (boxSet B) := by
  have heq : boxSet B = Set.pi Set.univ fun i ↦ Set.Icc (B i).fst (B i).snd := by
    ext x
    simp only [mem_boxSet_iff, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc,
      NonemptyInterval.mem_def]
  rw [heq]
  exact isClosed_set_pi fun i _ ↦ isClosed_Icc

lemma convex_boxSet (B : ι → NonemptyInterval ℝ) :
    Convex ℝ (boxSet B) := by
  have heq : boxSet B = Set.pi Set.univ fun i ↦ Set.Icc (B i).fst (B i).snd := by
    ext x
    simp only [mem_boxSet_iff, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc,
      NonemptyInterval.mem_def]
  rw [heq]
  exact convex_pi fun i _ ↦ convex_Icc _ _

lemma isOpen_boxInterior [Finite ι] (B : ι → NonemptyInterval ℝ) :
    IsOpen (boxInterior B) := by
  have heq : boxInterior B = Set.pi Set.univ fun i ↦ Set.Ioo (B i).fst (B i).snd := by
    ext x
    simp only [mem_boxInterior_iff, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo]
  rw [heq]
  exact isOpen_set_pi Set.finite_univ fun i _ ↦ isOpen_Ioo

lemma convex_boxInterior (B : ι → NonemptyInterval ℝ) :
    Convex ℝ (boxInterior B) := by
  have heq : boxInterior B = Set.pi Set.univ fun i ↦ Set.Ioo (B i).fst (B i).snd := by
    ext x
    simp only [mem_boxInterior_iff, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo]
  rw [heq]
  exact convex_pi fun i _ ↦ convex_Ioo _ _

end Helpers

section MatrixNormAndInvertibility

variable {ι κ : Type*}

/-- Coordinatewise $\ell_\infty$ bound on `M *ᵥ v` in terms of row $\ell_1$ norms. -/
theorem abs_mulVec_apply_le [Fintype ι] (M : Matrix κ ι ℝ) (v : ι → ℝ) (i : κ) :
    |(M *ᵥ v) i| ≤ (∑ j : ι, |M i j|) * ‖v‖ := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)

/-- $\ell_\infty$ norm bound on `M *ᵥ v` from a uniform row-sum bound. -/
theorem norm_mulVec_le_of_rowSum [Fintype ι] [Fintype κ] {M : Matrix κ ι ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ i : κ, ∑ j : ι, |M i j| ≤ C) (v : ι → ℝ) :
    ‖M *ᵥ v‖ ≤ C * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg v))).mpr fun i ↦ ?_
  exact le_trans (abs_mulVec_apply_le M v i)
    (mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg v))

/-- Operator norm bound for `Matrix.mulVecLin M` on `(ι → ℝ)`. -/
theorem opNorm_mulVecLin_le [Fintype ι] [Fintype κ] {M : Matrix κ ι ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hrow : ∀ i : κ, ∑ j : ι, |M i j| ≤ C) :
    ‖LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  simpa [Matrix.mulVecLin_apply] using norm_mulVec_le_of_rowSum hC hrow v

/-- Strict contraction `∀ i, ∑ j, |(1 - B) i j| ≤ ρ < 1` forces `B` to be nonsingular. -/
theorem isUnit_of_one_sub_rowSum_lt_one [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hrow : ∀ i : ι, ∑ j : ι, |(1 - B) i j| ≤ ρ) :
    IsUnit B := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hv_fix : (1 - B) *ᵥ v = v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hBv, sub_zero]
  have hnorm : ‖v‖ ≤ ρ * ‖v‖ := by
    simpa [hv_fix] using norm_mulVec_le_of_rowSum hρ0 hrow v
  have hpos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hle : (1 - ρ) * ‖v‖ ≤ 0 := by linarith
  have hn0 : ‖v‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hpos
  exact hv0 (norm_le_zero_iff.mp hn0)

end MatrixNormAndInvertibility

/-! ### 2. The General Interval Krawczyk Operator -/

section KrawczykOperator

variable {ι ι₁ ι₂ : Type*}

/-- General square interval Krawczyk operator:
`K(y_hat, gyBox, Jbox, A, J) = -A * gyBox + (I - A * Jbox) * (J - y_hat)`. -/
@[expose]
noncomputable def krawczykBox [Fintype ι] [DecidableEq ι]
    (y_hat : ι → ℝ) (gyBox : ι → NonemptyInterval ℝ)
    (Jbox : Matrix ι ι (NonemptyInterval ℝ)) (A : Matrix ι ι ℝ)
    (J : ι → NonemptyInterval ℝ) : ι → NonemptyInterval ℝ :=
  matMulIntervalVec (-A) gyBox +
    intervalMatMulVec (pureMat (1 : Matrix ι ι ℝ) - matMulIntervalMat A Jbox)
      (J - pureBox y_hat)

lemma krawczykBox_def [Fintype ι] [DecidableEq ι]
    (y_hat : ι → ℝ) (gyBox : ι → NonemptyInterval ℝ)
    (Jbox : Matrix ι ι (NonemptyInterval ℝ)) (A : Matrix ι ι ℝ)
    (J : ι → NonemptyInterval ℝ) :
    krawczykBox y_hat gyBox Jbox A J =
      matMulIntervalVec (-A) gyBox +
        intervalMatMulVec (pureMat (1 : Matrix ι ι ℝ) - matMulIntervalMat A Jbox)
          (J - pureBox y_hat) := rfl

/-- Inclusion isotonicity of `krawczykBox` in `(gyBox, Jbox, J)`. -/
theorem krawczykBox_mono [Fintype ι] [DecidableEq ι]
    (y_hat : ι → ℝ) (A : Matrix ι ι ℝ)
    {gyBox₁ gyBox₂ : ι → NonemptyInterval ℝ}
    {Jbox₁ Jbox₂ : Matrix ι ι (NonemptyInterval ℝ)}
    {J₁ J₂ : ι → NonemptyInterval ℝ}
    (hgy : gyBox₁ ≤ gyBox₂) (hJb : ∀ i j, Jbox₁ i j ≤ Jbox₂ i j) (hJ : J₁ ≤ J₂) :
    krawczykBox y_hat gyBox₁ Jbox₁ A J₁ ≤ krawczykBox y_hat gyBox₂ Jbox₂ A J₂ := by
  intro i
  refine IntervalArithmetic.add_mono (matMulIntervalVec_mono (-A) hgy i) ?_
  refine intervalMatMulVec_mono (fun r c ↦ ?_) (fun j ↦ IntervalArithmetic.sub_mono (hJ j) le_rfl) i
  refine IntervalArithmetic.sub_mono le_rfl ?_
  exact sum_mono Finset.univ fun k _ ↦ smul_mono (A r k) (hJb k c)

/-- Pointwise enclosure: if `gy ∈ gyBox`, `M ∈ Jbox`, and `y ∈ J`, then
`-A *ᵥ gy + (1 - A * M) *ᵥ (y - y_hat) ∈ krawczykBox y_hat gyBox Jbox A J`. -/
theorem krawczykBox_mem [Fintype ι] [DecidableEq ι]
    (y_hat : ι → ℝ) {gy : ι → ℝ} {gyBox : ι → NonemptyInterval ℝ}
    {M : Matrix ι ι ℝ} {Jbox : Matrix ι ι (NonemptyInterval ℝ)}
    (A : Matrix ι ι ℝ) {y : ι → ℝ} {J : ι → NonemptyInterval ℝ}
    (hgy : boxMem gy gyBox) (hM : intervalMatMem M Jbox) (hy : boxMem y J) :
    boxMem (-(A *ᵥ gy) + (1 - A * M) *ᵥ (y - y_hat))
      (krawczykBox y_hat gyBox Jbox A J) := by
  have h1 : boxMem (-(A *ᵥ gy)) (matMulIntervalVec (-A) gyBox) := by
    simpa [Matrix.neg_mulVec] using mulVec_mem_matMulIntervalVec (-A) hgy
  have h2 : intervalMatMem (1 - A * M)
      (pureMat (1 : Matrix ι ι ℝ) - matMulIntervalMat A Jbox) :=
    sub_intervalMatMem (pure_intervalMatMem (1 : Matrix ι ι ℝ))
      (matMul_mem_matMulIntervalMat A hM)
  have h3 : boxMem (y - y_hat) (J - pureBox y_hat) :=
    sub_mem_sub_box hy (boxMem_pureBox y_hat)
  exact add_mem_add_box h1 (mulVec_mem_intervalMatMulVec h2 h3)

/-- Parameterized interval Krawczyk operator on split boxes `I = x_hat + r₁[-1,1]^ι₁` and
`J = y_hat + r₂[-1,1]^ι₂`. -/
@[expose]
noncomputable def krawczykOp [Fintype ι₂] [DecidableEq ι₂]
    (Fbox : (ι₁ ⊕ ι₂ → NonemptyInterval ℝ) → ι₂ → NonemptyInterval ℝ)
    (Jbox : (ι₁ ⊕ ι₂ → NonemptyInterval ℝ) → Matrix ι₂ ι₂ (NonemptyInterval ℝ))
    (x_hat : ι₁ → ℝ) (y_hat : ι₂ → ℝ) (r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (A : Matrix ι₂ ι₂ ℝ) : ι₂ → NonemptyInterval ℝ :=
  let I := centeredBox x_hat r₁ hr₁
  let J := centeredBox y_hat r₂ hr₂
  krawczykBox y_hat (Fbox (Sum.elim I (pureBox y_hat))) (Jbox (Sum.elim I J)) A J

lemma krawczykOp_def [Fintype ι₂] [DecidableEq ι₂]
    (Fbox : (ι₁ ⊕ ι₂ → NonemptyInterval ℝ) → ι₂ → NonemptyInterval ℝ)
    (Jbox : (ι₁ ⊕ ι₂ → NonemptyInterval ℝ) → Matrix ι₂ ι₂ (NonemptyInterval ℝ))
    (x_hat : ι₁ → ℝ) (y_hat : ι₂ → ℝ) (r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (A : Matrix ι₂ ι₂ ℝ) :
    krawczykOp Fbox Jbox x_hat y_hat r₁ r₂ hr₁ hr₂ A =
      krawczykBox y_hat
        (Fbox (Sum.elim (centeredBox x_hat r₁ hr₁) (pureBox y_hat)))
        (Jbox (Sum.elim (centeredBox x_hat r₁ hr₁) (centeredBox y_hat r₂ hr₂)))
        A (centeredBox y_hat r₂ hr₂) := rfl

/-- Rowwise contraction extraction: on a centered box `J = y_hat + r₂[-1, 1]^ι`,
for every `gy ∈ gyBox` and row `i`,
`|-(A *ᵥ gy) i| + r₂ * ∑ j, ‖(I - A * Jbox) i j‖ ≤ ‖(krawczykBox ...) i‖`. -/
theorem abs_neg_mulVec_add_mul_rowNorm_le_krawczyk [Fintype ι] [DecidableEq ι]
    (y_hat : ι → ℝ) {gy : ι → ℝ} {gyBox : ι → NonemptyInterval ℝ}
    (Jbox : Matrix ι ι (NonemptyInterval ℝ)) (A : Matrix ι ι ℝ)
    {r₂ : ℝ} (hr₂ : 0 ≤ r₂) (hgy : boxMem gy gyBox) (i : ι) :
    |(-(A *ᵥ gy)) i| + r₂ * ∑ j : ι,
        intervalNorm ((pureMat (1 : Matrix ι ι ℝ) - matMulIntervalMat A Jbox) i j) ≤
      intervalNorm (krawczykBox y_hat gyBox Jbox A (centeredBox y_hat r₂ hr₂) i) := by
  let J := centeredBox y_hat r₂ hr₂
  let Mbox := pureMat (1 : Matrix ι ι ℝ) - matMulIntervalMat A Jbox
  let R := r₂ * ∑ j : ι, intervalNorm (Mbox i j)
  have hR : 0 ≤ R := mul_nonneg hr₂ (Finset.sum_nonneg fun _ _ ↦ intervalNorm_nonneg _)
  have hsub : J - pureBox y_hat = centeredBox (fun _ ↦ 0) r₂ hr₂ :=
    centeredBox_sub_pureBox y_hat r₂ hr₂
  have hmat : intervalMatMulVec Mbox (J - pureBox y_hat) i = centeredInterval 0 R hR := by
    rw [hsub, intervalMatMulVec_centeredBox_zero Mbox hr₂ i]
    congr 1
    exact _root_.mul_comm _ _
  have hgy' : (-(A *ᵥ gy)) i ∈ matMulIntervalVec (-A) gyBox i := by
    simpa [Matrix.neg_mulVec] using mulVec_mem_matMulIntervalVec (-A) hgy i
  have hadd := intervalNorm_add_centered_ge (matMulIntervalVec (-A) gyBox i) hR hgy'
  rw [krawczykBox_def, Pi.add_apply]
  change _ ≤ intervalNorm
    (matMulIntervalVec (-A) gyBox i + intervalMatMulVec Mbox (J - pureBox y_hat) i)
  rw [hmat]
  exact hadd

/-- From `boxMaxNorm (krawczykBox ... J) ≤ r₂ * ρ` with `0 < r₂`, the row norms of
`I - A * Jbox` are at most `ρ`. -/
theorem rowNorm_le_of_krawczyk [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (y_hat : ι → ℝ) (gyBox : ι → NonemptyInterval ℝ)
    (Jbox : Matrix ι ι (NonemptyInterval ℝ)) (A : Matrix ι ι ℝ)
    {r₂ ρ : ℝ} (hr₂ : 0 < r₂)
    (hK : boxMaxNorm (krawczykBox y_hat gyBox Jbox A (centeredBox y_hat r₂ hr₂.le)) ≤ r₂ * ρ)
    (i : ι) :
    ∑ j : ι, intervalNorm ((pureMat (1 : Matrix ι ι ℝ) - matMulIntervalMat A Jbox) i j) ≤ ρ := by
  have hle := abs_neg_mulVec_add_mul_rowNorm_le_krawczyk y_hat Jbox A hr₂.le
    (boxMidpoint_mem gyBox) i
  have hnorm : intervalNorm (krawczykBox y_hat gyBox Jbox A (centeredBox y_hat r₂ hr₂.le) i) ≤
      r₂ * ρ :=
    le_trans (intervalNorm_le_boxMaxNorm _ i) hK
  have hmul : r₂ * ∑ j : ι,
      intervalNorm ((pureMat (1 : Matrix ι ι ℝ) - matMulIntervalMat A Jbox) i j) ≤ r₂ * ρ :=
    le_trans (le_add_of_nonneg_left (abs_nonneg _)) (le_trans hle hnorm)
  exact le_of_mul_le_mul_left hmul hr₂

/-- For any matrix `M ∈ Jbox`, if `krawczykBox` is bounded by `r₂ * ρ` with `ρ < 1`, then both
`A` and `M` are invertible. -/
theorem isUnit_of_krawczyk [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (y_hat : ι → ℝ) (gyBox : ι → NonemptyInterval ℝ)
    {M : Matrix ι ι ℝ} {Jbox : Matrix ι ι (NonemptyInterval ℝ)} (A : Matrix ι ι ℝ)
    {r₂ ρ : ℝ} (hr₂ : 0 < r₂) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hM : intervalMatMem M Jbox)
    (hK : boxMaxNorm (krawczykBox y_hat gyBox Jbox A (centeredBox y_hat r₂ hr₂.le)) ≤ r₂ * ρ) :
    IsUnit A ∧ IsUnit M := by
  have hIM : intervalMatMem (1 - A * M)
      (pureMat (1 : Matrix ι ι ℝ) - matMulIntervalMat A Jbox) :=
    sub_intervalMatMem (pure_intervalMatMem _) (matMul_mem_matMulIntervalMat A hM)
  have hrow : ∀ i : ι, ∑ j : ι, |(1 - A * M) i j| ≤ ρ := fun i ↦ by
    refine le_trans (Finset.sum_le_sum fun j _ ↦ abs_le_intervalNorm_of_mem (hIM i j)) ?_
    exact rowNorm_le_of_krawczyk y_hat gyBox Jbox A hr₂ hK i
  have hAM : IsUnit (A * M) := isUnit_of_one_sub_rowSum_lt_one hρ0 hρ1 hrow
  have hdet : (A * M).det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hAM)
  rw [Matrix.det_mul, mul_ne_zero_iff] at hdet
  exact ⟨(Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet.1),
    (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet.2)⟩

/-- Box inclusion `K ≤ ρ • (J - y_hat)` is equivalent to `boxMaxNorm K ≤ r₂ * ρ` when `J` is the
centered box around `y_hat` of radius `r₂ ≥ 0` and `ρ ≥ 0`. -/
theorem krawczyk_le_smul_iff [Fintype ι] [Nonempty ι]
    (K : ι → NonemptyInterval ℝ) (y_hat : ι → ℝ) {r₂ ρ : ℝ} (hr₂ : 0 ≤ r₂) (hρ : 0 ≤ ρ) :
    (K ≤ fun i ↦ smul ρ ((centeredBox y_hat r₂ hr₂ - pureBox y_hat) i)) ↔
      boxMaxNorm K ≤ r₂ * ρ := by
  have hsub : centeredBox y_hat r₂ hr₂ - pureBox y_hat = centeredBox (fun _ ↦ 0) r₂ hr₂ :=
    centeredBox_sub_pureBox y_hat r₂ hr₂
  have hr : (fun i : ι ↦ smul ρ ((centeredBox y_hat r₂ hr₂ - pureBox y_hat) i)) =
      centeredBox (fun _ ↦ 0) (r₂ * ρ) (mul_nonneg hr₂ hρ) := by
    ext i : 1
    simp only [hsub, centeredBox_apply, centeredInterval_zero_smul ρ r₂ hρ hr₂,
      _root_.mul_comm ρ r₂]
  rw [hr, le_centeredBox_zero_iff (mul_nonneg hr₂ hρ)]

end KrawczykOperator

/-! ### 3. Existence, Uniqueness, and Smooth Implicit Branches -/

section MainTheorems

variable {ι ι₁ ι₂ : Type*}

/-- **Square Interval Krawczyk Theorem**: if `g : (ι → ℝ) → (ι → ℝ)` has derivative matrix `Jg`
enclosed by `Jbox` on `J = y_hat + r₂[-1, 1]^ι` and `boxMaxNorm (krawczykBox ...) ≤ r₂ * ρ` with
`0 ≤ ρ < 1` and `r₂ > 0`, then `A` and every `Jg y` (`y ∈ J`) are invertible, and there exists a
unique `y* ∈ J` with `g y* = 0`, satisfying `‖y* - y_hat‖ ≤ r₂ * ρ`. -/
theorem krawczyk_square_existsUnique [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {g : (ι → ℝ) → (ι → ℝ)} {Jg : (ι → ℝ) → Matrix ι ι ℝ}
    {y_hat : ι → ℝ} {gyBox : ι → NonemptyInterval ℝ}
    {Jbox : Matrix ι ι (NonemptyInterval ℝ)} (A : Matrix ι ι ℝ)
    {r₂ ρ : ℝ} (hr₂ : 0 < r₂) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hdiff : ∀ y ∈ boxSet (centeredBox y_hat r₂ hr₂.le),
      HasFDerivWithinAt g (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Jg y)))
        (boxSet (centeredBox y_hat r₂ hr₂.le)) y)
    (hgy : boxMem (g y_hat) gyBox)
    (hJbox : ∀ y ∈ boxSet (centeredBox y_hat r₂ hr₂.le), intervalMatMem (Jg y) Jbox)
    (hK : boxMaxNorm (krawczykBox y_hat gyBox Jbox A (centeredBox y_hat r₂ hr₂.le)) ≤ r₂ * ρ) :
    IsUnit A ∧ (∀ y ∈ boxSet (centeredBox y_hat r₂ hr₂.le), IsUnit (Jg y)) ∧
      ∃ yStar ∈ boxSet (centeredBox y_hat r₂ hr₂.le), g yStar = 0 ∧
        ‖yStar - y_hat‖ ≤ r₂ * ρ ∧
        ∀ y' ∈ boxSet (centeredBox y_hat r₂ hr₂.le), g y' = 0 → y' = yStar := by
  let J := centeredBox y_hat r₂ hr₂.le
  let S : Set (ι → ℝ) := boxSet J
  have hy_mem : y_hat ∈ S := (mem_centeredBox_iff hr₂.le).mpr fun i ↦ by simp [hr₂.le]
  have hunit : IsUnit A ∧ ∀ y ∈ S, IsUnit (Jg y) := by
    have h0 := isUnit_of_krawczyk y_hat gyBox A hr₂ hρ0 hρ1 (hJbox y_hat hy_mem) hK
    refine ⟨h0.1, fun y hy ↦ (isUnit_of_krawczyk y_hat gyBox A hr₂ hρ0 hρ1 (hJbox y hy) hK).2⟩
  let T : (ι → ℝ) → (ι → ℝ) := fun y ↦ y - A *ᵥ g y
  have hT_fderiv : ∀ y ∈ S,
      HasFDerivWithinAt T
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (1 - A * Jg y))) S y := by
    intro y hy
    let LA : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
    have hAg : HasFDerivWithinAt (fun z ↦ A *ᵥ g z)
        (LA.comp (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Jg y)))) S y :=
      LA.hasFDerivAt.comp_hasFDerivWithinAt y (hdiff y hy)
    refine ((hasFDerivWithinAt_id y S).sub hAg).congr_fderiv ?_
    ext v i
    simp [LA, Matrix.mulVec_mulVec]
  have hMbox : ∀ i : ι,
      ∑ j : ι, intervalNorm ((pureMat (1 : Matrix ι ι ℝ) - matMulIntervalMat A Jbox) i j) ≤ ρ :=
    fun i ↦ rowNorm_le_of_krawczyk y_hat gyBox Jbox A hr₂ hK i
  have hT_row : ∀ y ∈ S, ∀ i : ι, ∑ j : ι, |(1 - A * Jg y) i j| ≤ ρ := fun y hy i ↦ by
    have hIM : intervalMatMem (1 - A * Jg y)
        (pureMat (1 : Matrix ι ι ℝ) - matMulIntervalMat A Jbox) :=
      sub_intervalMatMem (pure_intervalMatMem _) (matMul_mem_matMulIntervalMat A (hJbox y hy))
    exact le_trans (Finset.sum_le_sum fun j _ ↦ abs_le_intervalNorm_of_mem (hIM i j)) (hMbox i)
  have hT_maps : ∀ y ∈ S, ‖T y - y_hat‖ ≤ r₂ * ρ := by
    intro y hy
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hr₂.le hρ0)).mpr fun i ↦ ?_
    let h_i : ℝ → ℝ := fun t ↦ T ((1 - t) • y_hat + t • y) i
    let proj_i : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
    let γ : ℝ → (ι → ℝ) := fun t ↦ (1 - t) • y_hat + t • y
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S := fun t ht ↦
      (convex_boxSet J).segment_subset hy_mem hy
        ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring, rfl⟩
    have hγ_deriv : ∀ t, HasDerivAt γ (y - y_hat) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • y_hat) ((0 - 1 : ℝ) • y_hat) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const y_hat
      have h2 : HasDerivAt (fun s : ℝ ↦ s • y) ((1 : ℝ) • y) t :=
        (hasDerivAt_id t).smul_const y
      convert h1.add h2 using 1
      ext j
      simp [sub_eq_add_neg]
      ring
    let dh : ℝ → ℝ := fun t ↦ ((1 - A * Jg (γ t)) *ᵥ (y - y_hat)) i
    have h_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt h_i (dh t) (Set.Icc (0 : ℝ) 1) t := by
      intro t ht
      have hTγ : HasFDerivWithinAt (proj_i ∘ T)
          (proj_i.comp (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (1 - A * Jg (γ t)))))
          S (γ t) :=
        proj_i.hasFDerivAt.comp_hasFDerivWithinAt (γ t) (hT_fderiv (γ t) (hγ_mem t ht))
      have hcomp := hTγ.comp_hasDerivWithinAt t (hγ_deriv t).hasDerivWithinAt
        (fun s hs ↦ hγ_mem s hs)
      simpa [h_i, dh, proj_i, Function.comp_def, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
        Matrix.one_mulVec] using hcomp
    have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        ‖dh t‖ ≤ (∑ j : ι,
          intervalNorm ((pureMat (1 : Matrix ι ι ℝ) - matMulIntervalMat A Jbox) i j)) * r₂ := by
      intro t ht
      have hyt := hγ_mem t (Set.Ico_subset_Icc_self ht)
      have hIM : intervalMatMem (1 - A * Jg (γ t))
          (pureMat (1 : Matrix ι ι ℝ) - matMulIntervalMat A Jbox) :=
        sub_intervalMatMem (pure_intervalMatMem _)
          (matMul_mem_matMulIntervalMat A (hJbox (γ t) hyt))
      have hrow_i : ∑ j : ι, |(1 - A * Jg (γ t)) i j| ≤
          ∑ j : ι, intervalNorm ((pureMat (1 : Matrix ι ι ℝ) - matMulIntervalMat A Jbox) i j) :=
        Finset.sum_le_sum fun j _ ↦ abs_le_intervalNorm_of_mem (hIM i j)
      have hynorm : ‖y - y_hat‖ ≤ r₂ :=
        (pi_norm_le_iff_of_nonneg hr₂.le).mpr fun j ↦ (mem_centeredBox_iff hr₂.le).mp hy j
      calc ‖dh t‖ = |((1 - A * Jg (γ t)) *ᵥ (y - y_hat)) i| := rfl
        _ ≤ (∑ j : ι, |(1 - A * Jg (γ t)) i j|) * ‖y - y_hat‖ :=
            abs_mulVec_apply_le _ (y - y_hat) i
        _ ≤ (∑ j : ι, intervalNorm ((pureMat (1 : Matrix ι ι ℝ) - matMulIntervalMat A Jbox) i j)) *
              r₂ :=
            mul_le_mul hrow_i hynorm (norm_nonneg _)
              (Finset.sum_nonneg fun _ _ ↦ intervalNorm_nonneg _)
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' h_deriv hbound
    have hdiff_i : |T y i - T y_hat i| ≤
        r₂ * ∑ j : ι,
          intervalNorm ((pureMat (1 : Matrix ι ι ℝ) - matMulIntervalMat A Jbox) i j) := by
      have h10 : h_i 1 - h_i 0 = T y i - T y_hat i := by simp [h_i]
      rw [h10, Real.norm_eq_abs, _root_.mul_comm] at hmvt
      exact hmvt
    have hK_row := le_trans (abs_neg_mulVec_add_mul_rowNorm_le_krawczyk y_hat Jbox A hr₂.le hgy i)
      (le_trans (intervalNorm_le_boxMaxNorm _ i) hK)
    have htri : |T y i - y_hat i| ≤ |T y i - T y_hat i| + |T y_hat i - y_hat i| := by
      calc |T y i - y_hat i| = |(T y i - T y_hat i) + (T y_hat i - y_hat i)| := by ring_nf
        _ ≤ |T y i - T y_hat i| + |T y_hat i - y_hat i| := abs_add_le _ _
    have hTy0 : T y_hat i - y_hat i = (-(A *ᵥ g y_hat)) i := by simp [T]
    have hle_final : |T y i - y_hat i| ≤
        |(-(A *ᵥ g y_hat)) i| + r₂ * ∑ j : ι,
          intervalNorm ((pureMat (1 : Matrix ι ι ℝ) - matMulIntervalMat A Jbox) i j) := by
      rw [hTy0] at htri
      linarith
    exact le_trans hle_final (by simpa [_root_.mul_comm r₂ ρ] using hK_row)
  have hmaps : Set.MapsTo T S S := fun y hy ↦ by
    refine (mem_centeredBox_iff hr₂.le).mpr fun i ↦ ?_
    have hi := le_trans (norm_le_pi_norm (T y - y_hat) i) (hT_maps y hy)
    exact le_trans hi (mul_le_of_le_one_right hr₂.le hρ1.le)
  let K : NNReal := ⟨ρ, hρ0⟩
  have hK_lt : K < 1 := hρ1
  have hLip : LipschitzOnWith K T S := by
    refine (convex_boxSet J).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le hT_fderiv fun y hy ↦ ?_
    rw [← NNReal.coe_le_coe]
    exact opNorm_mulVecLin_le hρ0 (hT_row y hy)
  have hContr : ContractingWith K (hmaps.restrict T S S) := ⟨hK_lt, hLip.to_restrict⟩
  have hS_comp : IsComplete S := (isClosed_boxSet J).isComplete
  obtain ⟨yStar, hyStar_mem, hyStar_fix, _, _⟩ :=
    hContr.exists_fixedPoint' hS_comp hmaps hy_mem (edist_ne_top _ _)
  have h_eq_zero : ∀ y ∈ S, T y = y ↔ g y = 0 := fun y _ ↦ by
    constructor
    · intro h
      have hAg : A *ᵥ g y = 0 := by
        have := congrArg (fun z ↦ y - z) h
        simpa [T, sub_sub_cancel] using this
      have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hunit.1
      have hinv := congrArg (fun v ↦ A⁻¹ *ᵥ v) hAg
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetA, Matrix.mulVec_zero] using hinv
    · intro hg0
      simp [T, hg0]
  have hyStar_zero : g yStar = 0 := (h_eq_zero yStar hyStar_mem).mp hyStar_fix
  have hyStar_ball : ‖yStar - y_hat‖ ≤ r₂ * ρ := by
    rw [← hyStar_fix.eq]
    exact hT_maps yStar hyStar_mem
  refine ⟨hunit.1, hunit.2, yStar, hyStar_mem, hyStar_zero, hyStar_ball, fun y' hy' hg' ↦ ?_⟩
  have hfix' : hmaps.restrict T S S ⟨y', hy'⟩ = ⟨y', hy'⟩ :=
    Subtype.ext ((h_eq_zero y' hy').mpr hg')
  have hfix_star : hmaps.restrict T S S ⟨yStar, hyStar_mem⟩ = ⟨yStar, hyStar_mem⟩ :=
    Subtype.ext hyStar_fix.eq
  exact congrArg Subtype.val (hContr.fixedPoint_unique' hfix' hfix_star)

/-- **Parameterized Interval Krawczyk Theorem**: for a map `F : (ι₁ ⊕ ι₂ → ℝ) → (ι₂ → ℝ)` with
interval extensions `Fbox`, `JyBox` and `boxMaxNorm (krawczykOp ...) ≤ r₂ * ρ`, every `x ∈ I` has
a unique zero `y* ∈ J` of `F (Sum.elim x y*) = 0`, satisfying `‖y* - y_hat‖ ≤ r₂ * ρ`. -/
theorem krawczyk_existsUnique [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    {F : (ι₁ ⊕ ι₂ → ℝ) → (ι₂ → ℝ)}
    {Fbox : (ι₁ ⊕ ι₂ → NonemptyInterval ℝ) → ι₂ → NonemptyInterval ℝ}
    {Jy : (ι₁ ⊕ ι₂ → ℝ) → Matrix ι₂ ι₂ ℝ}
    {JyBox : (ι₁ ⊕ ι₂ → NonemptyInterval ℝ) → Matrix ι₂ ι₂ (NonemptyInterval ℝ)}
    (x_hat : ι₁ → ℝ) (y_hat : ι₂ → ℝ) (r₁ r₂ ρ : ℝ)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 < r₂) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (A : Matrix ι₂ ι₂ ℝ)
    (hFbox : IsVectorIntervalExt F Fbox)
    (hJbox : IsMatrixIntervalExt Jy JyBox)
    (hdiff : ∀ x ∈ boxSet (centeredBox x_hat r₁ hr₁),
      ∀ y ∈ boxSet (centeredBox y_hat r₂ hr₂.le),
      HasFDerivWithinAt (fun y' ↦ F (Sum.elim x y'))
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Jy (Sum.elim x y))))
        (boxSet (centeredBox y_hat r₂ hr₂.le)) y)
    (hK : boxMaxNorm (krawczykOp Fbox JyBox x_hat y_hat r₁ r₂ hr₁ hr₂.le A) ≤ r₂ * ρ) :
    IsUnit A ∧
      (∀ x ∈ boxSet (centeredBox x_hat r₁ hr₁),
        ∀ y ∈ boxSet (centeredBox y_hat r₂ hr₂.le), IsUnit (Jy (Sum.elim x y))) ∧
      ∀ x ∈ boxSet (centeredBox x_hat r₁ hr₁),
        ∃ yStar ∈ boxSet (centeredBox y_hat r₂ hr₂.le), F (Sum.elim x yStar) = 0 ∧
          ‖yStar - y_hat‖ ≤ r₂ * ρ ∧
          ∀ y' ∈ boxSet (centeredBox y_hat r₂ hr₂.le), F (Sum.elim x y') = 0 → y' = yStar := by
  let I := centeredBox x_hat r₁ hr₁
  let J := centeredBox y_hat r₂ hr₂.le
  have hx_mem : x_hat ∈ boxSet I := (mem_centeredBox_iff hr₁).mpr fun i ↦ by simp [hr₁]
  have hy_mem : y_hat ∈ boxSet J := (mem_centeredBox_iff hr₂.le).mpr fun j ↦ by simp [hr₂.le]
  have hunitA : IsUnit A := by
    have hxhyJ : boxMem (Sum.elim x_hat y_hat) (Sum.elim I J) :=
      boxMem_sumElim_iff.mpr ⟨hx_mem, hy_mem⟩
    exact (isUnit_of_krawczyk y_hat (Fbox (Sum.elim I (pureBox y_hat))) A hr₂ hρ0 hρ1
      (hJbox _ _ hxhyJ) hK).1
  have hforx : ∀ x ∈ boxSet I,
      (∀ y ∈ boxSet J, IsUnit (Jy (Sum.elim x y))) ∧
      (∃ yStar ∈ boxSet J, F (Sum.elim x yStar) = 0 ∧ ‖yStar - y_hat‖ ≤ r₂ * ρ ∧
        ∀ y' ∈ boxSet J, F (Sum.elim x y') = 0 → y' = yStar) := by
    intro x hx
    have hgy : boxMem (F (Sum.elim x y_hat)) (Fbox (Sum.elim I (pureBox y_hat))) := fun i ↦
      hFbox i _ _ (boxMem_sumElim_iff.mpr ⟨hx, boxMem_pureBox y_hat⟩)
    have hJx : ∀ y ∈ boxSet J, intervalMatMem (Jy (Sum.elim x y)) (JyBox (Sum.elim I J)) :=
      fun y hy ↦ hJbox _ _ (boxMem_sumElim_iff.mpr ⟨hx, hy⟩)
    have hsq := krawczyk_square_existsUnique (g := fun y ↦ F (Sum.elim x y))
      (Jg := fun y ↦ Jy (Sum.elim x y)) A hr₂ hρ0 hρ1 (hdiff x hx) hgy hJx hK
    exact ⟨hsq.2.1, hsq.2.2⟩
  exact ⟨hunitA, fun x hx y hy ↦ (hforx x hx).1 y hy, fun x hx ↦ (hforx x hx).2⟩

/-- Continuous linear map `(y, x) ↦ Sum.elim x y`. -/
private noncomputable def sumSwapCLM (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂] :
    ((ι₂ → ℝ) × (ι₁ → ℝ)) →L[ℝ] (ι₁ ⊕ ι₂ → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ Sum.elim p.2 p.1
      map_add' := fun p q ↦ by ext (i | j) <;> rfl
      map_smul' := fun c p ↦ by ext (i | j) <;> rfl }

/-- **Smooth Krawczyk Implicit Branch Theorem**: under the hypotheses of `krawczyk_existsUnique`
and `C^n` smoothness (`n ≠ 0`) of `F` on an open set `Ω ⊇ boxSet (Sum.elim I J)`, the unique
zero branch `yStar : (ι₁ → ℝ) → (ι₂ → ℝ)` satisfies:
- `yStar x ∈ boxInterior J` and `‖yStar x - y_hat‖ ≤ r₂ * ρ` for all `x ∈ boxSet I`;
- `yStar` is continuous on `boxSet I` and `ContDiffOn ℝ n yStar (boxInterior I)`. -/
theorem krawczyk_contDiffOn_implicitBranch [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₂] [Nonempty ι₂]
    {F : (ι₁ ⊕ ι₂ → ℝ) → (ι₂ → ℝ)}
    {Fbox : (ι₁ ⊕ ι₂ → NonemptyInterval ℝ) → ι₂ → NonemptyInterval ℝ}
    {Jy : (ι₁ ⊕ ι₂ → ℝ) → Matrix ι₂ ι₂ ℝ}
    {JyBox : (ι₁ ⊕ ι₂ → NonemptyInterval ℝ) → Matrix ι₂ ι₂ (NonemptyInterval ℝ)}
    {Ω : Set (ι₁ ⊕ ι₂ → ℝ)} {n : ℕ∞ω}
    (x_hat : ι₁ → ℝ) (y_hat : ι₂ → ℝ) (r₁ r₂ ρ : ℝ)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 < r₂) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (A : Matrix ι₂ ι₂ ℝ)
    (hΩ : IsOpen Ω) (hsub : boxSet (Sum.elim (centeredBox x_hat r₁ hr₁)
      (centeredBox y_hat r₂ hr₂.le)) ⊆ Ω)
    (hF : ContDiffOn ℝ n F Ω) (hn : n ≠ 0)
    (hFbox : IsVectorIntervalExt F Fbox)
    (hJbox : IsMatrixIntervalExt Jy JyBox)
    (hdiff : ∀ x ∈ boxSet (centeredBox x_hat r₁ hr₁),
      ∀ y ∈ boxSet (centeredBox y_hat r₂ hr₂.le),
      HasFDerivAt (fun y' ↦ F (Sum.elim x y'))
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Jy (Sum.elim x y)))) y)
    (hK : boxMaxNorm (krawczykOp Fbox JyBox x_hat y_hat r₁ r₂ hr₁ hr₂.le A) ≤ r₂ * ρ) :
    ∃ yStar : (ι₁ → ℝ) → (ι₂ → ℝ),
      (∀ x ∈ boxSet (centeredBox x_hat r₁ hr₁),
        yStar x ∈ boxInterior (centeredBox y_hat r₂ hr₂.le) ∧
        F (Sum.elim x (yStar x)) = 0 ∧ ‖yStar x - y_hat‖ ≤ r₂ * ρ ∧
        ∀ y' ∈ boxSet (centeredBox y_hat r₂ hr₂.le), F (Sum.elim x y') = 0 → y' = yStar x) ∧
      ContinuousOn yStar (boxSet (centeredBox x_hat r₁ hr₁)) ∧
      ContDiffOn ℝ n yStar (boxInterior (centeredBox x_hat r₁ hr₁)) := by
  classical
  let I := centeredBox x_hat r₁ hr₁
  let J := centeredBox y_hat r₂ hr₂.le
  have hdiffWithin : ∀ x ∈ boxSet I, ∀ y ∈ boxSet J,
      HasFDerivWithinAt (fun y' ↦ F (Sum.elim x y'))
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Jy (Sum.elim x y)))) (boxSet J) y :=
    fun x hx y hy ↦ (hdiff x hx y hy).hasFDerivWithinAt
  have hkr := krawczyk_existsUnique x_hat y_hat r₁ r₂ ρ hr₁ hr₂ hρ0 hρ1 A hFbox hJbox hdiffWithin hK
  let yStar : (ι₁ → ℝ) → (ι₂ → ℝ) := fun x ↦
    if hx : x ∈ boxSet I then Classical.choose (hkr.2.2 x hx) else y_hat
  have hyStar_spec : ∀ x ∈ boxSet I,
      yStar x ∈ boxInterior J ∧ F (Sum.elim x (yStar x)) = 0 ∧ ‖yStar x - y_hat‖ ≤ r₂ * ρ ∧
      ∀ y' ∈ boxSet J, F (Sum.elim x y') = 0 → y' = yStar x := by
    intro x hx
    have hs := Classical.choose_spec (hkr.2.2 x hx)
    have hys : yStar x = Classical.choose (hkr.2.2 x hx) := by simp only [yStar, hx, ↓reduceDIte]
    rw [hys]
    have hint : Classical.choose (hkr.2.2 x hx) ∈ boxInterior J := by
      refine (mem_boxInterior_centeredBox_iff hr₂.le).mpr fun j ↦ ?_
      have hj := le_trans (norm_le_pi_norm (Classical.choose (hkr.2.2 x hx) - y_hat) j) hs.2.2.1
      exact lt_of_le_of_lt hj ((mul_lt_iff_lt_one_right hr₂).mpr hρ1)
    exact ⟨hint, hs.2.1, hs.2.2.1, hs.2.2.2⟩
  let g : (ι₂ → ℝ) → (ι₁ → ℝ) → (ι₂ → ℝ) := fun y x ↦ F (Sum.elim x y)
  let Ω' : Set ((ι₂ → ℝ) × (ι₁ → ℝ)) := sumSwapCLM ι₁ ι₂ ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage (sumSwapCLM ι₁ ι₂).continuous
  have hg_cd : ContDiffOn ℝ n (Function.uncurry g) Ω' := by
    have heq : Function.uncurry g = F ∘ sumSwapCLM ι₁ ι₂ := by
      ext p i; rfl
    rw [heq]
    exact hF.comp (sumSwapCLM ι₁ ι₂).contDiff.contDiffOn fun _ hp ↦ hp
  have hloc : ∀ x₀ ∈ boxSet I,
      ∃ (W : Set (ι₁ → ℝ)) (yLoc : (ι₁ → ℝ) → (ι₂ → ℝ)),
        IsOpen W ∧ x₀ ∈ W ∧ ContDiffOn ℝ n yLoc W ∧
        ∀ x ∈ W ∩ boxSet I, yStar x = yLoc x := by
    intro x₀ hx₀
    have hy₀ := hyStar_spec x₀ hx₀
    have hy₀_mem : yStar x₀ ∈ boxSet J := boxInterior_subset_boxSet hy₀.1
    have hmemΩ' : (yStar x₀, x₀) ∈ Ω' :=
      hsub (boxMem_sumElim_iff.mpr ⟨hx₀, hy₀_mem⟩)
    have hjac : IsUnit (AdjointSensitivity.partialJacX g (yStar x₀) x₀) := by
      have heq : AdjointSensitivity.partialJacX g (yStar x₀) x₀ = Jy (Sum.elim x₀ (yStar x₀)) := by
        ext i j
        have hfd_i : HasFDerivAt (fun x' ↦ g x' x₀ i)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι₂ ↦ ℝ) i).comp
              (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Jy (Sum.elim x₀ (yStar x₀))))))
            (yStar x₀) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι₂ ↦ ℝ) i).hasFDerivAt.comp
            (yStar x₀) (hdiff x₀ hx₀ (yStar x₀) hy₀_mem)
        rw [AdjointSensitivity.partialJacX_apply, hfd_i.fderiv]
        simp
      rw [heq]
      exact hkr.2.1 x₀ hx₀ (yStar x₀) hy₀_mem
    obtain ⟨W₀, _, yLoc, hW₀_open, _, _, _, hx₀_W₀, hyLoc_x₀, hcdLoc, hgraphLoc, _⟩ :=
      AdjointSensitivity.exists_implicitStateMap hΩ' hg_cd hn hmemΩ' hy₀.2.1 hjac
    let W : Set (ι₁ → ℝ) := W₀ ∩ (fun x ↦ (yLoc x, x)) ⁻¹' (boxInterior J ×ˢ Set.univ)
    have hW_open : IsOpen W := by
      have hcont : ContinuousOn (fun x ↦ (yLoc x, x)) W₀ :=
        hcdLoc.continuousOn.prodMk continuousOn_id
      exact hcont.isOpen_inter_preimage hW₀_open ((isOpen_boxInterior J).prod isOpen_univ)
    have hx₀_W : x₀ ∈ W := ⟨hx₀_W₀, by simpa [hyLoc_x₀] using hy₀.1, trivial⟩
    refine ⟨W, yLoc, hW_open, hx₀_W, hcdLoc.mono Set.inter_subset_left, ?_⟩
    intro x ⟨⟨hxW₀, hxJ, _⟩, hxI⟩
    have hzero : F (Sum.elim x (yLoc x)) = 0 := (hgraphLoc x hxW₀).2.1
    exact ((hyStar_spec x hxI).2.2.2 (yLoc x) (boxInterior_subset_boxSet hxJ) hzero).symm
  have hcont : ContinuousOn yStar (boxSet I) := by
    intro x₀ hx₀
    obtain ⟨W, yLoc, hW_open, hx₀W, hcdLoc, heq⟩ := hloc x₀ hx₀
    have hcontLoc : ContinuousWithinAt yLoc (boxSet I) x₀ :=
      (hcdLoc.continuousOn.continuousAt (hW_open.mem_nhds hx₀W)).continuousWithinAt
    have hnhds : W ∩ boxSet I ∈ 𝓝[boxSet I] x₀ := by
      rw [Set.inter_comm]
      exact inter_mem_nhdsWithin (boxSet I) (hW_open.mem_nhds hx₀W)
    refine ContinuousWithinAt.congr_of_eventuallyEq hcontLoc ?_ (heq x₀ ⟨hx₀W, hx₀⟩)
    exact Filter.Eventually.mono hnhds fun x hx ↦ heq x hx
  have hcd : ContDiffOn ℝ n yStar (boxInterior I) := by
    intro x₀ hx₀
    have hx₀I : x₀ ∈ boxSet I := boxInterior_subset_boxSet hx₀
    obtain ⟨W, yLoc, hW_open, hx₀W, hcdLoc, heq⟩ := hloc x₀ hx₀I
    have hU : IsOpen (W ∩ boxInterior I) := hW_open.inter (isOpen_boxInterior I)
    have hx₀U : x₀ ∈ W ∩ boxInterior I := ⟨hx₀W, hx₀⟩
    have heqU : Set.EqOn yStar yLoc (W ∩ boxInterior I) := fun x hx ↦
      heq x ⟨hx.1, boxInterior_subset_boxSet hx.2⟩
    have hcdU : ContDiffOn ℝ n yStar (W ∩ boxInterior I) :=
      (hcdLoc.mono Set.inter_subset_left).congr heqU
    exact (hcdU.contDiffAt (hU.mem_nhds hx₀U)).contDiffWithinAt
  exact ⟨yStar, hyStar_spec, hcont, hcd⟩

private lemma hasFDerivAt_mvPolyVecEval_sumElim [Finite ι₁] [Fintype ι₂]
    (F : ι₂ → MvPolynomial (ι₁ ⊕ ι₂) ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    HasFDerivAt (fun y' ↦ mvPolyVecEval F (Sum.elim x y'))
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin
        (Matrix.of fun i j ↦ mvPolyJacobian F (Sum.elim x y) i (Sum.inr j)))) y := by
  cases nonempty_fintype ι₁
  let Jy : Matrix ι₂ ι₂ ℝ :=
    Matrix.of fun i j ↦ mvPolyJacobian F (Sum.elim x y) i (Sum.inr j)
  let injR : (ι₂ → ℝ) →L[ℝ] (ι₁ ⊕ ι₂ → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := Sum.elim (0 : ι₁ → ℝ)
        map_add' := fun a b ↦ by ext (i | j) <;> simp
        map_smul' := fun c a ↦ by ext (i | j) <;> simp }
  let z : ι₁ ⊕ ι₂ → ℝ := Sum.elim x y
  have haff : HasFDerivAt (fun y' : ι₂ → ℝ ↦ Sum.elim x y') injR y := by
    have heq : (fun y' : ι₂ → ℝ ↦ Sum.elim x y') =
        (fun y' : ι₂ → ℝ ↦ Sum.elim x 0 + injR y') := by
      ext y' (i | j) <;> simp [injR]
    rw [heq]
    simpa using (hasFDerivAt_const (Sum.elim x (0 : ι₂ → ℝ)) y).add injR.hasFDerivAt
  refine ((hasFDerivAt_mvPolyVecEval F z).comp y haff).congr_fderiv ?_
  ext v i
  have h1 := mvPolyJacobian_mulVec_eq F z (injR v) i
  have h2 : fderiv ℝ (fun z' ↦ MvPolynomial.eval z' (F i)) z (injR v) =
      ((∑ j : ι₁ ⊕ ι₂, MvPolynomial.eval z (MvPolynomial.pderiv j (F i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j)) (injR v) :=
    congrArg (fun L ↦ L (injR v)) (fderiv_mvPolyEval_eq (F i) z)
  have h3 : (mvPolyJacobian F z).mulVec (injR v) i = Jy.mulVec v i := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp [z, Jy, Matrix.mulVec, dotProduct, injR]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply, ← h2, ← h1, h3]
  rfl

/-- **Polynomial Parameterized Interval Krawczyk Theorem** specializing `krawczyk_existsUnique` to
`mvPolyVecEval F` and `mvPolyJacobianIntervalEval`. -/
theorem krawczyk_poly_existsUnique [Finite ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    (F : ι₂ → MvPolynomial (ι₁ ⊕ ι₂) ℝ)
    (x_hat : ι₁ → ℝ) (y_hat : ι₂ → ℝ) (r₁ r₂ ρ : ℝ)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 < r₂) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (A : Matrix ι₂ ι₂ ℝ)
    (hK : boxMaxNorm (krawczykOp (mvPolyVecIntervalEval F)
      (fun B ↦ Matrix.of fun i j ↦
        (mvPolyJacobianIntervalEval F B) i (Sum.inr j))
      x_hat y_hat r₁ r₂ hr₁ hr₂.le A) ≤ r₂ * ρ) :
    IsUnit A ∧
      (∀ x ∈ boxSet (centeredBox x_hat r₁ hr₁),
        ∀ y ∈ boxSet (centeredBox y_hat r₂ hr₂.le),
          IsUnit (Matrix.of fun i j ↦ mvPolyJacobian F (Sum.elim x y) i (Sum.inr j))) ∧
      ∀ x ∈ boxSet (centeredBox x_hat r₁ hr₁),
        ∃ yStar ∈ boxSet (centeredBox y_hat r₂ hr₂.le),
          mvPolyVecEval F (Sum.elim x yStar) = 0 ∧ ‖yStar - y_hat‖ ≤ r₂ * ρ ∧
          ∀ y' ∈ boxSet (centeredBox y_hat r₂ hr₂.le),
            mvPolyVecEval F (Sum.elim x y') = 0 → y' = yStar := by
  let Jy : (ι₁ ⊕ ι₂ → ℝ) → Matrix ι₂ ι₂ ℝ :=
    fun z ↦ Matrix.of fun i j ↦ mvPolyJacobian F z i (Sum.inr j)
  let JyBox : (ι₁ ⊕ ι₂ → NonemptyInterval ℝ) → Matrix ι₂ ι₂ (NonemptyInterval ℝ) :=
    fun B ↦ Matrix.of fun i j ↦ (mvPolyJacobianIntervalEval F B) i (Sum.inr j)
  have hFbox : IsVectorIntervalExt (mvPolyVecEval F) (mvPolyVecIntervalEval F) := fun i _ _ hx ↦
    mvPoly_eval_mem_mvPolyIntervalEval (F i) hx
  have hJbox : IsMatrixIntervalExt Jy JyBox := fun B z hz i j ↦
    mvPolyJacobian_mem_intervalEval F hz i (Sum.inr j)
  have hdiff : ∀ x ∈ boxSet (centeredBox x_hat r₁ hr₁),
      ∀ y ∈ boxSet (centeredBox y_hat r₂ hr₂.le),
      HasFDerivWithinAt (fun y' ↦ mvPolyVecEval F (Sum.elim x y'))
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Jy (Sum.elim x y))))
        (boxSet (centeredBox y_hat r₂ hr₂.le)) y :=
    fun x _ y _ ↦ (hasFDerivAt_mvPolyVecEval_sumElim F x y).hasFDerivWithinAt
  exact krawczyk_existsUnique x_hat y_hat r₁ r₂ ρ hr₁ hr₂ hρ0 hρ1 A hFbox hJbox hdiff hK

/-- **Smooth Polynomial Krawczyk Implicit Branch Theorem**: for a polynomial system `F`, a passing
interval Krawczyk test produces a unique zero branch `yStar` that is continuous on `boxSet I` and
`C^n` on `boxInterior I` for all `n ≠ 0` (including `n = ω`). -/
theorem krawczyk_poly_contDiffOn_implicitBranch [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₂] [Nonempty ι₂]
    (F : ι₂ → MvPolynomial (ι₁ ⊕ ι₂) ℝ) {n : ℕ∞ω} (hn : n ≠ 0)
    (x_hat : ι₁ → ℝ) (y_hat : ι₂ → ℝ) (r₁ r₂ ρ : ℝ)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 < r₂) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (A : Matrix ι₂ ι₂ ℝ)
    (hK : boxMaxNorm (krawczykOp (mvPolyVecIntervalEval F)
      (fun B ↦ Matrix.of fun i j ↦
        (mvPolyJacobianIntervalEval F B) i (Sum.inr j))
      x_hat y_hat r₁ r₂ hr₁ hr₂.le A) ≤ r₂ * ρ) :
    ∃ yStar : (ι₁ → ℝ) → (ι₂ → ℝ),
      (∀ x ∈ boxSet (centeredBox x_hat r₁ hr₁),
        yStar x ∈ boxInterior (centeredBox y_hat r₂ hr₂.le) ∧
        mvPolyVecEval F (Sum.elim x (yStar x)) = 0 ∧ ‖yStar x - y_hat‖ ≤ r₂ * ρ ∧
        ∀ y' ∈ boxSet (centeredBox y_hat r₂ hr₂.le),
          mvPolyVecEval F (Sum.elim x y') = 0 → y' = yStar x) ∧
      ContinuousOn yStar (boxSet (centeredBox x_hat r₁ hr₁)) ∧
      ContDiffOn ℝ n yStar (boxInterior (centeredBox x_hat r₁ hr₁)) := by
  let Jy : (ι₁ ⊕ ι₂ → ℝ) → Matrix ι₂ ι₂ ℝ :=
    fun z ↦ Matrix.of fun i j ↦ mvPolyJacobian F z i (Sum.inr j)
  let JyBox : (ι₁ ⊕ ι₂ → NonemptyInterval ℝ) → Matrix ι₂ ι₂ (NonemptyInterval ℝ) :=
    fun B ↦ Matrix.of fun i j ↦ (mvPolyJacobianIntervalEval F B) i (Sum.inr j)
  have hFbox : IsVectorIntervalExt (mvPolyVecEval F) (mvPolyVecIntervalEval F) := fun i _ _ hx ↦
    mvPoly_eval_mem_mvPolyIntervalEval (F i) hx
  have hJbox : IsMatrixIntervalExt Jy JyBox := fun B z hz i j ↦
    mvPolyJacobian_mem_intervalEval F hz i (Sum.inr j)
  have hdiff : ∀ x ∈ boxSet (centeredBox x_hat r₁ hr₁),
      ∀ y ∈ boxSet (centeredBox y_hat r₂ hr₂.le),
      HasFDerivAt (fun y' ↦ mvPolyVecEval F (Sum.elim x y'))
        (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Jy (Sum.elim x y)))) y :=
    fun x _ y _ ↦ hasFDerivAt_mvPolyVecEval_sumElim F x y
  exact krawczyk_contDiffOn_implicitBranch x_hat y_hat r₁ r₂ ρ hr₁ hr₂ hρ0 hρ1 A
    isOpen_univ (Set.subset_univ _) (contDiff_mvPolyVecEval F n).contDiffOn hn
    hFbox hJbox hdiff hK

end MainTheorems

end IntervalArithmetic
