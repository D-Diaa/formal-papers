/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.Dirac
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.ScalarTrace.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.HahnBanach
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis
import TauCeti.LinearAlgebra.CliffordAlgebra.Regular.Metric
import TauCeti.LinearAlgebra.CliffordAlgebra.Regular.Norm
import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Basic

/-!
# Euclidean Clifford Norms, Right Hilbert Modules, and Clifford Hahn–Banach

Euclidean inner product and coordinate geometry of the real Clifford algebra
`ℝₙ = CliffordAlgebra (TauCeti.realCliffordForm 0 n)` together with right Hilbert `ℝₙ`-modules and
Clifford Hahn–Banach extension on left `ℝₙ`-modules.

## Main declarations

- `PaperLib.CliffordAlgebra.euclidBasis`, `PaperLib.CliffordAlgebra.cliffordCoord`,
  `PaperLib.CliffordAlgebra.cliffordCoordL`: ordered-product basis and coordinate functionals on
  `ℝₙ`.
- `PaperLib.CliffordAlgebra.cliffordInner`, `PaperLib.CliffordAlgebra.cliffordNormSq`,
  `PaperLib.CliffordAlgebra.euclideanCliffordNorm`: Euclidean Clifford inner product and norm on
  `ℝₙ`.
- `PaperLib.CliffordAlgebra.CliffordEuclidean`: Euclidean-norm wrapper around `ℝₙ` carrying
  `InnerProductSpace ℝ` and right `ℝₙ`-module instances without conflicting with TauCeti's
  operator norm on `CliffordAlgebra (realCliffordForm 0 n)`.
- `PaperLib.CliffordAlgebra.RightCliffordInner`, `PaperLib.CliffordAlgebra.clInner`: right Hilbert
  `ℝₙ`-modules, Cauchy–Schwarz, and Riesz representation
  (`PaperLib.CliffordAlgebra.existsUnique_clInner_eq_iff_bounded`).
- `PaperLib.CliffordAlgebra.exists_clifford_hahnBanach_extension`,
  `PaperLib.CliffordAlgebra.clifford_hahnBanach_false_without_module_bound`: Clifford Hahn–Banach
  extension and sharpness counterexample without the basis-action seminorm bound.
-/

public section
noncomputable section
open scoped RealInnerProductSpace Topology symmDiff

namespace PaperLib.CliffordAlgebra
open TauCeti _root_.CliffordAlgebra
local notation "Cl" => fun n : ℕ ↦ CliffordAlgebra (realCliffordForm 0 n)

section EuclidBasis
private theorem isOrtho_stdEuclidBasis (n : ℕ) :
    (QuadraticMap.associated (realCliffordForm 0 n)).IsOrthoᵢ
      ((Pi.basisFun ℝ (Fin (0 + n))).reindex (finCongr (zero_add n))) := fun i j hij ↦ by
  have hcast : Fin.cast (zero_add n).symm i ≠ Fin.cast (zero_add n).symm j := fun h ↦
    hij (Fin.ext (by simpa using congrArg Fin.val h))
  simpa only [Function.onFun, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply,
    Pi.basisFun_apply] using
    QuadraticMap.associated_isOrtho.mpr (isOrtho_realCliffordForm_single hcast 1 1)

private theorem realCliffordForm_stdEuclidBasis (n : ℕ) (i : Fin n) :
    realCliffordForm 0 n (((Pi.basisFun ℝ (Fin (0 + n))).reindex (finCongr (zero_add n))) i) =
      -1 := by
  simp only [Module.Basis.reindex_apply, finCongr_symm, finCongr_apply, Pi.basisFun_apply,
    realCliffordForm_apply_single, realCliffordWeight_of_le (Nat.zero_le _), one_pow, mul_one]

private theorem neg_posDef_realCliffordForm (n : ℕ) :
    (-(realCliffordForm 0 n)).PosDef := fun v hv ↦ by
  rw [_root_.neg_apply, realCliffordForm_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ?_
  · rw [realCliffordWeight_of_le (Nat.zero_le _), neg_one_mul, neg_neg]; exact mul_self_nonneg _
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv; refine ⟨i, Finset.mem_univ i, ?_⟩
    rw [realCliffordWeight_of_le (Nat.zero_le _), neg_one_mul, neg_neg]; exact mul_self_pos.mpr hi

/-- The ordered-product basis `{e_A}_{A ⊆ Fin n}` of `ℝₙ`. -/
def euclidBasis (n : ℕ) : Module.Basis (Finset (Fin n)) ℝ (Cl n) :=
  basis (realCliffordForm 0 n) ((Pi.basisFun ℝ (Fin (0 + n))).reindex (finCongr (zero_add n)))

theorem euclidBasis_def (n : ℕ) : euclidBasis n = basis (realCliffordForm 0 n)
    ((Pi.basisFun ℝ (Fin (0 + n))).reindex (finCongr (zero_add n))) := by rfl

@[simp, grind =] theorem euclidBasis_empty (n : ℕ) : euclidBasis n ∅ = 1 := by
  rw [euclidBasis_def, basis_empty]

@[simp, grind =] theorem euclidBasis_singleton (n : ℕ) (i : Fin n) :
    euclidBasis n {i} = euclidVec n (EuclideanSpace.single i 1) := by
  rw [euclidBasis_def, basis_singleton, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply,
    Pi.basisFun_apply, euclidVec_single]

/-- The `A`-th coordinate linear map `x ↦ x_A` on `ℝₙ` with respect to `euclidBasis n`. -/
def cliffordCoord (n : ℕ) (A : Finset (Fin n)) : Cl n →ₗ[ℝ] ℝ := (euclidBasis n).coord A

theorem cliffordCoord_def (n : ℕ) (A : Finset (Fin n)) :
    cliffordCoord n A = (euclidBasis n).coord A := by rfl

@[grind =] theorem cliffordCoord_apply (n : ℕ) (A : Finset (Fin n)) (x : Cl n) :
    cliffordCoord n A x = (euclidBasis n).repr x A := by rfl

/-- The `A`-th coordinate continuous linear map on `ℝₙ` with respect to `euclidBasis n`. -/
def cliffordCoordL (n : ℕ) (A : Finset (Fin n)) : Cl n →L[ℝ] ℝ :=
  (cliffordCoord n A).toContinuousLinearMap

theorem cliffordCoordL_def (n : ℕ) (A : Finset (Fin n)) :
    cliffordCoordL n A = (cliffordCoord n A).toContinuousLinearMap := by rfl

@[simp, grind =] theorem cliffordCoordL_apply (n : ℕ) (A : Finset (Fin n)) (x : Cl n) :
    cliffordCoordL n A x = cliffordCoord n A x := by rfl

@[simp] theorem cliffordCoord_euclidBasis (n : ℕ) (A B : Finset (Fin n)) :
    cliffordCoord n A (euclidBasis n B) = if B = A then 1 else 0 := by
  rw [cliffordCoord_apply, Module.Basis.repr_self, Finsupp.single_apply]

/-- Every ordered-product basis vector of `ℝₙ` satisfies `star e_A * e_A = 1`. -/
@[simp, grind =] theorem euclidBasis_star_mul_self (n : ℕ) (A : Finset (Fin n)) :
    star (euclidBasis n A) * euclidBasis n A = 1 := by
  let b := (Pi.basisFun ℝ (Fin (0 + n))).reindex (finCongr (zero_add n))
  rw [euclidBasis_def, star_def, involute_basis (isOrtho_stdEuclidBasis n), map_smul,
    smul_mul_assoc, basis_eq_prod_map_sort (isOrtho_stdEuclidBasis n),
    reverse_prod_map_ι_mul_prod_map_ι]
  have hprod : (((A.sort (· ≤ ·)).map b).map (realCliffordForm 0 n)).prod = (-1 : ℝ) ^ A.card := by
    rw [List.map_map, ← List.prod_toFinset _ (A.sort_nodup _), Finset.sort_toFinset]
    simp [b, Function.comp_def]
  rw [hprod, Algebra.algebraMap_eq_smul_one, smul_smul, ← pow_add, ← two_mul,
    (even_two_mul _).neg_one_pow, one_smul]

private theorem star_euclidBasis_eq_or (n : ℕ) (A : Finset (Fin n)) :
    star (euclidBasis n A) = euclidBasis n A ∨ star (euclidBasis n A) = -euclidBasis n A := by
  have hsq := basis_mul_self_eq_or (isOrtho_stdEuclidBasis n)
    (fun i ↦ Or.inr (realCliffordForm_stdEuclidBasis n i)) A
  rw [← euclidBasis_def] at hsq; rcases hsq with h | h
  · have h1 := congrArg (star (euclidBasis n A) * ·) h
    rw [← mul_assoc, euclidBasis_star_mul_self, one_mul, mul_one] at h1; exact Or.inl h1.symm
  · have h1 := congrArg (star (euclidBasis n A) * ·) h
    rw [← mul_assoc, euclidBasis_star_mul_self, one_mul, mul_neg, mul_one] at h1
    exact Or.inr (neg_eq_iff_eq_neg.mpr h1).symm

/-- Every ordered-product basis vector of `ℝₙ` satisfies `e_A * star e_A = 1`. -/
@[simp, grind =] theorem euclidBasis_mul_star_self (n : ℕ) (A : Finset (Fin n)) :
    euclidBasis n A * star (euclidBasis n A) = 1 := by
  rcases star_euclidBasis_eq_or n A with hs | hs
  · simpa only [hs] using euclidBasis_star_mul_self n A
  · have h := euclidBasis_star_mul_self n A; rw [hs, neg_mul] at h; rw [hs, mul_neg, h]

/-- Orthonormality of `euclidBasis n` under `(A, B) ↦ τ(e_A * star e_B)`. -/
theorem scalarTrace_euclidBasis_mul_star (n : ℕ) (A B : Finset (Fin n)) :
    scalarTrace (realCliffordForm 0 n) (euclidBasis n A * star (euclidBasis n B)) =
      if A = B then 1 else 0 := by
  rw [scalarTrace_mul_comm, ← regularBilinForm_apply, euclidBasis_def,
    regularBilinForm_basis_of_neg_one (realCliffordForm 0 n) (isOrtho_stdEuclidBasis n)
      (realCliffordForm_stdEuclidBasis n)]
  simp [eq_comm]

/-- Expansion of any element `x ∈ ℝₙ` in the ordered-product basis `euclidBasis n`. -/
theorem eq_sum_cliffordCoord_smul_euclidBasis (n : ℕ) (x : Cl n) :
    x = ∑ A : Finset (Fin n), cliffordCoord n A x • euclidBasis n A :=
  ((euclidBasis n).sum_repr x).symm

/-- Each coordinate `cliffordCoord n A x` equals the scalar trace `τ(x * star e_A)`. -/
theorem cliffordCoord_eq_scalarTrace_mul_star (n : ℕ) (x : Cl n) (A : Finset (Fin n)) :
    cliffordCoord n A x = scalarTrace (realCliffordForm 0 n) (x * star (euclidBasis n A)) := by
  conv_rhs => rw [eq_sum_cliffordCoord_smul_euclidBasis n x]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul,
    scalarTrace_euclidBasis_mul_star]
  simp

@[simp, grind =] theorem cliffordCoord_empty (n : ℕ) (x : Cl n) :
    cliffordCoord n ∅ x = scalarTrace (realCliffordForm 0 n) x := by
  rw [cliffordCoord_apply, euclidBasis_def, basis_repr_empty]
end EuclidBasis

section CliffordInnerNorm
/-- The Euclidean scalar-part inner product `(x, y) ↦ τ(x * star y)` on `ℝₙ`. -/
def cliffordInner (n : ℕ) (x y : Cl n) : ℝ := scalarTrace (realCliffordForm 0 n) (x * star y)

theorem cliffordInner_def (n : ℕ) (x y : Cl n) :
    cliffordInner n x y = scalarTrace (realCliffordForm 0 n) (x * star y) := by rfl

/-- The squared Euclidean Clifford norm `|x|² = τ(x * star x)` on `ℝₙ`. -/
def cliffordNormSq (n : ℕ) (x : Cl n) : ℝ := cliffordInner n x x

theorem cliffordNormSq_def (n : ℕ) (x : Cl n) : cliffordNormSq n x = cliffordInner n x x := by rfl

/-- The Euclidean Clifford norm `|x| = √(τ(x * star x))` on `ℝₙ` (plain function rather than `Norm`
instance to avoid conflicting with TauCeti's operator norm on `ℝₙ`). -/
def euclideanCliffordNorm (n : ℕ) (x : Cl n) : ℝ := √(cliffordNormSq n x)

theorem cliffordNorm_def (n : ℕ) (x : Cl n) : euclideanCliffordNorm n x = √(cliffordNormSq n x) :=
    by rfl

private theorem cliffordInner_eq_regularBilinForm (n : ℕ) (x y : Cl n) :
    cliffordInner n x y = regularBilinForm (realCliffordForm 0 n) y x := by
  rw [cliffordInner_def, scalarTrace_mul_comm, regularBilinForm_apply]

private theorem cliffordNorm_eq_regularNorm (n : ℕ) (x : Cl n) :
    euclideanCliffordNorm n x = regularNorm (realCliffordForm 0 n) x := by
  rw [cliffordNorm_def, cliffordNormSq_def, cliffordInner_eq_regularBilinForm, regularNorm_def]

private theorem sqrt_two_pow (n : ℕ) : √((2 : ℝ) ^ n) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) n,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]; congr 1; ring

/-- Coordinate expansion `cliffordInner n x y = ∑ A, cliffordCoord n A x * cliffordCoord n A y`. -/
theorem cliffordInner_eq_sum (n : ℕ) (x y : Cl n) :
    cliffordInner n x y = ∑ A : Finset (Fin n), cliffordCoord n A x * cliffordCoord n A y := by
  conv_lhs => rw [cliffordInner_def, eq_sum_cliffordCoord_smul_euclidBasis n y]
  rw [star_sum, Finset.mul_sum, map_sum]; exact Finset.sum_congr rfl fun A _ ↦ by
    rw [_root_.CliffordAlgebra.star_smul, mul_smul_comm, map_smul, smul_eq_mul,
      ← cliffordCoord_eq_scalarTrace_mul_star, mul_comm]

/-- Coordinate expansion `cliffordNormSq n x = ∑ A, (cliffordCoord n A x) ^ 2`. -/
theorem cliffordNormSq_eq_sum (n : ℕ) (x : Cl n) :
    cliffordNormSq n x = ∑ A : Finset (Fin n), (cliffordCoord n A x) ^ 2 := by
  simp only [cliffordNormSq_def, cliffordInner_eq_sum, sq]

theorem cliffordInner_symm (n : ℕ) (x y : Cl n) : cliffordInner n x y = cliffordInner n y x := by
  rw [cliffordInner_eq_regularBilinForm, cliffordInner_eq_regularBilinForm]
  exact (regularBilinForm_isSymm (realCliffordForm 0 n)).eq y x

@[simp, grind =] theorem cliffordInner_zero_left (n : ℕ) (y : Cl n) : cliffordInner n 0 y = 0 := by
  simp [cliffordInner_def]

@[simp, grind =] theorem cliffordInner_zero_right (n : ℕ) (x : Cl n) : cliffordInner n x 0 = 0 := by
  simp [cliffordInner_def]

theorem cliffordInner_add_left (n : ℕ) (x y z : Cl n) :
    cliffordInner n (x + y) z = cliffordInner n x z + cliffordInner n y z := by
  simp [cliffordInner_def, add_mul]

theorem cliffordInner_add_right (n : ℕ) (x y z : Cl n) :
    cliffordInner n x (y + z) = cliffordInner n x y + cliffordInner n x z := by
  simp [cliffordInner_def, mul_add]

theorem cliffordInner_smul_left (n : ℕ) (r : ℝ) (x y : Cl n) :
    cliffordInner n (r • x) y = r * cliffordInner n x y := by simp [cliffordInner_def]

theorem cliffordInner_smul_right (n : ℕ) (r : ℝ) (x y : Cl n) :
    cliffordInner n x (r • y) = r * cliffordInner n x y := by
  simp [cliffordInner_def, _root_.CliffordAlgebra.star_smul]

@[simp] theorem cliffordInner_neg_left (n : ℕ) (x y : Cl n) :
    cliffordInner n (-x) y = -cliffordInner n x y := by simp [cliffordInner_def]

@[simp] theorem cliffordInner_neg_right (n : ℕ) (x y : Cl n) :
    cliffordInner n x (-y) = -cliffordInner n x y := by simp [cliffordInner_def]

theorem cliffordInner_star_mul_left (n : ℕ) (a x y : Cl n) :
    cliffordInner n (star a * x) y = cliffordInner n x (a * y) := by
  rw [cliffordInner_def, cliffordInner_def, star_mul, mul_assoc, scalarTrace_mul_comm, mul_assoc]

theorem cliffordInner_mul_star_right (n : ℕ) (a x y : Cl n) :
    cliffordInner n x (y * star a) = cliffordInner n (x * a) y := by
  rw [cliffordInner_def, cliffordInner_def, star_mul, star_star, mul_assoc]

@[simp] theorem cliffordInner_star (n : ℕ) (x y : Cl n) :
    cliffordInner n (star x) (star y) = cliffordInner n y x := by
  rw [cliffordInner_def, star_star, scalarTrace_mul_comm, ← cliffordInner_def]

theorem cliffordNormSq_nonneg (n : ℕ) (x : Cl n) : 0 ≤ cliffordNormSq n x := by
  rw [cliffordNormSq_eq_sum]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =] theorem cliffordNormSq_zero (n : ℕ) : cliffordNormSq n 0 = 0 := by
  simp [cliffordNormSq_def]

@[simp, grind =] theorem cliffordNormSq_one (n : ℕ) : cliffordNormSq n 1 = 1 := by
  simp [cliffordNormSq_def, cliffordInner_def]

@[simp, grind =] theorem cliffordNormSq_eq_zero_iff (n : ℕ) (x : Cl n) :
    cliffordNormSq n x = 0 ↔ x = 0 := by
  rw [cliffordNormSq_def, cliffordInner_eq_regularBilinForm,
    regularBilinForm_self_eq_zero_iff (realCliffordForm 0 n) (neg_posDef_realCliffordForm n)]

@[simp] theorem cliffordNormSq_neg (n : ℕ) (x : Cl n) :
    cliffordNormSq n (-x) = cliffordNormSq n x := by simp [cliffordNormSq_def]

@[simp] theorem cliffordNormSq_star (n : ℕ) (x : Cl n) :
    cliffordNormSq n (star x) = cliffordNormSq n x := by
  rw [cliffordNormSq_def, cliffordInner_star, cliffordNormSq_def]

theorem cliffordNormSq_smul (n : ℕ) (r : ℝ) (x : Cl n) :
    cliffordNormSq n (r • x) = r ^ 2 * cliffordNormSq n x := by
  rw [cliffordNormSq_def, cliffordInner_smul_left, cliffordInner_smul_right, ← mul_assoc, ← sq,
    cliffordNormSq_def]

@[simp] theorem cliffordNormSq_algebraMap (n : ℕ) (r : ℝ) :
    cliffordNormSq n (algebraMap ℝ _ r) = r ^ 2 := by
  rw [Algebra.algebraMap_eq_smul_one, cliffordNormSq_smul, cliffordNormSq_one, mul_one]

theorem cliffordNorm_nonneg (n : ℕ) (x : Cl n) : 0 ≤ euclideanCliffordNorm n x := Real.sqrt_nonneg _

@[simp, grind =] theorem cliffordNorm_sq (n : ℕ) (x : Cl n) :
    (euclideanCliffordNorm n x) ^ 2 = cliffordNormSq n x := Real.sq_sqrt (cliffordNormSq_nonneg n x)

@[simp, grind =] theorem cliffordNorm_eq_zero_iff (n : ℕ) (x : Cl n) :
    euclideanCliffordNorm n x = 0 ↔ x = 0 := by
  rw [cliffordNorm_def, Real.sqrt_eq_zero (cliffordNormSq_nonneg n x), cliffordNormSq_eq_zero_iff]

@[simp, grind =] theorem cliffordNorm_zero (n : ℕ) : euclideanCliffordNorm n 0 = 0 := by
  simp [cliffordNorm_def]

@[simp, grind =] theorem cliffordNorm_one (n : ℕ) : euclideanCliffordNorm n 1 = 1 := by
  simp [cliffordNorm_def]

@[simp, grind =] theorem cliffordNorm_algebraMap (n : ℕ) (r : ℝ) :
    euclideanCliffordNorm n (algebraMap ℝ _ r) = |r| := by
  rw [cliffordNorm_def, cliffordNormSq_algebraMap, Real.sqrt_sq_eq_abs]

@[simp, grind =] theorem cliffordNorm_smul (n : ℕ) (r : ℝ) (x : Cl n) :
    euclideanCliffordNorm n (r • x) = |r| * euclideanCliffordNorm n x := by
  rw [cliffordNorm_eq_regularNorm, cliffordNorm_eq_regularNorm, regularNorm_smul]

@[simp, grind =] theorem cliffordNorm_neg (n : ℕ) (x : Cl n) :
    euclideanCliffordNorm n (-x) = euclideanCliffordNorm n x := by
  rw [cliffordNorm_eq_regularNorm, cliffordNorm_eq_regularNorm, regularNorm_neg]

@[simp, grind =] theorem cliffordNorm_star (n : ℕ) (x : Cl n) :
    euclideanCliffordNorm n (star x) = euclideanCliffordNorm n x := by
  rw [cliffordNorm_eq_regularNorm, cliffordNorm_eq_regularNorm, regularNorm_star]

@[simp, grind =] theorem cliffordNormSq_euclidBasis (n : ℕ) (A : Finset (Fin n)) :
    cliffordNormSq n (euclidBasis n A) = 1 := by
  rw [cliffordNormSq_def, cliffordInner_def, euclidBasis_mul_star_self, scalarTrace_one]

@[simp, grind =] theorem cliffordNorm_euclidBasis (n : ℕ) (A : Finset (Fin n)) :
    euclideanCliffordNorm n (euclidBasis n A) = 1 := by
  rw [cliffordNorm_def, cliffordNormSq_euclidBasis, Real.sqrt_one]

/-- Cauchy–Schwarz inequality `|cliffordInner n x y| ≤ euclideanCliffordNorm n x *
euclideanCliffordNorm n y`. -/
theorem abs_cliffordInner_le (n : ℕ) (x y : Cl n) :
    |cliffordInner n x y| ≤ euclideanCliffordNorm n x * euclideanCliffordNorm n y := by
  have hsq : (cliffordInner n x y) ^ 2 ≤
    (euclideanCliffordNorm n x * euclideanCliffordNorm n y) ^ 2 := by
    rw [mul_pow, cliffordNorm_sq, cliffordNorm_sq, cliffordInner_eq_sum, cliffordNormSq_eq_sum,
      cliffordNormSq_eq_sum]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun A ↦ cliffordCoord n A x)
      (fun A ↦ cliffordCoord n A y)
  have hnn := mul_nonneg (cliffordNorm_nonneg n x) (cliffordNorm_nonneg n y)
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq hnn] using Real.sqrt_le_sqrt hsq

/-- Triangle inequality for the Euclidean Clifford norm. -/
theorem cliffordNorm_add_le (n : ℕ) (x y : Cl n) :
    euclideanCliffordNorm n (x + y) ≤ euclideanCliffordNorm n x + euclideanCliffordNorm n y := by
  rw [cliffordNorm_eq_regularNorm, cliffordNorm_eq_regularNorm, cliffordNorm_eq_regularNorm]
  exact regularNorm_add_le (realCliffordForm 0 n) (neg_posDef_realCliffordForm n) x y

private theorem cliffordNorm_sum_le {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → Cl n) :
    euclideanCliffordNorm n (∑ i ∈ s, f i) ≤ ∑ i ∈ s, euclideanCliffordNorm n (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.sum_insert his, Finset.sum_insert his]
    exact (cliffordNorm_add_le n _ _).trans (add_le_add_right ih _)

theorem abs_cliffordCoord_le_cliffordNorm (n : ℕ) (A : Finset (Fin n)) (x : Cl n) :
    |cliffordCoord n A x| ≤ euclideanCliffordNorm n x := by
  rw [cliffordCoord_eq_scalarTrace_mul_star, ← cliffordInner_def]
  simpa only [cliffordNorm_euclidBasis, mul_one] using abs_cliffordInner_le n x (euclidBasis n A)

/-- The scalar trace of `x ∈ ℝₙ` is bounded in absolute value by `euclideanCliffordNorm n x`. -/
theorem abs_scalarTrace_le_cliffordNorm (n : ℕ) (x : Cl n) :
    |scalarTrace (realCliffordForm 0 n) x| ≤ euclideanCliffordNorm n x := by
  rw [← cliffordCoord_empty]; exact abs_cliffordCoord_le_cliffordNorm n ∅ x

@[simp, grind =] theorem cliffordNormSq_mul_euclidBasis (n : ℕ) (x : Cl n) (A : Finset (Fin n)) :
    cliffordNormSq n (x * euclidBasis n A) = cliffordNormSq n x := by
  rw [cliffordNormSq_def, cliffordInner_def, star_mul, ← mul_assoc, mul_assoc x,
    euclidBasis_mul_star_self, mul_one, ← cliffordInner_def, ← cliffordNormSq_def]

@[simp, grind =] theorem cliffordNormSq_euclidBasis_mul (n : ℕ) (A : Finset (Fin n)) (x : Cl n) :
    cliffordNormSq n (euclidBasis n A * x) = cliffordNormSq n x := by
  rcases star_euclidBasis_eq_or n A with hs | hs
  · rw [← cliffordNormSq_star, star_mul, hs, cliffordNormSq_mul_euclidBasis, cliffordNormSq_star]
  · rw [← cliffordNormSq_star, star_mul, hs, mul_neg, cliffordNormSq_neg,
      cliffordNormSq_mul_euclidBasis, cliffordNormSq_star]

@[simp, grind =] theorem cliffordNorm_mul_euclidBasis (n : ℕ) (x : Cl n) (A : Finset (Fin n)) :
    euclideanCliffordNorm n (x * euclidBasis n A) = euclideanCliffordNorm n x := by
  rw [cliffordNorm_def, cliffordNormSq_mul_euclidBasis, ← cliffordNorm_def]

@[simp, grind =] theorem cliffordNorm_euclidBasis_mul (n : ℕ) (A : Finset (Fin n)) (x : Cl n) :
    euclideanCliffordNorm n (euclidBasis n A * x) = euclideanCliffordNorm n x := by
  rw [cliffordNorm_def, cliffordNormSq_euclidBasis_mul, ← cliffordNorm_def]

/-- Submultiplicativity of `cliffordNormSq` with dimensional factor `2 ^ n`. -/
theorem cliffordNormSq_mul_le (n : ℕ) (x y : Cl n) :
    cliffordNormSq n (x * y) ≤ (2 : ℝ) ^ n * cliffordNormSq n x * cliffordNormSq n y := by
  have hsum : x * y = ∑ B : Finset (Fin n), cliffordCoord n B y • (x * euclidBasis n B) := by
    conv_lhs => rw [eq_sum_cliffordCoord_smul_euclidBasis n y]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun B _ ↦ mul_smul_comm _ _ _
  have htri : euclideanCliffordNorm n (x * y) ≤
      ∑ B : Finset (Fin n), |cliffordCoord n B y| * euclideanCliffordNorm n x := by
    rw [hsum]; refine (cliffordNorm_sum_le n _ _).trans (le_of_eq (Finset.sum_congr rfl fun B _ ↦
      by rw [cliffordNorm_smul, cliffordNorm_mul_euclidBasis]))
  have hcs : (∑ B : Finset (Fin n), |cliffordCoord n B y|) ^ 2 ≤
      (2 : ℝ) ^ n * cliffordNormSq n y := by
    simpa [cliffordNormSq_eq_sum] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Finset (Fin n)))
        (fun _ ↦ (1 : ℝ)) (fun B ↦ |cliffordCoord n B y|)
  calc cliffordNormSq n (x * y) = (euclideanCliffordNorm n (x * y)) ^ 2 :=
          (cliffordNorm_sq n _).symm
    _ ≤ (∑ B : Finset (Fin n), |cliffordCoord n B y| * euclideanCliffordNorm n x) ^ 2 :=
        pow_le_pow_left₀ (cliffordNorm_nonneg n _) htri 2
    _ = (∑ B : Finset (Fin n), |cliffordCoord n B y|) ^ 2 * cliffordNormSq n x := by
        rw [← Finset.sum_mul, mul_pow, cliffordNorm_sq]
    _ ≤ ((2 : ℝ) ^ n * cliffordNormSq n y) * cliffordNormSq n x :=
        mul_le_mul_of_nonneg_right hcs (cliffordNormSq_nonneg n x)
    _ = (2 : ℝ) ^ n * cliffordNormSq n x * cliffordNormSq n y := by ring

/-- Submultiplicativity of `euclideanCliffordNorm` with dimensional factor `2 ^ (n / 2)`. -/
theorem cliffordNorm_mul_le (n : ℕ) (x y : Cl n) :
    euclideanCliffordNorm n (x * y) ≤
      (2 : ℝ) ^ ((n : ℝ) / 2) * euclideanCliffordNorm n x * euclideanCliffordNorm n y := by
  calc euclideanCliffordNorm n (x * y) = √(cliffordNormSq n (x * y)) := by rw [cliffordNorm_def]
    _ ≤ √((2 : ℝ) ^ n * cliffordNormSq n x * cliffordNormSq n y) :=
        Real.sqrt_le_sqrt (cliffordNormSq_mul_le n x y)
    _ = √((2 : ℝ) ^ n) * √(cliffordNormSq n x) * √(cliffordNormSq n y) := by
        rw [Real.sqrt_mul (mul_nonneg (by positivity) (cliffordNormSq_nonneg n x)),
          Real.sqrt_mul (by positivity)]
    _ = (2 : ℝ) ^ ((n : ℝ) / 2) * euclideanCliffordNorm n x * euclideanCliffordNorm n y := by
        rw [sqrt_two_pow, ← cliffordNorm_def, ← cliffordNorm_def]

private theorem paravector_mul_star_self (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    paravector n v * star (paravector n v) = algebraMap ℝ _ (‖v‖ ^ 2) := by
  let w : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ v i.succ)
  have hw : ∑ i : Fin n, v i.succ • euclidVec n (EuclideanSpace.single i 1) = euclidVec n w := by
    rw [euclidVec_eq_sum n w]; rfl
  rw [star_paravector, paravector_def, hw]
  have hexp : (algebraMap ℝ (Cl n) (v 0) + euclidVec n w) *
        (algebraMap ℝ _ (v 0) - euclidVec n w) =
      algebraMap ℝ _ (v 0 * v 0) - euclidVec n w * euclidVec n w := by
    rw [mul_sub, add_mul, add_mul, map_mul, Algebra.commutes (v 0) (euclidVec n w)]; abel
  rw [hexp, euclidVec_mul_self, map_neg, sub_neg_eq_add, ← map_add]; congr 1
  rw [EuclideanSpace.real_norm_sq_eq v, Fin.sum_univ_succ, EuclideanSpace.real_norm_sq_eq w, sq]
  rfl

@[simp, grind =] theorem cliffordNormSq_paravector (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    cliffordNormSq n (paravector n v) = ‖v‖ ^ 2 := by
  rw [cliffordNormSq_def, cliffordInner_def, paravector_mul_star_self, scalarTrace_algebraMap]

@[simp, grind =] theorem cliffordNorm_paravector (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    euclideanCliffordNorm n (paravector n v) = ‖v‖ := by
  rw [cliffordNorm_def, cliffordNormSq_paravector, Real.sqrt_sq (norm_nonneg v)]

/-- Exact multiplicativity of `cliffordNormSq` under right multiplication by a paravector. -/
theorem cliffordNormSq_mul_paravector (n : ℕ) (x : Cl n) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    cliffordNormSq n (x * paravector n v) = cliffordNormSq n x * ‖v‖ ^ 2 := by
  rw [cliffordNormSq_def, cliffordInner_def, star_mul, ← mul_assoc, mul_assoc x,
    paravector_mul_star_self, ← Algebra.commutes, ← Algebra.smul_def, smul_mul_assoc, map_smul,
    smul_eq_mul, mul_comm, ← cliffordInner_def, ← cliffordNormSq_def]

/-- Exact multiplicativity of `cliffordNormSq` under left multiplication by a paravector. -/
theorem cliffordNormSq_paravector_mul (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1))) (x : Cl n) :
    cliffordNormSq n (paravector n v * x) = ‖v‖ ^ 2 * cliffordNormSq n x := by
  let v' : EuclideanSpace ℝ (Fin (n + 1)) :=
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (Fin.cases (v 0) (fun i ↦ -(v i.succ)))
  have hstar : star (paravector n v) = paravector n v' := by
    rw [star_paravector, paravector_def, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ (neg_smul (v i.succ) _).symm)
  have hnorm : ‖v'‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ,
      Fin.sum_univ_succ]
    exact congrArg (fun s ↦ _ + s) (Finset.sum_congr rfl fun i _ ↦ neg_sq (v i.succ))
  rw [← cliffordNormSq_star, star_mul, hstar, cliffordNormSq_mul_paravector, hnorm,
    cliffordNormSq_star, mul_comm]

theorem cliffordNorm_mul_paravector (n : ℕ) (x : Cl n) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    euclideanCliffordNorm n (x * paravector n v) = euclideanCliffordNorm n x * ‖v‖ := by
  rw [cliffordNorm_def, cliffordNormSq_mul_paravector, Real.sqrt_mul (cliffordNormSq_nonneg n x),
    Real.sqrt_sq (norm_nonneg v), ← cliffordNorm_def]

theorem cliffordNorm_paravector_mul (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 1))) (x : Cl n) :
    euclideanCliffordNorm n (paravector n v * x) = ‖v‖ * euclideanCliffordNorm n x := by
  rw [cliffordNorm_def, cliffordNormSq_paravector_mul, Real.sqrt_mul (sq_nonneg ‖v‖),
    Real.sqrt_sq (norm_nonneg v), ← cliffordNorm_def]

@[fun_prop] theorem continuous_cliffordInner (n : ℕ) :
    Continuous fun p : Cl n × Cl n ↦ cliffordInner n p.1 p.2 := by
  have hEq : (fun p : Cl n × Cl n ↦ cliffordInner n p.1 p.2) =
      fun p ↦ ∑ A : Finset (Fin n), cliffordCoordL n A p.1 * cliffordCoordL n A p.2 := by
    ext p; exact cliffordInner_eq_sum n p.1 p.2
  rw [hEq]; fun_prop

@[fun_prop] theorem continuous_cliffordNormSq (n : ℕ) : Continuous (cliffordNormSq n) :=
  (continuous_cliffordInner n).comp (continuous_id.prodMk continuous_id)

@[fun_prop] theorem continuous_euclideanCliffordNorm (n : ℕ) : Continuous (euclideanCliffordNorm n)
    :=
  Real.continuous_sqrt.comp (continuous_cliffordNormSq n)

@[fun_prop] theorem measurable_cliffordNorm (n : ℕ) [MeasurableSpace (Cl n)]
    [OpensMeasurableSpace (Cl n)] : Measurable (euclideanCliffordNorm n) :=
  (continuous_euclideanCliffordNorm n).measurable

/-- Copy of `ℝₙ` equipped with `cliffordInner n` and `euclideanCliffordNorm n` (analogous to
`WithLp`),
avoiding typeclass conflict with TauCeti's left-regular operator norm on `ℝₙ`. -/
@[ext] structure CliffordEuclidean (n : ℕ) where
  /-- Wraps an element of `ℝₙ` in `CliffordEuclidean n`. -/ ofClifford ::
  /-- Extracts the underlying element of `ℝₙ` from `CliffordEuclidean n`. -/ toClifford : Cl n

namespace CliffordEuclidean
@[simp] theorem toClifford_ofClifford (n : ℕ) (x : Cl n) :
    (ofClifford x : CliffordEuclidean n).toClifford = x := by rfl

@[simp] theorem ofClifford_toClifford (n : ℕ) (x : CliffordEuclidean n) :
    ofClifford x.toClifford = x := by rfl

/-- `CliffordEuclidean n` is nontrivial for every `n`. -/
instance instNontrivial (n : ℕ) : Nontrivial (CliffordEuclidean n) :=
  ⟨⟨ofClifford 0, ofClifford 1, fun h ↦ zero_ne_one (congrArg toClifford h)⟩⟩

/-- Additive abelian group instance on `CliffordEuclidean n` inherited from `ℝₙ`. -/
instance instAddCommGroup (n : ℕ) : AddCommGroup (CliffordEuclidean n) where
  zero := ofClifford 0; add x y := ofClifford (x.toClifford + y.toClifford)
  neg x := ofClifford (-x.toClifford); sub x y := ofClifford (x.toClifford - y.toClifford)
  nsmul m x := ofClifford (m • x.toClifford); zsmul z x := ofClifford (z • x.toClifford)
  add_assoc x y z := CliffordEuclidean.ext (add_assoc x.toClifford y.toClifford z.toClifford)
  zero_add x := CliffordEuclidean.ext (zero_add x.toClifford)
  add_zero x := CliffordEuclidean.ext (add_zero x.toClifford)
  add_comm x y := CliffordEuclidean.ext (add_comm x.toClifford y.toClifford)
  sub_eq_add_neg x y := CliffordEuclidean.ext (sub_eq_add_neg x.toClifford y.toClifford)
  nsmul_zero x := CliffordEuclidean.ext (zero_smul ℕ x.toClifford)
  nsmul_succ m x := CliffordEuclidean.ext (succ_nsmul x.toClifford m)
  zsmul_zero' x := CliffordEuclidean.ext (zero_smul ℤ x.toClifford)
  zsmul_succ' m x := CliffordEuclidean.ext (SubNegMonoid.zsmul_succ' m x.toClifford)
  zsmul_neg' m x := CliffordEuclidean.ext (SubNegMonoid.zsmul_neg' m x.toClifford)
  neg_add_cancel x := CliffordEuclidean.ext (neg_add_cancel x.toClifford)

/-- Real vector-space instance on `CliffordEuclidean n`. -/
instance instModuleReal (n : ℕ) : Module ℝ (CliffordEuclidean n) where
  smul r x := ofClifford (r • x.toClifford)
  one_smul x := CliffordEuclidean.ext (one_smul ℝ x.toClifford)
  mul_smul r s x := CliffordEuclidean.ext (mul_smul r s x.toClifford)
  smul_zero r := CliffordEuclidean.ext (smul_zero r)
  smul_add r x y := CliffordEuclidean.ext (smul_add r x.toClifford y.toClifford)
  add_smul r s x := CliffordEuclidean.ext (add_smul r s x.toClifford)
  zero_smul x := CliffordEuclidean.ext (zero_smul ℝ x.toClifford)

@[simp, grind =] theorem toClifford_zero (n : ℕ) : (0 : CliffordEuclidean n).toClifford = 0 := by
  rfl

@[simp] theorem ofClifford_zero (n : ℕ) : (ofClifford 0 : CliffordEuclidean n) = 0 := by rfl

@[simp, grind =] theorem toClifford_add (n : ℕ) (x y : CliffordEuclidean n) :
    (x + y).toClifford = x.toClifford + y.toClifford := by rfl

@[simp] theorem ofClifford_add (n : ℕ) (x y : Cl n) :
    (ofClifford (x + y) : CliffordEuclidean n) = ofClifford x + ofClifford y := by rfl

@[simp, grind =] theorem toClifford_neg (n : ℕ) (x : CliffordEuclidean n) :
    (-x).toClifford = -x.toClifford := by rfl

@[simp] theorem ofClifford_neg (n : ℕ) (x : Cl n) :
    (ofClifford (-x) : CliffordEuclidean n) = -ofClifford x := by rfl

@[simp, grind =] theorem toClifford_sub (n : ℕ) (x y : CliffordEuclidean n) :
    (x - y).toClifford = x.toClifford - y.toClifford := by rfl

@[simp] theorem ofClifford_sub (n : ℕ) (x y : Cl n) :
    (ofClifford (x - y) : CliffordEuclidean n) = ofClifford x - ofClifford y := by rfl

@[simp, grind =] theorem toClifford_smul (n : ℕ) (r : ℝ) (x : CliffordEuclidean n) :
    (r • x).toClifford = r • x.toClifford := by rfl

@[simp] theorem ofClifford_smul (n : ℕ) (r : ℝ) (x : Cl n) :
    (ofClifford (r • x) : CliffordEuclidean n) = r • ofClifford x := by rfl

/-- Real-linear isomorphism between `CliffordEuclidean n` and `ℝₙ`. -/
def equivClifford (n : ℕ) : CliffordEuclidean n ≃ₗ[ℝ] Cl n where
  toFun := toClifford; invFun := ofClifford; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem equivClifford_apply (n : ℕ) (x : CliffordEuclidean n) :
    equivClifford n x = x.toClifford := by rfl

@[simp, grind =] theorem equivClifford_symm_apply (n : ℕ) (x : Cl n) :
    (equivClifford n).symm x = ofClifford x := by rfl

/-- Inner-product core on `CliffordEuclidean n` defined by `cliffordInner n`. -/
@[instance_reducible] def innerCore (n : ℕ) : InnerProductSpace.Core ℝ (CliffordEuclidean n) where
  inner x y := cliffordInner n x.toClifford y.toClifford
  conj_inner_symm x y := by simp [cliffordInner_symm]
  re_inner_nonneg x := cliffordNormSq_nonneg n x.toClifford
  add_left x y z := cliffordInner_add_left n x.toClifford y.toClifford z.toClifford
  smul_left x y r := by simp [cliffordInner_smul_left]
  definite x hx := CliffordEuclidean.ext ((cliffordNormSq_eq_zero_iff n x.toClifford).mp hx)

/-- Euclidean normed-group instance on `CliffordEuclidean n`. -/
instance instNormedAddCommGroup (n : ℕ) : NormedAddCommGroup (CliffordEuclidean n) :=
  (innerCore n).toNormedAddCommGroup

/-- Real inner-product-space instance on `CliffordEuclidean n`. -/
instance instInnerProductSpace (n : ℕ) : InnerProductSpace ℝ (CliffordEuclidean n) :=
  InnerProductSpace.ofCore (innerCore n).toCore

@[simp, grind =] theorem inner_eq (n : ℕ) (x y : CliffordEuclidean n) :
    ⟪x, y⟫ = cliffordInner n x.toClifford y.toClifford := by rfl

@[simp, grind =] theorem norm_eq (n : ℕ) (x : CliffordEuclidean n) :
    ‖x‖ = euclideanCliffordNorm n x.toClifford := by rfl

/-- `CliffordEuclidean n` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensional (n : ℕ) : FiniteDimensional ℝ (CliffordEuclidean n) :=
  Module.Finite.equiv (equivClifford n).symm

/-- `CliffordEuclidean n` is complete under its Euclidean norm. -/
instance instCompleteSpace (n : ℕ) : CompleteSpace (CliffordEuclidean n) :=
  FiniteDimensional.completeSpace ℝ (CliffordEuclidean n)

/-- Continuous real-linear isomorphism between `CliffordEuclidean n` and `ℝₙ`. -/
def equivCliffordL (n : ℕ) : CliffordEuclidean n ≃L[ℝ] Cl n :=
  (equivClifford n).toContinuousLinearEquiv

@[simp, grind =] theorem equivCliffordL_apply (n : ℕ) (x : CliffordEuclidean n) :
    equivCliffordL n x = x.toClifford := by rfl

@[simp, grind =] theorem equivCliffordL_symm_apply (n : ℕ) (x : Cl n) :
    (equivCliffordL n).symm x = ofClifford x := by rfl

/-- Right `ℝₙ`-module structure on `CliffordEuclidean n` via right Clifford multiplication. -/
instance instModuleMulOpposite (n : ℕ) : Module (Cl n)ᵐᵒᵖ (CliffordEuclidean n) where
  smul a x := ofClifford (x.toClifford * a.unop)
  one_smul x := CliffordEuclidean.ext (mul_one x.toClifford)
  mul_smul a b x := CliffordEuclidean.ext (mul_assoc x.toClifford b.unop a.unop).symm
  smul_zero a := CliffordEuclidean.ext (zero_mul a.unop)
  smul_add a x y := CliffordEuclidean.ext (add_mul x.toClifford y.toClifford a.unop)
  add_smul a b x := CliffordEuclidean.ext (mul_add x.toClifford a.unop b.unop)
  zero_smul x := CliffordEuclidean.ext (mul_zero x.toClifford)

@[simp, grind =] theorem toClifford_op_smul (n : ℕ) (a : Cl n) (x : CliffordEuclidean n) :
    (MulOpposite.op a • x).toClifford = x.toClifford * a := by rfl

@[simp] theorem op_smul_ofClifford (n : ℕ) (a x : Cl n) :
    MulOpposite.op a • (ofClifford x : CliffordEuclidean n) = ofClifford (x * a) := by rfl

/-- Canonical Borel measurable space on `CliffordEuclidean n`. -/
instance instMeasurableSpace (n : ℕ) : MeasurableSpace (CliffordEuclidean n) :=
  borel (CliffordEuclidean n)

/-- `CliffordEuclidean n` is a `BorelSpace`. -/
instance instBorelSpace (n : ℕ) : BorelSpace (CliffordEuclidean n) := ⟨rfl⟩
end CliffordEuclidean

/-- Equivalence of `euclideanCliffordNorm n` and TauCeti's left-regular operator norm `‖·‖` on `ℝₙ`.
-/
theorem exists_cliffordNorm_equiv_norm (n : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ x : Cl n, c₁ * ‖x‖ ≤ euclideanCliffordNorm n x ∧ euclideanCliffordNorm n x ≤ c₂ * ‖x‖ := by
  let f := (CliffordEuclidean.equivCliffordL n).toContinuousLinearMap
  let g := (CliffordEuclidean.equivCliffordL n).symm.toContinuousLinearMap
  have hf : 0 < ‖f‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg f) zero_lt_one
  have hg : 0 < ‖g‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg g) zero_lt_one
  refine ⟨(‖f‖ + 1)⁻¹, ‖g‖ + 1, inv_pos.mpr hf, hg, fun x ↦ ⟨(inv_mul_le_iff₀ hf).mpr ?_, ?_⟩⟩
  · calc ‖x‖ = ‖f (g x)‖ := by simp [f, g]
      _ ≤ ‖f‖ * euclideanCliffordNorm n x := by simpa [g] using f.le_opNorm (g x)
      _ ≤ (‖f‖ + 1) * euclideanCliffordNorm n x :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (cliffordNorm_nonneg n x)
  · calc euclideanCliffordNorm n x = ‖g x‖ := by simp [g]
      _ ≤ ‖g‖ * ‖x‖ := g.le_opNorm x
      _ ≤ (‖g‖ + 1) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg x)
end CliffordInnerNorm

section RightHilbertModule
/-- Compatibility mixin for a real inner product space `H` equipped with a right `ℝₙ`-module action:
real scalars act consistently, and right Clifford multiplication is adjoint via `star`. -/
class RightCliffordInner (n : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Module (Cl n)ᵐᵒᵖ H] : Prop where
  /-- Embedded real scalars act on the right as standard real scalar multiplication. -/
  op_algebraMap_smul (r : ℝ) (f : H) : MulOpposite.op (algebraMap ℝ (Cl n) r) • f = r • f
  /-- Right multiplication by `a ∈ ℝₙ` has adjoint given by right multiplication by `star a`. -/
  inner_op_smul_right (f g : H) (a : Cl n) :
    ⟪f, MulOpposite.op a • g⟫ = ⟪MulOpposite.op (star a) • f, g⟫

/-- Canonical `RightCliffordInner` instance on `CliffordEuclidean n`. -/
instance instRightCliffordInnerCliffordEuclidean (n : ℕ) :
    RightCliffordInner n (CliffordEuclidean n) where
  op_algebraMap_smul r f := CliffordEuclidean.ext <| by
    change f.toClifford * algebraMap ℝ _ r = r • f.toClifford
    rw [← Algebra.commutes, Algebra.smul_def]
  inner_op_smul_right f g a := by
    simpa only [CliffordEuclidean.inner_eq, CliffordEuclidean.toClifford_op_smul, star_star] using
      cliffordInner_mul_star_right n (star a) f.toClifford g.toClifford

/-- Non-tautology witness: on `CliffordEuclidean 1`, omitting `star` breaks right-adjointness. -/
theorem exists_not_rightCliffordInner_unstarred :
    ∃ (f g : CliffordEuclidean 1) (a : Cl 1),
      ⟪f, MulOpposite.op a • g⟫ ≠ ⟪MulOpposite.op a • f, g⟫ := by
  let e₀ := euclidBasis 1 {(0 : Fin 1)}
  refine ⟨CliffordEuclidean.ofClifford 1, CliffordEuclidean.ofClifford e₀, e₀, ?_⟩
  have he₀_sq : e₀ * e₀ = -1 := by dsimp [e₀]; rw [euclidBasis_singleton, euclidVec_single_mul_self]
  have hs_e₀ : star e₀ = -e₀ := by dsimp [e₀]; rw [euclidBasis_singleton, euclidVec_single, star_ι]
  have hlhs : ⟪CliffordEuclidean.ofClifford (1 : Cl 1),
      MulOpposite.op e₀ • CliffordEuclidean.ofClifford e₀⟫ = -1 := by
    change scalarTrace (realCliffordForm 0 1) (1 * star (e₀ * e₀)) = -1
    rw [he₀_sq, one_mul, star_neg, star_one, map_neg, scalarTrace_one]
  have hrhs : ⟪MulOpposite.op e₀ • CliffordEuclidean.ofClifford 1,
      CliffordEuclidean.ofClifford e₀⟫ = 1 := by
    change scalarTrace (realCliffordForm 0 1) ((1 * e₀) * star e₀) = 1
    rw [one_mul, hs_e₀, mul_neg, he₀_sq, neg_neg, scalarTrace_one]
  rw [hlhs, hrhs]; norm_num

/-- The `ℝₙ`-valued inner product `⟪f, g⟫_{ℝₙ} = ∑_A ⟪f, g · star e_A⟫_ℝ • e_A` on a right
Hilbert `ℝₙ`-module `H`, linear in the right argument. -/
def clInner (n : ℕ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Module (Cl n)ᵐᵒᵖ H]
    (f g : H) : Cl n :=
  ∑ A : Finset (Fin n), ⟪f, MulOpposite.op (star (euclidBasis n A)) • g⟫ • euclidBasis n A

theorem clInner_def {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Module (Cl n)ᵐᵒᵖ H] (f g : H) : clInner n f g =
      ∑ A : Finset (Fin n), ⟪f, MulOpposite.op (star (euclidBasis n A)) • g⟫ • euclidBasis n A := by
  rfl

@[simp, grind =] theorem cliffordCoord_clInner {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Module (Cl n)ᵐᵒᵖ H] (f g : H) (A : Finset (Fin n)) :
    cliffordCoord n A (clInner n f g) = ⟪f, MulOpposite.op (star (euclidBasis n A)) • g⟫ := by
  rw [clInner_def, map_sum, Finset.sum_eq_single A]
  · simp
  · intro B _ hBA; rw [map_smul, cliffordCoord_euclidBasis, ite_eq_right hBA, smul_eq_mul, mul_zero]
  · intro hA; exact absurd (Finset.mem_univ A) hA

@[simp, grind =] theorem clInner_zero_left {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Module (Cl n)ᵐᵒᵖ H] (g : H) : clInner n 0 g = 0 := by
  simp [clInner_def]

@[simp, grind =] theorem clInner_zero_right {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Module (Cl n)ᵐᵒᵖ H] (f : H) : clInner n f 0 = 0 := by
  simp [clInner_def]

theorem clInner_add_left {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Module (Cl n)ᵐᵒᵖ H] (f₁ f₂ g : H) :
    clInner n (f₁ + f₂) g = clInner n f₁ g + clInner n f₂ g := by
  simp only [clInner_def, inner_add_left, add_smul, Finset.sum_add_distrib]

theorem clInner_add_right {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Module (Cl n)ᵐᵒᵖ H] (f g₁ g₂ : H) :
    clInner n f (g₁ + g₂) = clInner n f g₁ + clInner n f g₂ := by
  simp only [clInner_def, smul_add, inner_add_right, add_smul, Finset.sum_add_distrib]

theorem clInner_smul_left {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Module (Cl n)ᵐᵒᵖ H] (r : ℝ) (f g : H) : clInner n (r • f) g = r • clInner n f g := by
  simp only [clInner_def, inner_smul_left, starRingEnd_apply, star_trivial, Finset.smul_sum,
    smul_smul]

private theorem eq_of_forall_scalarTrace_mul_eq {n : ℕ} {x y : Cl n}
    (h : ∀ b, scalarTrace (realCliffordForm 0 n) (x * b) =
      scalarTrace (realCliffordForm 0 n) (y * b)) : x = y := by
  rw [eq_sum_cliffordCoord_smul_euclidBasis n x, eq_sum_cliffordCoord_smul_euclidBasis n y]
  exact Finset.sum_congr rfl fun A _ ↦ by
    rw [cliffordCoord_eq_scalarTrace_mul_star, cliffordCoord_eq_scalarTrace_mul_star, h]

private theorem op_finset_sum {ι R : Type*} [AddCommMonoid R] (s : Finset ι) (f : ι → R) :
    MulOpposite.op (∑ i ∈ s, f i) = ∑ i ∈ s, MulOpposite.op (f i) :=
  map_sum (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ) f s

section GeneralHilbertModule
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [Module (Cl n)ᵐᵒᵖ H] [RightCliffordInner n H]

theorem op_algebraMap_smul (r : ℝ) (f : H) :
    MulOpposite.op (algebraMap ℝ (Cl n) r) • f = r • f := RightCliffordInner.op_algebraMap_smul r f

theorem inner_op_smul_right (f g : H) (a : Cl n) :
    ⟪f, MulOpposite.op a • g⟫ = ⟪MulOpposite.op (star a) • f, g⟫ :=
  RightCliffordInner.inner_op_smul_right f g a

theorem inner_op_smul_left (f g : H) (a : Cl n) :
    ⟪MulOpposite.op a • f, g⟫ = ⟪f, MulOpposite.op (star a) • g⟫ := by
  rw [inner_op_smul_right, star_star]

theorem op_real_smul (r : ℝ) (a : Cl n) (f : H) :
    MulOpposite.op (r • a) • f = r • (MulOpposite.op a • f) := by
  have ha : r • a = a * algebraMap ℝ _ r := by rw [Algebra.smul_def, Algebra.commutes]
  rw [ha, MulOpposite.op_mul, mul_smul, op_algebraMap_smul]

/-- Fundamental duality `τ(clInner n f g * b) = ⟪f, g · b⟫_ℝ` for all `b ∈ ℝₙ`. -/
theorem scalarTrace_clInner_mul (f g : H) (b : Cl n) :
    scalarTrace (realCliffordForm 0 n) (clInner n f g * b) = ⟪f, MulOpposite.op b • g⟫ := by
  have hb : b = ∑ A : Finset (Fin n), cliffordCoord n A (star b) • star (euclidBasis n A) := by
    conv_lhs => rw [← star_star b, eq_sum_cliffordCoord_smul_euclidBasis n (star b)]
    rw [star_sum]; exact Finset.sum_congr rfl fun A _ ↦ star_smul _ _
  have hlhs : scalarTrace (realCliffordForm 0 n) (clInner n f g * b) =
      cliffordInner n (clInner n f g) (star b) := by rw [cliffordInner_def, star_star]
  rw [hlhs, cliffordInner_eq_sum]; conv_rhs => rw [hb]
  have hop : MulOpposite.op
        (∑ A : Finset (Fin n), cliffordCoord n A (star b) • star (euclidBasis n A)) • g =
      ∑ A : Finset (Fin n),
        cliffordCoord n A (star b) • (MulOpposite.op (star (euclidBasis n A)) • g) := by
    rw [op_finset_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun A _ ↦ op_real_smul (n := n) _ _ _
  rw [hop, inner_sum]
  exact Finset.sum_congr rfl fun A _ ↦ by rw [cliffordCoord_clInner, inner_smul_right, mul_comm]

@[simp, grind =] theorem scalarTrace_clInner_self (f : H) :
    scalarTrace (realCliffordForm 0 n) (clInner n f f) = ‖f‖ ^ 2 := by
  simpa only [mul_one, MulOpposite.op_one, one_smul, real_inner_self_eq_norm_sq] using
    scalarTrace_clInner_mul f f 1

theorem clInner_smul_right (r : ℝ) (f g : H) : clInner n f (r • g) = r • clInner n f g := by
  refine eq_of_forall_scalarTrace_mul_eq fun b ↦ ?_
  rw [scalarTrace_clInner_mul, smul_mul_assoc, map_smul, scalarTrace_clInner_mul, smul_eq_mul,
    ← inner_smul_right]; congr 1
  rw [← op_algebraMap_smul (n := n) r g, ← mul_smul, ← MulOpposite.op_mul, Algebra.commutes,
    MulOpposite.op_mul, mul_smul, op_algebraMap_smul (n := n)]

/-- Right `ℝₙ`-linearity of `clInner`: `clInner n f (g · a) = clInner n f g * a`. -/
theorem clInner_op_smul_right (f g : H) (a : Cl n) :
    clInner n f (MulOpposite.op a • g) = clInner n f g * a := by
  refine eq_of_forall_scalarTrace_mul_eq fun b ↦ ?_
  rw [scalarTrace_clInner_mul, mul_assoc, scalarTrace_clInner_mul, ← mul_smul, ← MulOpposite.op_mul]

/-- Conjugate-symmetry of `clInner`: `clInner n f g = star (clInner n g f)`. -/
theorem clInner_symm (f g : H) : clInner n f g = star (clInner n g f) := by
  refine eq_of_forall_scalarTrace_mul_eq fun b ↦ ?_
  have hs : ∀ z : Cl n, scalarTrace (realCliffordForm 0 n) (star z) =
      scalarTrace (realCliffordForm 0 n) z :=
    fun z ↦ by rw [star_def, scalarTrace_reverse, scalarTrace_involute]
  have htrace : scalarTrace (realCliffordForm 0 n) (star (clInner n g f) * b) =
      scalarTrace (realCliffordForm 0 n) (clInner n g f * star b) := by
    rw [← hs (star (clInner n g f) * b), star_mul, star_star, scalarTrace_mul_comm]
  rw [scalarTrace_clInner_mul, htrace, scalarTrace_clInner_mul, real_inner_comm,
    inner_op_smul_left (n := n)]

theorem clInner_op_smul_left (f g : H) (a : Cl n) :
    clInner n (MulOpposite.op a • f) g = star a * clInner n f g := by
  rw [clInner_symm, clInner_op_smul_right, star_mul, ← clInner_symm]

@[simp, grind =] theorem norm_op_euclidBasis_smul (f : H) (A : Finset (Fin n)) :
    ‖MulOpposite.op (euclidBasis n A) • f‖ = ‖f‖ := by
  have hsq : ‖MulOpposite.op (euclidBasis n A) • f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_op_smul_right (n := n), ← mul_smul,
      ← MulOpposite.op_mul, euclidBasis_mul_star_self, MulOpposite.op_one, one_smul,
      real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (MulOpposite.op (euclidBasis n A) • f), norm_nonneg f]

@[simp, grind =] theorem norm_op_star_euclidBasis_smul (f : H) (A : Finset (Fin n)) :
    ‖star (MulOpposite.op (euclidBasis n A)) • f‖ = ‖f‖ := by
  have hsq : ‖MulOpposite.op (star (euclidBasis n A)) • f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_op_smul_right (n := n), star_star, ← mul_smul,
      ← MulOpposite.op_mul, euclidBasis_star_mul_self, MulOpposite.op_one, one_smul,
      real_inner_self_eq_norm_sq]
  rw [← MulOpposite.op_star]
  nlinarith [norm_nonneg (MulOpposite.op (star (euclidBasis n A)) • f), norm_nonneg f]

/-- Boundedness `‖f · a‖ ≤ 2 ^ (n / 2 : ℝ) * euclideanCliffordNorm n a * ‖f‖` on any
`RightCliffordInner`
module. -/
theorem norm_op_smul_le (f : H) (a : Cl n) :
    ‖MulOpposite.op a • f‖ ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * euclideanCliffordNorm n a * ‖f‖ := by
  have ha : MulOpposite.op a • f =
      ∑ A : Finset (Fin n), cliffordCoord n A a • (MulOpposite.op (euclidBasis n A) • f) := by
    conv_lhs => rw [eq_sum_cliffordCoord_smul_euclidBasis n a]
    rw [op_finset_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun A _ ↦ op_real_smul (n := n) _ _ _
  have htri : ‖MulOpposite.op a • f‖ ≤ (∑ A : Finset (Fin n), |cliffordCoord n A a|) * ‖f‖ := by
    rw [ha, Finset.sum_mul]; refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl
      fun A _ ↦ by rw [norm_smul, Real.norm_eq_abs, norm_op_euclidBasis_smul]))
  have hcs_sq : (∑ A : Finset (Fin n), |cliffordCoord n A a|) ^ 2 ≤
      ((2 : ℝ) ^ ((n : ℝ) / 2) * euclideanCliffordNorm n a) ^ 2 := by
    rw [mul_pow, ← sqrt_two_pow, Real.sq_sqrt (by positivity), cliffordNorm_sq]
    simpa [cliffordNormSq_eq_sum] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Finset (Fin n)))
        (fun _ ↦ (1 : ℝ)) (fun A ↦ |cliffordCoord n A a|)
  have hnn := mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2))
    (cliffordNorm_nonneg n a)
  have hcs := Real.sqrt_le_sqrt hcs_sq
  rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), Real.sqrt_sq hnn] at hcs
  exact htri.trans (mul_le_mul_of_nonneg_right hcs (norm_nonneg f))

/-- Clifford Cauchy–Schwarz inequality with dimensional factor `2 ^ (n / 2)`. -/
theorem cliffordNorm_clInner_le (f g : H) :
    euclideanCliffordNorm n (clInner n f g) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * ‖f‖ * ‖g‖ := by
  have hsq : cliffordNormSq n (clInner n f g) ≤ (2 : ℝ) ^ n * ‖f‖ ^ 2 * ‖g‖ ^ 2 := by
    rw [cliffordNormSq_eq_sum]
    calc ∑ A : Finset (Fin n), (cliffordCoord n A (clInner n f g)) ^ 2
        ≤ ∑ _A : Finset (Fin n), ‖f‖ ^ 2 * ‖g‖ ^ 2 := Finset.sum_le_sum fun A _ ↦ by
          rw [cliffordCoord_clInner, MulOpposite.op_star]
          have hcs := abs_real_inner_le_norm f (star (MulOpposite.op (euclidBasis n A)) • g)
          rw [norm_op_star_euclidBasis_smul] at hcs
          simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
      _ = (2 : ℝ) ^ n * ‖f‖ ^ 2 * ‖g‖ ^ 2 := by simp [mul_assoc]
  calc euclideanCliffordNorm n (clInner n f g) = √(cliffordNormSq n (clInner n f g)) := by
        rw [cliffordNorm_def]
    _ ≤ √((2 : ℝ) ^ n * ‖f‖ ^ 2 * ‖g‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √((2 : ℝ) ^ n) * √(‖f‖ ^ 2) * √(‖g‖ ^ 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    _ = (2 : ℝ) ^ ((n : ℝ) / 2) * ‖f‖ * ‖g‖ := by
        rw [sqrt_two_pow, Real.sqrt_sq (norm_nonneg f), Real.sqrt_sq (norm_nonneg g)]

/-- Clifford Cauchy–Schwarz inequality with integer power factor `2 ^ n`. -/
theorem cliffordNorm_clInner_le_two_pow (f g : H) :
    euclideanCliffordNorm n (clInner n f g) ≤ (2 : ℝ) ^ n * ‖f‖ * ‖g‖ := by
  have hpow : (2 : ℝ) ^ ((n : ℝ) / 2) ≤ (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast (2 : ℝ) n]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  exact (cliffordNorm_clInner_le f g).trans <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (norm_nonneg f)) (norm_nonneg g)
end GeneralHilbertModule

section RieszRepresentation
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [Module (Cl n)ᵐᵒᵖ H] [RightCliffordInner n H]

/-- Explicit Riesz representation with norm bound on a complete right Hilbert `ℝₙ`-module `H`:
every bounded right `ℝₙ`-linear map `T : H →ₗ[ℝ] ℝₙ` with `euclideanCliffordNorm n (T f) ≤ C * ‖f‖`
(`C ≥ 0`)
is represented by a unique `g : H` satisfying `T f = clInner n g f` for all `f` and `‖g‖ ≤ C`. -/
theorem existsUnique_clInner_eq_of_bounded (T : H →ₗ[ℝ] Cl n)
    (hT_op : ∀ (f : H) (a : Cl n), T (MulOpposite.op a • f) = T f * a)
    {C : ℝ} (hC : 0 ≤ C) (hT_bound : ∀ f : H, euclideanCliffordNorm n (T f) ≤ C * ‖f‖) :
    ∃! g : H, (∀ f : H, T f = clInner n g f) ∧ ‖g‖ ≤ C := by
  let φ_lin : H →ₗ[ℝ] ℝ := (scalarTrace (realCliffordForm 0 n)).comp T
  have hφ : ∀ f : H, ‖φ_lin f‖ ≤ C * ‖f‖ := fun f ↦ by
    rw [Real.norm_eq_abs]; exact (abs_scalarTrace_le_cliffordNorm n (T f)).trans (hT_bound f)
  let g : H := (InnerProductSpace.toDual ℝ H).symm (φ_lin.mkContinuous C hφ)
  have hg_in : ∀ f : H, ⟪g, f⟫ = scalarTrace (realCliffordForm 0 n) (T f) := fun f ↦ by
    simp [g, φ_lin]
  have hg_norm : ‖g‖ ≤ C := by
    rw [LinearIsometryEquiv.norm_map]; exact φ_lin.mkContinuous_norm_le hC hφ
  have hg_rep : ∀ f : H, T f = clInner n g f := fun f ↦
    eq_of_forall_scalarTrace_mul_eq fun b ↦ by rw [scalarTrace_clInner_mul, ← hT_op f b, hg_in]
  refine ⟨g, ⟨hg_rep, hg_norm⟩, fun g' ⟨hg'_rep, _⟩ ↦ ext_inner_right ℝ fun f ↦ ?_⟩
  have h1 := congrArg (fun z ↦ scalarTrace (realCliffordForm 0 n) (z * 1)) (hg'_rep f)
  have h2 := congrArg (fun z ↦ scalarTrace (realCliffordForm 0 n) (z * 1)) (hg_rep f)
  rw [scalarTrace_clInner_mul, MulOpposite.op_one, one_smul] at h1 h2; exact h1.symm.trans h2

/-- Clifford Riesz representation theorem (`iff` characterization): for a right `ℝₙ`-linear map
`T : H →ₗ[ℝ] ℝₙ` on a complete right Hilbert `ℝₙ`-module `H`, `T` is bounded in
`euclideanCliffordNorm`
if and only if there exists a unique `g : H` such that `∀ f, T f = clInner n g f`. -/
theorem existsUnique_clInner_eq_iff_bounded (T : H →ₗ[ℝ] Cl n)
    (hT_op : ∀ (f : H) (a : Cl n), T (MulOpposite.op a • f) = T f * a) :
    (∃ C ≥ 0, ∀ f : H, euclideanCliffordNorm n (T f) ≤ C * ‖f‖) ↔
      ∃! g : H, ∀ f : H, T f = clInner n g f := by
  constructor
  · rintro ⟨C, hC, hbound⟩
    obtain ⟨g, ⟨hg, _⟩, _⟩ := existsUnique_clInner_eq_of_bounded T hT_op hC hbound
    refine ⟨g, hg, fun g' hg' ↦ ext_inner_right ℝ fun f ↦ ?_⟩
    have h1 := congrArg (fun z ↦ scalarTrace (realCliffordForm 0 n) (z * 1)) (hg' f)
    have h2 := congrArg (fun z ↦ scalarTrace (realCliffordForm 0 n) (z * 1)) (hg f)
    rw [scalarTrace_clInner_mul, MulOpposite.op_one, one_smul] at h1 h2; exact h1.symm.trans h2
  · rintro ⟨g, hg, _⟩
    refine ⟨(2 : ℝ) ^ ((n : ℝ) / 2) * ‖g‖, mul_nonneg (by positivity) (norm_nonneg g), fun f ↦ ?_⟩
    rw [hg f]; exact cliffordNorm_clInner_le g f
end RieszRepresentation
end RightHilbertModule

section CliffordHahnBanach
/-- **Clifford Hahn–Banach extension theorem** for left `ℝₙ`-modules: if `p` is a real seminorm on
a left `ℝₙ`-module `X` satisfying `p (euclidBasis n A • x) ≤ K * p x` (`0 ≤ K`) for all basis
blades `A`, and `T : Y →ₗ[ℝₙ] ℝₙ` is a left `ℝₙ`-linear functional on a left `ℝₙ`-submodule `Y`
dominated by `euclideanCliffordNorm n (T y) ≤ c * p y` (`0 ≤ c`), then `T` extends to a left
`ℝₙ`-linear
functional `T̃ : X →ₗ[ℝₙ] ℝₙ` with `euclideanCliffordNorm n (T̃ x) ≤ 2 ^ (n / 2 : ℝ) * c * K * p x`.
-/
theorem exists_clifford_hahnBanach_extension {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
    [Module (Cl n) X] [IsScalarTower ℝ (Cl n) X] (Y : Submodule (Cl n) X) (p : Seminorm ℝ X)
    {K c : ℝ} (hK : 0 ≤ K) (hp : ∀ (A : Finset (Fin n)) (x : X), p (euclidBasis n A • x) ≤ K * p x)
    (hc : 0 ≤ c) (T : Y →ₗ[Cl n] Cl n) (hT : ∀ y : Y, euclideanCliffordNorm n (T y) ≤ c * p y) :
    ∃ T_ext : X →ₗ[Cl n] Cl n, (∀ y : Y, T_ext y = T y) ∧
      ∀ x : X, euclideanCliffordNorm n (T_ext x) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * c * K * p x := by
  let YR : Subspace ℝ X := Y.restrictScalars ℝ
  let f₀ : Module.Dual ℝ YR := (scalarTrace (realCliffordForm 0 n)).comp (T.restrictScalars ℝ)
  let q : Seminorm ℝ X := Seminorm.of (fun x ↦ c * p x)
    (fun x y ↦ by
      linarith [map_add_le_add p x y, mul_le_mul_of_nonneg_left (map_add_le_add p x y) hc])
    (fun r x ↦ by rw [map_smul_eq_mul]; ring)
  have hf₀_le : ∀ y : YR, f₀ y ≤ q y := fun y ↦
    (le_abs_self _).trans ((abs_scalarTrace_le_cliffordNorm n (T y)).trans (hT y))
  obtain ⟨g, hg_ext, hg_bound⟩ := Module.Dual.exists_extension_of_le_seminorm_real YR f₀ hf₀_le
  have hstar_le : ∀ (A : Finset (Fin n)) (x : X), p (star (euclidBasis n A) • x) ≤ K * p x :=
    fun A x ↦ by
      rcases star_euclidBasis_eq_or n A with hs | hs
      · rw [hs]; exact hp A x
      · rw [hs, neg_smul, map_neg_eq_map]; exact hp A x
  let T_fun : X → Cl n := fun x ↦
    ∑ A : Finset (Fin n), g (star (euclidBasis n A) • x) • euclidBasis n A
  have hcoord : ∀ (x : X) (A : Finset (Fin n)),
      cliffordCoord n A (T_fun x) = g (star (euclidBasis n A) • x) := fun x A ↦ by
    dsimp [T_fun]; rw [map_sum, Finset.sum_eq_single A]
    · simp
    · intro B _ hBA; rw [map_smul, cliffordCoord_euclidBasis, ite_eq_right hBA, smul_eq_mul,
        mul_zero]
    · intro hA; exact absurd (Finset.mem_univ A) hA
  have hT_trace : ∀ (x : X) (b : Cl n),
      scalarTrace (realCliffordForm 0 n) (b * T_fun x) = g (b • x) := fun x b ↦ by
    have hb : b = ∑ A : Finset (Fin n), cliffordCoord n A (star b) • star (euclidBasis n A) := by
      conv_lhs => rw [← star_star b, eq_sum_cliffordCoord_smul_euclidBasis n (star b)]
      rw [star_sum]; exact Finset.sum_congr rfl fun A _ ↦ star_smul _ _
    have hlhs : scalarTrace (realCliffordForm 0 n) (b * T_fun x) =
        cliffordInner n (T_fun x) (star b) := by
      rw [scalarTrace_mul_comm, cliffordInner_def, star_star]
    rw [hlhs, cliffordInner_eq_sum]; conv_rhs => rw [hb]
    rw [Finset.sum_smul, map_sum]
    exact Finset.sum_congr rfl fun A _ ↦ by rw [hcoord, smul_assoc, g.map_smul, smul_eq_mul,
      mul_comm]
  let T_ext : X →ₗ[Cl n] Cl n :=
    { toFun := T_fun
      map_add' := fun x₁ x₂ ↦ by simp only [T_fun, smul_add, map_add, add_smul,
        Finset.sum_add_distrib]
      map_smul' := fun a x ↦ eq_of_forall_scalarTrace_mul_eq fun b ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [scalarTrace_mul_comm (T_fun (a • x)) b, hT_trace,
          scalarTrace_mul_comm (a * T_fun x) b, ← mul_assoc, hT_trace, mul_smul] }
  refine ⟨T_ext, fun y ↦ eq_of_forall_scalarTrace_mul_eq fun b ↦ ?_, fun x ↦ ?_⟩
  · change scalarTrace (realCliffordForm 0 n) (T_fun (y : X) * b) =
      scalarTrace (realCliffordForm 0 n) (T y * b)
    rw [scalarTrace_mul_comm, hT_trace]
    have hgy := hg_ext (⟨(b • y : Y), (b • y).2⟩ : YR)
    change g (b • (y : X)) = scalarTrace (realCliffordForm 0 n) (T (b • y)) at hgy
    rw [hgy, T.map_smul, smul_eq_mul, scalarTrace_mul_comm]
  · have hcoord_le : ∀ A : Finset (Fin n), |cliffordCoord n A (T_ext x)| ≤ c * K * p x := fun A ↦ by
      rw [show cliffordCoord n A (T_ext x) = g (star (euclidBasis n A) • x) from hcoord x A]
      exact (hg_bound _).trans ((mul_le_mul_of_nonneg_left (hstar_le A x) hc).trans_eq
        (mul_assoc c K (p x)).symm)
    have hsq : cliffordNormSq n (T_ext x) ≤ (2 : ℝ) ^ n * (c * K * p x) ^ 2 := by
      rw [cliffordNormSq_eq_sum]
      calc ∑ A : Finset (Fin n), (cliffordCoord n A (T_ext x)) ^ 2
          ≤ ∑ _A : Finset (Fin n), (c * K * p x) ^ 2 := Finset.sum_le_sum fun A _ ↦ by
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcoord_le A) 2
        _ = (2 : ℝ) ^ n * (c * K * p x) ^ 2 := by simp
    have hckp : 0 ≤ c * K * p x := mul_nonneg (mul_nonneg hc hK) (apply_nonneg p x)
    calc euclideanCliffordNorm n (T_ext x) = √(cliffordNormSq n (T_ext x)) := by
            rw [cliffordNorm_def]
      _ ≤ √((2 : ℝ) ^ n * (c * K * p x) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = √((2 : ℝ) ^ n) * √((c * K * p x) ^ 2) := Real.sqrt_mul (by positivity) _
      _ = (2 : ℝ) ^ ((n : ℝ) / 2) * c * K * p x := by rw [sqrt_two_pow, Real.sqrt_sq hckp]; ring

/-- **Sharpness counterexample for Clifford Hahn–Banach (`n = 1`)**: without the Clifford
basis-action bound `p (euclidBasis n A • x) ≤ K * p x`, there exist a bare `ℝ`-seminorm `p` on the
left `ℝ₁`-module `ℝ₁ × ℝ₁` and a `p`-bounded `ℝ₁`-linear functional `T : Y →ₗ[ℝ₁] ℝ₁` on a
submodule `Y` that admits **no** `p`-bounded `ℝ₁`-linear extension to `ℝ₁ × ℝ₁` with **any**
constant `M`. -/
theorem clifford_hahnBanach_false_without_module_bound :
    ∃ (Y : Submodule (Cl 1) (Cl 1 × Cl 1)) (p : Seminorm ℝ (Cl 1 × Cl 1)) (T : Y →ₗ[Cl 1] Cl 1),
      (∀ y : Y, euclideanCliffordNorm 1 (T y) ≤ p y) ∧
        ¬ ∃ (T_ext : (Cl 1 × Cl 1) →ₗ[Cl 1] Cl 1) (M : ℝ),
          (∀ y : Y, T_ext y = T y) ∧ ∀ x, euclideanCliffordNorm 1 (T_ext x) ≤ M * p x := by
  let e₀ : Cl 1 := euclidBasis 1 {(0 : Fin 1)}
  let Y : Submodule (Cl 1) (Cl 1 × Cl 1) := LinearMap.ker (LinearMap.snd (Cl 1) (Cl 1) (Cl 1))
  let L₁ : Cl 1 × Cl 1 →ₗ[ℝ] ℝ :=
    (cliffordCoord 1 ∅).comp (LinearMap.fst ℝ (Cl 1) (Cl 1)) +
      (cliffordCoord 1 ∅).comp (LinearMap.snd ℝ (Cl 1) (Cl 1)) +
      (cliffordCoord 1 {(0 : Fin 1)}).comp (LinearMap.snd ℝ (Cl 1) (Cl 1))
  let L₂ : Cl 1 × Cl 1 →ₗ[ℝ] ℝ :=
    (cliffordCoord 1 {(0 : Fin 1)}).comp (LinearMap.fst ℝ (Cl 1) (Cl 1))
  let p : Seminorm ℝ (Cl 1 × Cl 1) := (normSeminorm ℝ ℝ).comp L₁ + (normSeminorm ℝ ℝ).comp L₂
  let T : Y →ₗ[Cl 1] Cl 1 := (LinearMap.fst (Cl 1) (Cl 1) (Cl 1)).comp Y.subtype
  refine ⟨Y, p, T, ?_, ?_⟩
  · rintro ⟨⟨a, b⟩, hab⟩; have hb : b = 0 := hab; subst hb
    have ha : a = cliffordCoord 1 ∅ a • euclidBasis 1 ∅ +
        cliffordCoord 1 {(0 : Fin 1)} a • euclidBasis 1 {(0 : Fin 1)} := by
      have h := eq_sum_cliffordCoord_smul_euclidBasis 1 a
      have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {(0 : Fin 1)}} := by decide
      rwa [huniv, Finset.sum_pair (by decide)] at h
    change euclideanCliffordNorm 1 a ≤ p (a, 0)
    have hp_val : p (a, 0) = |cliffordCoord 1 ∅ a| + |cliffordCoord 1 {(0 : Fin 1)} a| := by
      simp [p, L₁, L₂]
    rw [hp_val]; conv_lhs => rw [ha]
    refine (cliffordNorm_add_le 1 _ _).trans_eq ?_
    rw [cliffordNorm_smul, cliffordNorm_smul, cliffordNorm_euclidBasis, cliffordNorm_euclidBasis,
      mul_one, mul_one]
  · rintro ⟨T_ext, M, hT_ext, hM⟩
    have hneq : ({(0 : Fin 1)} : Finset (Fin 1)) ≠ ∅ := by simp
    have hc_e0_empty : cliffordCoord 1 ∅ e₀ = 0 := by
      dsimp [e₀]; rw [cliffordCoord_euclidBasis, ite_eq_right hneq]
    have hc_e0_sing : cliffordCoord 1 {(0 : Fin 1)} e₀ = 1 := by
      dsimp [e₀]; rw [cliffordCoord_euclidBasis, ite_eq_left rfl]
    have hc_1_empty : cliffordCoord 1 ∅ (1 : Cl 1) = 1 := by
      rw [cliffordCoord_empty, scalarTrace_one]
    have hc_1_sing : cliffordCoord 1 {(0 : Fin 1)} (1 : Cl 1) = 0 := by
      rw [← euclidBasis_empty 1, cliffordCoord_euclidBasis, ite_eq_right hneq.symm]
    let v : Cl 1 × Cl 1 := (-1, 1); let w : Cl 1 × Cl 1 := (-1, e₀)
    have hp_v : p v = 0 := by simp [p, v, L₁, L₂, hc_1_empty, hc_1_sing]
    have hp_w : p w = 0 := by simp [p, w, L₁, L₂, hc_1_empty, hc_1_sing, hc_e0_empty, hc_e0_sing]
    have hTv : T_ext v = 0 := (cliffordNorm_eq_zero_iff 1 _).mp
      (le_antisymm (by simpa [hp_v] using hM v) (cliffordNorm_nonneg 1 _))
    have hTw : T_ext w = 0 := (cliffordNorm_eq_zero_iff 1 _).mp
      (le_antisymm (by simpa [hp_w] using hM w) (cliffordNorm_nonneg 1 _))
    have hTm1 : T_ext (-1, 0) = -1 := hT_ext ⟨(-1, 0), rfl⟩
    have hT01 : T_ext (0, 1) = 1 := by
      have hadd : T_ext v = T_ext (-1, 0) + T_ext (0, 1) := by
        rw [show v = (-1, 0) + (0, 1) by ext <;> simp [v], map_add]
      rw [hTv, hTm1] at hadd; exact eq_of_sub_eq_zero (by simpa [sub_eq_neg_add] using hadd.symm)
    have hTw_calc : T_ext w = -1 + e₀ := by
      rw [show w = (-1, 0) + e₀ • ((0 : Cl 1), (1 : Cl 1)) by ext <;> simp [w], map_add,
        T_ext.map_smul, smul_eq_mul, hTm1, hT01, mul_one]
    rw [hTw] at hTw_calc
    have hscalar := congrArg (scalarTrace (realCliffordForm 0 1)) hTw_calc
    dsimp [e₀] at hscalar
    rw [map_zero, map_add, map_neg, scalarTrace_one, euclidBasis_singleton, euclidVec_single,
      scalarTrace_ι, add_zero] at hscalar
    norm_num at hscalar
end CliffordHahnBanach

end PaperLib.CliffordAlgebra
