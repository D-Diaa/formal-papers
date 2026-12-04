module

public import PaperLib.Analysis.Matrix.SparsityNorm
public import PaperLib.Analysis.Matrix.SymmVec
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.WithLp
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Entrywise Matrix $\ell_p$ Norms and Quadratic Positive (Semi)Definiteness

Finite-dimensional vector and matrix entrywise $\ell_p$ norms (`Matrix.vecLpNorm` and
`Matrix.entrywiseLpNorm`), bridging `p = 1` to `Matrix.entryL1Norm`, `p = 2` to the Frobenius norm
and `WithLp.toLp 2`, general `1 ≤ p` to `PiLp` via Minkowski's inequality, and `entryMaxNorm`
comparison bounds; together with non-Hermitian quadratic positive (semi)definiteness predicates
(`Matrix.IsQuadraticPosDef` and `Matrix.IsQuadraticPosSemidef`) bridging to `Matrix.PosDef` and
`Matrix.PosSemidef`.

## Main declarations

* **Vector $\ell_p$ norms (`Matrix`)**:
  `vecLpNorm`, `vecLpNorm_def`, `vecLpNorm_nonneg`, `vecLpNorm_zero`, `vecLpNorm_neg`,
  `vecLpNorm_smul`, `vecLpNorm_one_eq_sum`, `vecLpNorm_two_eq_norm_toLp`,
  `vecLpNorm_eq_norm_toLp`, `vecLpNorm_add_le`, `abs_apply_le_vecLpNorm`,
  `vecLpNorm_eq_zero_iff`.
* **Entrywise matrix $\ell_p$ norms (`Matrix`)**:
  `entrywiseLpNorm`, `entrywiseLpNorm_def`, `entrywiseLpNorm_nonneg`, `entrywiseLpNorm_zero`,
  `entrywiseLpNorm_neg`, `entrywiseLpNorm_transpose`, `entrywiseLpNorm_smul`,
  `entrywiseLpNorm_one_eq_entryL1Norm`, `entrywiseLpNorm_two_eq_norm`, `entrywiseLpNorm_add_le`,
  `abs_entry_le_entrywiseLpNorm`, `entrywiseLpNorm_eq_zero_iff`,
  `entryMaxNorm_le_entrywiseLpNorm`.
* **Quadratic positive (semi)definiteness (`Matrix`)**:
  `IsQuadraticPosDef`, `isQuadraticPosDef_def`, `isQuadraticPosDef_iff`,
  `IsQuadraticPosSemidef`, `isQuadraticPosSemidef_def`, `isQuadraticPosSemidef_iff`,
  `posDef_iff_isHermitian_and_isQuadraticPosDef`,
  `posSemidef_iff_isHermitian_and_isQuadraticPosSemidef`,
  `IsQuadraticPosDef.isQuadraticPosSemidef`, `IsQuadraticPosDef.posDef_symmPart`,
  `IsQuadraticPosDef.mulVec_ne_zero`, `IsQuadraticPosDef.isUnit`,
  `IsQuadraticPosDef.det_ne_zero`.
* **Concrete witnesses (`Matrix`)**:
  `skewPosTwoByTwo_isQuadraticPosDef_and_not_posDef`, `entrywiseLpNorm_one_witness`,
  `entrywiseLpNorm_two_witness`, `entrywiseLpNorm_triangle_witness`.
-/

public section

noncomputable section

namespace Matrix

/-! ### 1. Finite-dimensional vector $\ell_p$ norms -/

section VecLpNorm

variable {n : Type*} [Fintype n]

/-- The finite-dimensional vector $\ell_p$ norm `(∑ i : n, |x i| ^ p) ^ (1 / p)` for `x : n → ℝ`
and exponent `p : ℝ`. -/
def vecLpNorm (p : ℝ) (x : n → ℝ) : ℝ :=
  (∑ i : n, |x i| ^ p) ^ (1 / p)

/-- Definitional equality for `Matrix.vecLpNorm`. -/
theorem vecLpNorm_def (p : ℝ) (x : n → ℝ) :
    vecLpNorm p x = (∑ i : n, |x i| ^ p) ^ (1 / p) := by
  rfl

/-- `Matrix.vecLpNorm` is always nonnegative. -/
theorem vecLpNorm_nonneg (p : ℝ) (x : n → ℝ) : 0 ≤ vecLpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

/-- For `0 < p`, the $\ell_p$ norm of the zero vector is `0`. -/
theorem vecLpNorm_zero {p : ℝ} (hp : 0 < p) : vecLpNorm p (0 : n → ℝ) = 0 := by
  rw [vecLpNorm_def]
  simp only [Pi.zero_apply, abs_zero, Real.zero_rpow hp.ne', Finset.sum_const_zero]
  exact Real.zero_rpow (one_div_ne_zero hp.ne')

/-- Negation preserves `Matrix.vecLpNorm`. -/
@[simp] theorem vecLpNorm_neg (p : ℝ) (x : n → ℝ) : vecLpNorm p (-x) = vecLpNorm p x := by
  simp only [vecLpNorm_def, Pi.neg_apply, abs_neg]

/-- Positive homogeneity of `Matrix.vecLpNorm` for `0 < p`. -/
theorem vecLpNorm_smul {p : ℝ} (hp : 0 < p) (c : ℝ) (x : n → ℝ) :
    vecLpNorm p (c • x) = |c| * vecLpNorm p x := by
  rw [vecLpNorm_def, vecLpNorm_def]
  have hsum : ∑ i : n, |(c • x) i| ^ p = |c| ^ p * ∑ i : n, |x i| ^ p := by
    simp_rw [Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _),
      ← Finset.mul_sum]
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
  congr 1
  rw [one_div]
  exact Real.rpow_rpow_inv (abs_nonneg c) hp.ne'

/-- At `p = 1`, `Matrix.vecLpNorm 1 x` equals `∑ i, |x i|`. -/
theorem vecLpNorm_one_eq_sum (x : n → ℝ) : vecLpNorm 1 x = ∑ i : n, |x i| := by
  simp [vecLpNorm_def]

/-- At `p = 2`, `Matrix.vecLpNorm 2 x` equals the `PiLp` Euclidean norm `‖WithLp.toLp 2 x‖`. -/
theorem vecLpNorm_two_eq_norm_toLp (x : n → ℝ) : vecLpNorm 2 x = ‖WithLp.toLp 2 x‖ := by
  rw [vecLpNorm_def, PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow]
  simp [Real.norm_eq_abs]

/-- For `1 ≤ p`, `Matrix.vecLpNorm p x` coincides with the `PiLp` norm
`‖WithLp.toLp (ENNReal.ofReal p) x‖`. -/
theorem vecLpNorm_eq_norm_toLp {p : ℝ} (hp : 1 ≤ p) (x : n → ℝ) :
    vecLpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hpos : 0 < (ENNReal.ofReal p).toReal := htoReal.symm ▸ hp_pos
  rw [PiLp.norm_eq_sum hpos, htoReal, vecLpNorm_def]
  simp [Real.norm_eq_abs]

/-- Minkowski's triangle inequality for `Matrix.vecLpNorm` when `1 ≤ p`. -/
theorem vecLpNorm_add_le {p : ℝ} (hp : 1 ≤ p) (x y : n → ℝ) :
    vecLpNorm p (x + y) ≤ vecLpNorm p x + vecLpNorm p y := by
  simpa only [vecLpNorm_def, Pi.add_apply] using Real.Lp_add_le Finset.univ x y hp

/-- For `0 < p`, every coordinate magnitude `|x i|` is bounded by `vecLpNorm p x`. -/
theorem abs_apply_le_vecLpNorm {p : ℝ} (hp : 0 < p) (x : n → ℝ) (i : n) :
    |x i| ≤ vecLpNorm p x := by
  rw [vecLpNorm_def]
  have hle : |x i| ^ p ≤ ∑ k : n, |x k| ^ p :=
    Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ i)
  calc |x i| = (|x i| ^ p) ^ (1 / p) := by
        rw [one_div]
        exact (Real.rpow_rpow_inv (abs_nonneg (x i)) hp.ne').symm
    _ ≤ (∑ k : n, |x k| ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) hle (div_nonneg zero_le_one hp.le)

/-- For `0 < p`, `Matrix.vecLpNorm p x = 0` holds if and only if `x = 0`. -/
theorem vecLpNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) (x : n → ℝ) :
    vecLpNorm p x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ vecLpNorm_zero hp⟩
  have hle : |x i| ≤ 0 := h ▸ abs_apply_le_vecLpNorm hp x i
  exact abs_nonpos_iff.mp hle

end VecLpNorm

/-! ### 2. Entrywise matrix $\ell_p$ norms -/

section EntrywiseLpNorm

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The entrywise $\ell_p$ norm `(∑ j : n, ∑ i : m, |A i j| ^ p) ^ (1 / p)` of a real matrix
`A : Matrix m n ℝ`. -/
def entrywiseLpNorm (p : ℝ) (A : Matrix m n ℝ) : ℝ :=
  (∑ j : n, ∑ i : m, |A i j| ^ p) ^ (1 / p)

/-- Definitional equality for `Matrix.entrywiseLpNorm`. -/
theorem entrywiseLpNorm_def (p : ℝ) (A : Matrix m n ℝ) :
    entrywiseLpNorm p A = (∑ j : n, ∑ i : m, |A i j| ^ p) ^ (1 / p) := by
  rfl

private lemma entrywiseLpNorm_eq_vecLpNorm_prod (p : ℝ) (A : Matrix m n ℝ) :
    entrywiseLpNorm p A = vecLpNorm p (fun ij : n × m ↦ A ij.2 ij.1) := by
  rw [entrywiseLpNorm_def, vecLpNorm_def, Fintype.sum_prod_type]

/-- `Matrix.entrywiseLpNorm` is always nonnegative. -/
theorem entrywiseLpNorm_nonneg (p : ℝ) (A : Matrix m n ℝ) : 0 ≤ entrywiseLpNorm p A := by
  rw [entrywiseLpNorm_eq_vecLpNorm_prod]
  exact vecLpNorm_nonneg p _

/-- For `0 < p`, the entrywise $\ell_p$ norm of the zero matrix is `0`. -/
theorem entrywiseLpNorm_zero {p : ℝ} (hp : 0 < p) :
    entrywiseLpNorm p (0 : Matrix m n ℝ) = 0 := by
  rw [entrywiseLpNorm_eq_vecLpNorm_prod]
  exact vecLpNorm_zero hp

/-- Negation preserves `Matrix.entrywiseLpNorm`. -/
@[simp] theorem entrywiseLpNorm_neg (p : ℝ) (A : Matrix m n ℝ) :
    entrywiseLpNorm p (-A) = entrywiseLpNorm p A := by
  rw [entrywiseLpNorm_eq_vecLpNorm_prod, entrywiseLpNorm_eq_vecLpNorm_prod]
  exact vecLpNorm_neg p (fun ij : n × m ↦ A ij.2 ij.1)

/-- Transposition preserves `Matrix.entrywiseLpNorm`. -/
@[simp] theorem entrywiseLpNorm_transpose (p : ℝ) (A : Matrix m n ℝ) :
    entrywiseLpNorm p Aᵀ = entrywiseLpNorm p A := by
  rw [entrywiseLpNorm_def, entrywiseLpNorm_def]
  simp only [transpose_apply]
  rw [Finset.sum_comm]

/-- Positive homogeneity of `Matrix.entrywiseLpNorm` for `0 < p`. -/
theorem entrywiseLpNorm_smul {p : ℝ} (hp : 0 < p) (c : ℝ) (A : Matrix m n ℝ) :
    entrywiseLpNorm p (c • A) = |c| * entrywiseLpNorm p A := by
  rw [entrywiseLpNorm_eq_vecLpNorm_prod, entrywiseLpNorm_eq_vecLpNorm_prod]
  exact vecLpNorm_smul hp c (fun ij : n × m ↦ A ij.2 ij.1)

/-- At `p = 1`, `Matrix.entrywiseLpNorm 1 A` equals `Matrix.entryL1Norm A`. -/
theorem entrywiseLpNorm_one_eq_entryL1Norm (A : Matrix m n ℝ) :
    entrywiseLpNorm 1 A = A.entryL1Norm := by
  rw [entrywiseLpNorm_def, entryL1Norm_def, Finset.sum_comm]
  simp

open scoped Matrix.Norms.Frobenius in
/-- At `p = 2`, `Matrix.entrywiseLpNorm 2 A` equals the Frobenius norm `‖A‖`. -/
theorem entrywiseLpNorm_two_eq_norm (A : Matrix m n ℝ) :
    entrywiseLpNorm 2 A = ‖A‖ := by
  rw [entrywiseLpNorm_def, Matrix.frobenius_norm_def, Finset.sum_comm]
  simp [Real.norm_eq_abs]

/-- Triangle inequality for `Matrix.entrywiseLpNorm` when `1 ≤ p`. -/
theorem entrywiseLpNorm_add_le {p : ℝ} (hp : 1 ≤ p) (A B : Matrix m n ℝ) :
    entrywiseLpNorm p (A + B) ≤ entrywiseLpNorm p A + entrywiseLpNorm p B := by
  rw [entrywiseLpNorm_eq_vecLpNorm_prod, entrywiseLpNorm_eq_vecLpNorm_prod,
    entrywiseLpNorm_eq_vecLpNorm_prod]
  exact vecLpNorm_add_le hp (fun ij : n × m ↦ A ij.2 ij.1) (fun ij : n × m ↦ B ij.2 ij.1)

/-- For `0 < p`, every entry magnitude `|A i j|` is bounded by `entrywiseLpNorm p A`. -/
theorem abs_entry_le_entrywiseLpNorm {p : ℝ} (hp : 0 < p) (A : Matrix m n ℝ) (i : m) (j : n) :
    |A i j| ≤ entrywiseLpNorm p A := by
  rw [entrywiseLpNorm_eq_vecLpNorm_prod]
  exact abs_apply_le_vecLpNorm hp (fun ij : n × m ↦ A ij.2 ij.1) (j, i)

/-- For `0 < p`, `Matrix.entrywiseLpNorm p A = 0` holds if and only if `A = 0`. -/
theorem entrywiseLpNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) (A : Matrix m n ℝ) :
    entrywiseLpNorm p A = 0 ↔ A = 0 := by
  rw [entrywiseLpNorm_eq_vecLpNorm_prod, vecLpNorm_eq_zero_iff hp]
  constructor
  · intro h
    ext i j
    exact congrFun h (j, i)
  · intro h
    subst h
    rfl

/-- For `0 < p`, the entrywise $\ell_\infty$ norm `entryMaxNorm A` is at most
`entrywiseLpNorm p A`. -/
theorem entryMaxNorm_le_entrywiseLpNorm {p : ℝ} (hp : 0 < p) (A : Matrix m n ℝ) :
    entryMaxNorm A ≤ entrywiseLpNorm p A :=
  (entryMaxNorm_le_iff A).mpr ⟨entrywiseLpNorm_nonneg p A, abs_entry_le_entrywiseLpNorm hp A⟩

end EntrywiseLpNorm

/-! ### 3. Quadratic positive definiteness and bridges to `PosDef` / `PosSemidef` -/

section QuadraticPosDef

variable {n : Type*} [Fintype n]

/-- A real square matrix `A : Matrix n n ℝ` is **quadratic positive definite** if its quadratic form
`x ⬝ᵥ (A *ᵥ x)` is strictly positive for every nonzero `x : n → ℝ` (without requiring symmetry). -/
def IsQuadraticPosDef (A : Matrix n n ℝ) : Prop :=
  ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)

/-- Definitional equivalence for `Matrix.IsQuadraticPosDef`. -/
theorem isQuadraticPosDef_def (A : Matrix n n ℝ) :
    A.IsQuadraticPosDef ↔ ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x) :=
  Iff.rfl

/-- Characterization of `Matrix.IsQuadraticPosDef`. -/
@[simp] theorem isQuadraticPosDef_iff {A : Matrix n n ℝ} :
    A.IsQuadraticPosDef ↔ ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x) :=
  Iff.rfl

/-- A real square matrix `A : Matrix n n ℝ` is **quadratic positive semidefinite** if its quadratic
form `x ⬝ᵥ (A *ᵥ x)` is nonnegative for every `x : n → ℝ` (without requiring symmetry). -/
def IsQuadraticPosSemidef (A : Matrix n n ℝ) : Prop :=
  ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x)

/-- Definitional equivalence for `Matrix.IsQuadraticPosSemidef`. -/
theorem isQuadraticPosSemidef_def (A : Matrix n n ℝ) :
    A.IsQuadraticPosSemidef ↔ ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x) :=
  Iff.rfl

/-- Characterization of `Matrix.IsQuadraticPosSemidef`. -/
@[simp] theorem isQuadraticPosSemidef_iff {A : Matrix n n ℝ} :
    A.IsQuadraticPosSemidef ↔ ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x) :=
  Iff.rfl

/-- A real square matrix is `PosDef` if and only if it is Hermitian (symmetric) and
`IsQuadraticPosDef`. -/
theorem posDef_iff_isHermitian_and_isQuadraticPosDef {A : Matrix n n ℝ} :
    A.PosDef ↔ A.IsHermitian ∧ A.IsQuadraticPosDef := by
  rw [posDef_iff_dotProduct_mulVec, isQuadraticPosDef_iff]
  simp only [star_trivial]

/-- A real square matrix is `PosSemidef` if and only if it is Hermitian (symmetric) and
`IsQuadraticPosSemidef`. -/
theorem posSemidef_iff_isHermitian_and_isQuadraticPosSemidef {A : Matrix n n ℝ} :
    A.PosSemidef ↔ A.IsHermitian ∧ A.IsQuadraticPosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec, isQuadraticPosSemidef_iff]
  simp only [star_trivial]

/-- Every quadratic positive definite matrix is quadratic positive semidefinite. -/
theorem IsQuadraticPosDef.isQuadraticPosSemidef {A : Matrix n n ℝ}
    (hA : A.IsQuadraticPosDef) : A.IsQuadraticPosSemidef := by
  intro x
  by_cases hx : x = 0
  · subst hx
    simp
  · exact (hA x hx).le

/-- The symmetric part `(2⁻¹ : ℝ) • (A + Aᵀ)` of a quadratic positive definite matrix is
`PosDef`. -/
theorem IsQuadraticPosDef.posDef_symmPart {A : Matrix n n ℝ} (hA : A.IsQuadraticPosDef) :
    ((2⁻¹ : ℝ) • (A + Aᵀ)).PosDef := by
  rw [posDef_iff_isHermitian_and_isQuadraticPosDef]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    simp [mul_add, add_comm]
  · have htr : x ⬝ᵥ (Aᵀ *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    rw [smul_mulVec, dotProduct_smul, add_mulVec, dotProduct_add, htr, smul_eq_mul, ← two_mul,
      ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]
    exact hA x hx

/-- If `A` is quadratic positive definite and `x ≠ 0`, then `A *ᵥ x ≠ 0`. -/
theorem IsQuadraticPosDef.mulVec_ne_zero {A : Matrix n n ℝ} (hA : A.IsQuadraticPosDef)
    {x : n → ℝ} (hx : x ≠ 0) : A *ᵥ x ≠ 0 := by
  intro h0
  have hpos := hA x hx
  rw [h0, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Every quadratic positive definite matrix is invertible (`IsUnit`). -/
theorem IsQuadraticPosDef.isUnit [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsQuadraticPosDef) : IsUnit A := by
  rw [← Matrix.isUnit_toLin'_iff, LinearMap.isUnit_iff_ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  by_contra hx0
  rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hx
  exact hA.mulVec_ne_zero hx0 hx

/-- Every quadratic positive definite matrix has nonzero determinant. -/
theorem IsQuadraticPosDef.det_ne_zero [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsQuadraticPosDef) : A.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit).ne_zero

end QuadraticPosDef

/-! ### 4. Concrete witnesses -/

section ConcreteWitnesses

/-- The non-symmetric matrix `Matrix.of ![![1, 1], ![-1, 1]]` is quadratic positive definite but
not `PosDef`. -/
theorem skewPosTwoByTwo_isQuadraticPosDef_and_not_posDef :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![-1, 1]]
    A.IsQuadraticPosDef ∧ ¬ A.PosDef := by
  intro A
  refine ⟨fun x hx ↦ ?_, fun hpos ↦ ?_⟩
  · have hquad : x ⬝ᵥ (A *ᵥ x) = x 0 ^ 2 + x 1 ^ 2 := by
      simp only [A, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hquad]
    have h01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hx
      ext i
      fin_cases i <;> simp [hboth]
    rcases h01 with h0 | h1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
  · have hherm : A.IsHermitian := hpos.isHermitian
    have h01 := congrFun (congrFun hherm 0) 1
    simp [A] at h01
    norm_num at h01

/-- Concrete `p = 1` witness: `entrywiseLpNorm 1` of `![![1, -2], ![3, -4]]` equals `10`. -/
theorem entrywiseLpNorm_one_witness :
    entrywiseLpNorm 1 (Matrix.of ![![1, -2], ![3, -4]] : Matrix (Fin 2) (Fin 2) ℝ) = 10 := by
  rw [entrywiseLpNorm_one_eq_entryL1Norm, entryL1Norm_def, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Concrete `p = 2` witness: `entrywiseLpNorm 2` of `![![3, 0], ![0, 4]]` equals `5`. -/
theorem entrywiseLpNorm_two_witness :
    entrywiseLpNorm 2 (Matrix.of ![![3, 0], ![0, 4]] : Matrix (Fin 2) (Fin 2) ℝ) = 5 := by
  rw [entrywiseLpNorm_def]
  have hsum : ∑ j : Fin 2, ∑ i : Fin 2,
      |(Matrix.of ![![3, 0], ![0, 4]] : Matrix (Fin 2) (Fin 2) ℝ) i j| ^ (2 : ℝ) = 25 := by
    simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rw [hsum]
  norm_num

/-- Concrete triangle inequality witness for `entrywiseLpNorm 2`. -/
theorem entrywiseLpNorm_triangle_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]
    entrywiseLpNorm 2 (A + B) ≤ entrywiseLpNorm 2 A + entrywiseLpNorm 2 B :=
  entrywiseLpNorm_add_le (by norm_num) _ _

end ConcreteWitnesses

end Matrix
