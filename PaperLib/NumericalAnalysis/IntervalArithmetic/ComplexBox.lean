/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.ComplexInterval
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

/-!
# Complex Box Norms, Induced Matrix Norms, and Rectangular Interval Vectors/Matrices

Foundational normed-space and interval-arithmetic infrastructure on $\mathbb{C}^n \cong
\mathbb{R}^{2n}$ with the rectangular ($\ell_\infty$ on $\mathbb{R}^{2n}$) box norm.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

1. **Complex and vector box norms**: `complexBoxNorm` on $\mathbb{C}$
   ($\|z\|_\infty = \max\{|\Re z|, |\Im z|\}$), `complexVecBoxNorm` on `Fin n → ℂ`
   ($\|v\|_\infty = \max_{1 \le i \le n} \max\{|\Re(v_i)|, |\Im(v_i)|\}$), and norm-equivalence
   bounds against the standard product supremum norm.
2. **Real Banach space `ComplexBoxSpace n`**: wrapper around `Fin n → ℂ` equipped with the real
   Banach-space structure induced by `complexVecBoxNorm`, together with the continuous real linear
   equivalence `ComplexBoxSpace.continuousLinearEquivPi`.
3. **Induced matrix operator norm**: `toComplexBoxCLM` and `complexMatrixBoxNorm` on
   `Matrix (Fin n) (Fin n) ℂ`, with submultiplicativity and vector-action bounds.
4. **Complex rectangular interval vectors, matrices, and boxes**: `ComplexIntervalVec n`,
   `ComplexIntervalMat n`, membership predicates `memComplexIntervalVec` and
   `memComplexIntervalMat`, interval norms `complexRectNorm` and `complexIntervalVecNorm`,
   closed boxes `closedComplexBox`, `unitComplexBox`, `scaleComplexBox`, `centerComplexBox`, and
   inclusion-sound interval vector/matrix arithmetic (`complexIntervalVecAdd`,
   `complexIntervalMatSub`, `complexIntervalMatId`, `finComplexRectSum`,
   `matComplexIntervalMatMul`, `complexIntervalMatMulVec`).

## Main definitions

- `NumericalAnalysis.complexBoxNorm`, `NumericalAnalysis.complexVecBoxNorm`.
- `NumericalAnalysis.ComplexBoxSpace`, `NumericalAnalysis.ComplexBoxSpace.linearEquivPi`,
  `NumericalAnalysis.ComplexBoxSpace.continuousLinearEquivPi`.
- `NumericalAnalysis.toComplexBoxCLM`, `NumericalAnalysis.complexMatrixBoxNorm`.
- `NumericalAnalysis.ComplexIntervalVec`, `NumericalAnalysis.ComplexIntervalMat`,
  `NumericalAnalysis.memComplexIntervalVec`, `NumericalAnalysis.memComplexIntervalMat`,
  `NumericalAnalysis.complexRectNorm`, `NumericalAnalysis.complexIntervalVecNorm`,
  `NumericalAnalysis.closedComplexBox`, `NumericalAnalysis.unitComplexBox`,
  `NumericalAnalysis.scaleComplexBox`, `NumericalAnalysis.centerComplexBox`.
- `NumericalAnalysis.complexIntervalVecAdd`, `NumericalAnalysis.complexIntervalMatSub`,
  `NumericalAnalysis.complexIntervalMatId`, `NumericalAnalysis.finComplexRectSum`,
  `NumericalAnalysis.matComplexIntervalMatMul`, `NumericalAnalysis.complexIntervalMatMulVec`.

## Main results

- `NumericalAnalysis.complexVecBoxNorm_le_norm`,
  `NumericalAnalysis.norm_le_two_mul_complexVecBoxNorm`,
  `NumericalAnalysis.ComplexBoxSpace.instCompleteSpace`.
- `NumericalAnalysis.complexVecBoxNorm_mulVec_entry_bound`,
  `NumericalAnalysis.complexVecBoxNorm_mulVec_le`,
  `NumericalAnalysis.complexMatrixBoxNorm_mul_le`.
- `NumericalAnalysis.closedComplexBox_convex`,
  `NumericalAnalysis.closedComplexBox_isCompact`,
  `NumericalAnalysis.memComplexIntervalVec_centerComplexBox_iff`,
  `NumericalAnalysis.mem_complexIntervalVecAdd`,
  `NumericalAnalysis.mem_complexIntervalMatSub`,
  `NumericalAnalysis.mem_matComplexIntervalMatMul`,
  `NumericalAnalysis.mem_complexIntervalMatMulVec`.

## References

* R. E. Moore, R. B. Kearfott, and M. J. Cloud, *Introduction to Interval Analysis*, Society for
  Industrial and Applied Mathematics, Philadelphia, PA, 2009, doi:10.1137/1.9780898717716.
* A. Neumaier, *Interval Methods for Systems of Equations*, Encyclopedia of Mathematics and its
  Applications **37**, Cambridge University Press, Cambridge, 1990,
  doi:10.1017/cbo9780511526473.
* W. Tucker, *Validated Numerics: A Short Introduction to Rigorous Computations*, Princeton
  University Press, Princeton, NJ, 2011, doi:10.1515/9781400838974.
-/

public section

namespace NumericalAnalysis

noncomputable section

/-! ### Part A: Complex and Vector Box Norms -/

/-- The rectangular ($\ell_\infty$ on $\mathbb{R}^2$) norm $\max\{|\Re z|, |\Im z|\}$ on
$\mathbb{C}$. -/
@[expose] def complexBoxNorm (z : ℂ) : ℝ := max |z.re| |z.im|

/-- Definitional formula for `complexBoxNorm`. -/
theorem complexBoxNorm_def (z : ℂ) : complexBoxNorm z = max |z.re| |z.im| := rfl

/-- Nonnegativity of `complexBoxNorm`. -/
theorem complexBoxNorm_nonneg (z : ℂ) : 0 ≤ complexBoxNorm z :=
  le_trans (abs_nonneg z.re) (le_max_left _ _)

/-- `complexBoxNorm 0 = 0`. -/
@[simp]
theorem complexBoxNorm_zero : complexBoxNorm 0 = 0 := by
  simp [complexBoxNorm_def]

/-- `complexBoxNorm (-z) = complexBoxNorm z`. -/
@[simp]
theorem complexBoxNorm_neg (z : ℂ) : complexBoxNorm (-z) = complexBoxNorm z := by
  simp [complexBoxNorm_def]

/-- `complexBoxNorm z = 0` iff `z = 0`. -/
@[simp]
theorem complexBoxNorm_eq_zero_iff (z : ℂ) : complexBoxNorm z = 0 ↔ z = 0 := by
  rw [complexBoxNorm_def]
  constructor
  · intro h
    have h1 : |z.re| ≤ 0 := le_trans (le_max_left _ _) h.le
    have h2 : |z.im| ≤ 0 := le_trans (le_max_right _ _) h.le
    exact Complex.ext (abs_nonpos_iff.mp h1) (abs_nonpos_iff.mp h2)
  · rintro rfl
    simp

/-- Triangle inequality for `complexBoxNorm`. -/
theorem complexBoxNorm_add_le (z w : ℂ) :
    complexBoxNorm (z + w) ≤ complexBoxNorm z + complexBoxNorm w := by
  rw [complexBoxNorm_def, complexBoxNorm_def, complexBoxNorm_def]
  refine max_le ?_ ?_
  · rw [Complex.add_re]
    exact le_trans (abs_add_le _ _) (add_le_add (le_max_left _ _) (le_max_left _ _))
  · rw [Complex.add_im]
    exact le_trans (abs_add_le _ _) (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- Real scalar homogeneity of `complexBoxNorm`. -/
theorem complexBoxNorm_real_smul (c : ℝ) (z : ℂ) :
    complexBoxNorm (c • z) = |c| * complexBoxNorm z := by
  rw [complexBoxNorm_def, complexBoxNorm_def, Complex.smul_re, Complex.smul_im,
    smul_eq_mul, smul_eq_mul, abs_mul, abs_mul, mul_max_of_nonneg _ _ (abs_nonneg c)]

/-- Upper bound `complexBoxNorm z ≤ ‖z‖` by the Euclidean modulus on $\mathbb{C}$. -/
theorem complexBoxNorm_le_norm (z : ℂ) : complexBoxNorm z ≤ ‖z‖ :=
  max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)

/-- Upper bound `‖z‖ ≤ 2 * complexBoxNorm z` relating Euclidean modulus and box norm. -/
theorem norm_le_two_mul_complexBoxNorm (z : ℂ) : ‖z‖ ≤ 2 * complexBoxNorm z := by
  have h := Complex.norm_le_abs_re_add_abs_im z
  have hre : |z.re| ≤ complexBoxNorm z := le_max_left _ _
  have him : |z.im| ≤ complexBoxNorm z := le_max_right _ _
  linarith

/-- The box ($\ell_\infty$ on $\mathbb{R}^{2n}$) norm
$\|v\|_\infty = \max_{1 \le i \le n} \max\{|\Re(v_i)|, |\Im(v_i)|\}$ on `Fin n → ℂ`. -/
@[expose] def complexVecBoxNorm {n : ℕ} (v : Fin n → ℂ) : ℝ := ⨆ i : Fin n, complexBoxNorm (v i)

/-- Definitional formula for `complexVecBoxNorm`. -/
theorem complexVecBoxNorm_def {n : ℕ} (v : Fin n → ℂ) :
    complexVecBoxNorm v = ⨆ i : Fin n, complexBoxNorm (v i) := rfl

/-- Componentwise upper bound `complexBoxNorm (v i) ≤ complexVecBoxNorm v`. -/
theorem complexBoxNorm_apply_le_complexVecBoxNorm {n : ℕ} (v : Fin n → ℂ) (i : Fin n) :
    complexBoxNorm (v i) ≤ complexVecBoxNorm v :=
  le_ciSup ((Set.range fun j ↦ complexBoxNorm (v j)).toFinite.bddAbove) i

/-- Characterization `complexVecBoxNorm v ≤ c ↔ ∀ i, complexBoxNorm (v i) ≤ c` for `0 ≤ c`. -/
theorem complexVecBoxNorm_le_iff {n : ℕ} {v : Fin n → ℂ} {c : ℝ} (hc : 0 ≤ c) :
    complexVecBoxNorm v ≤ c ↔ ∀ i, complexBoxNorm (v i) ≤ c := by
  cases isEmpty_or_nonempty (Fin n)
  · simp [complexVecBoxNorm_def, hc]
  · rw [complexVecBoxNorm_def]
    exact ⟨fun h i ↦ le_trans (complexBoxNorm_apply_le_complexVecBoxNorm v i) h, ciSup_le⟩

/-- Nonnegativity of `complexVecBoxNorm`. -/
theorem complexVecBoxNorm_nonneg {n : ℕ} (v : Fin n → ℂ) : 0 ≤ complexVecBoxNorm v := by
  cases isEmpty_or_nonempty (Fin n)
  · simp [complexVecBoxNorm_def]
  · obtain ⟨i⟩ := ‹Nonempty (Fin n)›
    exact le_trans (complexBoxNorm_nonneg (v i))
      (complexBoxNorm_apply_le_complexVecBoxNorm v i)

/-- `complexVecBoxNorm 0 = 0`. -/
@[simp]
theorem complexVecBoxNorm_zero (n : ℕ) : complexVecBoxNorm (0 : Fin n → ℂ) = 0 := by
  refine le_antisymm ?_ (complexVecBoxNorm_nonneg _)
  rw [complexVecBoxNorm_le_iff le_rfl]
  intro i
  simp

/-- `complexVecBoxNorm (-v) = complexVecBoxNorm v`. -/
@[simp]
theorem complexVecBoxNorm_neg {n : ℕ} (v : Fin n → ℂ) :
    complexVecBoxNorm (-v) = complexVecBoxNorm v := by
  simp [complexVecBoxNorm_def]

/-- `complexVecBoxNorm v = 0` iff `v = 0`. -/
@[simp]
theorem complexVecBoxNorm_eq_zero_iff {n : ℕ} (v : Fin n → ℂ) :
    complexVecBoxNorm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext i
    have hi : complexBoxNorm (v i) ≤ 0 := h ▸ complexBoxNorm_apply_le_complexVecBoxNorm v i
    exact (complexBoxNorm_eq_zero_iff (v i)).mp
      (le_antisymm hi (complexBoxNorm_nonneg (v i)))
  · rintro rfl
    exact complexVecBoxNorm_zero n

/-- Triangle inequality for `complexVecBoxNorm`. -/
theorem complexVecBoxNorm_add_le {n : ℕ} (u v : Fin n → ℂ) :
    complexVecBoxNorm (u + v) ≤ complexVecBoxNorm u + complexVecBoxNorm v := by
  rw [complexVecBoxNorm_le_iff
    (add_nonneg (complexVecBoxNorm_nonneg u) (complexVecBoxNorm_nonneg v))]
  intro i
  exact le_trans (complexBoxNorm_add_le (u i) (v i))
    (add_le_add (complexBoxNorm_apply_le_complexVecBoxNorm u i)
      (complexBoxNorm_apply_le_complexVecBoxNorm v i))

/-- Subadditivity for subtraction under `complexVecBoxNorm`. -/
theorem complexVecBoxNorm_sub_le {n : ℕ} (u v : Fin n → ℂ) :
    complexVecBoxNorm (u - v) ≤ complexVecBoxNorm u + complexVecBoxNorm v := by
  rw [sub_eq_add_neg]
  simpa only [complexVecBoxNorm_neg] using complexVecBoxNorm_add_le u (-v)

/-- Symmetry of distance `complexVecBoxNorm (u - v) = complexVecBoxNorm (v - u)`. -/
theorem complexVecBoxNorm_sub_comm {n : ℕ} (u v : Fin n → ℂ) :
    complexVecBoxNorm (u - v) = complexVecBoxNorm (v - u) := by
  rw [← neg_sub, complexVecBoxNorm_neg]

/-- Real scalar homogeneity `complexVecBoxNorm (c • v) = |c| * complexVecBoxNorm v`. -/
theorem complexVecBoxNorm_real_smul {n : ℕ} (c : ℝ) (v : Fin n → ℂ) :
    complexVecBoxNorm (c • v) = |c| * complexVecBoxNorm v := by
  refine le_antisymm ?_ ?_
  · rw [complexVecBoxNorm_le_iff (mul_nonneg (abs_nonneg c) (complexVecBoxNorm_nonneg v))]
    intro i
    rw [Pi.smul_apply, complexBoxNorm_real_smul]
    exact mul_le_mul_of_nonneg_left (complexBoxNorm_apply_le_complexVecBoxNorm v i) (abs_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have hcpos : 0 < |c| := abs_pos.mpr hc
      rw [mul_comm, ← le_div_iff₀ hcpos,
        complexVecBoxNorm_le_iff (div_nonneg (complexVecBoxNorm_nonneg _) hcpos.le)]
      intro i
      rw [le_div_iff₀ hcpos, mul_comm, ← complexBoxNorm_real_smul]
      exact complexBoxNorm_apply_le_complexVecBoxNorm (c • v) i

/-- Upper bound `complexVecBoxNorm v ≤ ‖v‖` by Mathlib's sup-Euclidean norm on `Fin n → ℂ`. -/
theorem complexVecBoxNorm_le_norm {n : ℕ} (v : Fin n → ℂ) : complexVecBoxNorm v ≤ ‖v‖ := by
  rw [complexVecBoxNorm_le_iff (norm_nonneg v)]
  intro i
  exact le_trans (complexBoxNorm_le_norm (v i)) (norm_le_pi_norm v i)

/-- Upper bound `‖v‖ ≤ 2 * complexVecBoxNorm v` relating Mathlib's norm and
`complexVecBoxNorm`. -/
theorem norm_le_two_mul_complexVecBoxNorm {n : ℕ} (v : Fin n → ℂ) :
    ‖v‖ ≤ 2 * complexVecBoxNorm v := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (complexVecBoxNorm_nonneg v))]
  intro i
  exact le_trans (norm_le_two_mul_complexBoxNorm (v i))
    (mul_le_mul_of_nonneg_left (complexBoxNorm_apply_le_complexVecBoxNorm v i) (by norm_num))

/-! ### Part B: `ComplexBoxSpace n`: Real Banach Space Equipped with `complexVecBoxNorm` -/

/-- Type wrapper around `Fin n → ℂ` equipped with the real Banach-space norm
$\|x\| = \max_{1 \le i \le n} \max\{|\Re(x_i)|, |\Im(x_i)|\}$. -/
@[ext]
structure ComplexBoxSpace (n : ℕ) where
  /-- Construct a `ComplexBoxSpace n` element from a coordinate vector in `Fin n → ℂ`. -/
  ofPi ::
  /-- Underlying coordinate vector in `Fin n → ℂ`. -/
  toPi : Fin n → ℂ

namespace ComplexBoxSpace

/-- Extracting `toPi` after `ofPi` returns the underlying vector. -/
@[simp]
lemma toPi_ofPi {n : ℕ} (v : Fin n → ℂ) : (ofPi v).toPi = v := rfl

/-- Constructing `ofPi` from `x.toPi` recovers `x`. -/
@[simp]
lemma ofPi_toPi {n : ℕ} (x : ComplexBoxSpace n) : ofPi x.toPi = x := rfl

/-- Zero element of `ComplexBoxSpace n`. -/
instance instZero (n : ℕ) : Zero (ComplexBoxSpace n) := ⟨ofPi 0⟩

/-- Addition on `ComplexBoxSpace n`. -/
instance instAdd (n : ℕ) : Add (ComplexBoxSpace n) :=
  ⟨fun x y ↦ ofPi (x.toPi + y.toPi)⟩

/-- Negation on `ComplexBoxSpace n`. -/
instance instNeg (n : ℕ) : Neg (ComplexBoxSpace n) := ⟨fun x ↦ ofPi (-x.toPi)⟩

/-- Subtraction on `ComplexBoxSpace n`. -/
instance instSub (n : ℕ) : Sub (ComplexBoxSpace n) :=
  ⟨fun x y ↦ ofPi (x.toPi - y.toPi)⟩

/-- Real scalar multiplication on `ComplexBoxSpace n`. -/
instance instSMulReal (n : ℕ) : SMul ℝ (ComplexBoxSpace n) :=
  ⟨fun c x ↦ ofPi (c • x.toPi)⟩

/-- Natural-number scalar multiplication on `ComplexBoxSpace n`. -/
instance instNSmul (n : ℕ) : SMul ℕ (ComplexBoxSpace n) :=
  ⟨fun k x ↦ ofPi (k • x.toPi)⟩

/-- Integer scalar multiplication on `ComplexBoxSpace n`. -/
instance instZSmul (n : ℕ) : SMul ℤ (ComplexBoxSpace n) :=
  ⟨fun k x ↦ ofPi (k • x.toPi)⟩

/-- Box norm on `ComplexBoxSpace n`. -/
instance instNorm (n : ℕ) : Norm (ComplexBoxSpace n) :=
  ⟨fun x ↦ complexVecBoxNorm x.toPi⟩

/-- Underlying coordinate vector of `0 : ComplexBoxSpace n`. -/
@[simp]
lemma zero_toPi (n : ℕ) : (0 : ComplexBoxSpace n).toPi = 0 := rfl

/-- Underlying coordinate vector of `x + y`. -/
@[simp]
lemma add_toPi {n : ℕ} (x y : ComplexBoxSpace n) : (x + y).toPi = x.toPi + y.toPi := rfl

/-- Underlying coordinate vector of `-x`. -/
@[simp]
lemma neg_toPi {n : ℕ} (x : ComplexBoxSpace n) : (-x).toPi = -x.toPi := rfl

/-- Underlying coordinate vector of `x - y`. -/
@[simp]
lemma sub_toPi {n : ℕ} (x y : ComplexBoxSpace n) : (x - y).toPi = x.toPi - y.toPi := rfl

/-- Underlying coordinate vector of `c • x` for `c : ℝ`. -/
@[simp]
lemma smul_real_toPi {n : ℕ} (c : ℝ) (x : ComplexBoxSpace n) :
    (c • x).toPi = c • x.toPi := rfl

/-- Additive commutative group structure on `ComplexBoxSpace n`. -/
instance instAddCommGroup (n : ℕ) : AddCommGroup (ComplexBoxSpace n) where
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  nsmul k a := k • a
  nsmul_zero a := by ext; exact zero_nsmul _
  nsmul_succ k a := by ext; exact succ_nsmul _ _
  zsmul k a := k • a
  zsmul_zero' a := by ext; exact zero_zsmul _
  zsmul_succ' k a := by
    ext i
    change ((k + 1 : ℕ) : ℤ) • a.toPi i = (k : ℤ) • a.toPi i + a.toPi i
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' k a := by
    ext i
    change Int.negSucc k • a.toPi i = -(((k + 1 : ℕ) : ℤ) • a.toPi i)
    simp only [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one]
  neg_add_cancel a := by ext; exact neg_add_cancel _
  add_comm a b := by ext; exact add_comm _ _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _

/-- Real vector space structure on `ComplexBoxSpace n`. -/
instance instModuleReal (n : ℕ) : Module ℝ (ComplexBoxSpace n) where
  one_smul a := by ext i; exact one_smul ℝ (a.toPi i)
  mul_smul c d a := by ext i; exact mul_smul c d (a.toPi i)
  smul_zero c := by ext; exact smul_zero c
  smul_add c a b := by ext i; exact smul_add c (a.toPi i) (b.toPi i)
  add_smul c d a := by ext i; exact add_smul c d (a.toPi i)
  zero_smul a := by ext i; exact zero_smul ℝ (a.toPi i)

/-- Normed space core structure for `ComplexBoxSpace n` over $\mathbb{R}$. -/
theorem core (n : ℕ) : NormedSpace.Core ℝ (ComplexBoxSpace n) where
  norm_eq_zero_iff x := by
    change complexVecBoxNorm x.toPi = 0 ↔ x = 0
    rw [complexVecBoxNorm_eq_zero_iff]
    exact ⟨fun h ↦ ComplexBoxSpace.ext h, fun h ↦ congrArg toPi h⟩
  norm_nonneg x := complexVecBoxNorm_nonneg x.toPi
  norm_smul c x := by
    change complexVecBoxNorm (c • x.toPi) = ‖c‖ * complexVecBoxNorm x.toPi
    rw [complexVecBoxNorm_real_smul, Real.norm_eq_abs]
  norm_triangle x y := complexVecBoxNorm_add_le x.toPi y.toPi

/-- Normed additive commutative group structure on `ComplexBoxSpace n`. -/
instance instNormedAddCommGroup (n : ℕ) : NormedAddCommGroup (ComplexBoxSpace n) :=
  NormedAddCommGroup.ofCore (core n)

/-- Norm on `ComplexBoxSpace n` equals `complexVecBoxNorm x.toPi`. -/
@[simp]
theorem norm_def {n : ℕ} (x : ComplexBoxSpace n) : ‖x‖ = complexVecBoxNorm x.toPi := rfl

/-- Distance on `ComplexBoxSpace n` equals `complexVecBoxNorm (x.toPi - y.toPi)`. -/
@[simp]
theorem dist_def {n : ℕ} (x y : ComplexBoxSpace n) :
    dist x y = complexVecBoxNorm (x.toPi - y.toPi) :=
  dist_eq_norm x y

/-- Real normed space structure on `ComplexBoxSpace n`. -/
instance instNormedSpaceReal (n : ℕ) : NormedSpace ℝ (ComplexBoxSpace n) :=
  NormedSpace.ofCore (core n)

/-- Real linear equivalence `ComplexBoxSpace n ≃ₗ[ℝ] (Fin n → ℂ)`. -/
@[expose] def linearEquivPi (n : ℕ) : ComplexBoxSpace n ≃ₗ[ℝ] (Fin n → ℂ) where
  toFun := toPi
  invFun := ofPi
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Continuous real linear equivalence `ComplexBoxSpace n ≃L[ℝ] (Fin n → ℂ)`. -/
@[expose] def continuousLinearEquivPi (n : ℕ) : ComplexBoxSpace n ≃L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((linearEquivPi n).toLinearMap.mkContinuous 2
      (fun x ↦ norm_le_two_mul_complexVecBoxNorm x.toPi))
    ((linearEquivPi n).symm.toLinearMap.mkContinuous 1 (fun v ↦ by
      change complexVecBoxNorm v ≤ 1 * ‖v‖
      rw [one_mul]
      exact complexVecBoxNorm_le_norm v))
    (fun _ ↦ rfl)
    (fun _ ↦ rfl)

/-- Completeness of `ComplexBoxSpace n` inherited from `Fin n → ℂ`. -/
instance instCompleteSpace (n : ℕ) : CompleteSpace (ComplexBoxSpace n) := by
  refine Metric.complete_of_cauchySeq_tendsto (fun u hu ↦ ?_)
  have huPi : CauchySeq (fun k ↦ (u k).toPi) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
    refine ⟨N, fun k hk m hm ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 := norm_le_two_mul_complexVecBoxNorm ((u k).toPi - (u m).toPi)
    have h2 : complexVecBoxNorm ((u k).toPi - (u m).toPi) < ε / 2 := by
      simpa only [dist_def] using hN k hk m hm
    linarith
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete huPi
  refine ⟨ofPi v, ?_⟩
  rw [Metric.tendsto_atTop] at hv ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hv ε hε
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_def, toPi_ofPi]
  exact lt_of_le_of_lt (complexVecBoxNorm_le_norm ((u k).toPi - v))
    (by simpa only [dist_eq_norm] using hN k hk)

end ComplexBoxSpace

/-! ### Part C: Induced Matrix Operator Norm (`complexMatrixBoxNorm`) -/

private lemma complexBoxNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    complexBoxNorm (∑ j ∈ s, f j) ≤ ∑ j ∈ s, complexBoxNorm (f j) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact le_trans (complexBoxNorm_add_le _ _) (add_le_add le_rfl ih)

private lemma complexBoxNorm_mul_le (a z : ℂ) :
    complexBoxNorm (a * z) ≤ (|a.re| + |a.im|) * complexBoxNorm z := by
  rw [complexBoxNorm_def, max_le_iff]
  have hre : |z.re| ≤ complexBoxNorm z := le_max_left _ _
  have him : |z.im| ≤ complexBoxNorm z := le_max_right _ _
  constructor
  · rw [Complex.mul_re]
    calc
      |a.re * z.re - a.im * z.im|
        ≤ |a.re * z.re| + |a.im * z.im| := abs_sub _ _
      _ = |a.re| * |z.re| + |a.im| * |z.im| := by rw [abs_mul, abs_mul]
      _ ≤ |a.re| * complexBoxNorm z + |a.im| * complexBoxNorm z := by gcongr
      _ = (|a.re| + |a.im|) * complexBoxNorm z := by ring
  · rw [Complex.mul_im]
    calc
      |a.re * z.im + a.im * z.re|
        ≤ |a.re * z.im| + |a.im * z.re| := abs_add_le _ _
      _ = |a.re| * |z.im| + |a.im| * |z.re| := by rw [abs_mul, abs_mul]
      _ ≤ |a.re| * complexBoxNorm z + |a.im| * complexBoxNorm z := by gcongr
      _ = (|a.re| + |a.im|) * complexBoxNorm z := by ring

/-- Entrywise Frobenius-type upper bound on `complexVecBoxNorm (M.mulVec v)`. -/
theorem complexVecBoxNorm_mulVec_entry_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n → ℂ) :
    complexVecBoxNorm (M.mulVec v) ≤
      (∑ i : Fin n, ∑ j : Fin n, (|(M i j).re| + |(M i j).im|)) * complexVecBoxNorm v := by
  have hC : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (|(M i j).re| + |(M i j).im|) :=
    Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦
      add_nonneg (abs_nonneg _) (abs_nonneg _)))
  rw [complexVecBoxNorm_le_iff (mul_nonneg hC (complexVecBoxNorm_nonneg v))]
  intro i
  have hrow : complexBoxNorm ((M.mulVec v) i) ≤
      (∑ j : Fin n, (|(M i j).re| + |(M i j).im|)) * complexVecBoxNorm v := by
    rw [Matrix.mulVec, dotProduct]
    calc
      complexBoxNorm (∑ j : Fin n, M i j * v j)
        ≤ ∑ j : Fin n, complexBoxNorm (M i j * v j) := complexBoxNorm_sum_le _ _
      _ ≤ ∑ j : Fin n, (|(M i j).re| + |(M i j).im|) * complexVecBoxNorm v := by
          refine Finset.sum_le_sum (fun j _ ↦ ?_)
          exact le_trans (complexBoxNorm_mul_le (M i j) (v j))
            (mul_le_mul_of_nonneg_left (complexBoxNorm_apply_le_complexVecBoxNorm v j)
              (add_nonneg (abs_nonneg _) (abs_nonneg _)))
      _ = (∑ j : Fin n, (|(M i j).re| + |(M i j).im|)) * complexVecBoxNorm v := by
          rw [Finset.sum_mul]
  refine le_trans hrow ?_
  refine mul_le_mul_of_nonneg_right ?_ (complexVecBoxNorm_nonneg v)
  exact Finset.single_le_sum (f := fun i' ↦ ∑ j : Fin n, (|(M i' j).re| + |(M i' j).im|))
    (fun i' _ ↦ Finset.sum_nonneg (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)))
    (Finset.mem_univ i)

/-- Continuous $\mathbb{R}$-linear operator on `ComplexBoxSpace n` induced by a complex
$n \times n$ matrix $M$. -/
@[expose] def toComplexBoxCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ComplexBoxSpace n →L[ℝ] ComplexBoxSpace n :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ComplexBoxSpace.ofPi (M.mulVec x.toPi)
      map_add' := fun x y ↦ by
        ext
        simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by
        ext i
        simp only [ComplexBoxSpace.smul_real_toPi, Matrix.mulVec, dotProduct, Pi.smul_apply,
          Complex.real_smul, Finset.mul_sum, RingHom.id_apply]
        refine Finset.sum_congr rfl (fun j _ ↦ ?_)
        ring }
    (∑ i : Fin n, ∑ j : Fin n, (|(M i j).re| + |(M i j).im|))
    (fun x ↦ complexVecBoxNorm_mulVec_entry_bound M x.toPi)

/-- Evaluation of `toComplexBoxCLM M` on `x`. -/
@[simp]
theorem toComplexBoxCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x : ComplexBoxSpace n) :
    toComplexBoxCLM M x = ComplexBoxSpace.ofPi (M.mulVec x.toPi) := rfl

/-- `toComplexBoxCLM` preserves matrix addition. -/
theorem toComplexBoxCLM_add {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    toComplexBoxCLM (M + N) = toComplexBoxCLM M + toComplexBoxCLM N := by
  ext x i
  simp [Matrix.add_mulVec]

/-- `toComplexBoxCLM` preserves matrix subtraction. -/
theorem toComplexBoxCLM_sub {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    toComplexBoxCLM (M - N) = toComplexBoxCLM M - toComplexBoxCLM N := by
  ext x i
  simp [Matrix.sub_mulVec]

/-- `toComplexBoxCLM` preserves real scalar multiplication. -/
theorem toComplexBoxCLM_real_smul {n : ℕ} (c : ℝ) (M : Matrix (Fin n) (Fin n) ℂ) :
    toComplexBoxCLM (c • M) = c • toComplexBoxCLM M := by
  ext x i
  simp only [toComplexBoxCLM_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
    Complex.real_smul, ComplexBoxSpace.smul_real_toPi, Pi.smul_apply, Finset.mul_sum,
    FunLike.coe_smul]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  ring

/-- `toComplexBoxCLM` sends matrix multiplication to operator composition. -/
theorem toComplexBoxCLM_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    toComplexBoxCLM (M * N) = (toComplexBoxCLM M).comp (toComplexBoxCLM N) := by
  ext x i
  simp [Matrix.mulVec_mulVec]

/-- `toComplexBoxCLM 1` is the identity operator on `ComplexBoxSpace n`. -/
@[simp]
theorem toComplexBoxCLM_one (n : ℕ) :
    toComplexBoxCLM (1 : Matrix (Fin n) (Fin n) ℂ) =
      ContinuousLinearMap.id ℝ (ComplexBoxSpace n) := by
  ext x i
  simp

/-- Induced operator norm $\|M\|_\infty = \sup_{\|v\|_\infty \le 1} \|M v\|_\infty$ of a complex
$n \times n$ matrix with respect to `complexVecBoxNorm`. -/
@[expose] def complexMatrixBoxNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ‖toComplexBoxCLM M‖

/-- Definitional formula for `complexMatrixBoxNorm`. -/
theorem complexMatrixBoxNorm_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    complexMatrixBoxNorm M = ‖toComplexBoxCLM M‖ := rfl

/-- Nonnegativity of `complexMatrixBoxNorm`. -/
theorem complexMatrixBoxNorm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ complexMatrixBoxNorm M :=
  norm_nonneg _

/-- Operator norm inequality
`complexVecBoxNorm (M.mulVec v) ≤ complexMatrixBoxNorm M * complexVecBoxNorm v`. -/
theorem complexVecBoxNorm_mulVec_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    complexVecBoxNorm (M.mulVec v) ≤ complexMatrixBoxNorm M * complexVecBoxNorm v :=
  (toComplexBoxCLM M).le_opNorm (ComplexBoxSpace.ofPi v)

/-- Upper bound `complexMatrixBoxNorm M ≤ C` from a uniform vector bound. -/
theorem complexMatrixBoxNorm_le_of_mulVec_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ v : Fin n → ℂ, complexVecBoxNorm (M.mulVec v) ≤ C * complexVecBoxNorm v) :
    complexMatrixBoxNorm M ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (fun x ↦ h (ComplexBoxSpace.toPi x))

/-- Triangle inequality for `complexMatrixBoxNorm`. -/
theorem complexMatrixBoxNorm_add_le {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    complexMatrixBoxNorm (M + N) ≤ complexMatrixBoxNorm M + complexMatrixBoxNorm N := by
  rw [complexMatrixBoxNorm, toComplexBoxCLM_add]
  exact norm_add_le _ _

/-- Subadditivity for subtraction under `complexMatrixBoxNorm`. -/
theorem complexMatrixBoxNorm_sub_le {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    complexMatrixBoxNorm (M - N) ≤ complexMatrixBoxNorm M + complexMatrixBoxNorm N := by
  rw [complexMatrixBoxNorm, toComplexBoxCLM_sub]
  exact norm_sub_le _ _

/-- Real scalar homogeneity of `complexMatrixBoxNorm`. -/
theorem complexMatrixBoxNorm_real_smul {n : ℕ} (c : ℝ) (M : Matrix (Fin n) (Fin n) ℂ) :
    complexMatrixBoxNorm (c • M) = |c| * complexMatrixBoxNorm M := by
  rw [complexMatrixBoxNorm, toComplexBoxCLM_real_smul, norm_smul, Real.norm_eq_abs]
  rfl

/-- Submultiplicativity
`complexMatrixBoxNorm (M * N) ≤ complexMatrixBoxNorm M * complexMatrixBoxNorm N`. -/
theorem complexMatrixBoxNorm_mul_le {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    complexMatrixBoxNorm (M * N) ≤ complexMatrixBoxNorm M * complexMatrixBoxNorm N := by
  rw [complexMatrixBoxNorm, toComplexBoxCLM_mul]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- `complexMatrixBoxNorm 1 ≤ 1`. -/
theorem complexMatrixBoxNorm_one_le (n : ℕ) :
    complexMatrixBoxNorm (1 : Matrix (Fin n) (Fin n) ℂ) ≤ 1 := by
  rw [complexMatrixBoxNorm, toComplexBoxCLM_one]
  exact ContinuousLinearMap.norm_id_le

/-- Lower bound `complexVecBoxNorm (M.mulVec v) ≤ complexMatrixBoxNorm M` when
`complexVecBoxNorm v = 1`. -/
theorem le_complexMatrixBoxNorm_of_unit_mulVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    {v : Fin n → ℂ} (hv : complexVecBoxNorm v = 1) :
    complexVecBoxNorm (M.mulVec v) ≤ complexMatrixBoxNorm M := by
  simpa only [hv, mul_one] using complexVecBoxNorm_mulVec_le M v

/-! ### Part D: Complex Rectangular Interval Vectors, Matrices, and Boxes -/

/-- An $n$-dimensional complex rectangular interval vector $(I_1, \dots, I_n)$. -/
abbrev ComplexIntervalVec (n : ℕ) := Fin n → ComplexRectInterval

/-- An $n \times n$ complex rectangular interval matrix. -/
abbrev ComplexIntervalMat (n : ℕ) := Matrix (Fin n) (Fin n) ComplexRectInterval

/-- Pointwise membership $v \in I$ for a complex vector $v : \mathrm{Fin}\ n \to \mathbb{C}$ in a
`ComplexIntervalVec n`. -/
@[expose] def memComplexIntervalVec {n : ℕ} (I : ComplexIntervalVec n) (v : Fin n → ℂ) : Prop :=
  ∀ i : Fin n, (I i).mem (v i)

/-- Entrywise membership $M \in A$ for a complex matrix $M$ in a `ComplexIntervalMat n`. -/
@[expose] def memComplexIntervalMat {n : ℕ} (A : ComplexIntervalMat n)
    (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j : Fin n, (A i j).mem (M i j)

/-- Magnitude $\max\{|\Re(Z)|, |\Im(Z)|\}$ of a single `ComplexRectInterval`. -/
@[expose] def complexRectNorm (Z : ComplexRectInterval) : ℝ := max Z.re.abs.hi Z.im.abs.hi

/-- Definitional formula for `complexRectNorm`. -/
theorem complexRectNorm_def (Z : ComplexRectInterval) :
    complexRectNorm Z = max Z.re.abs.hi Z.im.abs.hi := rfl

/-- Nonnegativity of `complexRectNorm`. -/
theorem complexRectNorm_nonneg (Z : ComplexRectInterval) : 0 ≤ complexRectNorm Z :=
  le_trans (le_trans Z.re.abs_lo_nonneg Z.re.abs.le) (le_max_left _ _)

/-- Every member $z \in Z$ satisfies `complexBoxNorm z ≤ complexRectNorm Z`. -/
theorem complexBoxNorm_le_complexRectNorm {Z : ComplexRectInterval} {z : ℂ} (hz : Z.mem z) :
    complexBoxNorm z ≤ complexRectNorm Z :=
  max_le (le_trans (RealInterval.abs_le_of_mem hz.1) (le_max_left _ _))
    (le_trans (RealInterval.abs_le_of_mem hz.2) (le_max_right _ _))

/-- Interval vector norm $\|I\|_\infty = \max_{1 \le i \le n} \max\{|\Re(I_i)|, |\Im(I_i)|\}$. -/
@[expose] def complexIntervalVecNorm {n : ℕ} (I : ComplexIntervalVec n) : ℝ :=
  ⨆ i : Fin n, complexRectNorm (I i)

/-- Definitional formula for `complexIntervalVecNorm`. -/
theorem complexIntervalVecNorm_def {n : ℕ} (I : ComplexIntervalVec n) :
    complexIntervalVecNorm I = ⨆ i : Fin n, complexRectNorm (I i) := rfl

/-- Nonnegativity of `complexIntervalVecNorm`. -/
theorem complexIntervalVecNorm_nonneg {n : ℕ} (I : ComplexIntervalVec n) :
    0 ≤ complexIntervalVecNorm I := by
  cases isEmpty_or_nonempty (Fin n)
  · simp [complexIntervalVecNorm]
  · obtain ⟨i⟩ := ‹Nonempty (Fin n)›
    exact le_trans (complexRectNorm_nonneg (I i))
      (le_ciSup ((Set.range fun j ↦ complexRectNorm (I j)).toFinite.bddAbove) i)

/-- Every member $v \in I$ satisfies `complexVecBoxNorm v ≤ complexIntervalVecNorm I`. -/
theorem complexVecBoxNorm_le_complexIntervalVecNorm {n : ℕ} {I : ComplexIntervalVec n}
    {v : Fin n → ℂ} (hv : memComplexIntervalVec I v) :
    complexVecBoxNorm v ≤ complexIntervalVecNorm I := by
  rw [complexVecBoxNorm_le_iff (complexIntervalVecNorm_nonneg I)]
  intro i
  exact le_trans (complexBoxNorm_le_complexRectNorm (hv i))
    (le_ciSup ((Set.range fun j ↦ complexRectNorm (I j)).toFinite.bddAbove) i)

/-- The closed box $x + rB = \{z \in \mathbb{C}^n : \|z - x\|_\infty \le r\}$ in `Fin n → ℂ`. -/
@[expose] def closedComplexBox {n : ℕ} (x : Fin n → ℂ) (r : ℝ) : Set (Fin n → ℂ) :=
  {z | complexVecBoxNorm (z - x) ≤ r}

/-- Membership characterization for `closedComplexBox x r`. -/
@[simp]
theorem mem_closedComplexBox_iff {n : ℕ} (x z : Fin n → ℂ) (r : ℝ) :
    z ∈ closedComplexBox x r ↔ complexVecBoxNorm (z - x) ≤ r := Iff.rfl

/-- Center membership `x ∈ closedComplexBox x r` for `0 ≤ r`. -/
theorem self_mem_closedComplexBox {n : ℕ} (x : Fin n → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    x ∈ closedComplexBox x r := by
  simp [hr]

/-- Nonemptiness of `closedComplexBox x r` for `0 ≤ r`. -/
theorem closedComplexBox_nonempty {n : ℕ} (x : Fin n → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (closedComplexBox x r).Nonempty :=
  ⟨x, self_mem_closedComplexBox x hr⟩

/-- Convexity of `closedComplexBox x r` over $\mathbb{R}$. -/
theorem closedComplexBox_convex {n : ℕ} (x : Fin n → ℂ) (r : ℝ) :
    Convex ℝ (closedComplexBox x r) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_closedComplexBox_iff] at hz₁ hz₂ ⊢
  have hid : (a • z₁ + b • z₂) - x = a • (z₁ - x) + b • (z₂ - x) := by
    calc
      (a • z₁ + b • z₂) - x = (a • z₁ + b • z₂) - (a + b) • x := by rw [hab, one_smul]
      _ = a • (z₁ - x) + b • (z₂ - x) := by simp only [add_smul, smul_sub]; abel
  rw [hid]
  calc
    complexVecBoxNorm (a • (z₁ - x) + b • (z₂ - x))
      ≤ complexVecBoxNorm (a • (z₁ - x)) + complexVecBoxNorm (b • (z₂ - x)) :=
          complexVecBoxNorm_add_le _ _
    _ = |a| * complexVecBoxNorm (z₁ - x) + |b| * complexVecBoxNorm (z₂ - x) := by
        rw [complexVecBoxNorm_real_smul, complexVecBoxNorm_real_smul]
    _ = a * complexVecBoxNorm (z₁ - x) + b * complexVecBoxNorm (z₂ - x) := by
        rw [abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r + b * r := by gcongr
    _ = (a + b) * r := by ring
    _ = r := by rw [hab, one_mul]

/-- Compactness of `closedComplexBox x r` in `Fin n → ℂ`. -/
theorem closedComplexBox_isCompact {n : ℕ} (x : Fin n → ℂ) (r : ℝ) :
    IsCompact (closedComplexBox x r) := by
  have hcont : Continuous (fun z : Fin n → ℂ ↦ complexVecBoxNorm (z - x)) := by
    have h1 : Continuous (fun z : Fin n → ℂ ↦
        (ComplexBoxSpace.continuousLinearEquivPi n).symm (z - x)) :=
      (ComplexBoxSpace.continuousLinearEquivPi n).symm.continuous.comp
        (continuous_id.sub continuous_const)
    exact h1.norm
  have hclosed : IsClosed (closedComplexBox x r) := isClosed_le hcont continuous_const
  refine (isCompact_closedBall x (2 * r)).of_isClosed_subset hclosed (fun z hz ↦ ?_)
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact le_trans (norm_le_two_mul_complexVecBoxNorm (z - x))
    (mul_le_mul_of_nonneg_left hz (by norm_num))

/-- The unit complex box $B = ([-1, 1] + i[-1, 1])^n$. -/
@[expose] def unitComplexBox (n : ℕ) : ComplexIntervalVec n :=
  fun _ ↦ ⟨RealInterval.unitInterval, RealInterval.unitInterval⟩

/-- The scaled complex box $r B = ([-r, r] + i[-r, r])^n$ for `0 ≤ r`. -/
@[expose] def scaleComplexBox (r : ℝ) (hr : 0 ≤ r) (n : ℕ) : ComplexIntervalVec n :=
  fun _ ↦ ⟨RealInterval.ofMidRad 0 r hr, RealInterval.ofMidRad 0 r hr⟩

/-- Componentwise formula for `scaleComplexBox`. -/
theorem scaleComplexBox_apply (r : ℝ) (hr : 0 ≤ r) (n : ℕ) (i : Fin n) :
    scaleComplexBox r hr n i = ⟨RealInterval.ofMidRad 0 r hr, RealInterval.ofMidRad 0 r hr⟩ := rfl

/-- `scaleComplexBox 1 zero_le_one n = unitComplexBox n`. -/
theorem scaleComplexBox_one (n : ℕ) : scaleComplexBox 1 zero_le_one n = unitComplexBox n := by
  ext i <;> simp [scaleComplexBox, unitComplexBox]

/-- Membership in `scaleComplexBox r hr n` is equivalent to `complexVecBoxNorm v ≤ r`. -/
theorem memComplexIntervalVec_scaleComplexBox_iff {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (v : Fin n → ℂ) :
    memComplexIntervalVec (scaleComplexBox r hr n) v ↔ complexVecBoxNorm v ≤ r := by
  rw [memComplexIntervalVec, complexVecBoxNorm_le_iff hr]
  refine forall_congr' (fun i ↦ ?_)
  simp [scaleComplexBox, ComplexRectInterval.mem_def, RealInterval.mem_ofMidRad_iff,
    complexBoxNorm_def, max_le_iff]

/-- Central symmetry of `scaleComplexBox`:
`v ∈ scaleComplexBox r hr n → -v ∈ scaleComplexBox r hr n`. -/
theorem memComplexIntervalVec_scaleComplexBox_neg {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {v : Fin n → ℂ}
    (hv : memComplexIntervalVec (scaleComplexBox r hr n) v) :
    memComplexIntervalVec (scaleComplexBox r hr n) (-v) := by
  rw [memComplexIntervalVec_scaleComplexBox_iff hr, complexVecBoxNorm_neg] at *
  exact hv

/-- The centered complex interval box $x + r B$. -/
@[expose] def centerComplexBox {n : ℕ} (x : Fin n → ℂ) (r : ℝ) (hr : 0 ≤ r) :
    ComplexIntervalVec n :=
  fun i ↦ ⟨RealInterval.ofMidRad (x i).re r hr, RealInterval.ofMidRad (x i).im r hr⟩

/-- Membership in `centerComplexBox x r hr` is equivalent to `z ∈ closedComplexBox x r`. -/
theorem memComplexIntervalVec_centerComplexBox_iff {n : ℕ} (x : Fin n → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (z : Fin n → ℂ) :
    memComplexIntervalVec (centerComplexBox x r hr) z ↔ z ∈ closedComplexBox x r := by
  rw [memComplexIntervalVec, mem_closedComplexBox_iff, complexVecBoxNorm_le_iff hr]
  refine forall_congr' (fun i ↦ ?_)
  simp [centerComplexBox, ComplexRectInterval.mem_def, RealInterval.mem_ofMidRad_iff,
    complexBoxNorm_def, max_le_iff]

/-! ### Part E: Interval Vector and Interval Matrix Arithmetic -/

/-- Componentwise addition of complex interval vectors. -/
@[expose] def complexIntervalVecAdd {n : ℕ} (I J : ComplexIntervalVec n) :
    ComplexIntervalVec n :=
  fun i ↦ (I i).add (J i)

/-- Componentwise formula for `complexIntervalVecAdd`. -/
theorem complexIntervalVecAdd_apply {n : ℕ} (I J : ComplexIntervalVec n) (i : Fin n) :
    complexIntervalVecAdd I J i = (I i).add (J i) := rfl

/-- Inclusion soundness for `complexIntervalVecAdd`. -/
theorem mem_complexIntervalVecAdd {n : ℕ} {I J : ComplexIntervalVec n} {u v : Fin n → ℂ}
    (hu : memComplexIntervalVec I u) (hv : memComplexIntervalVec J v) :
    memComplexIntervalVec (complexIntervalVecAdd I J) (u + v) :=
  fun i ↦ ComplexRectInterval.mem_add (hu i) (hv i)

/-- Entrywise subtraction of complex interval matrices. -/
@[expose] def complexIntervalMatSub {n : ℕ} (A B : ComplexIntervalMat n) :
    ComplexIntervalMat n :=
  fun i j ↦ (A i j).sub (B i j)

/-- Entrywise formula for `complexIntervalMatSub`. -/
theorem complexIntervalMatSub_apply {n : ℕ} (A B : ComplexIntervalMat n) (i j : Fin n) :
    complexIntervalMatSub A B i j = (A i j).sub (B i j) := rfl

/-- Inclusion soundness for `complexIntervalMatSub`. -/
theorem mem_complexIntervalMatSub {n : ℕ} {A B : ComplexIntervalMat n}
    {M N : Matrix (Fin n) (Fin n) ℂ}
    (hM : memComplexIntervalMat A M) (hN : memComplexIntervalMat B N) :
    memComplexIntervalMat (complexIntervalMatSub A B) (M - N) :=
  fun i j ↦ ComplexRectInterval.mem_sub (hM i j) (hN i j)

/-- Singleton identity interval matrix `Id`. -/
@[expose] def complexIntervalMatId (n : ℕ) : ComplexIntervalMat n :=
  fun i j ↦ ComplexRectInterval.singleton ((1 : Matrix (Fin n) (Fin n) ℂ) i j)

/-- Entrywise formula for `complexIntervalMatId`. -/
theorem complexIntervalMatId_apply (n : ℕ) (i j : Fin n) :
    complexIntervalMatId n i j =
      ComplexRectInterval.singleton ((1 : Matrix (Fin n) (Fin n) ℂ) i j) := rfl

/-- Inclusion soundness for `complexIntervalMatId`. -/
theorem mem_complexIntervalMatId (n : ℕ) :
    memComplexIntervalMat (complexIntervalMatId n) (1 : Matrix (Fin n) (Fin n) ℂ) :=
  fun _ _ ↦ (ComplexRectInterval.mem_singleton _ _).mpr rfl

/-- Finite sum in `ComplexRectInterval` over `Fin n`. -/
@[expose] def finComplexRectSum {n : ℕ} (f : Fin n → ComplexRectInterval) :
    ComplexRectInterval :=
  Fin.foldl n (fun acc k ↦ acc.add (f k)) (ComplexRectInterval.singleton 0)

/-- Definitional formula for `finComplexRectSum`. -/
theorem finComplexRectSum_def {n : ℕ} (f : Fin n → ComplexRectInterval) :
    finComplexRectSum f =
      Fin.foldl n (fun acc k ↦ acc.add (f k)) (ComplexRectInterval.singleton 0) := rfl

/-- Inclusion soundness of `finComplexRectSum` with respect to `Finset.univ.sum`. -/
theorem mem_finComplexRectSum {n : ℕ} {f : Fin n → ComplexRectInterval} {g : Fin n → ℂ}
    (hg : ∀ k, (f k).mem (g k)) :
    (finComplexRectSum f).mem (∑ k : Fin n, g k) := by
  induction n with
  | zero =>
    simp [finComplexRectSum]
  | succ m ih =>
    rw [finComplexRectSum, Fin.foldl_succ_last, Fin.sum_univ_castSucc]
    exact ComplexRectInterval.mem_add
      (ih (fun k ↦ hg k.castSucc)) (hg (Fin.last m))

/-- Left multiplication of an interval matrix $A$ by a point matrix
$Y \in \mathbb{C}^{n \times n}$. -/
@[expose] def matComplexIntervalMatMul {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    (A : ComplexIntervalMat n) : ComplexIntervalMat n :=
  fun i j ↦
    finComplexRectSum (fun k ↦ (ComplexRectInterval.singleton (Y i k)).mul (A k j))

/-- Entrywise formula for `matComplexIntervalMatMul`. -/
theorem matComplexIntervalMatMul_apply {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    (A : ComplexIntervalMat n) (i j : Fin n) :
    matComplexIntervalMatMul Y A i j =
      finComplexRectSum (fun k ↦ (ComplexRectInterval.singleton (Y i k)).mul (A k j)) := rfl

/-- Inclusion soundness for `matComplexIntervalMatMul`. -/
theorem mem_matComplexIntervalMatMul {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    {A : ComplexIntervalMat n} {M : Matrix (Fin n) (Fin n) ℂ} (hM : memComplexIntervalMat A M) :
    memComplexIntervalMat (matComplexIntervalMatMul Y A) (Y * M) := by
  intro i j
  rw [Matrix.mul_apply]
  refine mem_finComplexRectSum (fun k ↦ ?_)
  exact ComplexRectInterval.mem_mul ((ComplexRectInterval.mem_singleton _ _).mpr rfl) (hM k j)

/-- Multiplication of an interval matrix $A$ by an interval vector $I$. -/
@[expose] def complexIntervalMatMulVec {n : ℕ} (A : ComplexIntervalMat n)
    (I : ComplexIntervalVec n) : ComplexIntervalVec n :=
  fun i ↦ finComplexRectSum (fun j ↦ (A i j).mul (I j))

/-- Componentwise formula for `complexIntervalMatMulVec`. -/
theorem complexIntervalMatMulVec_apply {n : ℕ} (A : ComplexIntervalMat n)
    (I : ComplexIntervalVec n) (i : Fin n) :
    complexIntervalMatMulVec A I i = finComplexRectSum (fun j ↦ (A i j).mul (I j)) := rfl

/-- Inclusion soundness for `complexIntervalMatMulVec`. -/
theorem mem_complexIntervalMatMulVec {n : ℕ} {A : ComplexIntervalMat n}
    {M : Matrix (Fin n) (Fin n) ℂ} {I : ComplexIntervalVec n} {v : Fin n → ℂ}
    (hM : memComplexIntervalMat A M) (hv : memComplexIntervalVec I v) :
    memComplexIntervalVec (complexIntervalMatMulVec A I) (M.mulVec v) := by
  intro i
  rw [Matrix.mulVec, dotProduct]
  exact mem_finComplexRectSum (fun j ↦ ComplexRectInterval.mem_mul (hM i j) (hv j))

end

end NumericalAnalysis
