module

public import Mathlib.Algebra.Star.Free
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
import TauCeti.RingTheory.Semisimple.DoubleCentralizer

/-!
# Full Fock Space, Row Operator Tuples, and Burnside's Irreducibility Criterion

This module develops the full Fock space (free Hardy space) $\ell^2(\mathbb{F}_d^+)$ over $d$
noncommuting variables together with its left and right creation operators, word-reversal unitary,
Cuntz–Toeplitz vacuum defect identity, general row contractions, row isometries, row coisometries,
and Cuntz tuples on Hilbert spaces and in $\mathrm{C}^*$-algebras, cyclic vectors and topological
irreducibility of operator tuples, and Burnside's finite-dimensional irreducibility theorem:

1. **Full Fock space and word-reversal unitary**: `PaperLib.CStarAlgebra.FreeHardySpace`,
   orthonormal word basis `PaperLib.CStarAlgebra.FreeHardySpace.basisVec`,
   `PaperLib.CStarAlgebra.FreeHardySpace.hilbertBasis`, vacuum vector
   `PaperLib.CStarAlgebra.FreeHardySpace.vacuum`, infinite-dimensionality for $d > 0$
   (`PaperLib.CStarAlgebra.FreeHardySpace.not_finiteDimensional`), and involutive unitary
   `PaperLib.CStarAlgebra.FreeHardySpace.wordReversal`.
2. **Left and right creation operators and vacuum projection**:
   `PaperLib.CStarAlgebra.FreeHardySpace.leftCreation`,
   `PaperLib.CStarAlgebra.FreeHardySpace.rightCreation`, isometricity, Cuntz–Toeplitz orthogonality
   relations, rank-one compact projection `PaperLib.CStarAlgebra.FreeHardySpace.vacuumProj` with
   defect identity `PaperLib.CStarAlgebra.FreeHardySpace.one_sub_sum_leftCreation_mul_adjoint`,
   left-right commutation `PaperLib.CStarAlgebra.FreeHardySpace.leftCreation_mul_rightCreation`, and
   word-reversal conjugation
   `PaperLib.CStarAlgebra.FreeHardySpace.wordReversal_conj_leftCreation`.
3. **Row contractions, row isometries, row coisometries, and Cuntz tuples**:
   `PaperLib.ContinuousLinearMap.rowCLM`, `PaperLib.ContinuousLinearMap.colCLM`,
   `PaperLib.ContinuousLinearMap.IsRowContraction`, `PaperLib.ContinuousLinearMap.IsRowIsometry`,
   `PaperLib.ContinuousLinearMap.IsRowCoisometry`, `PaperLib.ContinuousLinearMap.IsCuntzTuple`, and
   abstract $\mathrm{C}^*$-algebraic counterparts `PaperLib.CStarAlgebra.IsRowIsometryTuple` and
   `PaperLib.CStarAlgebra.IsCuntzTuple`.
4. **Cyclic vectors, irreducible operator tuples, and Burnside's theorem**:
   `PaperLib.ContinuousLinearMap.IsCyclicTupleVector`,
   `PaperLib.ContinuousLinearMap.IsIrreducibleTuple`, adjoint and cyclic-vector characterizations,
   similarity invariance, Burnside's density theorem
   `PaperLib.ContinuousLinearMap.isIrreducibleTuple_iff_adjoin_eq_top`, and concrete nontrivial
   separating witnesses on $\mathbb{C}^2$.

## Main definitions

* `PaperLib.CStarAlgebra.FreeHardySpace`, `PaperLib.CStarAlgebra.FreeHardySpace.basisVec`,
  `PaperLib.CStarAlgebra.FreeHardySpace.hilbertBasis`,
  `PaperLib.CStarAlgebra.FreeHardySpace.vacuum`,
  `PaperLib.CStarAlgebra.FreeHardySpace.wordReversal`.
* `PaperLib.CStarAlgebra.FreeHardySpace.leftCreation`,
  `PaperLib.CStarAlgebra.FreeHardySpace.rightCreation`,
  `PaperLib.CStarAlgebra.FreeHardySpace.vacuumProj`.
* `PaperLib.ContinuousLinearMap.rowCLM`, `PaperLib.ContinuousLinearMap.colCLM`,
  `PaperLib.ContinuousLinearMap.IsRowContraction`, `PaperLib.ContinuousLinearMap.IsRowIsometry`,
  `PaperLib.ContinuousLinearMap.IsRowCoisometry`, `PaperLib.ContinuousLinearMap.IsCuntzTuple`.
* `PaperLib.CStarAlgebra.IsRowIsometryTuple`, `PaperLib.CStarAlgebra.IsCuntzTuple`.
* `PaperLib.ContinuousLinearMap.IsCyclicTupleVector`,
  `PaperLib.ContinuousLinearMap.IsIrreducibleTuple`.

## Main results

* `PaperLib.CStarAlgebra.FreeHardySpace.orthonormal_basisVec`,
  `PaperLib.CStarAlgebra.FreeHardySpace.dense_span_basisVec`,
  `PaperLib.CStarAlgebra.FreeHardySpace.ext_basisVec`,
  `PaperLib.CStarAlgebra.FreeHardySpace.not_finiteDimensional`.
* `PaperLib.CStarAlgebra.FreeHardySpace.isometry_leftCreation`,
  `PaperLib.CStarAlgebra.FreeHardySpace.isometry_rightCreation`,
  `PaperLib.CStarAlgebra.FreeHardySpace.adjoint_leftCreation_mul_leftCreation`,
  `PaperLib.CStarAlgebra.FreeHardySpace.adjoint_rightCreation_mul_rightCreation`,
  `PaperLib.CStarAlgebra.FreeHardySpace.isCompactOperator_vacuumProj`,
  `PaperLib.CStarAlgebra.FreeHardySpace.one_sub_sum_leftCreation_mul_adjoint`,
  `PaperLib.CStarAlgebra.FreeHardySpace.leftCreation_mul_rightCreation`,
  `PaperLib.CStarAlgebra.FreeHardySpace.wordReversal_conj_leftCreation`.
* `PaperLib.ContinuousLinearMap.isRowContraction_iff_forall_sum_norm_sq_le`,
  `PaperLib.ContinuousLinearMap.isRowContraction_iff_sum_mul_adjoint_le_one`,
  `PaperLib.ContinuousLinearMap.isRowIsometry_iff_adjoint_mul_self`,
  `PaperLib.ContinuousLinearMap.isRowIsometry_iff_adjoint_mul_eq`,
  `PaperLib.ContinuousLinearMap.isRowIsometry_leftCreation`,
  `PaperLib.ContinuousLinearMap.isRowCoisometry_iff_rowCLM_mul_adjoint`,
  `PaperLib.ContinuousLinearMap.isRowCoisometry_iff_isometry_colCLM`,
  `PaperLib.ContinuousLinearMap.not_isRowCoisometry_leftCreation`,
  `PaperLib.ContinuousLinearMap.isCuntzTuple_iff_bijective_and_isRowIsometry`.
* `PaperLib.CStarAlgebra.isRowIsometryTuple_clm_iff`,
  `PaperLib.CStarAlgebra.isCuntzTuple_clm_iff`.
* `PaperLib.ContinuousLinearMap.isIrreducibleTuple_adjoint_iff`,
  `PaperLib.ContinuousLinearMap.isIrreducibleTuple_iff_forall_isCyclicTupleVector`,
  `PaperLib.ContinuousLinearMap.isIrreducibleTuple_iff_adjoin_eq_top`,
  `PaperLib.ContinuousLinearMap.exists_isRowCoisometry_and_isIrreducibleTuple_fin_two`,
  `PaperLib.ContinuousLinearMap.exists_not_isRowCoisometry_and_not_isIrreducibleTuple_fin_two`.

## References

* K. R. Davidson, *$C^*$-Algebras by Example*, Fields Inst. Monogr., Amer. Math. Soc. (1996).
  DOI: `10.1090/fim/006`.
* G. Popescu, *Multi-analytic operators on Fock spaces*, Math. Ann. (1995).
  DOI: `10.1007/bf01460977`.
* K. R. Davidson and D. R. Pitts, *The algebraic structure of non-commutative analytic Toeplitz
  algebras*, Math. Ann. (1998). DOI: `10.1007/s002080050188`.
* W. Arveson, *Subalgebras of $C^*$-algebras III: Multivariable operator theory*, Acta Math. (1998).
  DOI: `10.1007/bf02392585`.
* P. R. Halmos, *A Hilbert Space Problem Book*, Grad. Texts in Math., Springer (1982).
  DOI: `10.1007/978-1-4684-9330-6`.
-/

public section

open scoped InnerProductSpace ENNReal

namespace PaperLib

namespace CStarAlgebra

/-- The full Fock space (free Hardy space) $\ell^2(\mathbb{F}_d^+)$ over $d$ noncommuting variables,
realized as the complex Hilbert space of square-summable functions on `FreeMonoid (Fin d)`. -/
abbrev FreeHardySpace (d : ℕ) : Type := lp (fun _ : FreeMonoid (Fin d) ↦ ℂ) 2

namespace FreeHardySpace

/-- Computable decidable equality on `FreeMonoid α` induced from `List α` (scoped to
`PaperLib.CStarAlgebra.FreeHardySpace` to avoid global typeclass overlap on `FreeMonoid`). -/
scoped instance instDecidableEqFreeMonoid {α : Type*} [DecidableEq α] :
    DecidableEq (FreeMonoid α) :=
  fun a b ↦ decidable_of_iff (a.toList = b.toList) FreeMonoid.ext_iff.symm

open scoped PaperLib.CStarAlgebra.FreeHardySpace

/-! ### 1. Orthonormal word basis, vacuum vector, and word-reversal unitary -/

/-- The canonical orthonormal basis vector $e_w \in \ell^2(\mathbb{F}_d^+)$ supported at a word
$w \in \mathbb{F}_d^+$. -/
noncomputable def basisVec {d : ℕ} (w : FreeMonoid (Fin d)) : FreeHardySpace d :=
  lp.single (E := fun _ : FreeMonoid (Fin d) ↦ ℂ) 2 w 1

/-- Definitional characterization of `FreeHardySpace.basisVec` via `lp.single`. -/
lemma basisVec_def {d : ℕ} (w : FreeMonoid (Fin d)) :
    basisVec w = lp.single (E := fun _ : FreeMonoid (Fin d) ↦ ℂ) 2 w 1 := by rfl

@[simp, grind =] lemma basisVec_apply {d : ℕ} (w u : FreeMonoid (Fin d)) [Decidable (u = w)] :
    basisVec w u = if u = w then 1 else 0 := by
  by_cases h : u = w <;> simp [basisVec_def, lp.single_apply, h]

@[simp] lemma norm_basisVec {d : ℕ} (w : FreeMonoid (Fin d)) : ‖basisVec w‖ = 1 := by
  rw [basisVec_def, lp.norm_single (by norm_num : 0 < (2 : ℝ≥0∞)), norm_one]

@[simp] lemma inner_basisVec {d : ℕ} (u v : FreeMonoid (Fin d)) [Decidable (u = v)] :
    ⟪basisVec (d := d) u, basisVec v⟫_ℂ = if u = v then 1 else 0 := by
  rw [basisVec_def, lp.inner_single_left, basisVec_apply]
  by_cases h : u = v <;> simp [h]

/-- The word vectors `basisVec` form an orthonormal family in `FreeHardySpace d`. -/
theorem orthonormal_basisVec (d : ℕ) : Orthonormal ℂ (basisVec (d := d)) :=
  orthonormal_iff_ite.mpr fun u v ↦ by classical exact inner_basisVec (d := d) u v

/-- The canonical Hilbert basis of `FreeHardySpace d` indexed by words in `FreeMonoid (Fin d)`. -/
noncomputable def hilbertBasis (d : ℕ) : HilbertBasis (FreeMonoid (Fin d)) ℂ (FreeHardySpace d) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (FreeHardySpace d))

/-- Definitional characterization of `FreeHardySpace.hilbertBasis` via `HilbertBasis.ofRepr`. -/
lemma hilbertBasis_def (d : ℕ) :
    hilbertBasis d = HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (FreeHardySpace d)) := by rfl

@[simp, grind =] lemma hilbertBasis_apply {d : ℕ} (w : FreeMonoid (Fin d)) :
    hilbertBasis d w = basisVec w := by
  rw [← (hilbertBasis d).repr_symm_single w, hilbertBasis_def]; rfl

/-- The linear span of the word basis vectors is dense in `FreeHardySpace d`. -/
theorem dense_span_basisVec (d : ℕ) :
    Dense (Submodule.span ℂ (Set.range (basisVec (d := d))) : Set (FreeHardySpace d)) := by
  have hEq : (basisVec (d := d)) = ⇑(hilbertBasis d) := funext fun w ↦ (hilbertBasis_apply w).symm
  rw [hEq, dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, (hilbertBasis d).dense_span,
    Submodule.top_coe]

/-- Two continuous linear maps out of `FreeHardySpace d` into a Hausdorff topological module agree
whenever they agree on every word basis vector `basisVec w`. -/
theorem ext_basisVec {d : ℕ} {F : Type*} [AddCommMonoid F] [Module ℂ F]
    [TopologicalSpace F] [T2Space F] {S T : FreeHardySpace d →L[ℂ] F}
    (h : ∀ w : FreeMonoid (Fin d), S (basisVec w) = T (basisVec w)) : S = T :=
  lp.ext_continuousLinearMap (by norm_num) fun w ↦ by ext; exact h w

/-- The vacuum vector $e_1 \in \ell^2(\mathbb{F}_d^+)$ corresponding to the empty word $1$. -/
noncomputable def vacuum (d : ℕ) : FreeHardySpace d := basisVec 1

/-- Definitional characterization of `FreeHardySpace.vacuum` as `basisVec 1`. -/
lemma vacuum_def (d : ℕ) : vacuum d = basisVec 1 := by rfl

@[simp] lemma norm_vacuum (d : ℕ) : ‖vacuum d‖ = 1 := norm_basisVec 1

/-- The vacuum vector in `FreeHardySpace d` is nonzero. -/
theorem vacuum_ne_zero (d : ℕ) : vacuum d ≠ 0 := by
  intro h; linarith [norm_vacuum d, show ‖vacuum d‖ = 0 by simp [h]]

/-- For every arity `d`, `FreeHardySpace d` is nontrivial, witnessed by the vacuum vector (scoped to
`FreeHardySpace` to avoid adding a global `lp` instance). -/
scoped instance instNontrivial (d : ℕ) : Nontrivial (FreeHardySpace d) :=
  ⟨⟨vacuum d, 0, vacuum_ne_zero d⟩⟩

/-- For every positive arity $d > 0$, the full Fock space `FreeHardySpace d` is infinite-dimensional
over $\mathbb{C}$. -/
theorem not_finiteDimensional {d : ℕ} (hd : 0 < d) : ¬ FiniteDimensional ℂ (FreeHardySpace d) := by
  intro _
  have hinj : Function.Injective
      (fun n : ℕ ↦ FreeMonoid.ofList (List.replicate n (⟨0, hd⟩ : Fin d))) :=
    fun _ _ hmn ↦ by simpa using congrArg (fun w : FreeMonoid (Fin d) ↦ w.toList.length) hmn
  have : Infinite (FreeMonoid (Fin d)) := Infinite.of_injective _ hinj
  have : Finite (FreeMonoid (Fin d)) := (orthonormal_basisVec d).linearIndependent.finite
  exact not_finite (FreeMonoid (Fin d))

private lemma memℓp_comp_star {d : ℕ} (f : FreeHardySpace d) :
    Memℓp (fun w : FreeMonoid (Fin d) ↦ f (star w)) 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  let revPerm : Equiv.Perm (FreeMonoid (Fin d)) := Function.Involutive.toPerm star star_involutive
  exact memℓp_gen (revPerm.summable_iff.mpr (f.2.summable hp))

/-- The involutive unitary operator on `FreeHardySpace d` induced by reversing words via `star` on
`FreeMonoid (Fin d)`. -/
noncomputable def wordReversal (d : ℕ) : FreeHardySpace d ≃ₗᵢ[ℂ] FreeHardySpace d where
  toFun f := ⟨fun w ↦ f (star w), memℓp_comp_star f⟩
  invFun f := ⟨fun w ↦ f (star w), memℓp_comp_star f⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  norm_map' f := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    let revPerm : Equiv.Perm (FreeMonoid (Fin d)) := Function.Involutive.toPerm star star_involutive
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    exact congrArg (· ^ (1 / (2 : ℝ≥0∞).toReal))
      (revPerm.tsum_eq (fun w ↦ ‖f w‖ ^ (2 : ℝ≥0∞).toReal))

/-- Definitional characterization of `FreeHardySpace.wordReversal` on `lp` coordinates. -/
lemma wordReversal_def {d : ℕ} (f : FreeHardySpace d) :
    (wordReversal d f : FreeMonoid (Fin d) → ℂ) = fun w ↦ f (star w) := by rfl

@[simp, grind =] lemma wordReversal_apply_lp {d : ℕ} (f : FreeHardySpace d)
    (w : FreeMonoid (Fin d)) : wordReversal d f w = f (star w) := by rfl

@[simp] lemma wordReversal_symm (d : ℕ) : (wordReversal d).symm = wordReversal d := by rfl

@[simp] lemma wordReversal_wordReversal {d : ℕ} (f : FreeHardySpace d) :
    wordReversal d (wordReversal d f) = f := by ext w; simp

@[simp] lemma wordReversal_basisVec {d : ℕ} (w : FreeMonoid (Fin d)) :
    wordReversal d (basisVec w) = basisVec (star w) := by
  ext u
  have heq : (star u = w) ↔ (u = star w) :=
    ⟨fun h ↦ by rw [← h, star_star], fun h ↦ by rw [h, star_star]⟩
  simp only [wordReversal_apply_lp, basisVec_apply, heq]

@[simp] lemma wordReversal_vacuum (d : ℕ) : wordReversal d (vacuum d) = vacuum d := by
  rw [vacuum_def, wordReversal_basisVec, star_one]

/-! ### 2. Left and right creation operators and the Cuntz–Toeplitz vacuum identity -/

private def leftShiftCoord {d : ℕ} (j : Fin d) (f : FreeMonoid (Fin d) → ℂ)
    (w : FreeMonoid (Fin d)) : ℂ :=
  FreeMonoid.mulCasesOn w 0 fun i u ↦ if i = j then f u else 0

private lemma of_mul_eq_of_mul_iff {d : ℕ} {i j : Fin d} {u w : FreeMonoid (Fin d)} :
    FreeMonoid.of i * u = FreeMonoid.of j * w ↔ i = j ∧ u = w := by
  rw [FreeMonoid.ext_iff, FreeMonoid.toList_of_mul, FreeMonoid.toList_of_mul, List.cons.injEq,
    ← FreeMonoid.ext_iff]

private lemma of_mul_ne_one {d : ℕ} (j : Fin d) (u : FreeMonoid (Fin d)) :
    FreeMonoid.of j * u ≠ 1 := fun h ↦ by simpa using congrArg FreeMonoid.toList h

private lemma hasSum_leftShiftCoord_norm {d : ℕ} (j : Fin d) (f : FreeHardySpace d) :
    HasSum (fun w : FreeMonoid (Fin d) ↦ ‖leftShiftCoord j f w‖ ^ (2 : ℝ≥0∞).toReal)
      (‖f‖ ^ (2 : ℝ≥0∞).toReal) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hcomp :
      ((fun w ↦ ‖leftShiftCoord j f w‖ ^ (2 : ℝ≥0∞).toReal) ∘
        fun u ↦ FreeMonoid.of j * u) = fun u ↦ ‖f u‖ ^ (2 : ℝ≥0∞).toReal := by
    ext u; simp [leftShiftCoord]
  refine ((mul_right_injective (FreeMonoid.of j)).hasSum_iff ?_).mp (hcomp ▸ lp.hasSum_norm hp f)
  intro w
  refine FreeMonoid.mulCasesOn w (fun _ ↦ by simp [leftShiftCoord]) fun i u hw ↦ ?_
  have hij : i ≠ j := fun h ↦ hw ⟨u, by rw [h]⟩
  simp [leftShiftCoord, hij]

private noncomputable def leftCreationLI {d : ℕ} (j : Fin d) :
    FreeHardySpace d →ₗᵢ[ℂ] FreeHardySpace d where
  toFun f := ⟨leftShiftCoord j f, memℓp_gen (hasSum_leftShiftCoord_norm j f).summable⟩
  map_add' f g := by
    ext w; change leftShiftCoord j (⇑(f + g)) w = leftShiftCoord j f w + leftShiftCoord j g w
    refine FreeMonoid.mulCasesOn w (by simp [leftShiftCoord]) fun i u ↦ ?_
    by_cases hij : i = j <;> simp [leftShiftCoord, hij]
  map_smul' c f := by
    ext w; change leftShiftCoord j (⇑(c • f)) w = c • leftShiftCoord j f w
    refine FreeMonoid.mulCasesOn w (by simp [leftShiftCoord]) fun i u ↦ ?_
    by_cases hij : i = j <;> simp [leftShiftCoord, hij]
  norm_map' f := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    let g : FreeHardySpace d :=
      ⟨leftShiftCoord j f, memℓp_gen (hasSum_leftShiftCoord_norm j f).summable⟩
    change ‖g‖ = ‖f‖
    have hg : ∀ w, g w = leftShiftCoord j f w := fun _ ↦ rfl
    rw [lp.norm_eq_tsum_rpow hp g]; simp_rw [hg]
    rw [(hasSum_leftShiftCoord_norm j f).tsum_eq, one_div,
      Real.rpow_rpow_inv (by positivity) hp.ne']

/-- The `j`-th left creation operator $L_j$ on the full Fock space `FreeHardySpace d`, satisfying
$L_j e_w = e_{j w}$ for every word $w \in \mathbb{F}_d^+$. -/
noncomputable def leftCreation {d : ℕ} (j : Fin d) : FreeHardySpace d →L[ℂ] FreeHardySpace d :=
  (leftCreationLI j).toContinuousLinearMap

/-- Definitional characterization of `FreeHardySpace.leftCreation` on `lp` coordinates. -/
lemma leftCreation_def {d : ℕ} (j : Fin d) (f : FreeHardySpace d) (w : FreeMonoid (Fin d)) :
    leftCreation j f w = FreeMonoid.mulCasesOn w 0 (fun i u ↦ if i = j then f u else 0) := by rfl

/-- The `j`-th right creation operator $R_j$ on the full Fock space `FreeHardySpace d`, conjugated
from `leftCreation j` by the word-reversal unitary and satisfying $R_j e_w = e_{w j}$. -/
noncomputable def rightCreation {d : ℕ} (j : Fin d) : FreeHardySpace d →L[ℂ] FreeHardySpace d :=
  (wordReversal d : FreeHardySpace d →L[ℂ] FreeHardySpace d) * leftCreation j *
    (wordReversal d : FreeHardySpace d →L[ℂ] FreeHardySpace d)

/-- Definitional characterization of `FreeHardySpace.rightCreation` via conjugation by
`FreeHardySpace.wordReversal`. -/
lemma rightCreation_def {d : ℕ} (j : Fin d) : rightCreation j =
      (wordReversal d : FreeHardySpace d →L[ℂ] FreeHardySpace d) * leftCreation j *
        (wordReversal d : FreeHardySpace d →L[ℂ] FreeHardySpace d) := by rfl

@[simp, grind =] lemma leftCreation_basisVec {d : ℕ} (j : Fin d) (w : FreeMonoid (Fin d)) :
    leftCreation j (basisVec w) = basisVec (FreeMonoid.of j * w) := by
  ext v; refine FreeMonoid.mulCasesOn v ?_ fun i u ↦ ?_
  · simp [leftCreation_def, basisVec_apply, (of_mul_ne_one j w).symm]
  · by_cases hij : i = j <;> simp [leftCreation_def, basisVec_apply, of_mul_eq_of_mul_iff, hij]

@[simp, grind =] lemma rightCreation_basisVec {d : ℕ} (j : Fin d) (w : FreeMonoid (Fin d)) :
    rightCreation j (basisVec w) = basisVec (w * FreeMonoid.of j) := by
  change wordReversal d (leftCreation j (wordReversal d (basisVec w))) =
    basisVec (w * FreeMonoid.of j)
  rw [wordReversal_basisVec, leftCreation_basisVec, wordReversal_basisVec, star_mul, star_star,
    FreeMonoid.star_of]

@[simp] lemma freeMonoidLift_leftCreation_vacuum {d : ℕ} (w : FreeMonoid (Fin d)) :
    FreeMonoid.lift (leftCreation (d := d)) w (vacuum d) = basisVec w := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp [vacuum_def]
  | of_mul j u ih =>
    rw [map_mul, FreeMonoid.lift_eval_of, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ih, leftCreation_basisVec]

private lemma adjoint_leftCreation_apply_lp {d : ℕ} (i : Fin d) (f : FreeHardySpace d)
    (u : FreeMonoid (Fin d)) : (leftCreation i).adjoint f u = f (FreeMonoid.of i * u) := by
  have hinner (g : FreeHardySpace d) (v : FreeMonoid (Fin d)) : ⟪basisVec v, g⟫_ℂ = g v := by
    simpa [basisVec_def] using lp.inner_single_left (𝕜 := ℂ) v (1 : ℂ) g
  rw [← hinner ((leftCreation i).adjoint f) u, ContinuousLinearMap.adjoint_inner_right,
    leftCreation_basisVec, hinner]

@[simp] lemma adjoint_leftCreation_vacuum {d : ℕ} (j : Fin d) :
    (leftCreation j).adjoint (vacuum d) = 0 := by
  ext u; simp [adjoint_leftCreation_apply_lp, vacuum_def, basisVec_apply, of_mul_ne_one j u]

@[simp] lemma adjoint_leftCreation_basisVec_of_mul {d : ℕ} (i j : Fin d) (w : FreeMonoid (Fin d)) :
    (leftCreation i).adjoint (basisVec (FreeMonoid.of j * w)) =
      if i = j then basisVec w else 0 := by
  ext u; rw [adjoint_leftCreation_apply_lp, basisVec_apply]
  by_cases hij : i = j <;> simp [of_mul_eq_of_mul_iff, hij, basisVec_apply]

/-- Every left creation operator `leftCreation j` on `FreeHardySpace d` is an isometry. -/
theorem isometry_leftCreation {d : ℕ} (j : Fin d) : Isometry (leftCreation j) :=
  (leftCreationLI j).isometry

/-- Every right creation operator `rightCreation j` on `FreeHardySpace d` is an isometry. -/
theorem isometry_rightCreation {d : ℕ} (j : Fin d) : Isometry (rightCreation j) :=
  (wordReversal d).isometry.comp ((isometry_leftCreation j).comp (wordReversal d).isometry)

@[simp] lemma norm_leftCreation {d : ℕ} (j : Fin d) : ‖leftCreation j‖ = 1 :=
  (leftCreationLI j).norm_toContinuousLinearMap

@[simp] lemma norm_rightCreation {d : ℕ} (j : Fin d) : ‖rightCreation j‖ = 1 :=
  ((wordReversal d).toLinearIsometry.comp
    ((leftCreationLI j).comp (wordReversal d).toLinearIsometry)).norm_toContinuousLinearMap

@[simp] lemma adjoint_leftCreation_mul_leftCreation {d : ℕ} (i j : Fin d) :
    (leftCreation i).adjoint * leftCreation j = if i = j then 1 else 0 := by
  refine ext_basisVec fun w ↦ ?_
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, leftCreation_basisVec,
    adjoint_leftCreation_basisVec_of_mul]
  by_cases hij : i = j <;> simp [hij]

@[simp] lemma adjoint_rightCreation_mul_rightCreation {d : ℕ} (i j : Fin d) :
    (rightCreation i).adjoint * rightCreation j = if i = j then 1 else 0 := by
  refine ext_basisVec fun w ↦ ?_
  have hU_adj : (wordReversal d : FreeHardySpace d →L[ℂ] FreeHardySpace d).adjoint =
      (wordReversal d : FreeHardySpace d →L[ℂ] FreeHardySpace d) := by
    rw [LinearIsometryEquiv.adjoint_eq_symm, wordReversal_symm]
  have hadj : (rightCreation i).adjoint =
      (wordReversal d : FreeHardySpace d →L[ℂ] FreeHardySpace d) * (leftCreation i).adjoint *
        (wordReversal d : FreeHardySpace d →L[ℂ] FreeHardySpace d) := by
    simp only [rightCreation_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      hU_adj]; rfl
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, rightCreation_basisVec, hadj]
  change wordReversal d
      ((leftCreation i).adjoint (wordReversal d (basisVec (w * FreeMonoid.of j)))) =
    (if i = j then (1 : FreeHardySpace d →L[ℂ] FreeHardySpace d) else 0) (basisVec w)
  rw [wordReversal_basisVec, star_mul, FreeMonoid.star_of, adjoint_leftCreation_basisVec_of_mul]
  by_cases hij : i = j <;> simp [hij, wordReversal_basisVec]

/-- The orthogonal rank-one projection $P_\Omega = |e_1\rangle\langle e_1|$ onto the vacuum line in
`FreeHardySpace d`. -/
noncomputable def vacuumProj (d : ℕ) : FreeHardySpace d →L[ℂ] FreeHardySpace d :=
  InnerProductSpace.rankOne ℂ (vacuum d) (vacuum d)

/-- Definitional characterization of `FreeHardySpace.vacuumProj` via `InnerProductSpace.rankOne`. -/
lemma vacuumProj_def (d : ℕ) :
    vacuumProj d = InnerProductSpace.rankOne ℂ (vacuum d) (vacuum d) := by rfl

@[simp] lemma vacuumProj_vacuum (d : ℕ) : vacuumProj d (vacuum d) = vacuum d := by
  rw [vacuumProj_def, InnerProductSpace.rankOne_apply, vacuum_def, inner_basisVec]; simp

@[simp] lemma vacuumProj_basisVec_of_ne_one {d : ℕ} {w : FreeMonoid (Fin d)} (hw : w ≠ 1) :
    vacuumProj d (basisVec w) = 0 := by
  rw [vacuumProj_def, InnerProductSpace.rankOne_apply, vacuum_def, inner_basisVec]; simp [hw.symm]

/-- The vacuum rank-one projection `vacuumProj d` is a compact operator on `FreeHardySpace d`. -/
theorem isCompactOperator_vacuumProj (d : ℕ) : IsCompactOperator (vacuumProj d) :=
  (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (vacuum d))).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ (vacuum d))

/-- **Cuntz–Toeplitz vacuum defect identity.** On `FreeHardySpace d`, the defect operator
$I - \sum_{j=0}^{d-1} L_j L_j^*$ equals the rank-one vacuum projection `vacuumProj d`. -/
theorem one_sub_sum_leftCreation_mul_adjoint (d : ℕ) :
    (1 : FreeHardySpace d →L[ℂ] FreeHardySpace d) -
      ∑ j : Fin d, leftCreation j * (leftCreation j).adjoint = vacuumProj d := by
  refine ext_basisVec fun w ↦ FreeMonoid.mulCasesOn w ?_ fun k u ↦ ?_
  · change (1 : FreeHardySpace d →L[ℂ] FreeHardySpace d) (vacuum d) -
        (∑ j : Fin d, leftCreation j * (leftCreation j).adjoint) (vacuum d) =
      vacuumProj d (vacuum d)
    simp [sum_apply, ContinuousLinearMap.mul_def]
  · rw [sub_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, sum_apply,
      vacuumProj_basisVec_of_ne_one (of_mul_ne_one k u)]
    have hterm (j : Fin d) :
        (leftCreation j * (leftCreation j).adjoint) (basisVec (FreeMonoid.of k * u)) =
          if j = k then basisVec (FreeMonoid.of k * u) else 0 := by
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        adjoint_leftCreation_basisVec_of_mul]
      by_cases hjk : j = k <;> [subst hjk; skip] <;> simp [*]
    simp_rw [hterm]; simp

/-- Every left creation operator commutes with every right creation operator on
`FreeHardySpace d`. -/
theorem leftCreation_mul_rightCreation {d : ℕ} (i j : Fin d) :
    leftCreation i * rightCreation j = rightCreation j * leftCreation i := by
  refine ext_basisVec fun w ↦ ?_; simp [ContinuousLinearMap.mul_def, mul_assoc]

/-- Conjugating `leftCreation j` by the word-reversal unitary yields `rightCreation j`. -/
theorem wordReversal_conj_leftCreation {d : ℕ} (j : Fin d) :
    (wordReversal d : FreeHardySpace d →L[ℂ] FreeHardySpace d) * leftCreation j *
      (wordReversal d : FreeHardySpace d →L[ℂ] FreeHardySpace d) = rightCreation j := by rfl

end FreeHardySpace

end CStarAlgebra

/-! ### 3. Row and column operators, row contractions, row isometries, and Cuntz tuples -/

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap

section RowTuple

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

/-- The row operator $[T_j]_{j \in \iota} : \bigoplus_{j \in \iota}^{\ell^2} H \to H$ associated to
a finite family `T : ι → (H →L[ℂ] H)`, mapping $\xi \mapsto \sum_{j \in \iota} T_j(\xi_j)$. -/
noncomputable def rowCLM (T : ι → (H →L[ℂ] H)) : PiLp 2 (fun _ : ι ↦ H) →L[ℂ] H :=
  ∑ j : ι, (T j).comp (PiLp.proj 2 (fun _ : ι ↦ H) j)

/-- Definitional characterization of `PaperLib.ContinuousLinearMap.rowCLM` as a coordinate
projection sum. -/
lemma rowCLM_def (T : ι → (H →L[ℂ] H)) :
    rowCLM T = ∑ j : ι, (T j).comp (PiLp.proj 2 (fun _ : ι ↦ H) j) := by rfl

@[simp, grind =] lemma rowCLM_apply (T : ι → (H →L[ℂ] H)) (ξ : PiLp 2 (fun _ : ι ↦ H)) :
    rowCLM T ξ = ∑ j : ι, T j (ξ j) := by simp [rowCLM_def]

/-- A finite tuple `T : ι → (H →L[ℂ] H)` is a **row contraction** if its row operator `rowCLM T` has
operator norm at most `1`. -/
def IsRowContraction (T : ι → (H →L[ℂ] H)) : Prop := ‖rowCLM T‖ ≤ 1

/-- Definitional characterization of `PaperLib.ContinuousLinearMap.IsRowContraction`. -/
lemma isRowContraction_def (T : ι → (H →L[ℂ] H)) : IsRowContraction T = (‖rowCLM T‖ ≤ 1) := by rfl

@[simp, grind =] lemma isRowContraction_iff {T : ι → (H →L[ℂ] H)} :
    IsRowContraction T ↔ ‖rowCLM T‖ ≤ 1 := by rfl

/-- A finite tuple `T : ι → (H →L[ℂ] H)` is a **row isometry** if its row operator `rowCLM T` is an
isometry from `PiLp 2 (fun _ : ι ↦ H)` into `H`. -/
def IsRowIsometry (T : ι → (H →L[ℂ] H)) : Prop := Isometry (rowCLM T)

/-- Definitional characterization of `PaperLib.ContinuousLinearMap.IsRowIsometry`. -/
lemma isRowIsometry_def (T : ι → (H →L[ℂ] H)) : IsRowIsometry T = Isometry (rowCLM T) := by rfl

@[simp, grind =] lemma isRowIsometry_iff {T : ι → (H →L[ℂ] H)} :
    IsRowIsometry T ↔ Isometry (rowCLM T) := by rfl

/-- Every row isometry tuple is a row contraction. -/
theorem IsRowIsometry.isRowContraction {T : ι → (H →L[ℂ] H)} (hT : IsRowIsometry T) :
    IsRowContraction T := by
  rw [isRowContraction_iff]
  refine (rowCLM T).opNorm_le_bound zero_le_one fun ξ ↦ ?_
  rw [one_mul, (AddMonoidHomClass.isometry_iff_norm (rowCLM T)).mp hT ξ]

end RowTuple

section ColCLM

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The column operator $H \to \bigoplus_{j \in \iota}^{\ell^2} H$ associated to a family
`T : ι → (H →L[ℂ] H)`, mapping $x \mapsto ((T_j)^* x)_{j \in \iota}$. -/
noncomputable def colCLM (T : ι → (H →L[ℂ] H)) : H →L[ℂ] PiLp 2 (fun _ : ι ↦ H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ H)).symm.toContinuousLinearMap.comp
    (_root_.ContinuousLinearMap.pi fun j ↦ (T j).adjoint)

/-- Definitional characterization of `PaperLib.ContinuousLinearMap.colCLM` via
`PiLp.continuousLinearEquiv` and `_root_.ContinuousLinearMap.pi`. -/
lemma colCLM_def (T : ι → (H →L[ℂ] H)) : colCLM T =
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ H)).symm.toContinuousLinearMap.comp
        (_root_.ContinuousLinearMap.pi fun j ↦ (T j).adjoint) := by rfl

@[simp, grind =] lemma colCLM_apply (T : ι → (H →L[ℂ] H)) (x : H) (j : ι) :
    colCLM T x j = (T j).adjoint x := by rfl

end ColCLM

section RowTupleComplete

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype ι]
@[simp] lemma adjoint_rowCLM (T : ι → (H →L[ℂ] H)) : (rowCLM T).adjoint = colCLM T :=
  _root_.ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun ξ ↦ by
    rw [adjoint_inner_left, rowCLM_apply, inner_sum, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [colCLM_apply, adjoint_inner_left]

@[simp] lemma adjoint_colCLM (T : ι → (H →L[ℂ] H)) : (colCLM T).adjoint = rowCLM T := by
  rw [← adjoint_rowCLM, adjoint_adjoint]

/-- Composing `rowCLM T` with `colCLM T` produces $\sum_{j \in \iota} T_j T_j^*$. -/
theorem rowCLM_comp_colCLM (T : ι → (H →L[ℂ] H)) :
    (rowCLM T).comp (colCLM T) = ∑ j : ι, T j * (T j).adjoint := by
  ext x; simp [sum_apply, mul_def]

/-- The squared $\ell^2$-norm of `colCLM T x` equals $\sum_{j \in \iota} \|(T_j)^* x\|^2$. -/
theorem norm_colCLM_sq (T : ι → (H →L[ℂ] H)) (x : H) :
    ‖colCLM T x‖ ^ 2 = ∑ j : ι, ‖(T j).adjoint x‖ ^ 2 := by
  simpa using PiLp.norm_sq_eq_of_L2 (fun _ : ι ↦ H) (colCLM T x)

/-- A tuple `T` on a Hilbert space is a row contraction if and only if
$\sum_{j \in \iota} \|(T_j)^* x\|^2 \le \|x\|^2$ for every vector $x \in H$. -/
theorem isRowContraction_iff_forall_sum_norm_sq_le {T : ι → (H →L[ℂ] H)} :
    IsRowContraction T ↔ ∀ x : H, ∑ j : ι, ‖(T j).adjoint x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [isRowContraction_iff, ← adjoint.norm_map (rowCLM T), adjoint_rowCLM]
  refine ⟨fun h x ↦ ?_, fun h ↦ (colCLM T).opNorm_le_bound zero_le_one fun x ↦ ?_⟩
  · rw [← norm_colCLM_sq, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact ((colCLM T).le_opNorm x).trans
      (by linarith [norm_nonneg x, mul_le_mul_of_nonneg_right h (norm_nonneg x)])
  · rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_colCLM_sq]; exact h x

/-- A tuple `T` on a Hilbert space is a row contraction if and only if
$\sum_{j \in \iota} T_j T_j^* \le 1$ in the Loewner order on `H →L[ℂ] H`. -/
theorem isRowContraction_iff_sum_mul_adjoint_le_one {T : ι → (H →L[ℂ] H)} :
    IsRowContraction T ↔ ∑ j : ι, T j * (T j).adjoint ≤ 1 := by
  rw [isRowContraction_iff_forall_sum_norm_sq_le, le_def, isPositive_iff_complex]
  have hinner (x : H) :
      ⟪((1 : H →L[ℂ] H) - ∑ j : ι, T j * (T j).adjoint) x, x⟫_ℂ =
        ((‖x‖ ^ 2 - ∑ j : ι, ‖(T j).adjoint x‖ ^ 2 : ℝ) : ℂ) := by
    rw [sub_apply, one_def, id_apply, inner_sub_left,
      sum_apply, sum_inner, inner_self_eq_norm_sq_to_K]
    push_cast; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Function.comp_apply, ← adjoint_inner_right, inner_self_eq_norm_sq_to_K]; rfl
  refine forall_congr' fun x ↦ ?_
  rw [hinner x]; simp only [RCLike.re_to_complex, Complex.ofReal_re]
  exact ⟨fun h ↦ ⟨trivial, sub_nonneg.mpr h⟩, fun h ↦ sub_nonneg.mp h.2⟩

/-- A tuple `T` on a Hilbert space is a row isometry if and only if
`(rowCLM T).adjoint.comp (rowCLM T) = 1`. -/
theorem isRowIsometry_iff_adjoint_mul_self {T : ι → (H →L[ℂ] H)} :
    IsRowIsometry T ↔ (rowCLM T).adjoint.comp (rowCLM T) = 1 :=
  (rowCLM T).isometry_iff_adjoint_comp_self

/-- Under decidable index equality, a tuple `T` on a Hilbert space is a row isometry if and only if
its components are isometric with pairwise orthogonal ranges: $(T_i)^* T_j = \delta_{i,j} I$. -/
theorem isRowIsometry_iff_adjoint_mul_eq [DecidableEq ι] {T : ι → (H →L[ℂ] H)} :
    IsRowIsometry T ↔ ∀ i j : ι, (T i).adjoint * T j = if i = j then 1 else 0 := by
  rw [isRowIsometry_iff_adjoint_mul_self, adjoint_rowCLM]
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · ext x
    let ξ : PiLp 2 (fun _ : ι ↦ H) := WithLp.toLp 2 (fun k ↦ if k = j then x else 0)
    have hrow : rowCLM T ξ = T j x := by
      rw [rowCLM_apply]
      have hterm (k : ι) : T k (ξ k) = if k = j then T j x else 0 := by
        by_cases hkj : k = j <;> [subst hkj; skip] <;> simp [ξ, *]
      simp_rw [hterm]; simp
    have hcomp := congrArg (fun η : PiLp 2 (fun _ : ι ↦ H) ↦ η i) (DFunLike.congr_fun h ξ)
    simp only [comp_apply, colCLM_apply, hrow, one_def, id_apply, ξ, PiLp.toLp_apply] at hcomp
    rw [mul_def, comp_apply, hcomp]
    by_cases hij : i = j <;> simp [hij]
  · ext ξ i; change (T i).adjoint (rowCLM T ξ) = ξ i; rw [rowCLM_apply, map_sum]
    have hterm (j : ι) : (T i).adjoint (T j (ξ j)) = if i = j then ξ j else 0 := by
      change ((T i).adjoint * T j) (ξ j) = if i = j then ξ j else 0
      rw [h i j]; by_cases hij : i = j <;> simp [hij]
    simp_rw [hterm]; simp

/-- Decidability-free orthogonality characterization of
`PaperLib.ContinuousLinearMap.IsRowIsometry`. -/
theorem isRowIsometry_iff_adjoint_mul_self_and_ne {T : ι → (H →L[ℂ] H)} : IsRowIsometry T ↔
      (∀ i : ι, (T i).adjoint * T i = 1) ∧ ∀ ⦃i j : ι⦄, i ≠ j → (T i).adjoint * T j = 0 := by
  classical
  rw [isRowIsometry_iff_adjoint_mul_eq]
  refine ⟨fun h ↦ ⟨fun i ↦ by simpa using h i i, fun i j hij ↦ by simpa [hij] using h i j⟩,
    fun ⟨hdiag, hoff⟩ i j ↦ ?_⟩
  by_cases hij : i = j <;> [subst hij; skip] <;> [simpa using hdiag i; simpa [hij] using hoff hij]

/-- The tuple of left creation operators on `PaperLib.CStarAlgebra.FreeHardySpace d` is a row
isometry. -/
theorem isRowIsometry_leftCreation (d : ℕ) :
    IsRowIsometry (CStarAlgebra.FreeHardySpace.leftCreation (d := d)) :=
  isRowIsometry_iff_adjoint_mul_eq.mpr
    CStarAlgebra.FreeHardySpace.adjoint_leftCreation_mul_leftCreation

/-- A finite tuple `T : ι → (H →L[ℂ] H)` on a Hilbert space is a **row coisometry** if
$\sum_{j \in \iota} T_j T_j^* = 1$. -/
def IsRowCoisometry (T : ι → (H →L[ℂ] H)) : Prop := ∑ j : ι, T j * (T j).adjoint = 1

/-- Definitional characterization of `PaperLib.ContinuousLinearMap.IsRowCoisometry`. -/
lemma isRowCoisometry_def (T : ι → (H →L[ℂ] H)) :
    IsRowCoisometry T = (∑ j : ι, T j * (T j).adjoint = 1) := by rfl

@[simp, grind =] lemma isRowCoisometry_iff {T : ι → (H →L[ℂ] H)} :
    IsRowCoisometry T ↔ ∑ j : ι, T j * (T j).adjoint = 1 := by rfl

/-- A tuple `T` is a row coisometry if and only if `(rowCLM T).comp (rowCLM T).adjoint = 1`. -/
theorem isRowCoisometry_iff_rowCLM_mul_adjoint {T : ι → (H →L[ℂ] H)} :
    IsRowCoisometry T ↔ (rowCLM T).comp (rowCLM T).adjoint = 1 := by
  rw [isRowCoisometry_iff, adjoint_rowCLM, rowCLM_comp_colCLM]

/-- A tuple `T` is a row coisometry if and only if its column operator `colCLM T` is an isometry. -/
theorem isRowCoisometry_iff_isometry_colCLM {T : ι → (H →L[ℂ] H)} :
    IsRowCoisometry T ↔ Isometry (colCLM T) := by
  rw [(colCLM T).isometry_iff_adjoint_comp_self, adjoint_colCLM, rowCLM_comp_colCLM,
    isRowCoisometry_iff]

/-- A tuple `T` is a row coisometry if and only if $\sum_{j \in \iota} \|(T_j)^* x\|^2 = \|x\|^2$
for every $x \in H$. -/
theorem isRowCoisometry_iff_forall_sum_norm_sq_eq {T : ι → (H →L[ℂ] H)} :
    IsRowCoisometry T ↔ ∀ x : H, ∑ j : ι, ‖(T j).adjoint x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [isRowCoisometry_iff_isometry_colCLM, AddMonoidHomClass.isometry_iff_norm]
  exact forall_congr' fun x ↦ by rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_colCLM_sq]

/-- Every row coisometry is a row contraction. -/
theorem IsRowCoisometry.isRowContraction {T : ι → (H →L[ℂ] H)} (hT : IsRowCoisometry T) :
    IsRowContraction T := by
  rw [isRowContraction_iff_sum_mul_adjoint_le_one, isRowCoisometry_iff.mp hT]

/-- On a nontrivial Hilbert space, the row operator of any row coisometry has norm `1`. -/
theorem IsRowCoisometry.norm_rowCLM [Nontrivial H] {T : ι → (H →L[ℂ] H)}
    (hT : IsRowCoisometry T) : ‖rowCLM T‖ = 1 := by
  refine le_antisymm hT.isRowContraction ?_
  rw [← adjoint.norm_map (rowCLM T), adjoint_rowCLM]
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hiso : ‖colCLM T x‖ = ‖x‖ :=
    (AddMonoidHomClass.isometry_iff_norm (colCLM T)).mp (isRowCoisometry_iff_isometry_colCLM.mp hT)
      x
  have hle : 1 * ‖x‖ ≤ ‖colCLM T‖ * ‖x‖ :=
    (by rw [one_mul, hiso] : 1 * ‖x‖ = ‖colCLM T x‖).trans_le ((colCLM T).le_opNorm x)
  exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hx)

/-- For every arity `d`, the left creation tuple on `PaperLib.CStarAlgebra.FreeHardySpace d` is
**not** a row coisometry, because of the nonzero vacuum defect projection. -/
theorem not_isRowCoisometry_leftCreation (d : ℕ) :
    ¬ IsRowCoisometry (CStarAlgebra.FreeHardySpace.leftCreation (d := d)) := by
  intro h
  have hproj : CStarAlgebra.FreeHardySpace.vacuumProj d = 0 := by
    rw [← CStarAlgebra.FreeHardySpace.one_sub_sum_leftCreation_mul_adjoint d,
      isRowCoisometry_iff.mp h, sub_self]
  exact CStarAlgebra.FreeHardySpace.vacuum_ne_zero d
    (by simpa using DFunLike.congr_fun hproj (CStarAlgebra.FreeHardySpace.vacuum d))

/-- A finite tuple `T : ι → (H →L[ℂ] H)` on a Hilbert space is a **Cuntz tuple** if it is both a row
isometry and a row coisometry, equivalently if `rowCLM T` is unitary. -/
def IsCuntzTuple (T : ι → (H →L[ℂ] H)) : Prop := IsRowIsometry T ∧ IsRowCoisometry T

/-- Definitional characterization of `PaperLib.ContinuousLinearMap.IsCuntzTuple`. -/
lemma isCuntzTuple_def (T : ι → (H →L[ℂ] H)) :
    IsCuntzTuple T = (IsRowIsometry T ∧ IsRowCoisometry T) := by rfl

@[grind =] lemma isCuntzTuple_iff {T : ι → (H →L[ℂ] H)} :
    IsCuntzTuple T ↔ IsRowIsometry T ∧ IsRowCoisometry T := by rfl

/-- The row operator of a Cuntz tuple is surjective. -/
theorem IsCuntzTuple.surjective_rowCLM {T : ι → (H →L[ℂ] H)} (hT : IsCuntzTuple T) :
    Function.Surjective (rowCLM T) := fun y ↦
  ⟨colCLM T y, by
    change ((rowCLM T).comp (colCLM T)) y = y
    rw [rowCLM_comp_colCLM, isRowCoisometry_iff.mp hT.2, one_def, id_apply]⟩

/-- A tuple `T` is a Cuntz tuple if and only if `rowCLM T` is bijective and `T` is a row
isometry. -/
theorem isCuntzTuple_iff_bijective_and_isRowIsometry {T : ι → (H →L[ℂ] H)} :
    IsCuntzTuple T ↔ Function.Bijective (rowCLM T) ∧ IsRowIsometry T := by
  refine ⟨fun hT ↦ ⟨⟨hT.1.injective, hT.surjective_rowCLM⟩, hT.1⟩, fun ⟨hbij, hiso⟩ ↦ ⟨hiso, ?_⟩⟩
  rw [isRowCoisometry_iff_rowCLM_mul_adjoint, adjoint_rowCLM]; ext y
  obtain ⟨ξ, rfl⟩ := hbij.surjective y
  have hleft : (colCLM T).comp (rowCLM T) = 1 := by
    rw [← adjoint_rowCLM]; exact isRowIsometry_iff_adjoint_mul_self.mp hiso
  change rowCLM T (((colCLM T).comp (rowCLM T)) ξ) = rowCLM T ξ
  rw [hleft, one_def, id_apply]

end RowTupleComplete

end ContinuousLinearMap

/-! ### 4. Abstract $\mathrm{C}^*$-algebraic row isometry and Cuntz tuples -/

namespace CStarAlgebra

/-- A family `t : ι → A` in a $\mathrm{C}^*$-algebra $A$ is a **row isometry tuple** if each $t_i$
is an isometry ($t_i^* t_i = 1$) and distinct components have orthogonal ranges ($t_i^* t_j = 0$
for $i \ne j$). -/
def IsRowIsometryTuple {A ι : Type*} [CStarAlgebra A] (t : ι → A) : Prop :=
  (∀ i : ι, star (t i) * t i = 1) ∧ ∀ ⦃i j : ι⦄, i ≠ j → star (t i) * t j = 0

/-- Definitional characterization of `PaperLib.CStarAlgebra.IsRowIsometryTuple`. -/
lemma isRowIsometryTuple_def {A ι : Type*} [CStarAlgebra A] (t : ι → A) : IsRowIsometryTuple t =
      ((∀ i : ι, star (t i) * t i = 1) ∧ ∀ ⦃i j : ι⦄, i ≠ j → star (t i) * t j = 0) := by rfl

@[grind =] lemma isRowIsometryTuple_iff {A ι : Type*} [CStarAlgebra A] {t : ι → A} :
    IsRowIsometryTuple t ↔
      (∀ i : ι, star (t i) * t i = 1) ∧ ∀ ⦃i j : ι⦄, i ≠ j → star (t i) * t j = 0 := by rfl

/-- Kronecker-delta characterization of `PaperLib.CStarAlgebra.IsRowIsometryTuple` under decidable
index equality. -/
theorem isRowIsometryTuple_iff_ite {A ι : Type*} [DecidableEq ι] [CStarAlgebra A] {t : ι → A} :
    IsRowIsometryTuple t ↔ ∀ i j : ι, star (t i) * t j = if i = j then 1 else 0 := by
  rw [isRowIsometryTuple_iff]
  refine ⟨fun ⟨hdiag, hoff⟩ i j ↦ ?_, fun h ↦
    ⟨fun i ↦ by simpa using h i i, fun i j hij ↦ by simpa [hij] using h i j⟩⟩
  by_cases hij : i = j <;> [subst hij; skip] <;> [simpa using hdiag i; simpa [hij] using hoff hij]

/-- Unital $*$-algebra homomorphisms between $\mathrm{C}^*$-algebras preserve row isometry
tuples. -/
theorem IsRowIsometryTuple.map {A B ι : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {t : ι → A} (ht : IsRowIsometryTuple t) (φ : A →⋆ₐ[ℂ] B) :
    IsRowIsometryTuple (fun j ↦ φ (t j)) := by
  rw [isRowIsometryTuple_iff] at ht ⊢
  exact ⟨fun i ↦ by rw [← map_star, ← map_mul, ht.1 i, map_one],
    fun i j hij ↦ by rw [← map_star, ← map_mul, ht.2 hij, map_zero]⟩

/-- On a Hilbert space `H`, `PaperLib.CStarAlgebra.IsRowIsometryTuple` coincides with
`PaperLib.ContinuousLinearMap.IsRowIsometry`. -/
theorem isRowIsometryTuple_clm_iff {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Fintype ι] (T : ι → (H →L[ℂ] H)) :
    IsRowIsometryTuple T ↔ ContinuousLinearMap.IsRowIsometry T := by
  rw [isRowIsometryTuple_iff, ContinuousLinearMap.isRowIsometry_iff_adjoint_mul_self_and_ne]
  simp_rw [_root_.ContinuousLinearMap.star_eq_adjoint]

/-- A finite family `t : ι → A` in a $\mathrm{C}^*$-algebra $A$ is a **Cuntz tuple** if it is a row
isometry tuple and $\sum_{j \in \iota} t_j t_j^* = 1$. -/
def IsCuntzTuple {A ι : Type*} [Fintype ι] [CStarAlgebra A] (t : ι → A) : Prop :=
  IsRowIsometryTuple t ∧ ∑ j : ι, t j * star (t j) = 1

/-- Definitional characterization of `PaperLib.CStarAlgebra.IsCuntzTuple`. -/
lemma isCuntzTuple_def {A ι : Type*} [Fintype ι] [CStarAlgebra A] (t : ι → A) :
    IsCuntzTuple t = (IsRowIsometryTuple t ∧ ∑ j : ι, t j * star (t j) = 1) := by rfl

@[grind =] lemma isCuntzTuple_iff {A ι : Type*} [Fintype ι] [CStarAlgebra A] {t : ι → A} :
    IsCuntzTuple t ↔ IsRowIsometryTuple t ∧ ∑ j : ι, t j * star (t j) = 1 := by rfl

/-- Unital $*$-algebra homomorphisms between $\mathrm{C}^*$-algebras preserve Cuntz tuples. -/
theorem IsCuntzTuple.map {A B ι : Type*} [Fintype ι] [CStarAlgebra A] [CStarAlgebra B]
    {t : ι → A} (ht : IsCuntzTuple t) (φ : A →⋆ₐ[ℂ] B) :
    IsCuntzTuple (fun j ↦ φ (t j)) := by
  rw [isCuntzTuple_iff] at ht ⊢
  refine ⟨ht.1.map φ, ?_⟩
  have hsum : ∑ j : ι, φ (t j) * star (φ (t j)) = φ (∑ j : ι, t j * star (t j)) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, map_star]
  rw [hsum, ht.2, map_one]

/-- On a Hilbert space `H`, `PaperLib.CStarAlgebra.IsCuntzTuple` coincides with
`PaperLib.ContinuousLinearMap.IsCuntzTuple`. -/
theorem isCuntzTuple_clm_iff {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Fintype ι] (T : ι → (H →L[ℂ] H)) :
    CStarAlgebra.IsCuntzTuple T ↔ ContinuousLinearMap.IsCuntzTuple T := by
  rw [isCuntzTuple_iff, ContinuousLinearMap.isCuntzTuple_iff, isRowIsometryTuple_clm_iff,
    ContinuousLinearMap.isRowCoisometry_iff]
  simp_rw [_root_.ContinuousLinearMap.star_eq_adjoint]

end CStarAlgebra

/-! ### 5. Cyclic vectors, irreducible operator tuples, and Burnside's theorem -/

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap

/-- Taking the Hilbert-space adjoint of a word product `FreeMonoid.lift T w` reverses the word via
`star w` and replaces each generator `T j` by `(T j).adjoint`. -/
theorem adjoint_freeMonoidLift {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : ι → (H →L[ℂ] H)) (w : FreeMonoid ι) :
    (FreeMonoid.lift T w).adjoint = FreeMonoid.lift (fun j ↦ (T j).adjoint) (star w) := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp [← star_eq_adjoint]
  | of_mul j u ih =>
    rw [map_mul, FreeMonoid.lift_eval_of, mul_def, adjoint_comp, ih, star_mul, FreeMonoid.star_of,
      map_mul, FreeMonoid.lift_eval_of, mul_def]

section CyclicAndIrreducible

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A vector $v \in H$ is a **cyclic vector** for an operator tuple `T : ι → (H →L[ℂ] H)` if the
linear span of all word evaluations `{FreeMonoid.lift T w v | w : FreeMonoid ι}` is dense in `H`. -/
def IsCyclicTupleVector (T : ι → (H →L[ℂ] H)) (v : H) : Prop :=
  Dense (Submodule.span ℂ (Set.range fun w : FreeMonoid ι ↦ FreeMonoid.lift T w v) : Set H)

/-- Definitional characterization of `PaperLib.ContinuousLinearMap.IsCyclicTupleVector`. -/
lemma isCyclicTupleVector_def (T : ι → (H →L[ℂ] H)) (v : H) : IsCyclicTupleVector T v =
      Dense (Submodule.span ℂ (Set.range fun w : FreeMonoid ι ↦ FreeMonoid.lift T w v) : Set H) :=
  by rfl

@[simp, grind =] lemma isCyclicTupleVector_iff {T : ι → (H →L[ℂ] H)} {v : H} :
    IsCyclicTupleVector T v ↔
      Dense (Submodule.span ℂ (Set.range fun w : FreeMonoid ι ↦ FreeMonoid.lift T w v) : Set H) :=
  by rfl

/-- In finite dimensions, a vector `v` is cyclic for `T` if and only if the word evaluations of `v`
algebraically span `H`. -/
theorem isCyclicTupleVector_iff_span_eq_top [FiniteDimensional ℂ H] (T : ι → (H →L[ℂ] H)) (v : H) :
    IsCyclicTupleVector T v ↔
      Submodule.span ℂ (Set.range fun w : FreeMonoid ι ↦ FreeMonoid.lift T w v) = ⊤ := by
  rw [isCyclicTupleVector_iff, dense_iff_closure_eq,
    (Submodule.span ℂ (Set.range fun w : FreeMonoid ι ↦
      FreeMonoid.lift T w v)).isClosed_of_finiteDimensional.closure_eq]
  exact ⟨fun h ↦ SetLike.ext' h, fun h ↦ by rw [h, Submodule.top_coe]⟩

/-- The vacuum vector is cyclic for the left creation tuple on
`PaperLib.CStarAlgebra.FreeHardySpace d`. -/
theorem isCyclicTupleVector_leftCreation_vacuum (d : ℕ) :
    IsCyclicTupleVector (CStarAlgebra.FreeHardySpace.leftCreation (d := d))
      (CStarAlgebra.FreeHardySpace.vacuum d) := by
  rw [isCyclicTupleVector_iff]
  simp_rw [CStarAlgebra.FreeHardySpace.freeMonoidLift_leftCreation_vacuum]
  exact CStarAlgebra.FreeHardySpace.dense_span_basisVec d

/-- An operator tuple `T : ι → (H →L[ℂ] H)` on a nonzero inner product space `H` is
**topologically irreducible** if `H` is nontrivial and has no proper nonzero closed subspace
invariant under every `T j`. -/
def IsIrreducibleTuple (T : ι → (H →L[ℂ] H)) : Prop := Nontrivial H ∧
    ∀ K : Submodule ℂ H, IsClosed (K : Set H) → (∀ j : ι, ∀ x ∈ K, T j x ∈ K) → K = ⊥ ∨ K = ⊤

/-- Definitional characterization of `PaperLib.ContinuousLinearMap.IsIrreducibleTuple`. -/
lemma isIrreducibleTuple_def (T : ι → (H →L[ℂ] H)) : IsIrreducibleTuple T =
      (Nontrivial H ∧
        ∀ K : Submodule ℂ H, IsClosed (K : Set H) → (∀ j : ι, ∀ x ∈ K, T j x ∈ K) →
          K = ⊥ ∨ K = ⊤) := by rfl

@[grind =] lemma isIrreducibleTuple_iff {T : ι → (H →L[ℂ] H)} : IsIrreducibleTuple T ↔
      Nontrivial H ∧
        ∀ K : Submodule ℂ H, IsClosed (K : Set H) → (∀ j : ι, ∀ x ∈ K, T j x ∈ K) →
          K = ⊥ ∨ K = ⊤ := by rfl

/-- Any space carrying an irreducible operator tuple is nontrivial. -/
theorem IsIrreducibleTuple.nontrivial {T : ι → (H →L[ℂ] H)} (hT : IsIrreducibleTuple T) :
    Nontrivial H := (isIrreducibleTuple_iff.mp hT).1

/-- On a finite-dimensional inner product space, topological irreducibility of `T` coincides with
the absence of proper nonzero `T`-invariant $\mathbb{C}$-submodules. -/
theorem isIrreducibleTuple_iff_forall_submodule [FiniteDimensional ℂ H] (T : ι → (H →L[ℂ] H)) :
    IsIrreducibleTuple T ↔
      Nontrivial H ∧ ∀ K : Submodule ℂ H, (∀ j : ι, ∀ x ∈ K, T j x ∈ K) → K = ⊥ ∨ K = ⊤ := by
  rw [isIrreducibleTuple_iff]
  exact and_congr_right' <| forall_congr' fun K ↦
    ⟨fun h hinv ↦ h K.isClosed_of_finiteDimensional hinv, fun h _ hinv ↦ h hinv⟩

/-- An operator tuple `T` is topologically irreducible if and only if `H` is nontrivial and every
nonzero vector in `H` is cyclic for `T`. -/
theorem isIrreducibleTuple_iff_forall_isCyclicTupleVector (T : ι → (H →L[ℂ] H)) :
    IsIrreducibleTuple T ↔ Nontrivial H ∧ ∀ v : H, v ≠ 0 → IsCyclicTupleVector T v := by
  rw [isIrreducibleTuple_iff]
  refine ⟨fun ⟨hN, hT⟩ ↦ ⟨hN, fun v hv ↦ ?_⟩, fun ⟨hN, hcyc⟩ ↦ ⟨hN, fun K hK hinv ↦ ?_⟩⟩
  · let S : Submodule ℂ H :=
      Submodule.span ℂ (Set.range fun w : FreeMonoid ι ↦ FreeMonoid.lift T w v)
    let K : Submodule ℂ H := S.topologicalClosure
    have hS_inv (j : ι) (x : H) (hx : x ∈ S) : T j x ∈ S := by
      have hle : S ≤ S.comap (T j).toLinearMap := Submodule.span_le.mpr fun _ ⟨w, hw⟩ ↦
        hw ▸ Submodule.subset_span ⟨FreeMonoid.of j * w, by
          dsimp only; rw [map_mul, FreeMonoid.lift_eval_of, mul_def, comp_apply]; rfl⟩
      exact hle hx
    have hK_inv (j : ι) (x : H) (hx : x ∈ K) : T j x ∈ K := by
      have hsub : (S : Set H) ⊆ (T j) ⁻¹' (K : Set H) := fun y hy ↦
        S.le_topologicalClosure (hS_inv j y hy)
      exact closure_minimal hsub
        ((Submodule.isClosed_topologicalClosure S).preimage (T j).continuous) hx
    have hvS : v ∈ K := S.le_topologicalClosure (Submodule.subset_span ⟨1, by simp⟩)
    have hKne : K ≠ ⊥ := fun hbot ↦ hv (by rwa [hbot, Submodule.mem_bot] at hvS)
    rcases hT K (Submodule.isClosed_topologicalClosure S) hK_inv with hbot | htop
    · exact False.elim (hKne hbot)
    · rw [isCyclicTupleVector_iff, dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
      exact congrArg ((↑) : Submodule ℂ H → Set H) htop
  · rw [or_iff_not_imp_left]; intro hKne
    obtain ⟨v, hvK, hv0⟩ := K.exists_mem_ne_zero_of_ne_bot hKne
    have hword (w : FreeMonoid ι) : FreeMonoid.lift T w v ∈ K := by
      induction w using FreeMonoid.inductionOn' with
      | one => simpa using hvK
      | of_mul j u ih =>
        rw [map_mul, FreeMonoid.lift_eval_of, mul_def, comp_apply]
        exact hinv j _ ih
    let S : Submodule ℂ H :=
      Submodule.span ℂ (Set.range fun w : FreeMonoid ι ↦ FreeMonoid.lift T w v)
    have hSK : S ≤ K := Submodule.span_le.mpr fun _ ⟨w, hw⟩ ↦ hw ▸ hword w
    have hcl := closure_minimal (hSK : (S : Set H) ⊆ K) hK
    rw [(isCyclicTupleVector_iff.mp (hcyc v hv0)).closure_eq] at hcl
    exact eq_top_iff.mpr fun x _ ↦ hcl trivial

/-- Topological irreducibility is preserved under conjugation by any continuous linear
equivalence. -/
theorem IsIrreducibleTuple.conj_equiv {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] {T : ι → (H →L[ℂ] H)} (S : H ≃L[ℂ] H')
    (hT : IsIrreducibleTuple T) :
    IsIrreducibleTuple
      (fun j ↦ (S : H →L[ℂ] H').comp ((T j).comp (S.symm : H' →L[ℂ] H))) := by
  rw [isIrreducibleTuple_iff] at hT ⊢
  obtain ⟨u, v, huv⟩ := hT.1
  refine ⟨⟨⟨S u, S v, S.injective.ne huv⟩⟩, fun K' hK' hinv ↦ ?_⟩
  let K : Submodule ℂ H := K'.comap S.toLinearEquiv.toLinearMap
  have hK_inv (j : ι) (x : H) (hx : x ∈ K) : T j x ∈ K := by
    change S (T j x) ∈ K'; simpa using hinv j (S x) hx
  rcases hT.2 K (hK'.preimage S.continuous) hK_inv with hbot | htop
  · left; rw [eq_bot_iff]; intro y hy
    have hxK : S.symm y ∈ K := by change S (S.symm y) ∈ K'; simpa using hy
    rw [hbot, Submodule.mem_bot] at hxK; simpa using congrArg S hxK
  · right; rw [eq_top_iff]; intro y _
    have hxK : S.symm y ∈ K := by rw [htop]; trivial
    change S (S.symm y) ∈ K' at hxK; simpa using hxK

end CyclicAndIrreducible

private theorem isIrreducibleTuple_adjoint_of_isIrreducibleTuple
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : ι → (H →L[ℂ] H)} (hT : IsIrreducibleTuple T) :
    IsIrreducibleTuple (fun j ↦ (T j).adjoint) := by
  rw [isIrreducibleTuple_iff] at hT ⊢
  refine ⟨hT.1, fun K hK hinv ↦ ?_⟩
  have hK_orth_inv (j : ι) (y : H) (hy : y ∈ Kᗮ) : T j y ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    rw [← adjoint_inner_left]
    exact Submodule.inner_right_of_mem_orthogonal (hinv j x hx) hy
  have : CompleteSpace K := hK.completeSpace_coe
  rcases hT.2 Kᗮ (Submodule.isClosed_orthogonal K) hK_orth_inv with hbot | htop
  · exact Or.inr (Submodule.orthogonal_eq_bot_iff.mp hbot)
  · refine Or.inl (eq_bot_iff.mpr fun x hx ↦ ?_)
    have hx_orth : x ∈ Kᗮ := by rw [htop]; trivial
    exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hx hx_orth)

/-- On a Hilbert space `H`, the adjoint tuple `fun j ↦ (T j).adjoint` is topologically irreducible
if and only if `T` is topologically irreducible. -/
theorem isIrreducibleTuple_adjoint_iff {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : ι → (H →L[ℂ] H)) :
    IsIrreducibleTuple (fun j ↦ (T j).adjoint) ↔ IsIrreducibleTuple T :=
  ⟨fun h ↦ by simpa only [adjoint_adjoint] using
      isIrreducibleTuple_adjoint_of_isIrreducibleTuple h,
    isIrreducibleTuple_adjoint_of_isIrreducibleTuple⟩

private noncomputable def clmAlgEquivEnd {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] : (H →L[ℂ] H) ≃ₐ[ℂ] Module.End ℂ H where
  toFun f := f.toLinearMap
  invFun g := LinearMap.toContinuousLinearMap g
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- **Burnside's theorem for finite-dimensional operator tuples.** On a finite-dimensional complex
inner product space `H`, an operator tuple `T : ι → (H →L[ℂ] H)` is irreducible if and only if `H`
is nontrivial and the unital $\mathbb{C}$-subalgebra generated by `Set.range T` is all of
`H →L[ℂ] H`. -/
theorem isIrreducibleTuple_iff_adjoin_eq_top {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (T : ι → (H →L[ℂ] H)) :
    IsIrreducibleTuple T ↔ Nontrivial H ∧ Algebra.adjoin ℂ (Set.range T) = ⊤ := by
  rw [isIrreducibleTuple_iff_forall_submodule]
  refine and_congr_right fun hN ↦ ?_
  let e : (H →L[ℂ] H) ≃ₐ[ℂ] Module.End ℂ H := clmAlgEquivEnd
  let A : Subalgebra ℂ (Module.End ℂ H) := (Algebra.adjoin ℂ (Set.range T)).map e.toAlgHom
  refine ⟨fun hinv ↦ ?_, fun htop K hK ↦ ?_⟩
  · have : Nontrivial H := hN
    have hsimple : IsSimpleModule A H := by
      rw [isSimpleModule_iff]
      refine ⟨fun U ↦ ?_⟩
      have hU_inv (j : ι) (x : H) (hx : x ∈ U.restrictScalars ℂ) :
          T j x ∈ U.restrictScalars ℂ :=
        U.smul_mem ⟨e (T j), Subalgebra.mem_map.mpr ⟨T j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩⟩ hx
      rcases hinv (U.restrictScalars ℂ) hU_inv with hU | hU
      · left; ext x; exact SetLike.ext_iff.mp hU x
      · right; ext x; exact SetLike.ext_iff.mp hU x
    have hsurj : Function.Surjective (Algebra.lsmul ℂ ℂ H : A →ₐ[ℂ] Module.End ℂ H) :=
      Algebra.lsmul_surjective_of_forall_end_eq_smul fun g ↦ by
        obtain ⟨c, hc⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed ℂ).surjective g
        exact ⟨c, fun v ↦ by
          simpa only [Module.algebraMap_end_apply] using (LinearMap.congr_fun hc v).symm⟩
    rw [eq_top_iff]; intro S _
    obtain ⟨a, ha⟩ := hsurj (e S)
    obtain ⟨S', hS', hS'eq⟩ := Subalgebra.mem_map.mp a.2
    change e S' = a.1 at hS'eq; change a.1 = e S at ha
    exact e.injective (hS'eq.trans ha) ▸ hS'
  · rw [or_iff_not_imp_left]; intro hKne
    obtain ⟨v, hvK, hv0⟩ := K.exists_mem_ne_zero_of_ne_bot hKne
    let stab : Subalgebra ℂ (H →L[ℂ] H) :=
      { carrier := { f : H →L[ℂ] H | ∀ x ∈ K, f x ∈ K }
        mul_mem' := fun hf hg x hx ↦ hf _ (hg x hx)
        one_mem' := fun x hx ↦ hx
        add_mem' := fun hf hg x hx ↦ K.add_mem (hf x hx) (hg x hx)
        zero_mem' := fun _ _ ↦ K.zero_mem
        algebraMap_mem' := fun c x hx ↦ K.smul_mem c hx }
    have hadj_le : Algebra.adjoin ℂ (Set.range T) ≤ stab :=
      Algebra.adjoin_le fun _ ⟨j, hj⟩ ↦ hj ▸ hK j
    rw [htop] at hadj_le; rw [eq_top_iff]; intro y _
    let F : H →L[ℂ] H := ((‖v‖ ^ 2 : ℂ))⁻¹ • InnerProductSpace.rankOne ℂ y v
    have hv_norm : (‖v‖ : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv0))
    have hFv : F v = y := by
      simp [F, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, smul_smul, hv_norm]
    exact hFv ▸ (hadj_le trivial : F ∈ stab) v hvK

/-! ### 6. Concrete nontrivial witnesses on `EuclideanSpace ℂ (Fin 2)` -/

private lemma euclideanSpace_inner_single_one (i : Fin 2) (x : EuclideanSpace ℂ (Fin 2)) :
    ⟪EuclideanSpace.single i (1 : ℂ), x⟫_ℂ = x i := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]

/-- On `EuclideanSpace ℂ (Fin 2)`, there exists a `2`-tuple of operators (built from the
off-diagonal matrix units $E_{01}, E_{10}$) that is simultaneously a row coisometry and an
irreducible tuple. -/
theorem exists_isRowCoisometry_and_isIrreducibleTuple_fin_two :
    ∃ T : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      IsRowCoisometry T ∧ IsIrreducibleTuple T := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_apply (i : Fin 2) : e₀ i = if i = 0 then 1 else 0 := PiLp.single_apply 2 _ 0 1 i
  have he₁_apply (i : Fin 2) : e₁ i = if i = 1 then 1 else 0 := PiLp.single_apply 2 _ 1 1 i
  have he₀0 : e₀ 0 = 1 := by simp [he₀_apply]
  have he₁1 : e₁ 1 = 1 := by simp [he₁_apply]
  have hdecomp (y : EuclideanSpace ℂ (Fin 2)) : y = y 0 • e₀ + y 1 • e₁ := by
    ext i; fin_cases i <;> simp [he₀_apply, he₁_apply]
  let T : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun j ↦ if j = 0 then InnerProductSpace.rankOne ℂ e₀ e₁ else InnerProductSpace.rankOne ℂ e₁ e₀
  have hT0 (x : EuclideanSpace ℂ (Fin 2)) : T 0 x = x 1 • e₀ := by
    change InnerProductSpace.rankOne ℂ e₀ e₁ x = x 1 • e₀
    rw [InnerProductSpace.rankOne_apply, euclideanSpace_inner_single_one]
  have hT1 (x : EuclideanSpace ℂ (Fin 2)) : T 1 x = x 0 • e₁ := by
    change InnerProductSpace.rankOne ℂ e₁ e₀ x = x 0 • e₁
    rw [InnerProductSpace.rankOne_apply, euclideanSpace_inner_single_one]
  refine ⟨T, ?_, ?_⟩
  · rw [isRowCoisometry_iff, Fin.sum_univ_two]
    have hadj0 : (T 0).adjoint = T 1 := InnerProductSpace.adjoint_rankOne e₀ e₁
    have hadj1 : (T 1).adjoint = T 0 := InnerProductSpace.adjoint_rankOne e₁ e₀
    refine _root_.ContinuousLinearMap.ext fun x ↦ ?_
    rw [add_apply, hadj0, hadj1, mul_def, comp_apply, mul_def, comp_apply, hT1 x, hT0 x,
      map_smul, map_smul, hT0 e₁, hT1 e₀, he₁1, he₀0, one_smul, one_smul, one_def, id_apply]
    exact (hdecomp x).symm
  · rw [isIrreducibleTuple_iff_forall_submodule]
    refine ⟨inferInstance, fun K hK ↦ or_iff_not_imp_left.mpr fun hKne ↦ ?_⟩
    obtain ⟨x, hxK, hx0⟩ := K.exists_mem_ne_zero_of_ne_bot hKne
    have hx_coord : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; exact hx0 (by rw [hdecomp x, h.1, h.2]; simp)
    have he : e₀ ∈ K ∧ e₁ ∈ K := by
      rcases hx_coord with hx0_ne | hx1_ne
      · have he₁ : e₁ ∈ K := by
          have hmem : (x 0)⁻¹ • (x 0 • e₁) ∈ K := K.smul_mem (x 0)⁻¹ (hT1 x ▸ hK 1 x hxK)
          rwa [smul_smul, inv_mul_cancel₀ hx0_ne, one_smul] at hmem
        have he₀ : e₀ ∈ K := by
          have hmem := hK 0 e₁ he₁; rwa [hT0 e₁, he₁1, one_smul] at hmem
        exact ⟨he₀, he₁⟩
      · have he₀ : e₀ ∈ K := by
          have hmem : (x 1)⁻¹ • (x 1 • e₀) ∈ K := K.smul_mem (x 1)⁻¹ (hT0 x ▸ hK 0 x hxK)
          rwa [smul_smul, inv_mul_cancel₀ hx1_ne, one_smul] at hmem
        have he₁ : e₁ ∈ K := by
          have hmem := hK 1 e₀ he₀; rwa [hT1 e₀, he₀0, one_smul] at hmem
        exact ⟨he₀, he₁⟩
    exact eq_top_iff.mpr fun y _ ↦
      hdecomp y ▸ K.add_mem (K.smul_mem (y 0) he.1) (K.smul_mem (y 1) he.2)

/-- On `EuclideanSpace ℂ (Fin 2)`, there exists a nonzero `2`-tuple of operators that is neither a
row coisometry nor an irreducible tuple. -/
theorem exists_not_isRowCoisometry_and_not_isIrreducibleTuple_fin_two :
    ∃ T : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ¬ IsRowCoisometry T ∧ ¬ IsIrreducibleTuple T := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_apply (i : Fin 2) : e₀ i = if i = 0 then 1 else 0 := PiLp.single_apply 2 _ 0 1 i
  have he₁_apply (i : Fin 2) : e₁ i = if i = 1 then 1 else 0 := PiLp.single_apply 2 _ 1 1 i
  let T : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun j ↦ if j = 0 then InnerProductSpace.rankOne ℂ e₀ e₀ else 0
  refine ⟨T, ?_, ?_⟩
  · rw [isRowCoisometry_iff, Fin.sum_univ_two]; intro h
    have hT0_adj : (T 0).adjoint = InnerProductSpace.rankOne ℂ e₀ e₀ :=
      InnerProductSpace.adjoint_rankOne e₀ e₀
    have hT1_zero : T 1 = 0 := by simp [T]
    have hval := DFunLike.congr_fun h e₁
    rw [add_apply, hT1_zero, zero_mul, zero_apply, add_zero, mul_def, comp_apply, hT0_adj,
      InnerProductSpace.rankOne_apply, euclideanSpace_inner_single_one,
      show e₁ 0 = 0 by simp [he₁_apply], zero_smul, map_zero, one_def, id_apply] at hval
    have h1 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 1) hval
    simp [he₁_apply] at h1
  · rw [isIrreducibleTuple_iff_forall_submodule]; rintro ⟨_, hK⟩
    let K : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ {e₀}
    have hinv (j : Fin 2) (x : EuclideanSpace ℂ (Fin 2)) : x ∈ K → T j x ∈ K := by
      intro hx; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      fin_cases j
      · change InnerProductSpace.rankOne ℂ e₀ e₀ (c • e₀) ∈ K
        rw [InnerProductSpace.rankOne_apply]; exact K.smul_mem _ (Submodule.subset_span rfl)
      · change (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (c • e₀) ∈ K; simp
    rcases hK K hinv with hbot | htop
    · have he₀K : e₀ ∈ K := Submodule.subset_span rfl
      rw [hbot, Submodule.mem_bot] at he₀K
      have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) he₀K
      simp [he₀_apply] at h0
    · have he₁K : e₁ ∈ K := by rw [htop]; trivial
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp he₁K
      have h1 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 1) hc
      simp [he₀_apply, he₁_apply] at h1

end ContinuousLinearMap

end PaperLib
