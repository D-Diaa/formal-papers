module

public import PaperLib.Probability.MarkovChain.Conductance
public import PaperLib.Probability.MarkovChain.DisjointDecomposition
public import PaperLib.Probability.MarkovChain.ReversibleSpectral
public import PaperLib.Probability.MarkovChain.Unichain

import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Detailed Balance, Matrix–Kernel Bridge, and Dirichlet Forms for Finite Reversible Markov Chains

This module establishes the canonical bridge between finite-state real stochastic matrices
(`ProbabilityTheory.IsStochasticMatrix`, `Matrix S S ℝ`) and Mathlib's Markov kernels
(`ProbabilityTheory.Kernel S S`), unifying detailed balance, stationary invariance,
symmetrization, Markov step operators, weighted $\ell^2(\pi)$ contractions, Dirichlet forms,
and total-variation distances across both formulations.

## Main declarations

* `ProbabilityTheory.stochasticMatrixToKernel` and `ProbabilityTheory.Kernel.toRealMatrix`:
  mutually inverse translations between real stochastic matrices on a finite measurable space
  with measurable singletons and finite-state Markov kernels, preserving identity, composition
  (matrix multiplication), powers, and lazy damping (`Matrix.lazyChain` $\leftrightarrow$
  `ProbabilityTheory.Kernel.stdLazyKernel`).
* `ProbabilityTheory.IsReversibleMatrix`: existence of a probability distribution satisfying
  detailed balance (`IsReversibleMeasure`), with closure under powers, lazy damping, and
  symmetry, plus automatic strict positivity for irreducible chains.
* `ProbabilityTheory.invariant_stochasticMatrixToKernel_iff`,
  `ProbabilityTheory.isReversible_stochasticMatrixToKernel_iff`,
  `ProbabilityTheory.Kernel.invariant_iff_isStationaryMeasure_toRealMatrix`,
  `ProbabilityTheory.Kernel.isReversible_iff_isReversibleMeasure_toRealMatrix`: exact
  equivalences of stationarity and detailed balance between matrices and kernels.
* `ProbabilityTheory.Kernel.markovStepOp_stochasticMatrixToKernel`,
  `ProbabilityTheory.Kernel.dirichletForm_stochasticMatrixToKernel`,
  `ProbabilityTheory.Kernel.dirichletEnergy_stochasticMatrixToKernel`: identification of kernel
  step operators, stationary inner products, variances, and Dirichlet forms/energies with their
  matrix counterparts.
* `Matrix.dirichletForm_eq_l2Inner_one_sub_mulVec`, `Matrix.l2Inner_mulVec_self_le`,
  `Matrix.l2Var_mulVec_le`, `Matrix.l2Var_pow_mulVec_antitone`: matrix Dirichlet-form
  identities and $\ell^2(\pi)$ / variance contraction under stationary stochastic transitions.
* `ProbabilityTheory.tvDistVec_pow_row_eq_probTvDist_stochasticMatrixToKernel` and
  `ProbabilityTheory.Kernel.probTvDist_kernel_pow_eq_tvDistVec_toRealMatrix`: exact
  total-variation distance bridge between matrix rows and kernel powers.
-/

public section

open scoped BigOperators Matrix NNReal ENNReal
open Finset MeasureTheory

namespace ProbabilityTheory

/-! ### 1. Finite probability measures and `IsProbDist` bridge -/

section ProbDistMeasureBridge
variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- For a probability distribution `π : S → ℝ`, the real mass of `{x}` under `hπ.toPMF.toMeasure`
equals `π x`. -/
@[simp, grind =]
lemma measureReal_singleton_toPMF_toMeasure {π : S → ℝ} (hπ : IsProbDist π) (x : S) :
    hπ.toPMF.toMeasure.real {x} = π x := by
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hπ.nonneg x)]

/-- The singleton mass function `x ↦ π.real {x}` of a finite probability measure is an
`IsProbDist`. -/
theorem isProbDist_measureReal_singleton (π : Measure S) [IsProbabilityMeasure π] :
    IsProbDist (fun x : S ↦ π.real {x}) := by
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ measureReal_nonneg, ?_⟩
  have hsum : ∑ x : S, π {x} = π Set.univ := by
    rw [← measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun x _ ↦ measurableSet_singleton x)]
    congr 1
    ext x
    simp
  have hne : ∀ x ∈ (univ : Finset S), π {x} ≠ ⊤ := fun x _ ↦ measure_ne_top π {x}
  calc
    ∑ x : S, π.real {x} = (∑ x : S, π {x}).toReal := by
      simp_rw [Measure.real]
      exact (ENNReal.toReal_sum hne).symm
    _ = (π Set.univ).toReal := by rw [hsum]
    _ = 1 := by simp

/-- Converting a finite probability measure `π` to its singleton probability vector and back via
`IsProbDist.toPMF.toMeasure` recovers `π`. -/
@[simp]
theorem toPMF_toMeasure_measureReal_singleton (π : Measure S) [IsProbabilityMeasure π] :
    (isProbDist_measureReal_singleton π).toPMF.toMeasure = π := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), IsProbDist.toPMF_apply,
    Measure.real, ENNReal.ofReal_toReal (measure_ne_top π {x})]

end ProbDistMeasureBridge

/-! ### 2. Canonical Matrix ↔ `ProbabilityTheory.Kernel` bridge -/

section MatrixKernelBridge
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Canonical Markov kernel associated to a finite-state real stochastic matrix `P`. -/
noncomputable def stochasticMatrixToKernel {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    Kernel S S :=
  Matrix.rowStochastic.toKernel hP.toRowStochastic

/-- Definitional formula for `stochasticMatrixToKernel`. -/
lemma stochasticMatrixToKernel_def {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    stochasticMatrixToKernel hP = Matrix.rowStochastic.toKernel hP.toRowStochastic := by
  rfl

/-- `stochasticMatrixToKernel hP` is a Markov kernel. -/
instance instIsMarkovKernelStochasticMatrixToKernel {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) : IsMarkovKernel (stochasticMatrixToKernel hP) := by
  rw [stochasticMatrixToKernel_def]
  infer_instance

/-- Singleton measure evaluation of `stochasticMatrixToKernel`. -/
@[simp, grind =]
theorem stochasticMatrixToKernel_apply_singleton {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (x y : S) :
    stochasticMatrixToKernel hP x {y} = ENNReal.ofReal (P x y) := by
  rw [stochasticMatrixToKernel_def, Matrix.rowStochastic.toKernel_apply_singleton,
    IsStochasticMatrix.toRowStochastic_def]
  simp [ENNReal.ofReal]

/-- Real singleton mass of `stochasticMatrixToKernel` recovers the matrix entry `P x y`. -/
@[simp, grind =]
theorem stochasticMatrixToKernel_real_singleton {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (x y : S) :
    (stochasticMatrixToKernel hP x).real {y} = P x y := by
  rw [Measure.real, stochasticMatrixToKernel_apply_singleton, ENNReal.toReal_ofReal (hP.nonneg x y)]

/-- `stochasticMatrixToKernel` maps the identity matrix to `Kernel.id`. -/
@[simp, grind =]
theorem stochasticMatrixToKernel_one :
    stochasticMatrixToKernel (isStochasticMatrix_one (S := S) (R := ℝ)) = Kernel.id := by
  rw [← Kernel.toMatrix_inj]
  ext i j
  rw [Kernel.toMatrix_id, stochasticMatrixToKernel_def, Matrix.rowStochastic.toMatrix_toKernel,
    IsStochasticMatrix.coe_toRowStochastic_apply, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- `stochasticMatrixToKernel` sends matrix multiplication to kernel composition (in reverse
order, matching Mathlib's `∘ₖ` convention). -/
theorem stochasticMatrixToKernel_mul {P Q : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q) :
    stochasticMatrixToKernel (hP.mul hQ) =
      stochasticMatrixToKernel hQ ∘ₖ stochasticMatrixToKernel hP := by
  rw [← Kernel.toMatrix_inj, Kernel.toMatrix_comp]
  simp only [stochasticMatrixToKernel_def, Matrix.rowStochastic.toMatrix_toKernel]
  ext i j
  rw [IsStochasticMatrix.coe_toRowStochastic_apply, Matrix.mul_apply, Matrix.mul_apply,
    NNReal.coe_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [NNReal.coe_mul, IsStochasticMatrix.coe_toRowStochastic_apply,
    IsStochasticMatrix.coe_toRowStochastic_apply]

/-- `stochasticMatrixToKernel` intertwines matrix powers with kernel powers. -/
theorem stochasticMatrixToKernel_pow {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (t : ℕ) :
    stochasticMatrixToKernel (hP.pow t) = (stochasticMatrixToKernel hP) ^ t := by
  rw [← Kernel.toMatrix_inj, Kernel.toMatrix_pow]
  simp only [stochasticMatrixToKernel_def, Matrix.rowStochastic.toMatrix_toKernel]
  ext i j
  rw [IsStochasticMatrix.coe_toRowStochastic_apply,
    IsStochasticMatrix.coe_toRowStochastic_pow_apply]

/-- `stochasticMatrixToKernel` sends `P.lazyChain` to `(stochasticMatrixToKernel hP).stdLazyKernel`.
-/
theorem stochasticMatrixToKernel_lazyChain {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    stochasticMatrixToKernel (Matrix.isStochasticMatrix_lazyChain hP) =
      (stochasticMatrixToKernel hP).stdLazyKernel := by
  refine Kernel.ext fun x ↦ Measure.ext_of_singleton fun y ↦ ?_
  rw [stochasticMatrixToKernel_apply_singleton, Kernel.stdLazyKernel_apply_singleton,
    stochasticMatrixToKernel_apply_singleton, Matrix.lazyChain_apply]
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp
  have hP0 : 0 ≤ P x y := hP.nonneg x y
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, hhalf, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hP0)]
    congr 1; ring
  · simp only [hxy, ↓reduceIte, zero_add, hhalf,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Pushing a finite probability distribution `ν` forward by `stochasticMatrixToKernel hP` agrees
with left matrix-vector multiplication `ν ᵥ* P`. -/
theorem stochasticMatrixToKernel_comp_toMeasure {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {ν : S → ℝ} (hν : IsProbDist ν) :
    stochasticMatrixToKernel hP ∘ₘ hν.toPMF.toMeasure =
      (hP.vecMul_isProbDist hν).toPMF.toMeasure := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  have h1 : ((stochasticMatrixToKernel hP ∘ₘ hν.toPMF.toMeasure) {y}).toNNReal =
      ((fun a ↦ (hν.toPMF.toMeasure {a}).toNNReal) ᵥ*
        (stochasticMatrixToKernel hP).toMatrix) y :=
    Kernel.comp_apply_singleton_eq_vecMul _ _ y
  have hfin1 : (stochasticMatrixToKernel hP ∘ₘ hν.toPMF.toMeasure) {y} ≠ ⊤ :=
    measure_ne_top _ _
  have hfin2 : (hP.vecMul_isProbDist hν).toPMF.toMeasure {y} ≠ ⊤ :=
    measure_ne_top _ _
  rw [← ENNReal.coe_toNNReal hfin1, ← ENNReal.coe_toNNReal hfin2]
  congr 1
  refine NNReal.coe_injective ?_
  rw [h1, Matrix.vecMul, dotProduct, NNReal.coe_sum]
  have hrhs : (((hP.vecMul_isProbDist hν).toPMF.toMeasure {y}).toNNReal : ℝ) = (ν ᵥ* P) y := by
    change ((hP.vecMul_isProbDist hν).toPMF.toMeasure).real {y} = (ν ᵥ* P) y
    exact measureReal_singleton_toPMF_toMeasure (hP.vecMul_isProbDist hν) y
  rw [hrhs, Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [NNReal.coe_mul, stochasticMatrixToKernel_def, Matrix.rowStochastic.toMatrix_toKernel,
    IsStochasticMatrix.coe_toRowStochastic_apply]
  have hx : ((hν.toPMF.toMeasure {x}).toNNReal : ℝ) = ν x := by
    change hν.toPMF.toMeasure.real {x} = ν x
    exact measureReal_singleton_toPMF_toMeasure hν x
  rw [hx]

/-- Iterated pushforward of `ν` under `(stochasticMatrixToKernel hP) ^ t` matches `ν ᵥ* P ^ t`. -/
theorem stochasticMatrixToKernel_pow_comp_toMeasure {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {ν : S → ℝ} (hν : IsProbDist ν) (t : ℕ) :
    ((stochasticMatrixToKernel hP) ^ t) ∘ₘ hν.toPMF.toMeasure =
      ((hP.pow t).vecMul_isProbDist hν).toPMF.toMeasure := by
  rw [← stochasticMatrixToKernel_pow hP t]
  exact stochasticMatrixToKernel_comp_toMeasure (hP.pow t) hν

/-- Real transition matrix associated to a kernel `κ : Kernel α α`, with entries `(κ x).real {y}`.
-/
noncomputable def Kernel.toRealMatrix {α : Type*} [MeasurableSpace α] (κ : Kernel α α) :
    Matrix α α ℝ :=
  Matrix.of fun x y ↦ (κ x).real {y}

/-- Definitional formula for `Kernel.toRealMatrix`. -/
lemma Kernel.toRealMatrix_def {α : Type*} [MeasurableSpace α] (κ : Kernel α α) :
    κ.toRealMatrix = Matrix.of fun x y ↦ (κ x).real {y} := by
  rfl

/-- Entrywise evaluation of `Kernel.toRealMatrix`. -/
@[simp, grind =]
lemma Kernel.toRealMatrix_apply {α : Type*} [MeasurableSpace α] (κ : Kernel α α) (x y : α) :
    κ.toRealMatrix x y = (κ x).real {y} := by
  rfl

/-- `Kernel.toRealMatrix` equals the `ℝ`-coercion of `Kernel.toMatrix`. -/
theorem Kernel.toRealMatrix_eq_map_toMatrix {α : Type*} [MeasurableSpace α] (κ : Kernel α α) :
    κ.toRealMatrix = κ.toMatrix.map NNReal.toReal := by
  ext x y
  simp [Kernel.toRealMatrix_apply, Kernel.toMatrix_apply, Measure.real, ENNReal.toReal]

omit [DecidableEq S] in
/-- The real transition matrix of a finite-state Markov kernel is row-stochastic. -/
theorem Kernel.isStochasticMatrix_toRealMatrix (κ : Kernel S S) [IsMarkovKernel κ] :
    IsStochasticMatrix κ.toRealMatrix := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun _ _ ↦ measureReal_nonneg, fun x ↦ ?_⟩
  exact (isProbDist_measureReal_singleton (κ x)).sum_eq_one

omit [Fintype S] in
/-- `Kernel.toRealMatrix` maps `Kernel.id` to the identity matrix `1`. -/
@[simp, grind =]
theorem Kernel.toRealMatrix_id : (Kernel.id : Kernel S S).toRealMatrix = 1 := by
  ext x y
  rw [Kernel.toRealMatrix_apply, Kernel.id_apply, Measure.real, Measure.dirac_apply' _
    (measurableSet_singleton y), Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · simp [h, Set.mem_singleton_iff]

omit [DecidableEq S] in
/-- `Kernel.toRealMatrix` sends kernel composition `η ∘ₖ κ` to matrix multiplication
`κ.toRealMatrix * η.toRealMatrix`. -/
theorem Kernel.toRealMatrix_comp (κ η : Kernel S S) [IsFiniteKernel κ] [IsFiniteKernel η] :
    (η ∘ₖ κ).toRealMatrix = κ.toRealMatrix * η.toRealMatrix := by
  ext x y
  rw [Kernel.toRealMatrix_eq_map_toMatrix, Matrix.map_apply, Kernel.toMatrix_comp,
    Matrix.mul_apply, Matrix.mul_apply, NNReal.coe_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [NNReal.coe_mul, Kernel.toRealMatrix_apply, Kernel.toRealMatrix_apply,
    Kernel.toMatrix_apply, Kernel.toMatrix_apply]
  rfl

/-- `Kernel.toRealMatrix` intertwines kernel powers with matrix powers. -/
theorem Kernel.toRealMatrix_pow (κ : Kernel S S) [IsFiniteKernel κ] (t : ℕ) :
    (κ ^ t).toRealMatrix = κ.toRealMatrix ^ t := by
  rw [Kernel.toRealMatrix_eq_map_toMatrix, Kernel.toMatrix_pow]
  induction t with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [h]
  | succ t ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext i j
    simp [Matrix.mul_apply, Kernel.toRealMatrix_eq_map_toMatrix]

omit [Fintype S] in
/-- `Kernel.toRealMatrix` sends `κ.stdLazyKernel` to `κ.toRealMatrix.lazyChain`. -/
theorem Kernel.toRealMatrix_stdLazyKernel (κ : Kernel S S) [IsFiniteKernel κ] :
    κ.stdLazyKernel.toRealMatrix = κ.toRealMatrix.lazyChain := by
  ext x y
  rw [Kernel.toRealMatrix_apply, Matrix.lazyChain_apply, Kernel.toRealMatrix_apply,
    Measure.real, Kernel.stdLazyKernel_apply_singleton]
  have hfin : κ x {y} ≠ ⊤ := measure_ne_top _ _
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, ENNReal.toReal_add (by simp : (1 / 2 : ℝ≥0∞) ≠ ⊤)
      (ENNReal.mul_ne_top (by simp : (1 / 2 : ℝ≥0∞) ≠ ⊤) hfin), ENNReal.toReal_mul]
    simp [Measure.real]; ring
  · simp only [hxy, ↓reduceIte, zero_add, ENNReal.toReal_mul]
    simp [Measure.real]

/-- Round-trip: `toRealMatrix ∘ stochasticMatrixToKernel = id`. -/
@[simp, grind =]
theorem Kernel.toRealMatrix_stochasticMatrixToKernel {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) :
    (stochasticMatrixToKernel hP).toRealMatrix = P := by
  ext x y
  exact stochasticMatrixToKernel_real_singleton hP x y

/-- Round-trip: `stochasticMatrixToKernel ∘ toRealMatrix = id` on Markov kernels. -/
@[simp, grind =]
theorem Kernel.stochasticMatrixToKernel_toRealMatrix (κ : Kernel S S) [IsMarkovKernel κ] :
    stochasticMatrixToKernel (κ.isStochasticMatrix_toRealMatrix) = κ := by
  refine Kernel.ext fun x ↦ Measure.ext_of_singleton fun y ↦ ?_
  rw [stochasticMatrixToKernel_apply_singleton, Kernel.toRealMatrix_apply, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top (κ x) {y})]

end MatrixKernelBridge

/-! ### 3. Reversibility predicate, invariance/reversibility bridge, and symmetrization -/

section ReversibilityBridge
variable {S : Type*} [Fintype S]

/-- A real matrix `P` is reversible if there exists a probability distribution `π` satisfying
detailed balance (`IsReversibleMeasure P π`). -/
def IsReversibleMatrix (P : Matrix S S ℝ) : Prop :=
  ∃ π : S → ℝ, IsProbDist π ∧ IsReversibleMeasure P π

/-- Definitional equality for `IsReversibleMatrix`. -/
lemma isReversibleMatrix_def (P : Matrix S S ℝ) :
    IsReversibleMatrix P = ∃ π : S → ℝ, IsProbDist π ∧ IsReversibleMeasure P π := by
  rfl

/-- Characterization of `IsReversibleMatrix`. -/
lemma isReversibleMatrix_iff (P : Matrix S S ℝ) :
    IsReversibleMatrix P ↔ ∃ π : S → ℝ, IsProbDist π ∧ IsReversibleMeasure P π := Iff.rfl

/-- An irreducible reversible stochastic matrix admits a strictly positive reversible probability
distribution. -/
theorem IsReversibleMatrix.exists_pos_of_isIrreducible {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMatrix P) :
    ∃ π : S → ℝ, IsProbDist π ∧ (∀ x, 0 < π x) ∧ IsReversibleMeasure P π := by
  rcases hrev with ⟨π, hπ_prob, hπ_rev⟩
  have hstat : IsStationaryMeasure P π := hπ_rev.isStationaryMeasure hP
  exact ⟨π, hπ_prob, hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr hstat, hπ_rev⟩

/-- Reversibility is preserved under matrix powers. -/
theorem IsReversibleMatrix.pow [DecidableEq S] {P : Matrix S S ℝ}
    (hrev : IsReversibleMatrix P) (t : ℕ) :
    IsReversibleMatrix (P ^ t) := by
  rcases hrev with ⟨π, hπ_prob, hπ_rev⟩
  exact ⟨π, hπ_prob, hπ_rev.pow t⟩

/-- Reversibility is preserved under lazy damping `P.lazyChain`. -/
theorem IsReversibleMatrix.lazyChain [DecidableEq S] {P : Matrix S S ℝ}
    (hrev : IsReversibleMatrix P) :
    IsReversibleMatrix P.lazyChain := by
  rcases hrev with ⟨π, hπ_prob, hπ_rev⟩
  exact ⟨π, hπ_prob, Matrix.isReversibleMeasure_lazyChain hπ_rev⟩

/-- Every symmetric real matrix on a nonempty finite state space is reversible with respect to
the uniform probability distribution. -/
theorem IsReversibleMatrix.of_isSymm [Nonempty S] {P : Matrix S S ℝ} (hP : P.IsSymm) :
    IsReversibleMatrix P := by
  let π : S → ℝ := fun _ ↦ (Fintype.card S : ℝ)⁻¹
  have hcard : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨π, ?_, ?_⟩
  · rw [isProbDist_iff]
    refine ⟨fun _ ↦ inv_nonneg.mpr hcard.le, ?_⟩
    simp [π]
  · rw [isReversibleMeasure_iff]
    intro x y
    have hxy : P x y = P y x := by
      have := congr_fun (congr_fun hP x) y
      simpa [Matrix.transpose_apply] using this.symm
    simp [π, hxy]

section KernelInvarianceBridge
variable [MeasurableSpace S] [MeasurableSingletonClass S]

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma coe_toNNReal_toPMF_apply {π : S → ℝ} (hπ : IsProbDist π) (x : S) :
    ((hπ.toPMF x).toNNReal : ℝ) = π x := by
  change (hπ.toPMF x).toReal = π x
  exact hπ.toReal_toPMF_apply x

/-- `IsStationaryMeasure P π` is equivalent to kernel invariance of `hπ.toPMF.toMeasure` under
`stochasticMatrixToKernel hP`. -/
theorem invariant_stochasticMatrixToKernel_iff [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {π : S → ℝ} (hπ : IsProbDist π) :
    (stochasticMatrixToKernel hP).Invariant hπ.toPMF.toMeasure ↔ IsStationaryMeasure P π := by
  rw [stochasticMatrixToKernel_def, Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul,
    isStationaryMeasure_iff]
  constructor
  · intro h
    ext y
    have hy := congr_arg (fun r : ℝ≥0 ↦ (r : ℝ)) (congr_fun h y)
    rw [Matrix.vecMul, dotProduct, NNReal.coe_sum] at hy
    rw [Matrix.vecMul, dotProduct]
    have hlhs : ∑ x : S, (((hπ.toPMF x).toNNReal * hP.toRowStochastic.val x y : ℝ≥0) : ℝ) =
        ∑ x : S, π x * P x y := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [NNReal.coe_mul, IsStochasticMatrix.coe_toRowStochastic_apply,
        coe_toNNReal_toPMF_apply hπ x]
    rw [hlhs, coe_toNNReal_toPMF_apply hπ y] at hy
    exact hy
  · intro h
    ext y
    rw [Matrix.vecMul, dotProduct, NNReal.coe_sum]
    have hy := congr_fun h y
    rw [Matrix.vecMul, dotProduct] at hy
    calc
      ∑ x : S, (((hπ.toPMF x).toNNReal * hP.toRowStochastic.val x y : ℝ≥0) : ℝ)
          = ∑ x : S, π x * P x y := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [NNReal.coe_mul, IsStochasticMatrix.coe_toRowStochastic_apply,
              coe_toNNReal_toPMF_apply hπ x]
      _ = π y := hy
      _ = ((hπ.toPMF y).toNNReal : ℝ) := (coe_toNNReal_toPMF_apply hπ y).symm

/-- `IsReversibleMeasure P π` is equivalent to kernel reversibility of `hπ.toPMF.toMeasure` under
`stochasticMatrixToKernel hP`. -/
theorem isReversible_stochasticMatrixToKernel_iff [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {π : S → ℝ} (hπ : IsProbDist π) :
    (stochasticMatrixToKernel hP).IsReversible hπ.toPMF.toMeasure ↔ IsReversibleMeasure P π := by
  rw [stochasticMatrixToKernel_def, isReversible_toKernel_iff_isReversibleMeasure,
    isReversibleMeasure_iff, isReversibleMeasure_iff]
  have hreal (z : S) : ((hπ.toPMF.toMeasure {z}).toNNReal : ℝ) = π z := by
    change hπ.toPMF.toMeasure.real {z} = π z
    exact measureReal_singleton_toPMF_toMeasure hπ z
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have hxy := congr_arg (fun r : ℝ≥0 ↦ (r : ℝ)) (h x y)
    rw [NNReal.coe_mul, NNReal.coe_mul, IsStochasticMatrix.coe_toRowStochastic_apply,
      IsStochasticMatrix.coe_toRowStochastic_apply, hreal x, hreal y] at hxy
    exact hxy
  · refine NNReal.coe_injective ?_
    rw [NNReal.coe_mul, NNReal.coe_mul, IsStochasticMatrix.coe_toRowStochastic_apply,
      IsStochasticMatrix.coe_toRowStochastic_apply, hreal x, hreal y]
    exact h x y

/-- Kernel invariance of `π` under `κ` is equivalent to `IsStationaryMeasure` for `κ.toRealMatrix`.
-/
theorem Kernel.invariant_iff_isStationaryMeasure_toRealMatrix (κ : Kernel S S) [IsMarkovKernel κ]
    (π : Measure S) [IsProbabilityMeasure π] :
    κ.Invariant π ↔ IsStationaryMeasure κ.toRealMatrix (fun x ↦ π.real {x}) := by
  classical
  have h1 := invariant_stochasticMatrixToKernel_iff κ.isStochasticMatrix_toRealMatrix
    (isProbDist_measureReal_singleton π)
  simpa [Kernel.stochasticMatrixToKernel_toRealMatrix, toPMF_toMeasure_measureReal_singleton]
    using h1

omit [Fintype S] in
/-- Kernel reversibility of `π` under `κ` is equivalent to `IsReversibleMeasure` for
`κ.toRealMatrix`. -/
theorem Kernel.isReversible_iff_isReversibleMeasure_toRealMatrix [Finite S]
    (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S) [IsProbabilityMeasure π] :
    κ.IsReversible π ↔ IsReversibleMeasure κ.toRealMatrix (fun x ↦ π.real {x}) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have h1 := isReversible_stochasticMatrixToKernel_iff κ.isStochasticMatrix_toRealMatrix
    (isProbDist_measureReal_singleton π)
  simpa [Kernel.stochasticMatrixToKernel_toRealMatrix, toPMF_toMeasure_measureReal_singleton]
    using h1

end KernelInvarianceBridge

end ReversibilityBridge

/-! ### 4. Operator, variance, and Dirichlet-form bridge -/

section OperatorDirichletBridge
variable {S : Type*} [Fintype S] [MeasurableSpace S]

/-- `markovStepOp` of `stochasticMatrixToKernel hP` coincides with matrix-vector multiplication
`P *ᵥ f`. -/
theorem Kernel.markovStepOp_stochasticMatrixToKernel [DecidableEq S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (f : S → ℝ) :
    markovStepOp (stochasticMatrixToKernel hP) f = P *ᵥ f := by
  ext x
  rw [Kernel.markovStepOp_eq_sum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [stochasticMatrixToKernel_real_singleton]

/-- Iterates of `markovStepOp (stochasticMatrixToKernel hP)` coincide with `(P ^ t) *ᵥ f`. -/
theorem Kernel.markovStepOp_iterate_stochasticMatrixToKernel [DecidableEq S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (t : ℕ)
    (f : S → ℝ) :
    (markovStepOp (stochasticMatrixToKernel hP))^[t] f = P ^ t *ᵥ f := by
  induction t generalizing f with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, Kernel.markovStepOp_stochasticMatrixToKernel, ih,
      pow_succ, Matrix.mulVec_mulVec]

/-- `markovStepOp κ f` equals `κ.toRealMatrix *ᵥ f`. -/
theorem Kernel.markovStepOp_eq_toRealMatrix_mulVec [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsFiniteKernel κ] (f : S → ℝ) :
    markovStepOp κ f = κ.toRealMatrix *ᵥ f := by
  ext x
  rw [Kernel.markovStepOp_eq_sum, Matrix.mulVec, dotProduct]
  rfl

/-- Iterates of `markovStepOp κ` equal `(κ.toRealMatrix ^ t) *ᵥ f`. -/
theorem Kernel.markovStepOp_iterate_eq_toRealMatrix_pow_mulVec [DecidableEq S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsFiniteKernel κ] (t : ℕ) (f : S → ℝ) :
    (markovStepOp κ)^[t] f = κ.toRealMatrix ^ t *ᵥ f := by
  induction t generalizing f with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, Kernel.markovStepOp_eq_toRealMatrix_mulVec, ih,
      pow_succ, Matrix.mulVec_mulVec]

/-- Kernel `stationaryMean` under `hπ.toPMF.toMeasure` equals `l2Inner π f 1`. -/
@[simp, grind =]
theorem Kernel.stationaryMean_toPMF_toMeasure [MeasurableSingletonClass S]
    {π : S → ℝ} (hπ : IsProbDist π) (f : S → ℝ) :
    Kernel.stationaryMean hπ.toPMF.toMeasure f = l2Inner π f (fun _ ↦ 1) := by
  rw [Kernel.stationaryMean_def, l2Inner_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [measureReal_singleton_toPMF_toMeasure, mul_one]

/-- Kernel `stationaryInner` under `hπ.toPMF.toMeasure` equals `l2Inner π f g`. -/
@[simp, grind =]
theorem Kernel.stationaryInner_toPMF_toMeasure [MeasurableSingletonClass S]
    {π : S → ℝ} (hπ : IsProbDist π) (f g : S → ℝ) :
    Kernel.stationaryInner hπ.toPMF.toMeasure f g = l2Inner π f g := by
  rw [Kernel.stationaryInner_def, l2Inner_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [measureReal_singleton_toPMF_toMeasure, mul_assoc]

/-- Kernel `stationaryVar` under `hπ.toPMF.toMeasure` equals `l2Var π f`. -/
@[simp, grind =]
theorem Kernel.stationaryVar_toPMF_toMeasure [MeasurableSingletonClass S]
    {π : S → ℝ} (hπ : IsProbDist π) (f : S → ℝ) :
    Kernel.stationaryVar hπ.toPMF.toMeasure f = l2Var π f := by
  rw [Kernel.stationaryVar_eq_sub_sq_mean, Kernel.stationaryInner_toPMF_toMeasure,
    Kernel.stationaryMean_toPMF_toMeasure, l2Var_def]

/-- `stationaryMean π f` equals `l2Inner (fun x ↦ π.real {x}) f 1`. -/
theorem Kernel.stationaryMean_eq_l2Inner_measureReal (π : Measure S) (f : S → ℝ) :
    Kernel.stationaryMean π f = l2Inner (fun x ↦ π.real {x}) f (fun _ ↦ 1) := by
  rw [Kernel.stationaryMean_def, l2Inner_def]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- `stationaryInner π f g` equals `l2Inner (fun x ↦ π.real {x}) f g`. -/
theorem Kernel.stationaryInner_eq_l2Inner_measureReal (π : Measure S) (f g : S → ℝ) :
    Kernel.stationaryInner π f g = l2Inner (fun x ↦ π.real {x}) f g := by
  rw [Kernel.stationaryInner_def, l2Inner_def]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- `stationaryVar π f` equals `l2Var (fun x ↦ π.real {x}) f` for any probability measure `π`. -/
theorem Kernel.stationaryVar_eq_l2Var_measureReal [MeasurableSingletonClass S]
    (π : Measure S) [IsProbabilityMeasure π] (f : S → ℝ) :
    Kernel.stationaryVar π f = l2Var (fun x ↦ π.real {x}) f := by
  rw [Kernel.stationaryVar_eq_sub_sq_mean, Kernel.stationaryInner_eq_l2Inner_measureReal,
    Kernel.stationaryMean_eq_l2Inner_measureReal, l2Var_def]

/-- Kernel Dirichlet energy of `stochasticMatrixToKernel hP` equals `P.dirichletEnergy π f`
(without requiring reversibility). -/
@[simp, grind =]
theorem Kernel.dirichletEnergy_stochasticMatrixToKernel [DecidableEq S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {π : S → ℝ}
    (hπ : IsProbDist π) (f : S → ℝ) :
    (stochasticMatrixToKernel hP).dirichletEnergy hπ.toPMF.toMeasure f =
      P.dirichletEnergy π f := by
  rw [Kernel.dirichletEnergy_def, Kernel.dirichletForm_def, Matrix.dirichletEnergy_def,
    Matrix.dirichletForm_def, Kernel.stationaryInner_toPMF_toMeasure,
    Kernel.markovStepOp_stochasticMatrixToKernel, l2Inner_comm]
  rfl

/-- For a reversible stochastic matrix `P`, the kernel Dirichlet form of
`stochasticMatrixToKernel hP` equals `P.dirichletForm π f g`. -/
theorem Kernel.dirichletForm_stochasticMatrixToKernel [DecidableEq S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {π : S → ℝ}
    (hπ : IsProbDist π) (hrev : IsReversibleMeasure P π) (f g : S → ℝ) :
    (stochasticMatrixToKernel hP).dirichletForm hπ.toPMF.toMeasure f g =
      P.dirichletForm π f g := by
  rw [Kernel.dirichletForm_def, Matrix.dirichletForm_def, Kernel.stationaryInner_toPMF_toMeasure,
    Kernel.markovStepOp_stochasticMatrixToKernel]
  have hsub : (fun x ↦ f x - (P *ᵥ f) x) = f - P *ᵥ f := rfl
  rw [hsub]
  simp only [l2Inner_def, Pi.sub_apply]
  have hsymm := l2Inner_mulVec_eq hrev f g
  simp only [l2Inner_def] at hsymm
  have h1 : ∑ x : S, π x * ((f x - (P *ᵥ f) x) * g x) =
      (∑ x : S, π x * (f x * g x)) - ∑ x : S, π x * ((P *ᵥ f) x * g x) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have h2 : ∑ x : S, π x * (f x * (g x - (P *ᵥ g) x)) =
      (∑ x : S, π x * (f x * g x)) - ∑ x : S, π x * (f x * (P *ᵥ g) x) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [h1, h2, hsymm]

/-- Kernel Dirichlet energy of any finite Markov kernel `κ` equals the matrix Dirichlet energy of
`κ.toRealMatrix`. -/
theorem Kernel.dirichletEnergy_eq_toRealMatrix_dirichletEnergy [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S) [IsProbabilityMeasure π] (f : S → ℝ) :
    κ.dirichletEnergy π f = κ.toRealMatrix.dirichletEnergy (fun x ↦ π.real {x}) f := by
  classical
  have h := Kernel.dirichletEnergy_stochasticMatrixToKernel κ.isStochasticMatrix_toRealMatrix
    (isProbDist_measureReal_singleton π) f
  simpa [Kernel.stochasticMatrixToKernel_toRealMatrix, toPMF_toMeasure_measureReal_singleton]
    using h

/-- For a reversible Markov kernel `κ`, `κ.dirichletForm π f g` equals
`κ.toRealMatrix.dirichletForm (fun x ↦ π.real {x}) f g`. -/
theorem Kernel.dirichletForm_eq_toRealMatrix_dirichletForm [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S) [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) (f g : S → ℝ) :
    κ.dirichletForm π f g = κ.toRealMatrix.dirichletForm (fun x ↦ π.real {x}) f g := by
  classical
  have hrevM : IsReversibleMeasure κ.toRealMatrix (fun x ↦ π.real {x}) :=
    (Kernel.isReversible_iff_isReversibleMeasure_toRealMatrix κ π).mp hrev
  have h := Kernel.dirichletForm_stochasticMatrixToKernel κ.isStochasticMatrix_toRealMatrix
    (isProbDist_measureReal_singleton π) hrevM f g
  simpa [Kernel.stochasticMatrixToKernel_toRealMatrix, toPMF_toMeasure_measureReal_singleton]
    using h

end OperatorDirichletBridge

/-! ### 5. Total-variation bridge between matrix rows and kernel powers -/

section TvKernelBridge
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Twice the vector TV distance between row `x` of `P ^ t` and `π` equals `MeasureTheory.tvDist`
of `((stochasticMatrixToKernel hP) ^ t) x` and `hπ.toPMF.toMeasure`. -/
theorem two_mul_tvDistVec_pow_row_eq_tvDist_stochasticMatrixToKernel {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {π : S → ℝ} (hπ : IsProbDist π) (t : ℕ) (x : S) :
    2 * tvDistVec ((P ^ t) x) π =
      MeasureTheory.tvDist (((stochasticMatrixToKernel hP) ^ t) x) hπ.toPMF.toMeasure := by
  rw [MeasureTheory.tvDist_eq_tsum_abs_singleton, tsum_fintype, tvDistVec_apply,
    ← stochasticMatrixToKernel_pow hP t]
  have hsum : ∑ y : S, |((stochasticMatrixToKernel (hP.pow t)) x).real {y} -
        hπ.toPMF.toMeasure.real {y}| = ∑ y : S, |(P ^ t) x y - π y| := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [stochasticMatrixToKernel_real_singleton, measureReal_singleton_toPMF_toMeasure]
  rw [hsum]; ring

/-- Vector TV distance `tvDistVec ((P ^ t) x) π` equals `probTvDist` of the kernel power at `x`. -/
theorem tvDistVec_pow_row_eq_probTvDist_stochasticMatrixToKernel {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {π : S → ℝ} (hπ : IsProbDist π) (t : ℕ) (x : S) :
    tvDistVec ((P ^ t) x) π =
      probTvDist (((stochasticMatrixToKernel hP) ^ t) x) hπ.toPMF.toMeasure := by
  rw [probTvDist_def, ← two_mul_tvDistVec_pow_row_eq_tvDist_stochasticMatrixToKernel hP hπ t x]
  ring

/-- Vector TV distance `tvDistVec (ν ᵥ* P ^ t) π` equals `probTvDist` of the kernel pushforward. -/
theorem tvDistVec_vecMul_pow_eq_probTvDist_stochasticMatrixToKernel {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {ν π : S → ℝ} (hν : IsProbDist ν) (hπ : IsProbDist π) (t : ℕ) :
    tvDistVec (ν ᵥ* P ^ t) π =
      probTvDist (((stochasticMatrixToKernel hP) ^ t) ∘ₘ hν.toPMF.toMeasure)
        hπ.toPMF.toMeasure := by
  rw [stochasticMatrixToKernel_pow_comp_toMeasure hP hν t]
  exact tvDistVec_eq_probTvDist ((hP.pow t).vecMul_isProbDist hν) hπ

/-- `probTvDist` of `(κ ^ t) x` to `π` equals `tvDistVec` of row `x` of `κ.toRealMatrix ^ t`. -/
theorem Kernel.probTvDist_kernel_pow_eq_tvDistVec_toRealMatrix (κ : Kernel S S) [IsMarkovKernel κ]
    (π : Measure S) [IsProbabilityMeasure π] (t : ℕ) (x : S) :
    probTvDist ((κ ^ t) x) π = tvDistVec ((κ.toRealMatrix ^ t) x) (fun y ↦ π.real {y}) := by
  have h := tvDistVec_pow_row_eq_probTvDist_stochasticMatrixToKernel
    κ.isStochasticMatrix_toRealMatrix (isProbDist_measureReal_singleton π) t x
  simpa [Kernel.stochasticMatrixToKernel_toRealMatrix, toPMF_toMeasure_measureReal_singleton]
    using h.symm

end TvKernelBridge

end ProbabilityTheory

/-! ### 6. Matrix symmetrization similarity, Dirichlet identities, and `L²(π)` contractions -/

namespace Matrix
open ProbabilityTheory

section MatrixReversibleAPI
variable {S : Type*}

/-- Equivalent square-root quotient entry formula for `symmetrizedMarkov`. -/
theorem symmetrizedMarkov_apply_eq_sqrt_div (P : Matrix S S ℝ) {π : S → ℝ}
    (hπ : ∀ x, 0 ≤ π x) (x y : S) :
    symmetrizedMarkov P π x y = √(π x / π y) * P x y := by
  rw [symmetrizedMarkov_apply, Real.sqrt_div (hπ x)]
  ring

section FiniteMatrixReversibleAPI
variable [Fintype S]

/-- Similarity intertwining for powers: `(symmetrizedMarkov P π) ^ t * D = D * P ^ t`. -/
theorem symmetrizedMarkov_pow_mul_diagonal_sqrt [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hπ : ∀ x, 0 < π x) (t : ℕ) :
    (symmetrizedMarkov P π) ^ t * diagonal (fun x ↦ √(π x)) =
      diagonal (fun x ↦ √(π x)) * P ^ t := by
  rw [symmetrizedMarkov_pow hπ t]
  exact (diagonal_sqrt_mul_eq_symmetrizedMarkov_mul_diagonal_sqrt (P := P ^ t) hπ).symm

/-- Conjugation recovery of `P ^ t` from `(symmetrizedMarkov P π) ^ t`. -/
theorem pow_eq_diagonal_sqrt_inv_mul_symmetrizedMarkov_pow [DecidableEq S] {P : Matrix S S ℝ}
    {π : S → ℝ} (hπ : ∀ x, 0 < π x) (t : ℕ) :
    P ^ t = diagonal (fun x ↦ (√(π x))⁻¹) * (symmetrizedMarkov P π) ^ t *
      diagonal (fun x ↦ √(π x)) := by
  rw [Matrix.mul_assoc, symmetrizedMarkov_pow_mul_diagonal_sqrt hπ t, ← Matrix.mul_assoc,
    diagonal_mul_diagonal]
  have hdiag : diagonal (fun x ↦ (√(π x))⁻¹ * √(π x)) = (1 : Matrix S S ℝ) := by
    rw [← diagonal_one]
    congr 1
    ext x
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hπ x)).ne'
  rw [hdiag, Matrix.one_mul]

/-- The matrix Dirichlet form equals `l2Inner π f ((1 - P) *ᵥ g)`. -/
theorem dirichletForm_eq_l2Inner_one_sub_mulVec [DecidableEq S] (π : S → ℝ) (P : Matrix S S ℝ)
    (f g : S → ℝ) :
    P.dirichletForm π f g = l2Inner π f ((1 - P) *ᵥ g) := by
  rw [dirichletForm_def, Matrix.sub_mulVec, Matrix.one_mulVec]

/-- Lazy damping halves the matrix Dirichlet form. -/
theorem dirichletForm_lazyChain [DecidableEq S] (π : S → ℝ) (P : Matrix S S ℝ) (f g : S → ℝ) :
    P.lazyChain.dirichletForm π f g = (1 / 2 : ℝ) * P.dirichletForm π f g := by
  rw [dirichletForm_def, dirichletForm_def, lazyChain_def, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec]
  simp only [l2Inner_def, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- Lazy damping halves the matrix Dirichlet energy. -/
theorem dirichletEnergy_lazyChain [DecidableEq S] (π : S → ℝ) (P : Matrix S S ℝ) (f : S → ℝ) :
    P.lazyChain.dirichletEnergy π f = (1 / 2 : ℝ) * P.dirichletEnergy π f :=
  dirichletForm_lazyChain π P f f

/-- A stationary stochastic matrix preserves the `π`-expectation of every observable `f`. -/
theorem l2Inner_mulVec_one_eq {P : Matrix S S ℝ} {π : S → ℝ}
    (hstat : IsStationaryMeasure P π) (f : S → ℝ) :
    l2Inner π (P *ᵥ f) (fun _ ↦ 1) = l2Inner π f (fun _ ↦ 1) := by
  simp only [l2Inner_def, mul_one, Matrix.mulVec, dotProduct]
  calc
    ∑ x : S, π x * ∑ y : S, P x y * f y
        = ∑ x : S, ∑ y : S, (π x * P x y) * f y := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ by ring
    _ = ∑ y : S, (∑ x : S, π x * P x y) * f y := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ y : S, π y * f y := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have hy := congr_fun ((ProbabilityTheory.isStationaryMeasure_iff P π).mp hstat) y
          rw [Matrix.vecMul, dotProduct] at hy
          rw [hy]

/-- `L²(π)` contraction of a stochastic matrix with a stationary nonnegative weight `π`:
`⟪P *ᵥ f, P *ᵥ f⟫_π ≤ ⟪f, f⟫_π`. -/
theorem l2Inner_mulVec_self_le {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x)
    (f : S → ℝ) :
    l2Inner π (P *ᵥ f) (P *ᵥ f) ≤ l2Inner π f f := by
  have hpoint (x : S) : ((P *ᵥ f) x) ^ 2 ≤ (P *ᵥ (fun y ↦ f y ^ 2)) x := by
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset S)
      (fun y ↦ √(P x y)) (fun y ↦ √(P x y) * f y)
    have hlhs : ∑ y : S, √(P x y) * (√(P x y) * f y) = ∑ y : S, P x y * f y := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hP.nonneg x y)]
    have hrhs1 : ∑ y : S, √(P x y) ^ 2 = 1 := by
      calc
        ∑ y : S, √(P x y) ^ 2 = ∑ y : S, P x y :=
          Finset.sum_congr rfl fun y _ ↦ Real.sq_sqrt (hP.nonneg x y)
        _ = 1 := hP.row_sum x
    have hrhs2 : ∑ y : S, (√(P x y) * f y) ^ 2 = ∑ y : S, P x y * f y ^ 2 := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hP.nonneg x y)]
    rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
    exact hcs
  have hsum : l2Inner π (P *ᵥ f) (P *ᵥ f) ≤
      l2Inner π (P *ᵥ (fun y ↦ f y ^ 2)) (fun _ ↦ 1) := by
    simp only [l2Inner_def, mul_one]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hx := mul_le_mul_of_nonneg_left (hpoint x) (hπ x)
    simpa [sq] using hx
  refine hsum.trans_eq ?_
  rw [l2Inner_mulVec_one_eq hstat]
  simp only [l2Inner_def, mul_one, sq]

/-- Iterated `L²(π)` contraction: `⟪P ^ t *ᵥ f, P ^ t *ᵥ f⟫_π ≤ ⟪f, f⟫_π`. -/
theorem l2Inner_pow_mulVec_self_le [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x)
    (t : ℕ) (f : S → ℝ) :
    l2Inner π (P ^ t *ᵥ f) (P ^ t *ᵥ f) ≤ l2Inner π f f :=
  l2Inner_mulVec_self_le (hP.pow t) (hstat.pow t) hπ f

/-- One-step variance contraction under a stationary stochastic matrix. -/
theorem l2Var_mulVec_le {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x)
    (f : S → ℝ) :
    l2Var π (P *ᵥ f) ≤ l2Var π f := by
  rw [l2Var_def, l2Var_def, l2Inner_mulVec_one_eq hstat]
  linarith [l2Inner_mulVec_self_le hP hstat hπ f]

/-- Multi-step variance contraction: `Var_π(P ^ t *ᵥ f) ≤ Var_π(f)`. -/
theorem l2Var_pow_mulVec_le [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x)
    (t : ℕ) (f : S → ℝ) :
    l2Var π (P ^ t *ᵥ f) ≤ l2Var π f :=
  l2Var_mulVec_le (hP.pow t) (hstat.pow t) hπ f

/-- Variance along `P ^ t *ᵥ f` is antitone in `t`. -/
theorem l2Var_pow_mulVec_antitone [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x)
    (f : S → ℝ) :
    Antitone (fun t : ℕ ↦ l2Var π (P ^ t *ᵥ f)) :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact l2Var_mulVec_le hP hstat hπ (P ^ t *ᵥ f)

end FiniteMatrixReversibleAPI

end MatrixReversibleAPI

end Matrix

/-! ### 7. Non-degenerate witnesses and sharpness examples -/

namespace ProbabilityTheory

/-- The two-state flip chain is reversible. -/
lemma isReversibleMatrix_flipChainFinTwo : IsReversibleMatrix Matrix.flipChainFinTwo :=
  ⟨fun _ : Fin 2 ↦ (1 / 2 : ℝ), by rw [isProbDist_iff]; constructor <;> norm_num,
    Matrix.isReversibleMeasure_flipChainFinTwo⟩

/-- The three-state asymmetric birth–death chain is reversible with respect to `(1/4, 1/2, 1/4)`.
-/
lemma isReversibleMatrix_birthDeathFinThree : IsReversibleMatrix Matrix.birthDeathFinThree :=
  ⟨Matrix.birthDeathPiFinThree, Matrix.isProbDist_birthDeathPiFinThree,
    Matrix.isReversibleMeasure_birthDeathFinThree⟩

/-- Witness of a non-reversible finite stochastic matrix on `Fin 3` (the directed 3-cycle). -/
theorem exists_not_isReversibleMatrix_fin_three :
    ∃ P : Matrix (Fin 3) (Fin 3) ℝ, IsStochasticMatrix P ∧ ¬ IsReversibleMatrix P := by
  let P : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j : Fin 3 ↦ if j = i + 1 then 1 else 0
  refine ⟨P, ?_, ?_⟩
  · rw [isStochasticMatrix_iff]
    refine ⟨fun i j ↦ by simp [P]; split_ifs <;> norm_num, fun i ↦ ?_⟩
    fin_cases i <;> simp [P]
  · rintro ⟨π, hπ_prob, hπ_rev⟩
    rw [isReversibleMeasure_iff] at hπ_rev
    have h01 := hπ_rev 0 1
    have h12 := hπ_rev 1 2
    have h20 := hπ_rev 2 0
    have hP01 : P 0 1 = 1 := by simp [P]
    have hP10 : P 1 0 = 0 := by simp [P]
    have hP12 : P 1 2 = 1 := by simp [P]
    have hP21 : P 2 1 = 0 := by simp [P]
    have hP20 : P 2 0 = 1 := by simp [P]
    have hP02 : P 0 2 = 0 := by simp [P]
    rw [hP01, hP10] at h01
    rw [hP12, hP21] at h12
    rw [hP20, hP02] at h20
    have hsum := hπ_prob.sum_eq_one
    rw [Fin.sum_univ_three] at hsum
    linarith

/-- Non-degenerate three-state witness matching kernel and matrix Dirichlet energies for
`Matrix.birthDeathFinThree` on the observable `f = (1, 0, -1)`. -/
theorem dirichletEnergy_birthDeathFinThree_witness :
    let κ := stochasticMatrixToKernel Matrix.isStochasticMatrix_birthDeathFinThree
    let μ := Matrix.isProbDist_birthDeathPiFinThree.toPMF.toMeasure
    let f : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then 0 else -1
    κ.IsReversible μ ∧
      κ.dirichletEnergy μ f = Matrix.birthDeathFinThree.dirichletEnergy
        Matrix.birthDeathPiFinThree f ∧
      Matrix.birthDeathFinThree.dirichletEnergy Matrix.birthDeathPiFinThree f = 1 / 8 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (isReversible_stochasticMatrixToKernel_iff Matrix.isStochasticMatrix_birthDeathFinThree
      Matrix.isProbDist_birthDeathPiFinThree).mpr Matrix.isReversibleMeasure_birthDeathFinThree
  · exact Kernel.dirichletEnergy_stochasticMatrixToKernel
      Matrix.isStochasticMatrix_birthDeathFinThree Matrix.isProbDist_birthDeathPiFinThree _
  · rw [Matrix.dirichletEnergy_def, Matrix.dirichletForm_def, l2Inner_def, Fin.sum_univ_three]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.birthDeathFinThree_apply,
      Matrix.birthDeathPiFinThree_apply]
    norm_num

end ProbabilityTheory
