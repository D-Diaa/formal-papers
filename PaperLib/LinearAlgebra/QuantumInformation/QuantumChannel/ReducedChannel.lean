module

public import PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumChannel.DiamondNorm
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Fidelity
public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import PaperLib.InformationTheory.UnitaryDesign.HaarTwirl
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import PaperLib.Analysis.Matrix.SchattenNorm
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Reduced Quantum Channels, Diamond Distance, and Haar Average-Case Distance

Foundations for multipartite reduced quantum channels, unitary channel conjugation, the diamond
distance, the Fubini–Study / Bures angle between density matrices, and the Haar-averaged
infidelity distance between finite-dimensional quantum channels, proved under standard Lean axioms.

## Main declarations

1. **Unitary channels and trace-norm bridge**:
   `PaperLib.QuantumChannel.unitaryMap`, `PaperLib.QuantumChannel.unitaryMap_def`,
   `PaperLib.QuantumChannel.unitaryMap_apply`, `PaperLib.QuantumChannel.unitaryMap_one`,
   `PaperLib.QuantumChannel.unitaryMap_mul`, `PaperLib.QuantumChannel.isCPTP_unitaryMap`, and
   `PaperLib.QuantumChannel.traceNorm_eq_schattenNorm_one`.
2. **Multipartite subset partial trace and reduced channels**:
   `PaperLib.QuantumChannel.subsetEquiv`, `PaperLib.QuantumChannel.partialTraceCompl`,
   `PaperLib.QuantumChannel.trace_partialTraceCompl`,
   `PaperLib.QuantumChannel.posSemidef_partialTraceCompl`,
   `PaperLib.QuantumChannel.isDensityMatrix_partialTraceCompl`,
   `PaperLib.QuantumChannel.isCPTP_partialTraceCompl`,
   `PaperLib.QuantumChannel.insertMaxMixed`, `PaperLib.QuantumChannel.trace_insertMaxMixed`,
   `PaperLib.QuantumChannel.isCPTP_insertMaxMixed`,
   `PaperLib.QuantumChannel.partialTraceCompl_insertMaxMixed`,
   `PaperLib.QuantumChannel.reducedChannel`, `PaperLib.QuantumChannel.isCPTP_reducedChannel`,
   `PaperLib.QuantumChannel.reducedChannel_id`, `PaperLib.QuantumChannel.reducedChannelNe`,
   `PaperLib.QuantumChannel.isCPTP_reducedChannelNe`,
   `PaperLib.QuantumChannel.reducedChannelNe_id`, `PaperLib.QuantumChannel.reducedChannelGt`,
   `PaperLib.QuantumChannel.isCPTP_reducedChannelGt`, and
   `PaperLib.QuantumChannel.reducedChannelGt_id`.
3. **Diamond distance, Fubini–Study distance, and Haar average-case distance**:
   `PaperLib.QuantumChannel.diamondDist`, `PaperLib.QuantumChannel.diamondDist_nonneg`,
   `PaperLib.QuantumChannel.diamondDist_self`, `PaperLib.QuantumChannel.diamondDist_comm`,
   `PaperLib.QuantumChannel.diamondDist_eq_zero_iff`,
   `PaperLib.QuantumChannel.diamondDist_triangle`, `PaperLib.QuantumChannel.fubiniStudyDist`,
   `PaperLib.QuantumChannel.fubiniStudyDist_nonneg`,
   `PaperLib.QuantumChannel.fubiniStudyDist_le_pi_div_two`,
   `PaperLib.QuantumChannel.fubiniStudyDist_comm`, `PaperLib.QuantumChannel.fubiniStudyDist_self`,
   `PaperLib.QuantumChannel.fubiniStudyDist_eq_zero_iff`, `PaperLib.QuantumChannel.averageDist`,
   `PaperLib.QuantumChannel.averageDist_eq_of_unit_vec`,
   `PaperLib.QuantumChannel.averageDist_comm`, `PaperLib.QuantumChannel.averageDist_nonneg`,
   `PaperLib.QuantumChannel.averageDist_nonneg_of_isCPTP`,
   `PaperLib.QuantumChannel.averageDist_self`,
   `PaperLib.QuantumChannel.averageDist_self_of_isCPTP`, and
   `PaperLib.QuantumChannel.averageDist_le_one`.
4. **Non-vacuity witness**:
   `PaperLib.QuantumChannel.exists_unitaryMap_reducedChannel_fin_two`.
-/

public section

namespace PaperLib.QuantumChannel

open _root_.Matrix
open scoped _root_.Matrix ComplexOrder Kronecker

/-! ### 1. Unitary channels and trace-norm bridge -/

/-- Unitary conjugation superoperator $X \mapsto U X U^\dagger$ on $M_A(\mathbb{C})$. -/
noncomputable def unitaryMap {A : Type*} [Fintype A] (U : Matrix A A ℂ) :
    Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ :=
  Matrix.unitaryChannel U

/-- Definitional expansion of `PaperLib.QuantumChannel.unitaryMap`. -/
theorem unitaryMap_def {A : Type*} [Fintype A] (U : Matrix A A ℂ) :
    unitaryMap U = Matrix.unitaryChannel U := by rfl

/-- Evaluation of `PaperLib.QuantumChannel.unitaryMap`. -/
@[simp, grind =]
theorem unitaryMap_apply {A : Type*} [Fintype A] (U X : Matrix A A ℂ) :
    unitaryMap U X = U * X * Uᴴ := by
  rw [unitaryMap_def, Matrix.unitaryChannel_apply]

/-- Conjugation by the identity matrix is the identity superoperator. -/
@[simp]
theorem unitaryMap_one {A : Type*} [Fintype A] [DecidableEq A] :
    unitaryMap (1 : Matrix A A ℂ) = LinearMap.id := by
  ext X i j
  simp [unitaryMap_apply]

/-- Conjugation by a product of matrices composes the corresponding conjugation maps. -/
theorem unitaryMap_mul {A : Type*} [Fintype A] (U V : Matrix A A ℂ) :
    unitaryMap (U * V) = (unitaryMap U).comp (unitaryMap V) := by
  ext X i j
  simp [unitaryMap_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Conjugation by a unitary matrix $U \in U(A)$ is a completely positive trace-preserving map. -/
theorem isCPTP_unitaryMap {A : Type*} [Fintype A] [DecidableEq A] {U : Matrix A A ℂ}
    (hU : U ∈ Matrix.unitaryGroup A ℂ) : IsCPTP (unitaryMap U) := by
  refine ⟨isCompletelyPositive_of_kraus_mul_conjTranspose (ι := Unit) (fun _ ↦ U)
      (fun X ↦ by simp [unitaryMap_apply]), fun X ↦ ?_⟩
  have hU' : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [unitaryMap_apply, Matrix.trace_mul_cycle, hU', Matrix.one_mul]

/-- The Day–So trace norm `Matrix.traceNorm` coincides with the Schatten $1$-norm
`Matrix.schattenNorm 1`. -/
theorem traceNorm_eq_schattenNorm_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : A.traceNorm = Matrix.schattenNorm 1 A := by
  rw [Matrix.traceNorm_eq_sum_singularValues, Matrix.schattenNorm_one]

/-! ### 2. Multipartite subset partial trace and reduced quantum channels -/

/-- Canonical splitting equivalence separating coordinates in a subset $S \subseteq V$ from those
in its complement $V \setminus S$. -/
def subsetEquiv {V : Type*} [DecidableEq V] (S : Finset V) (α : V → Type*) :
    (∀ v, α v) ≃ (∀ v : S, α v.1) × (∀ v : {v : V // v ∉ S}, α v.1) where
  toFun f := (fun v ↦ f v.1, fun v ↦ f v.1)
  invFun p v := if h : v ∈ S then p.1 ⟨v, h⟩ else p.2 ⟨v, h⟩
  left_inv f := by
    ext v
    by_cases h : v ∈ S <;> simp [h]
  right_inv p := by
    ext ⟨v, hv⟩
    · simp [hv]
    · simp [hv]

/-- Definitional expansion of `PaperLib.QuantumChannel.subsetEquiv`. -/
theorem subsetEquiv_def {V : Type*} [DecidableEq V] (S : Finset V) (α : V → Type*) :
    subsetEquiv S α =
      { toFun := fun f ↦ (fun v ↦ f v.1, fun v ↦ f v.1)
        invFun := fun p v ↦ if h : v ∈ S then p.1 ⟨v, h⟩ else p.2 ⟨v, h⟩
        left_inv := fun f ↦ by ext v; by_cases h : v ∈ S <;> simp [h]
        right_inv := fun p ↦ by ext ⟨v, hv⟩ <;> simp [hv] } := by rfl

/-- First projection of `PaperLib.QuantumChannel.subsetEquiv`. -/
@[simp, grind =]
theorem subsetEquiv_apply_fst {V : Type*} [DecidableEq V] (S : Finset V) (α : V → Type*)
    (f : ∀ v, α v) (v : S) :
    (subsetEquiv S α f).1 v = f v.1 := by rfl

/-- Second projection of `PaperLib.QuantumChannel.subsetEquiv`. -/
@[simp, grind =]
theorem subsetEquiv_apply_snd {V : Type*} [DecidableEq V] (S : Finset V) (α : V → Type*)
    (f : ∀ v, α v) (v : {v : V // v ∉ S}) :
    (subsetEquiv S α f).2 v = f v.1 := by rfl

/-- Inverse of `PaperLib.QuantumChannel.subsetEquiv` on coordinates belonging to $S$. -/
@[simp, grind =]
theorem subsetEquiv_symm_apply_mem {V : Type*} [DecidableEq V] (S : Finset V) (α : V → Type*)
    (p : (∀ v : S, α v.1) × (∀ v : {v : V // v ∉ S}, α v.1)) {v : V} (hv : v ∈ S) :
    (subsetEquiv S α).symm p v = p.1 ⟨v, hv⟩ := by
  change (if h : v ∈ S then p.1 ⟨v, h⟩ else p.2 ⟨v, h⟩) = p.1 ⟨v, hv⟩
  simp [hv]

/-- Inverse of `PaperLib.QuantumChannel.subsetEquiv` on coordinates outside $S$. -/
@[simp, grind =]
theorem subsetEquiv_symm_apply_notMem {V : Type*} [DecidableEq V] (S : Finset V) (α : V → Type*)
    (p : (∀ v : S, α v.1) × (∀ v : {v : V // v ∉ S}, α v.1)) {v : V} (hv : v ∉ S) :
    (subsetEquiv S α).symm p v = p.2 ⟨v, hv⟩ := by
  change (if h : v ∈ S then p.1 ⟨v, h⟩ else p.2 ⟨v, h⟩) = p.2 ⟨v, hv⟩
  simp [hv]

/-- Partial trace over the complement $V \setminus S$ of a subset $S \subseteq V$ of subsystems. -/
def partialTraceCompl {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] (S : Finset V) :
    Matrix (∀ v, α v) (∀ v, α v) ℂ →ₗ[ℂ]
      Matrix (∀ v : S, α v.1) (∀ v : S, α v.1) ℂ where
  toFun X :=
    Matrix.partialTraceRight (X.submatrix (subsetEquiv S α).symm (subsetEquiv S α).symm)
  map_add' X Y := by
    simp [Matrix.submatrix_add, Matrix.partialTraceRight_add]
  map_smul' c X := by
    simp [Matrix.submatrix_smul, Matrix.partialTraceRight_smul]

/-- Definitional expansion of `PaperLib.QuantumChannel.partialTraceCompl`. -/
theorem partialTraceCompl_def {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] (S : Finset V) :
    partialTraceCompl (α := α) S =
      { toFun := fun X ↦
          Matrix.partialTraceRight (X.submatrix (subsetEquiv S α).symm (subsetEquiv S α).symm)
        map_add' := fun X Y ↦ by simp [Matrix.submatrix_add, Matrix.partialTraceRight_add]
        map_smul' := fun c X ↦ by
          simp [Matrix.submatrix_smul, Matrix.partialTraceRight_smul] } := by
  rfl

/-- Evaluation of `PaperLib.QuantumChannel.partialTraceCompl`. -/
@[simp, grind =]
theorem partialTraceCompl_apply {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] (S : Finset V) (X : Matrix (∀ v, α v) (∀ v, α v) ℂ) :
    partialTraceCompl (α := α) S X =
      Matrix.partialTraceRight (X.submatrix (subsetEquiv S α).symm (subsetEquiv S α).symm) := by
  rfl

/-- Tracing out the complement $V \setminus S$ preserves the matrix trace. -/
theorem trace_partialTraceCompl {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] (S : Finset V) (X : Matrix (∀ v, α v) (∀ v, α v) ℂ) :
    (partialTraceCompl (α := α) S X).trace = X.trace := by
  rw [partialTraceCompl_apply, Matrix.trace_partialTraceRight]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp (subsetEquiv S α).symm (fun x ↦ X x x)

/-- Tracing out the complement $V \setminus S$ preserves positive semidefiniteness. -/
theorem posSemidef_partialTraceCompl {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] (S : Finset V) {X : Matrix (∀ v, α v) (∀ v, α v) ℂ}
    (hX : X.PosSemidef) : (partialTraceCompl (α := α) S X).PosSemidef := by
  rw [partialTraceCompl_apply]
  exact (hX.submatrix (subsetEquiv S α).symm).partialTraceRight

/-- Tracing out the complement $V \setminus S$ maps density matrices to density matrices. -/
theorem isDensityMatrix_partialTraceCompl {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] (S : Finset V) {ρ : Matrix (∀ v, α v) (∀ v, α v) ℂ}
    (hρ : ρ.IsDensityMatrix) : (partialTraceCompl (α := α) S ρ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨posSemidef_partialTraceCompl S hρ.posSemidef, (trace_partialTraceCompl S ρ).trans hρ.trace⟩

/-- Partial trace over the complement $V \setminus S$ is a quantum channel (`IsCPTP`). -/
theorem isCPTP_partialTraceCompl {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] (S : Finset V) :
    IsCPTP (partialTraceCompl (α := α) S) := by
  classical
  refine ⟨?_, trace_partialTraceCompl S⟩
  let L : (∀ v : {v : V // v ∉ S}, α v.1) →
      Matrix (∀ v : S, α v.1) (∀ v, α v) ℂ :=
    fun b ↦ Matrix.of fun a x ↦ if x = (subsetEquiv S α).symm (a, b) then 1 else 0
  refine isCompletelyPositive_of_kraus_mul_conjTranspose L fun X ↦ ?_
  ext a₁ a₂
  simp only [partialTraceCompl_apply, Matrix.partialTraceRight_apply, Matrix.submatrix_apply,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, L, Matrix.of_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single ((subsetEquiv S α).symm (a₂, b))]
  · simp only [↓reduceIte, star_one, mul_one]
    rw [Finset.sum_eq_single ((subsetEquiv S α).symm (a₁, b))]
    · simp
    · intro x _ hx
      simp [hx]
    · simp
  · intro y _ hy
    simp [hy]
  · simp

/-- Insertion of the maximally mixed state on the complement $V \setminus S$:
$\rho \mapsto \rho_S \otimes \frac{1}{d_{V \setminus S}} I_{V \setminus S}$. -/
noncomputable def insertMaxMixed {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] (S : Finset V) :
    Matrix (∀ v : S, α v.1) (∀ v : S, α v.1) ℂ →ₗ[ℂ]
      Matrix (∀ v, α v) (∀ v, α v) ℂ where
  toFun ρ :=
    (ρ ⊗ₖ ((Fintype.card (∀ v : {v : V // v ∉ S}, α v.1) : ℂ)⁻¹ •
      (1 : Matrix (∀ v : {v : V // v ∉ S}, α v.1) (∀ v : {v : V // v ∉ S}, α v.1) ℂ))).submatrix
        (subsetEquiv S α) (subsetEquiv S α)
  map_add' ρ₁ ρ₂ := by
    simp [Matrix.add_kronecker, Matrix.submatrix_add]
  map_smul' c ρ := by
    simp [Matrix.smul_kronecker, Matrix.submatrix_smul]

/-- Definitional expansion of `PaperLib.QuantumChannel.insertMaxMixed`. -/
theorem insertMaxMixed_def {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] (S : Finset V) :
    insertMaxMixed (α := α) S =
      { toFun := fun ρ ↦
          (ρ ⊗ₖ ((Fintype.card (∀ v : {v : V // v ∉ S}, α v.1) : ℂ)⁻¹ •
            (1 : Matrix (∀ v : {v : V // v ∉ S}, α v.1)
              (∀ v : {v : V // v ∉ S}, α v.1) ℂ))).submatrix
            (subsetEquiv S α) (subsetEquiv S α)
        map_add' := fun ρ₁ ρ₂ ↦ by simp [Matrix.add_kronecker, Matrix.submatrix_add]
        map_smul' := fun c ρ ↦ by simp [Matrix.smul_kronecker, Matrix.submatrix_smul] } := by
  rfl

/-- Evaluation of `PaperLib.QuantumChannel.insertMaxMixed`. -/
@[simp, grind =]
theorem insertMaxMixed_apply {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] (S : Finset V)
    (ρ : Matrix (∀ v : S, α v.1) (∀ v : S, α v.1) ℂ) :
    insertMaxMixed (α := α) S ρ =
      (ρ ⊗ₖ ((Fintype.card (∀ v : {v : V // v ∉ S}, α v.1) : ℂ)⁻¹ •
        (1 : Matrix (∀ v : {v : V // v ∉ S}, α v.1)
          (∀ v : {v : V // v ∉ S}, α v.1) ℂ))).submatrix
        (subsetEquiv S α) (subsetEquiv S α) := by rfl

/-- Tensoring with the maximally mixed state on the complement preserves the trace when every
subsystem is nonempty. -/
theorem trace_insertMaxMixed {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] [∀ v, Nonempty (α v)] (S : Finset V)
    (ρ : Matrix (∀ v : S, α v.1) (∀ v : S, α v.1) ℂ) :
    (insertMaxMixed (α := α) S ρ).trace = ρ.trace := by
  have hcard : (Fintype.card (∀ v : {v : V // v ∉ S}, α v.1) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [insertMaxMixed_apply]
  let M : Matrix ((∀ v : S, α v.1) × (∀ v : {v : V // v ∉ S}, α v.1))
      ((∀ v : S, α v.1) × (∀ v : {v : V // v ∉ S}, α v.1)) ℂ :=
    ρ ⊗ₖ ((Fintype.card (∀ v : {v : V // v ∉ S}, α v.1) : ℂ)⁻¹ •
      (1 : Matrix (∀ v : {v : V // v ∉ S}, α v.1) (∀ v : {v : V // v ∉ S}, α v.1) ℂ))
  have hsub : (M.submatrix (subsetEquiv S α) (subsetEquiv S α)).trace = M.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp (subsetEquiv S α) fun p ↦ M p p
  rw [hsub]
  simp only [M, Matrix.trace_kronecker, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    inv_mul_cancel₀ hcard, mul_one]

/-- Inserting the maximally mixed state on the complement $V \setminus S$ is a quantum channel
(`IsCPTP`) when every subsystem is nonempty. -/
theorem isCPTP_insertMaxMixed {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] [∀ v, Nonempty (α v)] (S : Finset V) :
    IsCPTP (insertMaxMixed (α := α) S) := by
  refine ⟨?_, trace_insertMaxMixed S⟩
  set d : ℕ := Fintype.card (∀ v : {v : V // v ∉ S}, α v.1)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Fintype.card_pos
  let c : ℂ := ((Real.sqrt d : ℝ) : ℂ)⁻¹
  have hc_mul : c * star c = (d : ℂ)⁻¹ := by
    simp only [c, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hd_pos.le, Complex.ofReal_natCast]
  let L : (∀ v : {v : V // v ∉ S}, α v.1) →
      Matrix (∀ v, α v) (∀ v : S, α v.1) ℂ :=
    fun b ↦ Matrix.of fun x a ↦
      if (subsetEquiv S α x).1 = a ∧ (subsetEquiv S α x).2 = b then c else 0
  refine isCompletelyPositive_of_kraus_mul_conjTranspose L fun ρ ↦ ?_
  ext x y
  simp only [insertMaxMixed_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, L, Matrix.of_apply]
  have hterm (b : ∀ v : {v : V // v ∉ S}, α v.1) :
      (∑ a₂, (∑ a₁, (if (subsetEquiv S α x).1 = a₁ ∧ (subsetEquiv S α x).2 = b then c else 0) *
          ρ a₁ a₂) *
          star (if (subsetEquiv S α y).1 = a₂ ∧ (subsetEquiv S α y).2 = b then c else 0)) =
        if (subsetEquiv S α x).2 = b ∧ (subsetEquiv S α y).2 = b then
          ρ (subsetEquiv S α x).1 (subsetEquiv S α y).1 * (d : ℂ)⁻¹
        else 0 := by
    rw [Finset.sum_eq_single (subsetEquiv S α y).1]
    · rw [Finset.sum_eq_single (subsetEquiv S α x).1]
      · simp only [true_and]
        by_cases hx2 : (subsetEquiv S α x).2 = b <;> by_cases hy2 : (subsetEquiv S α y).2 = b
        · simp only [hx2, hy2, and_self, ↓reduceIte]
          calc c * ρ (subsetEquiv S α x).1 (subsetEquiv S α y).1 * star c
              = ρ (subsetEquiv S α x).1 (subsetEquiv S α y).1 * (c * star c) := by ring
            _ = ρ (subsetEquiv S α x).1 (subsetEquiv S α y).1 * (d : ℂ)⁻¹ := by rw [hc_mul]
        · simp [hx2, hy2]
        · simp [hx2, hy2]
        · simp [hx2, hy2]
      · intro a₁ _ ha₁
        simp [Ne.symm ha₁]
      · simp
    · intro a₂ _ ha₂
      simp [Ne.symm ha₂]
    · simp
  simp_rw [hterm]
  rw [Finset.sum_eq_single (subsetEquiv S α x).2]
  · simp only [true_and, eq_comm (a := (subsetEquiv S α y).2)]
    split_ifs <;> simp [d]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- Tracing out the complement after inserting the maximally mixed state recovers the input. -/
theorem partialTraceCompl_insertMaxMixed {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] [∀ v, Nonempty (α v)] (S : Finset V)
    (ρ : Matrix (∀ v : S, α v.1) (∀ v : S, α v.1) ℂ) :
    partialTraceCompl (α := α) S (insertMaxMixed (α := α) S ρ) = ρ := by
  have hcard : (Fintype.card (∀ v : {v : V // v ∉ S}, α v.1) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [partialTraceCompl_apply, insertMaxMixed_apply, Matrix.submatrix_submatrix]
  have hcomp : (subsetEquiv S α) ∘ (subsetEquiv S α).symm = id :=
    funext (subsetEquiv S α).apply_symm_apply
  rw [hcomp, Matrix.submatrix_id_id, Matrix.partialTraceRight_kronecker, Matrix.trace_smul,
    Matrix.trace_one, smul_eq_mul, inv_mul_cancel₀ hcard, one_smul]

/-- Reduced quantum channel $\mathcal{E}^\Phi_S(\rho) =
\mathrm{Tr}_{V \setminus S}(\Phi(\rho \otimes \tau_{V \setminus S}))$ obtained by preparing the
maximally mixed state on $V \setminus S$, applying $\Phi$, and tracing out $V \setminus S$. -/
noncomputable def reducedChannel {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] (S : Finset V)
    (Φ : Matrix (∀ v, α v) (∀ v, α v) ℂ →ₗ[ℂ] Matrix (∀ v, α v) (∀ v, α v) ℂ) :
    Matrix (∀ v : S, α v.1) (∀ v : S, α v.1) ℂ →ₗ[ℂ]
      Matrix (∀ v : S, α v.1) (∀ v : S, α v.1) ℂ :=
  (partialTraceCompl (α := α) S).comp (Φ.comp (insertMaxMixed (α := α) S))

/-- Definitional expansion of `PaperLib.QuantumChannel.reducedChannel`. -/
theorem reducedChannel_def {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] (S : Finset V)
    (Φ : Matrix (∀ v, α v) (∀ v, α v) ℂ →ₗ[ℂ] Matrix (∀ v, α v) (∀ v, α v) ℂ) :
    reducedChannel S Φ =
      (partialTraceCompl (α := α) S).comp (Φ.comp (insertMaxMixed (α := α) S)) := by rfl

/-- Evaluation of `PaperLib.QuantumChannel.reducedChannel`. -/
@[simp, grind =]
theorem reducedChannel_apply {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] (S : Finset V)
    (Φ : Matrix (∀ v, α v) (∀ v, α v) ℂ →ₗ[ℂ] Matrix (∀ v, α v) (∀ v, α v) ℂ)
    (ρ : Matrix (∀ v : S, α v.1) (∀ v : S, α v.1) ℂ) :
    reducedChannel S Φ ρ = partialTraceCompl (α := α) S (Φ (insertMaxMixed (α := α) S ρ)) := by
  rfl

/-- The reduced channel of a quantum channel (`IsCPTP`) is again a quantum channel. -/
theorem isCPTP_reducedChannel {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] [∀ v, Nonempty (α v)] (S : Finset V)
    {Φ : Matrix (∀ v, α v) (∀ v, α v) ℂ →ₗ[ℂ] Matrix (∀ v, α v) (∀ v, α v) ℂ}
    (hΦ : IsCPTP Φ) : IsCPTP (reducedChannel S Φ) :=
  (isCPTP_partialTraceCompl S).comp (hΦ.comp (isCPTP_insertMaxMixed S))

/-- The reduced channel of the identity channel is the identity channel on $S$. -/
@[simp]
theorem reducedChannel_id {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] [∀ v, Nonempty (α v)] (S : Finset V) :
    reducedChannel (α := α) S LinearMap.id = LinearMap.id := by
  ext ρ
  rw [reducedChannel_apply, LinearMap.id_apply, LinearMap.id_apply,
    partialTraceCompl_insertMaxMixed]

/-- Reduced channel on all sites except $i \in V$, representing $\mathcal{E}^\Phi_{\neq i}$. -/
noncomputable def reducedChannelNe {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] (i : V)
    (Φ : Matrix (∀ v, α v) (∀ v, α v) ℂ →ₗ[ℂ] Matrix (∀ v, α v) (∀ v, α v) ℂ) :
    Matrix (∀ v : (Finset.univ.erase i), α v.1) (∀ v : (Finset.univ.erase i), α v.1) ℂ →ₗ[ℂ]
      Matrix (∀ v : (Finset.univ.erase i), α v.1) (∀ v : (Finset.univ.erase i), α v.1) ℂ :=
  reducedChannel (Finset.univ.erase i) Φ

/-- Definitional expansion of `PaperLib.QuantumChannel.reducedChannelNe`. -/
theorem reducedChannelNe_def {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] (i : V)
    (Φ : Matrix (∀ v, α v) (∀ v, α v) ℂ →ₗ[ℂ] Matrix (∀ v, α v) (∀ v, α v) ℂ) :
    reducedChannelNe i Φ = reducedChannel (Finset.univ.erase i) Φ := by rfl

/-- Evaluation of `PaperLib.QuantumChannel.reducedChannelNe`. -/
@[simp, grind =]
theorem reducedChannelNe_apply {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] (i : V)
    (Φ : Matrix (∀ v, α v) (∀ v, α v) ℂ →ₗ[ℂ] Matrix (∀ v, α v) (∀ v, α v) ℂ)
    (ρ : Matrix (∀ v : (Finset.univ.erase i), α v.1) (∀ v : (Finset.univ.erase i), α v.1) ℂ) :
    reducedChannelNe i Φ ρ = reducedChannel (Finset.univ.erase i) Φ ρ := by rfl

/-- The single-site-excluded reduced channel of a CPTP map is CPTP. -/
theorem isCPTP_reducedChannelNe {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] [∀ v, Nonempty (α v)] (i : V)
    {Φ : Matrix (∀ v, α v) (∀ v, α v) ℂ →ₗ[ℂ] Matrix (∀ v, α v) (∀ v, α v) ℂ}
    (hΦ : IsCPTP Φ) : IsCPTP (reducedChannelNe i Φ) :=
  isCPTP_reducedChannel (Finset.univ.erase i) hΦ

/-- The single-site-excluded reduced channel of the identity channel is the identity. -/
@[simp]
theorem reducedChannelNe_id {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] [∀ v, Nonempty (α v)] (i : V) :
    reducedChannelNe (α := α) i LinearMap.id = LinearMap.id :=
  reducedChannel_id (Finset.univ.erase i)

/-- Reduced channel on the tail subset $\{j \in \mathrm{Fin}\, n \mid k \le j\}$, representing
$\mathcal{E}^\Phi_{> k}$ in zero-indexed coordinates. -/
noncomputable def reducedChannelGt {n : ℕ} {α : Fin n → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] (k : ℕ)
    (Φ : Matrix (∀ v, α v) (∀ v, α v) ℂ →ₗ[ℂ] Matrix (∀ v, α v) (∀ v, α v) ℂ) :
    Matrix (∀ v : (Finset.univ.filter fun j : Fin n ↦ k ≤ j.val), α v.1)
        (∀ v : (Finset.univ.filter fun j : Fin n ↦ k ≤ j.val), α v.1) ℂ →ₗ[ℂ]
      Matrix (∀ v : (Finset.univ.filter fun j : Fin n ↦ k ≤ j.val), α v.1)
        (∀ v : (Finset.univ.filter fun j : Fin n ↦ k ≤ j.val), α v.1) ℂ :=
  reducedChannel (Finset.univ.filter fun j : Fin n ↦ k ≤ j.val) Φ

/-- Definitional expansion of `PaperLib.QuantumChannel.reducedChannelGt`. -/
theorem reducedChannelGt_def {n : ℕ} {α : Fin n → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] (k : ℕ)
    (Φ : Matrix (∀ v, α v) (∀ v, α v) ℂ →ₗ[ℂ] Matrix (∀ v, α v) (∀ v, α v) ℂ) :
    reducedChannelGt k Φ = reducedChannel (Finset.univ.filter fun j : Fin n ↦ k ≤ j.val) Φ := by
  rfl

/-- Evaluation of `PaperLib.QuantumChannel.reducedChannelGt`. -/
@[simp, grind =]
theorem reducedChannelGt_apply {n : ℕ} {α : Fin n → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] (k : ℕ)
    (Φ : Matrix (∀ v, α v) (∀ v, α v) ℂ →ₗ[ℂ] Matrix (∀ v, α v) (∀ v, α v) ℂ)
    (ρ : Matrix (∀ v : (Finset.univ.filter fun j : Fin n ↦ k ≤ j.val), α v.1)
      (∀ v : (Finset.univ.filter fun j : Fin n ↦ k ≤ j.val), α v.1) ℂ) :
    reducedChannelGt k Φ ρ =
      reducedChannel (Finset.univ.filter fun j : Fin n ↦ k ≤ j.val) Φ ρ := by rfl

/-- The tail-subset reduced channel of a CPTP map is CPTP. -/
theorem isCPTP_reducedChannelGt {n : ℕ} {α : Fin n → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] [∀ v, Nonempty (α v)] (k : ℕ)
    {Φ : Matrix (∀ v, α v) (∀ v, α v) ℂ →ₗ[ℂ] Matrix (∀ v, α v) (∀ v, α v) ℂ}
    (hΦ : IsCPTP Φ) : IsCPTP (reducedChannelGt k Φ) :=
  isCPTP_reducedChannel (Finset.univ.filter fun j : Fin n ↦ k ≤ j.val) hΦ

/-- The tail-subset reduced channel of the identity channel is the identity. -/
@[simp]
theorem reducedChannelGt_id {n : ℕ} {α : Fin n → Type*}
    [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)] [∀ v, Nonempty (α v)] (k : ℕ) :
    reducedChannelGt (α := α) k LinearMap.id = LinearMap.id :=
  reducedChannel_id (Finset.univ.filter fun j : Fin n ↦ k ≤ j.val)

/-! ### 3. Diamond distance, Fubini–Study distance, and Haar average-case distance -/

/-- The diamond distance $d_\diamond(\Phi, \Psi) = \tfrac{1}{2} \|\Phi - \Psi\|_\diamond$
between two linear superoperators. -/
noncomputable def diamondDist {A B : Type*} [Fintype A] [Fintype B]
    (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : ℝ :=
  (1 / 2 : ℝ) * diamondNorm (Φ - Ψ)

/-- Definitional expansion of `PaperLib.QuantumChannel.diamondDist`. -/
theorem diamondDist_def {A B : Type*} [Fintype A] [Fintype B]
    (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    diamondDist Φ Ψ = (1 / 2 : ℝ) * diamondNorm (Φ - Ψ) := by rfl

/-- The diamond distance is nonnegative. -/
theorem diamondDist_nonneg {A B : Type*} [Fintype A] [Fintype B]
    (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : 0 ≤ diamondDist Φ Ψ :=
  mul_nonneg (by positivity) (diamondNorm_nonneg (Φ - Ψ))

/-- The diamond distance from a superoperator to itself is zero. -/
@[simp]
theorem diamondDist_self {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : diamondDist Φ Φ = 0 := by
  simp [diamondDist_def, diamondNorm_zero]

/-- The diamond distance is symmetric. -/
theorem diamondDist_comm {A B : Type*} [Fintype A] [Fintype B]
    (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : diamondDist Φ Ψ = diamondDist Ψ Φ := by
  rw [diamondDist_def, diamondDist_def, ← neg_sub Ψ Φ, diamondNorm_neg]

/-- The diamond distance vanishes if and only if the two superoperators are equal. -/
theorem diamondDist_eq_zero_iff {A B : Type*} [Fintype A] [Fintype B]
    {Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} :
    diamondDist Φ Ψ = 0 ↔ Φ = Ψ := by
  rw [diamondDist_def, mul_eq_zero]
  simp [diamondNorm_eq_zero_iff, sub_eq_zero]

/-- The diamond distance satisfies the triangle inequality. -/
theorem diamondDist_triangle {A B : Type*} [Fintype A] [Fintype B]
    (Φ Ψ Θ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    diamondDist Φ Θ ≤ diamondDist Φ Ψ + diamondDist Ψ Θ := by
  rw [diamondDist_def, diamondDist_def, diamondDist_def, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsub : Φ - Θ = (Φ - Ψ) + (Ψ - Θ) := by abel
  rw [hsub]
  exact diamondNorm_add_le (Φ - Ψ) (Ψ - Θ)

/-- The Fubini–Study / Bures angle
$d_{\mathrm{FS}}(\rho, \sigma) = \arcsin\sqrt{1 - F(\rho, \sigma)}$ between two matrices. -/
noncomputable def fubiniStudyDist {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) : ℝ :=
  Real.arcsin (Real.sqrt (1 - Matrix.quantumFidelity ρ σ))

/-- Definitional expansion of `PaperLib.QuantumChannel.fubiniStudyDist`. -/
theorem fubiniStudyDist_def {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) :
    fubiniStudyDist ρ σ = Real.arcsin (Real.sqrt (1 - Matrix.quantumFidelity ρ σ)) := by rfl

/-- The Fubini–Study distance is nonnegative. -/
theorem fubiniStudyDist_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) : 0 ≤ fubiniStudyDist ρ σ :=
  Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)

/-- The Fubini–Study distance is at most $\pi / 2$. -/
theorem fubiniStudyDist_le_pi_div_two {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) : fubiniStudyDist ρ σ ≤ Real.pi / 2 :=
  Real.arcsin_le_pi_div_two _

/-- The Fubini–Study distance is symmetric. -/
theorem fubiniStudyDist_comm {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) : fubiniStudyDist ρ σ = fubiniStudyDist σ ρ := by
  rw [fubiniStudyDist_def, fubiniStudyDist_def, Matrix.quantumFidelity_comm]

/-- The Fubini–Study distance from a density matrix to itself is zero. -/
theorem fubiniStudyDist_self {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    fubiniStudyDist ρ ρ = 0 := by
  rw [fubiniStudyDist_def, hρ.quantumFidelity_self]
  simp

/-- Between density matrices, the Fubini–Study distance vanishes if and only if the states agree. -/
theorem fubiniStudyDist_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    fubiniStudyDist ρ σ = 0 ↔ ρ = σ := by
  rw [fubiniStudyDist_def]
  have h0 : 0 ≤ 1 - Matrix.quantumFidelity ρ σ := sub_nonneg.mpr (hρ.quantumFidelity_le_one hσ)
  have h1 : 1 - Matrix.quantumFidelity ρ σ ≤ 1 := by
    linarith [Matrix.quantumFidelity_nonneg ρ σ]
  have hsq0 : 0 ≤ Real.sqrt (1 - Matrix.quantumFidelity ρ σ) := Real.sqrt_nonneg _
  have hsq1 : Real.sqrt (1 - Matrix.quantumFidelity ρ σ) ≤ 1 := by
    calc Real.sqrt (1 - Matrix.quantumFidelity ρ σ) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
      _ = 1 := Real.sqrt_one
  constructor
  · intro h
    have hsin : Real.sin (Real.arcsin (Real.sqrt (1 - Matrix.quantumFidelity ρ σ))) = 0 := by
      rw [h, Real.sin_zero]
    rw [Real.sin_arcsin (by linarith) hsq1] at hsin
    have hsub : 1 - Matrix.quantumFidelity ρ σ = 0 := (Real.sqrt_eq_zero h0).mp hsin
    exact (hρ.quantumFidelity_eq_one_iff hσ).mp (by linarith)
  · rintro rfl
    exact fubiniStudyDist_self hρ

/-- Haar-averaged pure-state infidelity distance between two superoperators:
$d_{\mathrm{avg}}(\Phi, \Psi) = \mathbb{E}_{U \sim \mathrm{Haar}(U(A))}
\bigl[1 - F(\Phi(U |e_0\rangle\langle e_0| U^\dagger),
\Psi(U |e_0\rangle\langle e_0| U^\dagger))\bigr]$. -/
noncomputable def averageDist {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B]
    (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : ℝ :=
  ∫ U : Matrix.unitaryGroup A ℂ,
    (1 - Matrix.quantumFidelity
      (Φ (Matrix.pureVecDensity ((U : Matrix A A ℂ) *ᵥ
        Pi.single (Classical.arbitrary A) (1 : ℂ))))
      (Ψ (Matrix.pureVecDensity ((U : Matrix A A ℂ) *ᵥ
        Pi.single (Classical.arbitrary A) (1 : ℂ)))))
    ∂TauCeti.haarProb (Matrix.unitaryGroup A ℂ)

/-- Definitional expansion of `PaperLib.QuantumChannel.averageDist`. -/
theorem averageDist_def {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B]
    (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    averageDist Φ Ψ =
      ∫ U : Matrix.unitaryGroup A ℂ,
        (1 - Matrix.quantumFidelity
          (Φ (Matrix.pureVecDensity ((U : Matrix A A ℂ) *ᵥ
            Pi.single (Classical.arbitrary A) (1 : ℂ))))
          (Ψ (Matrix.pureVecDensity ((U : Matrix A A ℂ) *ᵥ
            Pi.single (Classical.arbitrary A) (1 : ℂ)))))
        ∂TauCeti.haarProb (Matrix.unitaryGroup A ℂ) := by rfl

private lemma sum_norm_sq_unitary_mulVec_single {A : Type*} [Fintype A] [DecidableEq A]
    (U : Matrix.unitaryGroup A ℂ) (a₀ : A) :
    ∑ a : A, ‖((U : Matrix A A ℂ) *ᵥ Pi.single a₀ (1 : ℂ)) a‖ ^ 2 = 1 := by
  have hU' : (U : Matrix A A ℂ)ᴴ * (U : Matrix A A ℂ) = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hdiag : ((U : Matrix A A ℂ)ᴴ * (U : Matrix A A ℂ)) a₀ a₀ = 1 := by
    rw [hU', Matrix.one_apply_eq]
  have hsum : ∑ a : A, ((‖(U : Matrix A A ℂ) a a₀‖ ^ 2 : ℝ) : ℂ) = 1 := by
    convert hdiag using 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Complex.conj_mul', Complex.ofReal_pow]
  have hre := congrArg Complex.re hsum
  simp only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] at hre
  convert hre using 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [Matrix.mulVec_single]

private lemma exists_unitary_mulVec_single_eq {A : Type*} [Fintype A] [DecidableEq A]
    (a₀ : A) {v : A → ℂ} (hv : ∑ a : A, ‖v a‖ ^ 2 = 1) :
    ∃ V : Matrix.unitaryGroup A ℂ,
      (V : Matrix A A ℂ) *ᵥ Pi.single a₀ (1 : ℂ) = v := by
  let u : EuclideanSpace ℂ A := WithLp.toLp 2 v
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact hv
    nlinarith [norm_nonneg u]
  let f : A → EuclideanSpace ℂ A := fun _ ↦ u
  have horth : Orthonormal ℂ (({a₀} : Set A).domRestrict f) := by
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hne ↦ ?_⟩
    · simp [Set.domRestrict, f, hu_norm]
    · exfalso
      exact hne (Subtype.ext ((Set.mem_singleton_iff.mp hi).trans
        (Set.mem_singleton_iff.mp hj).symm))
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ A) = Fintype.card A :=
    finrank_euclideanSpace
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  let b₀ : OrthonormalBasis A ℂ (EuclideanSpace ℂ A) := EuclideanSpace.basisFun A ℂ
  let e : EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A := b₀.equiv b (Equiv.refl A)
  let Vmat : Matrix A A ℂ := LinearMap.toMatrix b₀.toBasis b₀.toBasis e.toLinearEquiv.toLinearMap
  have hVmem : Vmat ∈ Matrix.unitaryGroup A ℂ :=
    e.toMatrix_mem_unitaryGroup b₀ b₀
  refine ⟨⟨Vmat, hVmem⟩, ?_⟩
  ext i
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
  change Vmat i a₀ = v i
  simp only [Vmat, LinearMap.toMatrix_apply, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv]
  have he : e (b₀ a₀) = b a₀ := by
    simp [e, OrthonormalBasis.equiv_apply, OrthonormalBasis.repr_self, EuclideanSpace.single]
  have hba₀ : b a₀ = u := hb a₀ (Set.mem_singleton a₀)
  change (b₀.toBasis.repr (e (b₀ a₀))) i = v i
  rw [he, hba₀]
  rfl

/-- `averageDist` is independent of the choice of reference pure state: any unit vector
$v \in \mathbb{C}^A$ gives the same Haar-averaged infidelity. -/
theorem averageDist_eq_of_unit_vec {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B]
    (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    {v : A → ℂ} (hv : ∑ a : A, ‖v a‖ ^ 2 = 1) :
    averageDist Φ Ψ =
      ∫ U : Matrix.unitaryGroup A ℂ,
        (1 - Matrix.quantumFidelity
          (Φ (Matrix.pureVecDensity ((U : Matrix A A ℂ) *ᵥ v)))
          (Ψ (Matrix.pureVecDensity ((U : Matrix A A ℂ) *ᵥ v))))
        ∂TauCeti.haarProb (Matrix.unitaryGroup A ℂ) := by
  obtain ⟨V, hV⟩ := exists_unitary_mulVec_single_eq (Classical.arbitrary A) hv
  let g : Matrix.unitaryGroup A ℂ → ℝ := fun U ↦
    1 - Matrix.quantumFidelity
      (Φ (Matrix.pureVecDensity ((U : Matrix A A ℂ) *ᵥ
        Pi.single (Classical.arbitrary A) (1 : ℂ))))
      (Ψ (Matrix.pureVecDensity ((U : Matrix A A ℂ) *ᵥ
        Pi.single (Classical.arbitrary A) (1 : ℂ))))
  rw [averageDist_def, ← Matrix.integral_unitaryGroup_mul_right g V]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  simp only [g, Submonoid.coe_mul]
  rw [← Matrix.mulVec_mulVec, hV]

/-- The Haar average-case distance is symmetric. -/
theorem averageDist_comm {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B]
    (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    averageDist Φ Ψ = averageDist Ψ Φ := by
  simp_rw [averageDist_def, Matrix.quantumFidelity_comm]

/-- The Haar average-case distance is nonnegative whenever both maps preserve density matrices. -/
theorem averageDist_nonneg {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B]
    {Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hΦ : ∀ ρ : Matrix A A ℂ, ρ.IsDensityMatrix → (Φ ρ).IsDensityMatrix)
    (hΨ : ∀ ρ : Matrix A A ℂ, ρ.IsDensityMatrix → (Ψ ρ).IsDensityMatrix) :
    0 ≤ averageDist Φ Ψ := by
  rw [averageDist_def]
  refine MeasureTheory.integral_nonneg fun U ↦ ?_
  have hρ : (Matrix.pureVecDensity ((U : Matrix A A ℂ) *ᵥ
      Pi.single (Classical.arbitrary A) (1 : ℂ))).IsDensityMatrix :=
    Matrix.isDensityMatrix_pureVecDensity
      (sum_norm_sq_unitary_mulVec_single U (Classical.arbitrary A))
  exact sub_nonneg.mpr ((hΦ _ hρ).quantumFidelity_le_one (hΨ _ hρ))

/-- The Haar average-case distance between two CPTP quantum channels is nonnegative. -/
theorem averageDist_nonneg_of_isCPTP {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B]
    {Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCPTP Φ) (hΨ : IsCPTP Ψ) :
    0 ≤ averageDist Φ Ψ :=
  averageDist_nonneg (fun _ hρ ↦ hΦ.map_isDensityMatrix hρ)
    (fun _ hρ ↦ hΨ.map_isDensityMatrix hρ)

/-- The Haar average-case distance from a density-matrix-preserving map to itself is zero. -/
theorem averageDist_self {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hΦ : ∀ ρ : Matrix A A ℂ, ρ.IsDensityMatrix → (Φ ρ).IsDensityMatrix) :
    averageDist Φ Φ = 0 := by
  rw [averageDist_def]
  have hzero : ∀ U : Matrix.unitaryGroup A ℂ,
      1 - Matrix.quantumFidelity
        (Φ (Matrix.pureVecDensity ((U : Matrix A A ℂ) *ᵥ
          Pi.single (Classical.arbitrary A) (1 : ℂ))))
        (Φ (Matrix.pureVecDensity ((U : Matrix A A ℂ) *ᵥ
          Pi.single (Classical.arbitrary A) (1 : ℂ)))) = 0 := by
    intro U
    have hρ : (Matrix.pureVecDensity ((U : Matrix A A ℂ) *ᵥ
        Pi.single (Classical.arbitrary A) (1 : ℂ))).IsDensityMatrix :=
      Matrix.isDensityMatrix_pureVecDensity
        (sum_norm_sq_unitary_mulVec_single U (Classical.arbitrary A))
    rw [(hΦ _ hρ).quantumFidelity_self, sub_self]
  simp_rw [hzero]
  simp

/-- The Haar average-case distance from a CPTP quantum channel to itself is zero. -/
theorem averageDist_self_of_isCPTP {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCPTP Φ) :
    averageDist Φ Φ = 0 :=
  averageDist_self (fun _ hρ ↦ hΦ.map_isDensityMatrix hρ)

/-- The Haar average-case distance is at most $1$. -/
theorem averageDist_le_one {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B]
    (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    averageDist Φ Ψ ≤ 1 := by
  rw [averageDist_def]
  set f : Matrix.unitaryGroup A ℂ → ℝ := fun U ↦
    1 - Matrix.quantumFidelity
      (Φ (Matrix.pureVecDensity ((U : Matrix A A ℂ) *ᵥ
        Pi.single (Classical.arbitrary A) (1 : ℂ))))
      (Ψ (Matrix.pureVecDensity ((U : Matrix A A ℂ) *ᵥ
        Pi.single (Classical.arbitrary A) (1 : ℂ))))
  by_cases hf : MeasureTheory.Integrable f (TauCeti.haarProb (Matrix.unitaryGroup A ℂ))
  · have hle : ∀ U, f U ≤ 1 := fun U ↦ by
      simp only [f]
      linarith [Matrix.quantumFidelity_nonneg
        (Φ (Matrix.pureVecDensity ((U : Matrix A A ℂ) *ᵥ
          Pi.single (Classical.arbitrary A) (1 : ℂ))))
        (Ψ (Matrix.pureVecDensity ((U : Matrix A A ℂ) *ᵥ
          Pi.single (Classical.arbitrary A) (1 : ℂ))))]
    have hconst : MeasureTheory.Integrable (fun _ : Matrix.unitaryGroup A ℂ ↦ (1 : ℝ))
        (TauCeti.haarProb (Matrix.unitaryGroup A ℂ)) := MeasureTheory.integrable_const 1
    calc ∫ U, f U ∂TauCeti.haarProb (Matrix.unitaryGroup A ℂ)
        ≤ ∫ _ : Matrix.unitaryGroup A ℂ, (1 : ℝ)
            ∂TauCeti.haarProb (Matrix.unitaryGroup A ℂ) :=
          MeasureTheory.integral_mono hf hconst hle
      _ = 1 := by
          simp [MeasureTheory.integral_const]
  · rw [MeasureTheory.integral_undef hf]
    norm_num

/-! ### 4. Non-vacuity witness on qubit systems -/

/-- Non-vacuity witness: Pauli-$X$ conjugation on a single qubit `Fin 2` and a two-qubit
swap-unitary reduced channel on `Fin 2 → Fin 2` are nontrivial CPTP quantum channels with
strictly positive diamond distance from the identity channel. -/
theorem exists_unitaryMap_reducedChannel_fin_two :
    ∃ (U : Matrix (Fin 2) (Fin 2) ℂ)
      (W : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ),
      U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      IsCPTP (unitaryMap U) ∧
      0 < diamondDist (unitaryMap U) LinearMap.id ∧
      W ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ ∧
      IsCPTP (reducedChannel (α := fun _ : Fin 2 ↦ Fin 2) ({0} : Finset (Fin 2)) (unitaryMap W)) ∧
      reducedChannel (α := fun _ : Fin 2 ↦ Fin 2) ({0} : Finset (Fin 2)) (unitaryMap W) ≠
        LinearMap.id := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  have hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hUne : unitaryMap U ≠ LinearMap.id := by
    intro h
    have h0 := congrArg (fun T ↦ T (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) 0 0) h
    simp [unitaryMap_apply, U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply] at h0
  have hdist : 0 < diamondDist (unitaryMap U) LinearMap.id := by
    have hne : diamondDist (unitaryMap U) LinearMap.id ≠ 0 :=
      mt diamondDist_eq_zero_iff.mp hUne
    exact lt_of_le_of_ne (diamondDist_nonneg _ _) hne.symm
  let swap : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) := fun f i ↦ f (1 - i)
  have hswap_inv : ∀ f, swap (swap f) = f := fun f ↦ by
    ext i
    fin_cases i <;> rfl
  have hswap_eq : ∀ f g, f = swap g ↔ g = swap f := fun f g ↦
    ⟨fun h ↦ by rw [h, hswap_inv], fun h ↦ by rw [h, hswap_inv]⟩
  let W : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
    Matrix.of fun f g ↦ if f = swap g then 1 else 0
  have hW : W ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext f g
    simp only [Matrix.mul_apply, star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, W, Matrix.of_apply]
    rw [Finset.sum_eq_single (swap f)]
    · simp only [↓reduceIte, star_one, one_mul]
      have heq : swap f = swap g ↔ f = g := by
        constructor
        · intro h; simpa [hswap_inv] using congrArg swap h
        · intro h; rw [h]
      simp [heq]
    · intro h _ hne
      simp [hne]
    · simp
  have hWred_cptp :
      IsCPTP (reducedChannel (α := fun _ : Fin 2 ↦ Fin 2) ({0} : Finset (Fin 2)) (unitaryMap W)) :=
    isCPTP_reducedChannel ({0} : Finset (Fin 2)) (isCPTP_unitaryMap hW)
  have hWred_ne :
      reducedChannel (α := fun _ : Fin 2 ↦ Fin 2) ({0} : Finset (Fin 2)) (unitaryMap W) ≠
        LinearMap.id := by
    intro h
    let a₀ : ∀ _v : ({0} : Finset (Fin 2)), Fin 2 := fun _ ↦ 0
    let E00 : Matrix (∀ _v : ({0} : Finset (Fin 2)), Fin 2)
        (∀ _v : ({0} : Finset (Fin 2)), Fin 2) ℂ := Matrix.single a₀ a₀ 1
    have h0 := congrArg (fun T ↦ T E00 a₀ a₀) h
    have hcard : Fintype.card (∀ _v : {v : Fin 2 // v ∉ ({0} : Finset (Fin 2))}, Fin 2) = 2 := by
      have heq : {v : Fin 2 // v ∉ ({0} : Finset (Fin 2))} ≃ Unit :=
        { toFun := fun _ ↦ ()
          invFun := fun _ ↦ ⟨1, by decide⟩
          left_inv := fun ⟨v, hv⟩ ↦ by fin_cases v <;> [simp at hv; rfl]
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_fun, Fintype.card_congr heq]
      simp
    have hconj : ∀ (M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) (p : Fin 2 → Fin 2),
        (W * M * Wᴴ) p p = M (swap p) (swap p) := by
      intro M p
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply]
      rw [Finset.sum_eq_single (swap p)]
      · rw [Finset.sum_eq_single (swap p)]
        · simp [hswap_inv]
        · intro x _ hx
          have : p ≠ swap x := fun hEq ↦ hx ((hswap_eq p x).mp hEq)
          simp [this]
        · simp
      · intro y _ hy
        have : p ≠ swap y := fun hEq ↦ hy ((hswap_eq p y).mp hEq)
        simp [this]
      · simp
    let b₀ : ∀ _v : {v : Fin 2 // v ∉ ({0} : Finset (Fin 2))}, Fin 2 := fun _ ↦ 0
    have hlhs :
        reducedChannel (α := fun _ : Fin 2 ↦ Fin 2) ({0} : Finset (Fin 2)) (unitaryMap W)
          E00 a₀ a₀ = (2 : ℂ)⁻¹ := by
      simp only [reducedChannel_apply, partialTraceCompl_apply, unitaryMap_apply,
        Matrix.partialTraceRight_apply, Matrix.submatrix_apply, hconj]
      rw [Finset.sum_eq_single b₀]
      · simp only [insertMaxMixed_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hcard, ↓reduceIte, mul_one]
        have heq0 :
            (subsetEquiv ({0} : Finset (Fin 2)) (fun _ ↦ Fin 2)
              (swap ((subsetEquiv ({0} : Finset (Fin 2)) (fun _ ↦ Fin 2)).symm (a₀, b₀)))).1 =
              a₀ := by
          ext ⟨v, hv⟩
          have hv0 : v = 0 := Finset.mem_singleton.mp hv
          subst hv0
          simp [swap, a₀, b₀]
        simp [E00, heq0]
      · intro b _ hb
        simp only [insertMaxMixed_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_one]
        have hne0 :
            (subsetEquiv ({0} : Finset (Fin 2)) (fun _ ↦ Fin 2)
              (swap ((subsetEquiv ({0} : Finset (Fin 2)) (fun _ ↦ Fin 2)).symm (a₀, b)))).1 ≠
              a₀ := by
          intro hEq
          apply hb
          ext ⟨v, hv⟩
          fin_cases v
          · simp at hv
          · have h0' := congrFun hEq ⟨0, by decide⟩
            simpa [swap, a₀, b₀] using h0'
        simp [E00, hne0.symm]
      · simp
    rw [hlhs] at h0
    simp only [LinearMap.id_apply, E00, Matrix.single_apply, and_self, ↓reduceIte] at h0
    norm_num at h0
  exact ⟨U, W, hU, isCPTP_unitaryMap hU, hdist, hW, hWred_cptp, hWred_ne⟩

end PaperLib.QuantumChannel
