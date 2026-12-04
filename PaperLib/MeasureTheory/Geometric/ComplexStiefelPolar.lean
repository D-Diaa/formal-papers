module

public import PaperLib.LinearAlgebra.QuantumInformation.QuantumWalkSVD.WeightedKyFan
public import PaperLib.Probability.RandomMatrix.UnitaryHaar
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Complex Stiefel Manifold Haar Measure and Polar Decomposition Homeomorphism

This module develops the measure-theoretic geometry of the complex Stiefel manifold
`V_k(ℂⁿ) = {V ∈ M_{n×k}(ℂ) : Vᴴ V = I_k}`, the coordinate Lebesgue measure on `k × k` complex
Hermitian matrices, and the polar decomposition homeomorphism on full-column-rank complex `n × k`
matrices under standard Lean axioms.

## Main declarations

* `Matrix.complexGLSet`, `Matrix.complexGLSet_def`, `Matrix.mem_complexGLSet_iff`,
  `Matrix.mem_complexGLSet_iff_posDef`, `Matrix.isOpen_complexGLSet`,
  `Matrix.measurableSet_complexGLSet`, `Matrix.volume_complexGLSet_compl`: open full-column-rank
  locus with null complement (`k ≤ n`).
* `Matrix.ComplexStiefel`, `Matrix.instCompactSpaceComplexStiefel`,
  `Matrix.complexStiefelLeftMul`, `Matrix.complexStiefelLeftMul_def`,
  `Matrix.coe_complexStiefelLeftMul`, `Matrix.complexStiefelLeftMul_one`,
  `Matrix.complexStiefelLeftMul_mul`, `Matrix.continuous_complexStiefelLeftMul`,
  `Matrix.continuous_complexStiefelLeftMul_left`, `Matrix.measurable_complexStiefelLeftMul_left`,
  `Matrix.unitaryToComplexStiefel`, `Matrix.unitaryToComplexStiefel_def`,
  `Matrix.coe_unitaryToComplexStiefel_apply`, `Matrix.unitaryToComplexStiefel_mul`,
  `Matrix.continuous_unitaryToComplexStiefel`, `Matrix.measurable_unitaryToComplexStiefel`,
  `Matrix.exists_unitary_mul_eq_of_mem_complexStiefel`, `Matrix.complexStiefelHaarMeasure`,
  `Matrix.complexStiefelHaarMeasure_def`, `Matrix.isProbabilityMeasure_complexStiefelHaarMeasure`,
  `Matrix.map_complexStiefelLeftMul_complexStiefelHaarMeasure`,
  `Matrix.lintegral_unitaryHaar_comp_leftMul`: compact complex Stiefel manifold and Haar measure.
* `Matrix.HermitianSpace`, `Matrix.conjTranspose_mul_self_mem_hermitianSpace`,
  `Matrix.hermitianCoordEquiv`, `Matrix.hermitianCoordEquiv_def`, `Matrix.hermitianCoordEquiv_fst`,
  `Matrix.hermitianCoordEquiv_snd`, `Matrix.hermitianCoordEquiv_symm_apply_diag`,
  `Matrix.hermitianCoordEquiv_symm_apply_lt`, `Matrix.hermitianCoordEquiv_symm_apply_gt`,
  `Matrix.continuous_hermitianCoordEquiv`, `Matrix.continuous_hermitianCoordEquiv_symm`,
  `Matrix.measurable_hermitianCoordEquiv`, `Matrix.measurable_hermitianCoordEquiv_symm`,
  `Matrix.hermitianLebesgue`, `Matrix.hermitianLebesgue_def`,
  `Matrix.lintegral_hermitianLebesgue`, `Matrix.hermitianPosDefSet`,
  `Matrix.hermitianPosDefSet_def`, `Matrix.mem_hermitianPosDefSet_iff`,
  `Matrix.isOpen_hermitianPosDefSet`, `Matrix.measurableSet_hermitianPosDefSet`: real coordinate
  Lebesgue measure on Hermitian matrices and the open positive-definite cone.
* `Matrix.polarDecompMap`, `Matrix.polarDecompMap_def`, `Matrix.polarDecompHomeomorph`,
  `Matrix.polarDecompHomeomorph_apply`, `Matrix.polarDecompHomeomorph_symm_fst`,
  `Matrix.polarDecompHomeomorph_symm_snd`: polar decomposition homeomorphism.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal NNReal MatrixOrder

namespace Matrix

open PaperLib.Matrix

section Helpers

private def sigmaSwapEquiv (α β : Type*) : ((_ : α) × β) ≃ ((_ : β) × α) :=
  (Equiv.sigmaEquivProd α β).trans ((Equiv.prodComm α β).trans (Equiv.sigmaEquivProd β α).symm)

private noncomputable def matrixColsEquiv (k n : ℕ) :
    Matrix (Fin n) (Fin k) ℂ ≃ᵐ (Fin k → Fin n → ℂ) :=
  (Matrix.ofMeasurableEquiv (Fin n) (Fin k) ℂ).symm.trans <|
    (MeasurableEquiv.piCurry (fun (_ : Fin n) (_ : Fin k) ↦ ℂ)).symm.trans <|
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) (sigmaSwapEquiv (Fin n) (Fin k))).trans <|
        MeasurableEquiv.piCurry (fun (_ : Fin k) (_ : Fin n) ↦ ℂ)

private theorem volume_preserving_matrixColsEquiv (k n : ℕ) :
    MeasurePreserving (matrixColsEquiv k n) volume volume :=
  (TauCeti.measurePreserving_piCurry (fun _ _ ↦ (volume : Measure ℂ))).comp <|
    (MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ (volume : Measure ℂ))
      (sigmaSwapEquiv (Fin n) (Fin k))).comp <|
      (TauCeti.measurePreserving_piCurry (fun _ _ ↦ (volume : Measure ℂ))).symm.comp
        (Matrix.volume_preserving_ofMeasurableEquiv (Fin n) (Fin k) ℂ).symm

private noncomputable def matrixSplitLastCol (k n : ℕ) :
    Matrix (Fin n) (Fin (k + 1)) ℂ ≃ᵐ Matrix (Fin n) (Fin k) ℂ × (Fin n → ℂ) :=
  (matrixColsEquiv (k + 1) n).trans <|
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Fin n → ℂ) (Fin.last k)).trans <|
      (MeasurableEquiv.prodComm).trans <|
        MeasurableEquiv.prodCongr (matrixColsEquiv k n).symm (MeasurableEquiv.refl _)

private theorem matrixSplitLastCol_apply (k n : ℕ) (T : Matrix (Fin n) (Fin (k + 1)) ℂ) :
    matrixSplitLastCol k n T =
      (Matrix.of fun i j ↦ T i j.castSucc, fun i ↦ T i (Fin.last k)) := by
  refine Prod.ext (Matrix.ext fun i j ↦ ?_) (funext fun i ↦ rfl)
  change matrixColsEquiv (k + 1) n T (Fin.succAbove (Fin.last k) j) i = T i j.castSucc
  rw [Fin.succAbove_last]; rfl

private theorem matrixSplitLastCol_symm_apply_castSucc (k n : ℕ)
    (T₁ : Matrix (Fin n) (Fin k) ℂ) (v : Fin n → ℂ) (i : Fin n) (j : Fin k) :
    (matrixSplitLastCol k n).symm (T₁, v) i j.castSucc = T₁ i j := by
  have h :=
    congr_arg Prod.fst (matrixSplitLastCol_apply k n ((matrixSplitLastCol k n).symm (T₁, v)))
  rw [MeasurableEquiv.apply_symm_apply] at h; exact congr_fun (congr_fun h.symm i) j

private theorem matrixSplitLastCol_symm_apply_last (k n : ℕ)
    (T₁ : Matrix (Fin n) (Fin k) ℂ) (v : Fin n → ℂ) (i : Fin n) :
    (matrixSplitLastCol k n).symm (T₁, v) i (Fin.last k) = v i := by
  have h :=
    congr_arg Prod.snd (matrixSplitLastCol_apply k n ((matrixSplitLastCol k n).symm (T₁, v)))
  rw [MeasurableEquiv.apply_symm_apply] at h; exact congr_fun h.symm i

private theorem volume_preserving_matrixSplitLastCol (k n : ℕ) :
    MeasurePreserving (matrixSplitLastCol k n) volume volume :=
  ((volume_preserving_matrixColsEquiv k n).symm.prod (MeasurePreserving.id _)).comp <|
    Measure.measurePreserving_swap.comp <|
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ Fin n → ℂ)
        (Fin.last k)).comp (volume_preserving_matrixColsEquiv (k + 1) n)

end Helpers

/-! ### Full-column-rank complex matrices -/

section ComplexGL

/-- The set of `n × k` complex matrices of full column rank (injective as `ℂᵏ → ℂⁿ`). -/
def complexGLSet (k n : ℕ) : Set (Matrix (Fin n) (Fin k) ℂ) := {T | Function.Injective T.mulVec}

/-- Definitional unfolding of `Matrix.complexGLSet`. -/
theorem complexGLSet_def (k n : ℕ) :
    complexGLSet k n = {T | Function.Injective T.mulVec} := by rfl

/-- Membership characterization for `Matrix.complexGLSet`. -/
@[simp] theorem mem_complexGLSet_iff {k n : ℕ} (T : Matrix (Fin n) (Fin k) ℂ) :
    T ∈ complexGLSet k n ↔ Function.Injective T.mulVec := by rfl

/-- A complex `n × k` matrix has full column rank iff its Gram matrix `Tᴴ * T` is positive
definite. -/
theorem mem_complexGLSet_iff_posDef {k n : ℕ} (T : Matrix (Fin n) (Fin k) ℂ) :
    T ∈ complexGLSet k n ↔ (Tᴴ * T).PosDef := by
  rw [mem_complexGLSet_iff, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun hT ↦ ⟨Matrix.isHermitian_conjTranspose_mul_self T, fun x hx ↦ ?_⟩, fun ⟨_, hpos⟩ ↦ ?_⟩
  · have hTx : T *ᵥ x ≠ 0 := fun h0 ↦ hx (hT (by rw [h0, Matrix.mulVec_zero]))
    have hEq : star x ⬝ᵥ (Tᴴ * T) *ᵥ x = star (T *ᵥ x) ⬝ᵥ (T *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
    rw [hEq, Complex.pos_iff]
    refine ⟨?_, by simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow]⟩
    have hsum : (star (T *ᵥ x) ⬝ᵥ (T *ᵥ x)).re = ∑ i : Fin n, ‖(T *ᵥ x) i‖ ^ 2 := by
      simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hTx
    rw [hsum]; exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
      ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  · intro x y hxy; by_contra hne
    have hEq : star (x - y) ⬝ᵥ (Tᴴ * T) *ᵥ (x - y) = 0 := by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hxy, sub_self, Matrix.mulVec_zero,
        dotProduct_zero]
    have hlt := hpos (sub_ne_zero.mpr hne); rw [hEq] at hlt; exact lt_irrefl 0 hlt

/-- The full-column-rank locus `Matrix.complexGLSet k n` is open in `Matrix (Fin n) (Fin k) ℂ`. -/
theorem isOpen_complexGLSet (k n : ℕ) : IsOpen (complexGLSet k n) := by
  have hcont : Continuous (fun T : Matrix (Fin n) (Fin k) ℂ ↦
      (⟨Tᴴ * T, Matrix.isHermitian_conjTranspose_mul_self T⟩ :
        selfAdjoint (Matrix (Fin k) (Fin k) ℂ))) :=
    Continuous.subtype_mk ((continuous_id.matrix_conjTranspose).matrix_mul continuous_id) _
  convert (Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := Fin k) (𝕜 := ℂ)).preimage hcont using 1
  ext T; exact mem_complexGLSet_iff_posDef T

/-- The full-column-rank locus `Matrix.complexGLSet k n` is measurable. -/
theorem measurableSet_complexGLSet (k n : ℕ) : MeasurableSet (complexGLSet k n) :=
  (isOpen_complexGLSet k n).measurableSet

/-- When `k ≤ n`, the complement of `Matrix.complexGLSet k n` has Lebesgue measure zero. -/
theorem volume_complexGLSet_compl {k n : ℕ} (hkn : k ≤ n) : volume (complexGLSet k n)ᶜ = 0 := by
  induction k with
  | zero =>
    rw [show (complexGLSet 0 n)ᶜ = ∅ by
      ext T; simp only [Set.mem_compl_iff, mem_complexGLSet_iff, Set.mem_empty_iff_false,
        iff_false, not_not]; exact fun x y _ ↦ Subsingleton.elim x y, measure_empty]
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hkn
    let S : Set (Matrix (Fin n) (Fin k) ℂ × (Fin n → ℂ)) :=
      (matrixSplitLastCol k n).symm ⁻¹' (complexGLSet (k + 1) n)ᶜ
    have hSmeas : MeasurableSet S :=
      (measurableSet_complexGLSet (k + 1) n).compl.preimage (matrixSplitLastCol k n).symm.measurable
    rw [show (complexGLSet (k + 1) n)ᶜ = (matrixSplitLastCol k n) ⁻¹' S by ext T; simp [S],
      (volume_preserving_matrixSplitLastCol k n).measure_preimage hSmeas.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_apply hSmeas]
    have hae : ∀ᵐ T₁ ∂(volume : Measure (Matrix (Fin n) (Fin k) ℂ)),
        volume (Prod.mk T₁ ⁻¹' S) = 0 := by
      filter_upwards [ae_iff.mpr (ih hk_le)] with T₁ hT₁
      have hsub : Prod.mk T₁ ⁻¹' S ⊆ (LinearMap.range T₁.mulVecLin : Set (Fin n → ℂ)) := by
        intro v hv
        simp only [S, Set.mem_preimage, Set.mem_compl_iff, mem_complexGLSet_iff] at hv
        obtain ⟨w, hw0, hTw⟩ : ∃ w : Fin (k + 1) → ℂ, w ≠ 0 ∧
            (matrixSplitLastCol k n).symm (T₁, v) *ᵥ w = 0 := by
          by_contra hall; push Not at hall; apply hv; intro x y hxy; by_contra hne
          exact hall (x - y) (sub_ne_zero.mpr hne) (by rw [Matrix.mulVec_sub, hxy, sub_self])
        let w₁ : Fin k → ℂ := fun j ↦ w j.castSucc
        have hsum : T₁ *ᵥ w₁ + w (Fin.last k) • v = 0 := by
          ext i; have hi := congr_fun hTw i
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Pi.zero_apply,
            matrixSplitLastCol_symm_apply_castSucc, matrixSplitLastCol_symm_apply_last] at hi
          simpa [w₁, Matrix.mulVec, dotProduct, mul_comm] using hi
        have hlast : w (Fin.last k) ≠ 0 := fun h0 ↦ by
          rw [h0, zero_smul, add_zero] at hsum
          have hw₁ : w₁ = 0 := (mem_complexGLSet_iff T₁).mp hT₁ (by rw [hsum, Matrix.mulVec_zero])
          exact hw0 (funext (Fin.lastCases h0 fun j' ↦ congr_fun hw₁ j'))
        refine ⟨(-(w (Fin.last k))⁻¹) • w₁, funext fun i ↦ ?_⟩
        have h1 : w (Fin.last k) * v i = -(T₁ *ᵥ w₁) i :=
          eq_neg_of_add_eq_zero_right (congr_fun hsum i)
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        rw [show -(w (Fin.last k))⁻¹ * (T₁ *ᵥ w₁) i =
          (w (Fin.last k))⁻¹ * (w (Fin.last k) * v i) by rw [h1]; ring,
          inv_mul_cancel_left₀ hlast]
      refine measure_mono_null hsub (Measure.addHaar_submodule volume
        ((LinearMap.range T₁.mulVecLin).restrictScalars ℝ) fun htop ↦ ?_)
      have htopC : LinearMap.range T₁.mulVecLin = ⊤ := Submodule.eq_top_iff'.mpr fun x ↦ by
        have : x ∈ (LinearMap.range T₁.mulVecLin).restrictScalars ℝ := by rw [htop]; trivial
        exact this
      have hle : Module.finrank ℂ (LinearMap.range T₁.mulVecLin) ≤ k := by
        simpa using LinearMap.finrank_range_le T₁.mulVecLin
      have heq : Module.finrank ℂ (LinearMap.range T₁.mulVecLin) = n := by
        rw [htopC, finrank_top, Module.finrank_pi, Fintype.card_fin]
      omega
    simp [lintegral_congr_ae hae]

end ComplexGL

section ComplexStiefel

/-- The complex Stiefel manifold `V_k(ℂⁿ)` of `n × k` complex matrices with orthonormal columns. -/
abbrev ComplexStiefel (k n : ℕ) : Type :=
  {V : Matrix (Fin n) (Fin k) ℂ // V ∈ complexStiefelSet (Fin n) (Fin k)}

/-- The complex Stiefel manifold `Matrix.ComplexStiefel k n` is compact. -/
instance instCompactSpaceComplexStiefel (k n : ℕ) : CompactSpace (ComplexStiefel k n) := by
  rw [← isCompact_iff_compactSpace]
  have hclosed : IsClosed (complexStiefelSet (Fin n) (Fin k)) := by
    rw [show complexStiefelSet (Fin n) (Fin k) = (fun V : Matrix (Fin n) (Fin k) ℂ ↦ Vᴴ * V) ⁻¹'
      {1} by ext V; simp [mem_complexStiefelSet_iff]]
    exact isClosed_singleton.preimage
      ((continuous_id.matrix_conjTranspose).matrix_mul continuous_id)
  have hsub : complexStiefelSet (Fin n) (Fin k) ⊆ Set.pi Set.univ fun _ : Fin n ↦
      Set.pi Set.univ fun _ : Fin k ↦ Metric.closedBall (0 : ℂ) 1 := by
    intro V hV i _ j _; rw [mem_complexStiefelSet_iff] at hV
    rw [Metric.mem_closedBall, dist_zero_right]
    have hdiag : ((Vᴴ * V) j j).re = 1 := by simp [hV]
    have hsum : ((Vᴴ * V) j j).re = ∑ r : Fin n, ‖V r j‖ ^ 2 := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, ← starRingEnd_apply,
        Complex.conj_mul', ← Complex.ofReal_pow]
    have hle : ‖V i j‖ ^ 2 ≤ 1 := by
      rw [← hdiag, hsum]; exact Finset.single_le_sum (f := fun r : Fin n ↦ ‖V r j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    nlinarith [norm_nonneg (V i j)]
  exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
    isCompact_closedBall 0 1).of_isClosed_subset hclosed hsub

/-- Left action of `U(n)` on `Matrix.ComplexStiefel k n` by matrix multiplication. -/
def complexStiefelLeftMul {k n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (V : ComplexStiefel k n) :
    ComplexStiefel k n :=
  ⟨(U : Matrix (Fin n) (Fin n) ℂ) * V.1, by
    have hU : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
      Unitary.star_mul_self_of_mem U.2
    rw [mem_complexStiefelSet_iff, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (U : Matrix (Fin n) (Fin n) ℂ)ᴴ, hU, Matrix.one_mul]
    exact (mem_complexStiefelSet_iff V.1).mp V.2⟩

/-- Definitional unfolding of `Matrix.complexStiefelLeftMul`. -/
theorem complexStiefelLeftMul_def {k n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (V : ComplexStiefel k n) :
    (complexStiefelLeftMul U V).1 = (U : Matrix (Fin n) (Fin n) ℂ) * V.1 := by rfl

/-- Underlying matrix of `Matrix.complexStiefelLeftMul`. -/
@[simp] theorem coe_complexStiefelLeftMul {k n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (V : ComplexStiefel k n) :
    (complexStiefelLeftMul U V : Matrix (Fin n) (Fin k) ℂ) = (U : Matrix (Fin n) (Fin n) ℂ) * V.1 :=
  by rfl

/-- Left action by the identity unitary matrix fixes every Stiefel frame. -/
@[simp] theorem complexStiefelLeftMul_one {k n : ℕ} (V : ComplexStiefel k n) :
    complexStiefelLeftMul 1 V = V := by ext i j; simp

/-- Left action of `U(n)` on `Matrix.ComplexStiefel k n` is associative. -/
theorem complexStiefelLeftMul_mul {k n : ℕ} (U₁ U₂ : Matrix.unitaryGroup (Fin n) ℂ)
    (V : ComplexStiefel k n) :
    complexStiefelLeftMul (U₁ * U₂) V = complexStiefelLeftMul U₁ (complexStiefelLeftMul U₂ V) := by
  ext i j; simp [Matrix.mul_assoc]

/-- Left action of `U(n)` on `Matrix.ComplexStiefel k n` is jointly continuous. -/
theorem continuous_complexStiefelLeftMul {k n : ℕ} :
    Continuous (fun p : Matrix.unitaryGroup (Fin n) ℂ × ComplexStiefel k n ↦
      complexStiefelLeftMul p.1 p.2) :=
  Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).matrix_mul
    (continuous_subtype_val.comp continuous_snd)) _

/-- Left multiplication by a fixed unitary matrix is continuous on `Matrix.ComplexStiefel k n`. -/
theorem continuous_complexStiefelLeftMul_left {k n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    Continuous (complexStiefelLeftMul (k := k) U) :=
  continuous_complexStiefelLeftMul.comp (continuous_const.prodMk continuous_id)

/-- Left multiplication by a fixed unitary matrix is measurable on `Matrix.ComplexStiefel k n`. -/
theorem measurable_complexStiefelLeftMul_left {k n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    Measurable (complexStiefelLeftMul (k := k) U) :=
  (continuous_complexStiefelLeftMul_left U).measurable

/-- Projection from `U(n)` to `Matrix.ComplexStiefel k n` retaining the first `k` columns. -/
def unitaryToComplexStiefel {k n : ℕ} (hkn : k ≤ n) (U : Matrix.unitaryGroup (Fin n) ℂ) :
    ComplexStiefel k n :=
  ⟨Matrix.of fun i j ↦ (U : Matrix (Fin n) (Fin n) ℂ) i (Fin.castLE hkn j), by
    rw [mem_complexStiefelSet_iff]; ext a b
    have hU : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
      Unitary.star_mul_self_of_mem U.2
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
      congr_fun (congr_fun hU (Fin.castLE hkn a)) (Fin.castLE hkn b)⟩

/-- Definitional unfolding of `Matrix.unitaryToComplexStiefel`. -/
theorem unitaryToComplexStiefel_def {k n : ℕ} (hkn : k ≤ n) (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (unitaryToComplexStiefel hkn U).1 =
      Matrix.of fun i j ↦ (U : Matrix (Fin n) (Fin n) ℂ) i (Fin.castLE hkn j) := by rfl

/-- Entrywise evaluation of `Matrix.unitaryToComplexStiefel`. -/
@[simp] theorem coe_unitaryToComplexStiefel_apply {k n : ℕ} (hkn : k ≤ n)
    (U : Matrix.unitaryGroup (Fin n) ℂ) (i : Fin n) (j : Fin k) :
    (unitaryToComplexStiefel hkn U).1 i j = (U : Matrix (Fin n) (Fin n) ℂ) i (Fin.castLE hkn j) :=
  by rfl

/-- `Matrix.unitaryToComplexStiefel` is equivariant for left `U(n)` multiplication. -/
theorem unitaryToComplexStiefel_mul {k n : ℕ} (hkn : k ≤ n) (U W : Matrix.unitaryGroup (Fin n) ℂ) :
    unitaryToComplexStiefel hkn (U * W) =
      complexStiefelLeftMul U (unitaryToComplexStiefel hkn W) := by ext i j; simp [Matrix.mul_apply]

/-- The projection `Matrix.unitaryToComplexStiefel` is continuous. -/
theorem continuous_unitaryToComplexStiefel {k n : ℕ} (hkn : k ≤ n) :
    Continuous (unitaryToComplexStiefel hkn) :=
  continuous_induced_rng.mpr (continuous_pi fun i ↦ continuous_pi fun j ↦
    ((continuous_apply (Fin.castLE hkn j)).comp ((continuous_apply i).comp continuous_subtype_val)))

/-- The projection `Matrix.unitaryToComplexStiefel` is measurable. -/
theorem measurable_unitaryToComplexStiefel {k n : ℕ} (hkn : k ≤ n) :
    Measurable (unitaryToComplexStiefel hkn) := (continuous_unitaryToComplexStiefel hkn).measurable

/-- Transitivity of `U(n)` on `Matrix.ComplexStiefel k n`: every `n × k` orthonormal frame extends
to an `n × n` unitary matrix whose first `k` columns equal `V`. -/
theorem exists_unitary_mul_eq_of_mem_complexStiefel {k n : ℕ} (hkn : k ≤ n)
    (V : ComplexStiefel k n) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ, unitaryToComplexStiefel hkn U = V := by
  let s : Set (Fin n) := {i | i.1 < k}
  let v : Fin n → EuclideanSpace ℂ (Fin n) :=
    fun j ↦ if h : j.1 < k then WithLp.toLp 2 (fun i ↦ V.1 i ⟨j.1, h⟩) else 0
  have hv : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]; intro a b; have ha : a.1.1 < k := a.2; have hb' : b.1.1 < k := b.2
    have h :=
      congr_fun (congr_fun ((mem_complexStiefelSet_iff V.1).mp V.2) ⟨a.1.1, ha⟩) ⟨b.1.1, hb'⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.ext_iff] at h
    rw [Set.domRestrict_apply, Set.domRestrict_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [v, ha, hb', ↓reduceDIte, dotProduct, Pi.star_apply, Complex.star_def,
      Subtype.ext_iff, Fin.ext_iff]; simpa [mul_comm] using h
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (ι := Fin n) (by simp)
  let Umat : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ (b j).ofLp i
  have hU : Umat ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']; ext a b'
    have h := (orthonormal_iff_ite.mp b.orthonormal) a b'
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [Umat, dotProduct, Matrix.mul_apply, Matrix.one_apply, mul_comm] using h
  refine ⟨⟨Umat, hU⟩, ?_⟩; ext i j
  simpa [Umat, v, j.2] using congr_fun (congr_arg WithLp.ofLp (hb (Fin.castLE hkn j) j.2)) i

/-- The normalized left `U(n)`-invariant Haar probability measure on `Matrix.ComplexStiefel k n`.
-/
noncomputable def complexStiefelHaarMeasure (k n : ℕ) (hkn : k ≤ n) :
    Measure (ComplexStiefel k n) :=
  (unitaryHaarMeasure (Fin n)).map (unitaryToComplexStiefel hkn)

/-- Definitional unfolding of `Matrix.complexStiefelHaarMeasure`. -/
theorem complexStiefelHaarMeasure_def (k n : ℕ) (hkn : k ≤ n) :
    complexStiefelHaarMeasure k n hkn =
      (unitaryHaarMeasure (Fin n)).map (unitaryToComplexStiefel hkn) := by rfl

/-- `Matrix.complexStiefelHaarMeasure k n hkn` is a probability measure. -/
instance isProbabilityMeasure_complexStiefelHaarMeasure (k n : ℕ) (hkn : k ≤ n) :
    IsProbabilityMeasure (complexStiefelHaarMeasure k n hkn) :=
  ⟨by rw [complexStiefelHaarMeasure_def, Measure.map_apply (measurable_unitaryToComplexStiefel hkn)
        MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- `Matrix.complexStiefelHaarMeasure k n hkn` is invariant under left `U(n)` multiplication. -/
theorem map_complexStiefelLeftMul_complexStiefelHaarMeasure {k n : ℕ} (hkn : k ≤ n)
    (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (complexStiefelHaarMeasure k n hkn).map (complexStiefelLeftMul U) =
      complexStiefelHaarMeasure k n hkn := by
  rw [complexStiefelHaarMeasure_def, Measure.map_map (measurable_complexStiefelLeftMul_left U)
    (measurable_unitaryToComplexStiefel hkn)]
  have hcomp : complexStiefelLeftMul U ∘ unitaryToComplexStiefel hkn =
      unitaryToComplexStiefel hkn ∘ (U * ·) := by ext W i j; simp [unitaryToComplexStiefel_mul]
  rw [hcomp, ← Measure.map_map (measurable_unitaryToComplexStiefel hkn)
      (measurePreserving_mul_left_unitaryHaarMeasure U).measurable,
    (measurePreserving_mul_left_unitaryHaarMeasure U).map_eq]

/-- Integrating over the `U(n)` orbit of any base frame reproduces the Stiefel Haar integral. -/
theorem lintegral_unitaryHaar_comp_leftMul {k n : ℕ} (hkn : k ≤ n) (V : ComplexStiefel k n)
    {f : ComplexStiefel k n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ U, f (complexStiefelLeftMul U V) ∂unitaryHaarMeasure (Fin n) =
      ∫⁻ W, f W ∂complexStiefelHaarMeasure k n hkn := by
  obtain ⟨U₀, rfl⟩ := exists_unitary_mul_eq_of_mem_complexStiefel hkn V
  have hcomp : (fun U ↦ f (complexStiefelLeftMul U (unitaryToComplexStiefel hkn U₀))) =
      fun U ↦ (f ∘ unitaryToComplexStiefel hkn) (U * U₀) := by
    ext U; simp [unitaryToComplexStiefel_mul]
  rw [hcomp, (measurePreserving_mul_right_unitaryHaarMeasure U₀).lintegral_comp
      (hf.comp (measurable_unitaryToComplexStiefel hkn)),
    complexStiefelHaarMeasure_def, lintegral_map hf (measurable_unitaryToComplexStiefel hkn)]; rfl

end ComplexStiefel

section HermitianLebesgue

/-- The real vector space of `k × k` complex Hermitian matrices. -/
abbrev HermitianSpace (k : ℕ) : Type := selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ)

/-- Membership of the Gram matrix `Tᴴ * T` in `Matrix.HermitianSpace k`. -/
theorem conjTranspose_mul_self_mem_hermitianSpace {k n : ℕ} (T : Matrix (Fin n) (Fin k) ℂ) :
    Tᴴ * T ∈ selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ) :=
  Matrix.isHermitian_conjTranspose_mul_self T

/-- Real-linear coordinate isomorphism identifying a `k × k` complex Hermitian matrix with its
real diagonal entries and its strictly upper-triangular complex entries. -/
noncomputable def hermitianCoordEquiv (k : ℕ) :
    HermitianSpace k ≃ₗ[ℝ] (Fin k → ℝ) × ({p : Fin k × Fin k // p.1 < p.2} → ℂ) where
  toFun Q := (fun i ↦ (Q.1 i i).re, fun p ↦ Q.1 p.1.1 p.1.2)
  map_add' _ _ := by ext i <;> simp
  map_smul' _ _ := by ext i <;> simp [Complex.real_smul]
  invFun x :=
    ⟨Matrix.of fun i j ↦
      if h : i = j then (x.1 i : ℂ)
      else if h' : i < j then x.2 ⟨(i, j), h'⟩
      else starRingEnd ℂ (x.2 ⟨(j, i), lt_of_le_of_ne (le_of_not_gt h') (Ne.symm h)⟩), by
      change IsSelfAdjoint _; ext i j
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij; simp
      · by_cases hlt : i < j
        · simp [hij, Ne.symm hij, hlt, not_lt.mpr hlt.le]
        · simp [hij, Ne.symm hij, hlt, lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)]⟩
  left_inv Q := by
    ext i j; have hH : Q.1.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr Q.2
    simp only [Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simpa using congr_fun (Matrix.IsHermitian.coe_re_diag hH) i
    · by_cases hlt : i < j
      · simp [hij, hlt]
      · simp only [hij, ↓reduceDIte, hlt]
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hH i) j
  right_inv x := Prod.ext (funext fun i ↦ by simp) (funext fun p ↦ by simp [ne_of_lt p.2, p.2])

/-- Definitional unfolding of `Matrix.hermitianCoordEquiv`. -/
theorem hermitianCoordEquiv_def (k : ℕ) (Q : HermitianSpace k) :
    hermitianCoordEquiv k Q = (fun i ↦ (Q.1 i i).re, fun p ↦ Q.1 p.1.1 p.1.2) := by rfl

/-- Evaluation of `Matrix.hermitianCoordEquiv` on diagonal entries. -/
@[simp] theorem hermitianCoordEquiv_fst {k : ℕ} (Q : HermitianSpace k) (i : Fin k) :
    (hermitianCoordEquiv k Q).1 i = (Q.1 i i).re := by rfl

/-- Evaluation of `Matrix.hermitianCoordEquiv` on strictly upper-triangular entries. -/
@[simp] theorem hermitianCoordEquiv_snd {k : ℕ} (Q : HermitianSpace k)
    (p : {p : Fin k × Fin k // p.1 < p.2}) : (hermitianCoordEquiv k Q).2 p = Q.1 p.1.1 p.1.2 :=
  by rfl

/-- Diagonal entry of `(Matrix.hermitianCoordEquiv k).symm`. -/
@[simp] theorem hermitianCoordEquiv_symm_apply_diag {k : ℕ}
    (x : (Fin k → ℝ) × ({p : Fin k × Fin k // p.1 < p.2} → ℂ)) (i : Fin k) :
    ((hermitianCoordEquiv k).symm x).1 i i = (x.1 i : ℂ) := by
  change (if h : i = i then (x.1 i : ℂ) else _) = _; simp

/-- Strictly upper-triangular entry of `(Matrix.hermitianCoordEquiv k).symm`. -/
@[simp] theorem hermitianCoordEquiv_symm_apply_lt {k : ℕ}
    (x : (Fin k → ℝ) × ({p : Fin k × Fin k // p.1 < p.2} → ℂ)) {i j : Fin k} (h : i < j) :
    ((hermitianCoordEquiv k).symm x).1 i j = x.2 ⟨(i, j), h⟩ := by
  change (if h₁ : i = j then _ else if h₂ : i < j then x.2 ⟨(i, j), h₂⟩ else _) = _
  simp [ne_of_lt h, h]

/-- Strictly lower-triangular entry of `(Matrix.hermitianCoordEquiv k).symm`. -/
@[simp] theorem hermitianCoordEquiv_symm_apply_gt {k : ℕ}
    (x : (Fin k → ℝ) × ({p : Fin k × Fin k // p.1 < p.2} → ℂ)) {i j : Fin k} (h : j < i) :
    ((hermitianCoordEquiv k).symm x).1 i j = starRingEnd ℂ (x.2 ⟨(j, i), h⟩) := by
  change (if h₁ : i = j then _ else if h₂ : i < j then _ else _) = _
  simp [ne_of_gt h, not_lt.mpr h.le]

/-- Continuity of `Matrix.hermitianCoordEquiv`. -/
theorem continuous_hermitianCoordEquiv (k : ℕ) : Continuous (hermitianCoordEquiv k) :=
  Continuous.prodMk (continuous_pi fun i ↦ Complex.continuous_re.comp
      ((continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val)))
    (continuous_pi fun p ↦ (continuous_apply p.1.2).comp
      ((continuous_apply p.1.1).comp continuous_subtype_val))

/-- Continuity of `(Matrix.hermitianCoordEquiv k).symm`. -/
theorem continuous_hermitianCoordEquiv_symm (k : ℕ) : Continuous (hermitianCoordEquiv k).symm := by
  refine Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_) _
  by_cases hij : i = j
  · subst hij; simp only [Matrix.of_apply, ↓reduceDIte]
    exact Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)
  · by_cases hlt : i < j
    · simp only [Matrix.of_apply, hij, hlt, ↓reduceDIte]
      exact (continuous_apply (⟨(i, j), hlt⟩ : {p : Fin k × Fin k // p.1 < p.2})).comp
        continuous_snd
    · have hgt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
      simp only [Matrix.of_apply, hij, hlt, ↓reduceDIte]
      exact continuous_star.comp
        ((continuous_apply (⟨(j, i), hgt⟩ : {p : Fin k × Fin k // p.1 < p.2})).comp continuous_snd)

/-- Measurability of `Matrix.hermitianCoordEquiv`. -/
theorem measurable_hermitianCoordEquiv (k : ℕ) : Measurable (hermitianCoordEquiv k) :=
  (continuous_hermitianCoordEquiv k).measurable

/-- Measurability of `(Matrix.hermitianCoordEquiv k).symm`. -/
theorem measurable_hermitianCoordEquiv_symm (k : ℕ) : Measurable (hermitianCoordEquiv k).symm :=
  (continuous_hermitianCoordEquiv_symm k).measurable

/-- Real coordinate Lebesgue measure `dQ = ∏ᵢ dQᵢᵢ ∏ᵢ<ⱼ d(Re Qᵢⱼ) d(Im Qᵢⱼ)` on
`Matrix.HermitianSpace k`. -/
noncomputable def hermitianLebesgue (k : ℕ) : Measure (HermitianSpace k) :=
  Measure.map (hermitianCoordEquiv k).symm volume

/-- Definitional unfolding of `Matrix.hermitianLebesgue`. -/
theorem hermitianLebesgue_def (k : ℕ) :
    hermitianLebesgue k = Measure.map (hermitianCoordEquiv k).symm volume := by rfl

/-- Integration against `Matrix.hermitianLebesgue k` in upper-triangular coordinates. -/
theorem lintegral_hermitianLebesgue {k : ℕ} {f : HermitianSpace k → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ Q, f Q ∂hermitianLebesgue k = ∫⁻ x, f ((hermitianCoordEquiv k).symm x) ∂volume := by
  rw [hermitianLebesgue_def, lintegral_map hf (measurable_hermitianCoordEquiv_symm k)]

/-- The open cone of positive-definite `k × k` complex Hermitian matrices. -/
def hermitianPosDefSet (k : ℕ) : Set (HermitianSpace k) := {Q | Q.1.PosDef}

/-- Definitional unfolding of `Matrix.hermitianPosDefSet`. -/
theorem hermitianPosDefSet_def (k : ℕ) : hermitianPosDefSet k = {Q | Q.1.PosDef} := by rfl

/-- Membership characterization for `Matrix.hermitianPosDefSet`. -/
@[simp] theorem mem_hermitianPosDefSet_iff {k : ℕ} (Q : HermitianSpace k) :
    Q ∈ hermitianPosDefSet k ↔ Q.1.PosDef := by rfl

/-- The positive-definite cone `Matrix.hermitianPosDefSet k` is open. -/
theorem isOpen_hermitianPosDefSet (k : ℕ) : IsOpen (hermitianPosDefSet k) :=
  (Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := Fin k) (𝕜 := ℂ)).preimage
    (Continuous.subtype_mk continuous_subtype_val (fun Q : HermitianSpace k ↦ Q.2))

/-- The positive-definite cone `Matrix.hermitianPosDefSet k` is measurable. -/
theorem measurableSet_hermitianPosDefSet (k : ℕ) : MeasurableSet (hermitianPosDefSet k) :=
  (isOpen_hermitianPosDefSet k).measurableSet

end HermitianLebesgue

section PolarDecomp

private theorem posDef_cfc_sqrt {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℂ} (hQ : Q.PosDef) :
    (CFC.sqrt Q).PosDef := by
  have hsq : CFC.sqrt Q * CFC.sqrt Q = Q := CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg
  have hpsd : (CFC.sqrt Q).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)
  have hdet_ne : (CFC.sqrt Q).det ≠ 0 := fun h0 ↦
    hQ.det_pos.ne' (by rw [← hsq, Matrix.det_mul, h0, zero_mul])
  exact hpsd.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hdet_ne.isUnit)

private theorem continuousOn_cfc_sqrt_posSemidef (k : ℕ) :
    ContinuousOn (CFC.sqrt : Matrix (Fin k) (Fin k) ℂ → Matrix (Fin k) (Fin k) ℂ)
      {A | A.PosSemidef} := by
  open scoped Matrix.Norms.L2Operator in
  simpa [Matrix.nonneg_iff_posSemidef] using (CFC.continuousOn_sqrt (A := Matrix (Fin k) (Fin k) ℂ))

private theorem continuousOn_matrix_inv (k : ℕ) :
    ContinuousOn (Inv.inv : Matrix (Fin k) (Fin k) ℂ → Matrix (Fin k) (Fin k) ℂ)
      {A | IsUnit A} := by
  have hadj : Continuous (Matrix.adjugate : Matrix (Fin k) (Fin k) ℂ → Matrix (Fin k) (Fin k) ℂ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp only [Matrix.adjugate_apply]
      refine Continuous.matrix_det (continuous_pi fun r ↦ continuous_pi fun c ↦ ?_)
      by_cases h : r = j
      · subst h; simp only [Matrix.updateRow_self]; exact continuous_const
      · simp only [Matrix.updateRow_ne h]; exact (continuous_apply c).comp (continuous_apply r)
  have hinv_det : ContinuousOn (fun A : Matrix (Fin k) (Fin k) ℂ ↦ A.det⁻¹) {A | IsUnit A} :=
    ContinuousOn.inv₀ continuous_id.matrix_det.continuousOn fun A hA ↦
      ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
  exact (hinv_det.smul hadj.continuousOn).congr fun A _ ↦ by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl

/-- The polar decomposition map `(V, Q) ↦ V * √Q`. -/
noncomputable def polarDecompMap {k n : ℕ} (V : ComplexStiefel k n)
    (Q : {Q : HermitianSpace k // Q.1.PosDef}) : Matrix (Fin n) (Fin k) ℂ := V.1 * CFC.sqrt Q.1.1

/-- Definitional unfolding of `Matrix.polarDecompMap`. -/
theorem polarDecompMap_def {k n : ℕ} (V : ComplexStiefel k n)
    (Q : {Q : HermitianSpace k // Q.1.PosDef}) : polarDecompMap V Q = V.1 * CFC.sqrt Q.1.1 := by rfl

/-- The polar decomposition homeomorphism between `ComplexStiefel k n × PosDef(k)` and
`Matrix.complexGLSet k n`. -/
noncomputable def polarDecompHomeomorph (k n : ℕ) :
    ComplexStiefel k n × {Q : HermitianSpace k // Q.1.PosDef} ≃ₜ
      {T : Matrix (Fin n) (Fin k) ℂ // T ∈ complexGLSet k n} where
  toFun p := ⟨polarDecompMap p.1 p.2, by
    rw [mem_complexGLSet_iff_posDef, polarDecompMap_def, Matrix.conjTranspose_mul,
      (posDef_cfc_sqrt p.2.2).isHermitian.eq, Matrix.mul_assoc, ← Matrix.mul_assoc p.1.1ᴴ,
      (mem_complexStiefelSet_iff p.1.1).mp p.1.2, Matrix.one_mul,
      CFC.sqrt_mul_sqrt_self p.2.1.1 p.2.2.posSemidef.nonneg]; exact p.2.2⟩
  invFun T :=
    (⟨T.1 * (CFC.sqrt (T.1ᴴ * T.1))⁻¹, by
      have hQ : (T.1ᴴ * T.1).PosDef := (mem_complexGLSet_iff_posDef T.1).mp T.2
      set Q := T.1ᴴ * T.1; set S := CFC.sqrt Q
      have hS := posDef_cfc_sqrt hQ
      have hS_det := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
      have hSsq : S * S = Q := CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg
      have hinvH : S⁻¹ᴴ = S⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hS.isHermitian.eq]
      rw [mem_complexStiefelSet_iff]
      calc (T.1 * S⁻¹)ᴴ * (T.1 * S⁻¹) = S⁻¹ * Q * S⁻¹ := by
            simp only [Matrix.conjTranspose_mul, hinvH, Matrix.mul_assoc, Q]
        _ = (S⁻¹ * S) * (S * S⁻¹) := by rw [← hSsq]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.nonsing_inv_mul _ hS_det, Matrix.mul_nonsing_inv _ hS_det,
            Matrix.one_mul]⟩,
     ⟨⟨T.1ᴴ * T.1, conjTranspose_mul_self_mem_hermitianSpace T.1⟩,
      (mem_complexGLSet_iff_posDef T.1).mp T.2⟩)
  left_inv p := by
    rcases p with ⟨V, ⟨Q, hQ⟩⟩; have hS := posDef_cfc_sqrt hQ
    have hgram : (V.1 * CFC.sqrt Q.1)ᴴ * (V.1 * CFC.sqrt Q.1) = Q.1 := by
      rw [Matrix.conjTranspose_mul, hS.isHermitian.eq, Matrix.mul_assoc, ← Matrix.mul_assoc V.1ᴴ,
        (mem_complexStiefelSet_iff V.1).mp V.2, Matrix.one_mul,
        CFC.sqrt_mul_sqrt_self Q.1 hQ.posSemidef.nonneg]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext (Subtype.ext hgram))
    change V.1 * CFC.sqrt Q.1 * (CFC.sqrt ((V.1 * CFC.sqrt Q.1)ᴴ * (V.1 * CFC.sqrt Q.1)))⁻¹ = V.1
    rw [hgram, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit), Matrix.mul_one]
  right_inv T := by
    have hS := posDef_cfc_sqrt ((mem_complexGLSet_iff_posDef T.1).mp T.2)
    ext i j; simp only [polarDecompMap_def, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit), Matrix.mul_one]
  continuous_toFun :=
    Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).matrix_mul
      ((continuousOn_cfc_sqrt_posSemidef k).comp_continuous
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
        (fun p ↦ p.2.2.posSemidef))) _
  continuous_invFun := by
    have hgram : Continuous (fun T : {T : Matrix (Fin n) (Fin k) ℂ // T ∈ complexGLSet k n} ↦
        T.1ᴴ * T.1) :=
      (continuous_subtype_val.matrix_conjTranspose).matrix_mul continuous_subtype_val
    have hinv : Continuous (fun T : {T : Matrix (Fin n) (Fin k) ℂ // T ∈ complexGLSet k n} ↦
        (CFC.sqrt (T.1ᴴ * T.1))⁻¹) :=
      (continuousOn_matrix_inv k).comp_continuous
        ((continuousOn_cfc_sqrt_posSemidef k).comp_continuous hgram
          (fun T ↦ ((mem_complexGLSet_iff_posDef T.1).mp T.2).posSemidef))
        (fun T ↦ (posDef_cfc_sqrt ((mem_complexGLSet_iff_posDef T.1).mp T.2)).isUnit)
    exact Continuous.prodMk (Continuous.subtype_mk (continuous_subtype_val.matrix_mul hinv) _)
      (Continuous.subtype_mk (Continuous.subtype_mk hgram _) _)

/-- Forward evaluation of `Matrix.polarDecompHomeomorph`. -/
@[simp] theorem polarDecompHomeomorph_apply {k n : ℕ}
    (p : ComplexStiefel k n × {Q : HermitianSpace k // Q.1.PosDef}) :
    (polarDecompHomeomorph k n p).1 = p.1.1 * CFC.sqrt p.2.1.1 := by rfl

/-- First component of `(Matrix.polarDecompHomeomorph k n).symm`. -/
@[simp] theorem polarDecompHomeomorph_symm_fst {k n : ℕ}
    (T : {T : Matrix (Fin n) (Fin k) ℂ // T ∈ complexGLSet k n}) :
    ((polarDecompHomeomorph k n).symm T).1.1 = T.1 * (CFC.sqrt (T.1ᴴ * T.1))⁻¹ := by rfl

/-- Second component of `(Matrix.polarDecompHomeomorph k n).symm`. -/
@[simp] theorem polarDecompHomeomorph_symm_snd {k n : ℕ}
    (T : {T : Matrix (Fin n) (Fin k) ℂ // T ∈ complexGLSet k n}) :
    ((polarDecompHomeomorph k n).symm T).2.1.1 = T.1ᴴ * T.1 := by rfl

end PolarDecomp

end Matrix
