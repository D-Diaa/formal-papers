/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Basic
public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Conjugation
public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Analysis.PositiveTrace
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.Modulus
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Transfer
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Ordinal
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive

/-!
# Symplectic Bogoliubov Matrices and the Bloch–Messiah Decomposition

Operator-theoretic theory of bosonic Shale–Stinespring Bogoliubov generator matrices on a complex
Hilbert space `H` with conjugation `J : H ≃ₗᵢ⋆[ℂ] H` (`PaperLib.InnerProductSpace.IsConjugation J`):

1. **Conjugation calculus (`PaperLib.InnerProductSpace.conjOp`)**: adjoint, positivity, continuous
   functional calculus (`conjOp_cfc`, `conjOp_sqrt`), Hilbert–Schmidt/trace-class invariance,
   `operatorTrace_conjOp`, and real-linear functional-calculus intertwining.
2. **Bogoliubov generator matrices (`SymmetricFock.BogoliubovMap`)**: `2 × 2` symplectic block
   representation `toBlockOp`, invertibility `isUnit_U`, and polar factorization `polarUnitaryU`.
3. **Group structure & constructors**: `one`, `inv`, `comp`, `ofUnitary`, `ofPosComm`, `ofDiag`.
4. **Functional-calculus intertwining**: `cfc f (V V†) (J (U x)) = J (U (cfc f (V† V) x))`,
   `cfc f (V V†) (V x) = V (cfc f (V† V) x)`, shifted inverses, square roots, and real powers.
5. **Bloch–Messiah / Autonne–Takagi decomposition** (`exists_blochMessiah_decomp`) and explicit
   non-vacuity witnesses on `ℂ` and `EuclideanSpace ℂ (Fin 2)`.
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter InnerProductSpace Topology
open PaperLib.ContinuousLinearMap PaperLib.InnerProductSpace
open scoped Cardinal ComplexOrder ENNReal InnerProduct InnerProductSpace lp NNReal

namespace SymmetricFock

universe u

/-! ### 1. Conjugation calculus for `PaperLib.InnerProductSpace.conjOp` -/

section ConjOpBasic

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {J : H ≃ₗᵢ⋆[ℂ] H}

/-- Double conjugation by an involution recovers the original operator. -/
@[simp] theorem conjOp_conjOp (hJ : IsConjugation J) (A : H →L[ℂ] H) :
    conjOp J (conjOp J A) = A := by ext x; simp [hJ.apply_apply]

/-- Conjugating the zero operator yields zero. -/
@[simp] theorem conjOp_zero (J : H ≃ₗᵢ⋆[ℂ] H) : conjOp J (0 : H →L[ℂ] H) = 0 := by ext x; simp

/-- Conjugation preserves operator addition. -/
@[simp] theorem conjOp_add (J : H ≃ₗᵢ⋆[ℂ] H) (A B : H →L[ℂ] H) :
    conjOp J (A + B) = conjOp J A + conjOp J B := by ext x; simp

/-- Conjugation preserves operator negation. -/
@[simp] theorem conjOp_neg (J : H ≃ₗᵢ⋆[ℂ] H) (A : H →L[ℂ] H) :
    conjOp J (-A) = -conjOp J A := by ext x; simp

/-- Conjugation preserves operator subtraction. -/
@[simp] theorem conjOp_sub (J : H ≃ₗᵢ⋆[ℂ] H) (A B : H →L[ℂ] H) :
    conjOp J (A - B) = conjOp J A - conjOp J B := by ext x; simp

/-- Conjugation is conjugate-linear for complex scalars. -/
@[simp] theorem conjOp_smul (J : H ≃ₗᵢ⋆[ℂ] H) (c : ℂ) (A : H →L[ℂ] H) :
    conjOp J (c • A) = (starRingEnd ℂ c) • conjOp J A := by ext x; simp [map_smulₛₗ]

/-- Conjugation is linear for real scalars. -/
@[simp] theorem conjOp_smul_real (J : H ≃ₗᵢ⋆[ℂ] H) (r : ℝ) (A : H →L[ℂ] H) :
    conjOp J (r • A) = r • conjOp J A := by
  ext x
  change J ((r : ℂ) • A (J x)) = (r : ℂ) • J (A (J x))
  rw [map_smulₛₗ, Complex.conj_ofReal]

/-- Conjugation preserves operator composition when `J` is a conjugation. -/
theorem conjOp_comp (hJ : IsConjugation J) (A B : H →L[ℂ] H) :
    conjOp J (A ∘L B) = conjOp J A ∘L conjOp J B := hJ.conjOp_mul A B

/-- Conjugation preserves the operator norm. -/
@[simp] theorem norm_conjOp (J : H ≃ₗᵢ⋆[ℂ] H) (A : H →L[ℂ] H) : ‖conjOp J A‖ = ‖A‖ := by
  refine le_antisymm
    (opNorm_le_bound _ (norm_nonneg A) fun x ↦ by
      rw [conjOp_apply, J.norm_map]; simpa [J.norm_map] using A.le_opNorm (J x))
    (opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      have h := (conjOp J A).le_opNorm (J.symm x)
      rwa [conjOp_apply, J.apply_symm_apply, J.norm_map, J.symm.norm_map] at h)

private theorem hilbertSchmidtEnergy_conjOp_eq (A : H →L[ℂ] H)
    {ι : Type*} (b : HilbertBasis ι ℂ H) (hb : ∀ i, J (b i) = b i) :
    (conjOp J A).hilbertSchmidtEnergy b = A.hilbertSchmidtEnergy b := by
  rw [hilbertSchmidtEnergy_def, hilbertSchmidtEnergy_def]
  exact tsum_congr fun i ↦ by rw [conjOp_apply, hb i, ← ofReal_norm, ← ofReal_norm, J.norm_map]

end ConjOpBasic

section ConjOpComplete

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : H ≃ₗᵢ⋆[ℂ] H}

/-- Conjugation commutes with the Hilbert-space adjoint: `(J A J)† = J A† J`. -/
@[simp] theorem conjOp_adjoint (hJ : IsConjugation J) (A : H →L[ℂ] H) :
    (conjOp J A)† = conjOp J (A†) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  simp only [conjOp_apply]
  calc ⟪J ((A†) (J x)), y⟫_ℂ = ⟪J y, (A†) (J x)⟫_ℂ := hJ.inner_left ((A†) (J x)) y
    _ = ⟪A (J y), J x⟫_ℂ := ContinuousLinearMap.adjoint_inner_right A (J y) (J x)
    _ = ⟪x, J (A (J y))⟫_ℂ := by rw [← inner_conjLinearIsometryEquiv J, hJ.apply_apply]

/-- Conjugation preserves self-adjointness. -/
theorem conjOp_isSelfAdjoint (hJ : IsConjugation J) {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (conjOp J A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', conjOp_adjoint hJ, hA.adjoint_eq]

/-- Conjugation preserves positivity in the Loewner order. -/
theorem conjOp_isPositive (hJ : IsConjugation J) {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    0 ≤ conjOp J A := by
  rw [nonneg_iff_isPositive] at hA ⊢
  refine ⟨(conjOp_isSelfAdjoint hJ hA.isSelfAdjoint).isSymmetric, fun x ↦ ?_⟩
  change 0 ≤ RCLike.re ⟪conjOp J A x, x⟫_ℂ
  rw [conjOp_apply, hJ.inner_left (A (J x)) x]; exact hA.re_inner_nonneg_right (J x)

/-- Conjugation `A ↦ J A J` bundled as an `ℝ`-linear `⋆`-algebra automorphism of `H →L[ℂ] H`. -/
def conjOpStarAlgEquiv (hJ : IsConjugation J) : (H →L[ℂ] H) ≃⋆ₐ[ℝ] (H →L[ℂ] H) where
  toFun := conjOp J; invFun := conjOp J
  left_inv := conjOp_conjOp hJ; right_inv := conjOp_conjOp hJ
  map_mul' := hJ.conjOp_mul; map_add' := conjOp_add J; map_smul' := conjOp_smul_real J
  map_star' A := (conjOp_adjoint hJ A).symm

/-- Evaluation of `conjOpStarAlgEquiv`. -/
@[simp] theorem conjOpStarAlgEquiv_apply (hJ : IsConjugation J) (A : H →L[ℂ] H) :
    conjOpStarAlgEquiv hJ A = conjOp J A := by rfl

/-- `conjOpStarAlgEquiv` is its own inverse. -/
@[simp] theorem conjOpStarAlgEquiv_symm (hJ : IsConjugation J) :
    (conjOpStarAlgEquiv hJ).symm = conjOpStarAlgEquiv hJ := by rfl

/-- `conjOpStarAlgEquiv` is continuous (in fact, an isometry). -/
theorem continuous_conjOpStarAlgEquiv (hJ : IsConjugation J) :
    Continuous (conjOpStarAlgEquiv hJ) :=
  (AddMonoidHomClass.isometry_of_norm (conjOpStarAlgEquiv hJ) fun A ↦ norm_conjOp J A).continuous

/-- Conjugation commutes with the real continuous functional calculus on self-adjoint operators:
`J f(A) J = f(J A J)`. -/
theorem conjOp_cfc (hJ : IsConjugation J) (f : ℝ → ℝ) (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) :
    conjOp J (cfc f A) = cfc f (conjOp J A) := by
  let e := conjOpStarAlgEquiv hJ
  have hsp : spectrum ℝ (e A) = spectrum ℝ A := AlgEquiv.spectrum_eq e.toAlgEquiv A
  by_cases hf : ContinuousOn f (spectrum ℝ A)
  · exact e.toStarAlgHom.map_cfc f A hf (continuous_conjOpStarAlgEquiv hJ) hA
      (conjOp_isSelfAdjoint hJ hA)
  · rw [cfc_apply_of_not_continuousOn A hf,
      cfc_apply_of_not_continuousOn (conjOp J A) (hsp.symm ▸ hf), conjOp_zero]

/-- Conjugation commutes with the positive operator square root: `J √A J = √(J A J)`. -/
theorem conjOp_sqrt (hJ : IsConjugation J) {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    conjOp J (CFC.sqrt A) = CFC.sqrt (conjOp J A) :=
  (CFC.sqrt_unique (by rw [← hJ.conjOp_mul, CFC.sqrt_mul_sqrt_self A hA])
    (conjOp_isPositive hJ (CFC.sqrt_nonneg A))).symm

/-- Conjugation preserves the Hilbert–Schmidt ideal. -/
theorem conjOp_isHilbertSchmidt (hJ : IsConjugation J) {A : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) : (conjOp J A).IsHilbertSchmidt := by
  obtain ⟨w, b, hb, -⟩ := exists_hilbertBasis_fixed_of_isConjugation hJ
  rw [isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b, hilbertSchmidtEnergy_conjOp_eq A b hb]
  exact hA.hilbertSchmidtEnergy_ne_top b

/-- Conjugation preserves the Hilbert–Schmidt norm. -/
@[simp] theorem hilbertSchmidtNorm_conjOp (hJ : IsConjugation J) (A : H →L[ℂ] H) :
    (conjOp J A).hilbertSchmidtNorm = A.hilbertSchmidtNorm := by
  obtain ⟨w, b, hb, -⟩ := exists_hilbertBasis_fixed_of_isConjugation hJ
  rw [hilbertSchmidtNorm_eq_sqrt _ b, hilbertSchmidtNorm_eq_sqrt _ b,
    hilbertSchmidtEnergy_conjOp_eq A b hb]

/-- Conjugation preserves the trace-class ideal. -/
theorem conjOp_mem_traceClass (hJ : IsConjugation J) {T : H →L[ℂ] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    conjOp J T ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  obtain ⟨S₁, S₂, hS₁, hS₂, rfl, -, -, -⟩ :=
    exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hT
  rw [conjOp_comp hJ, ← conjOp_adjoint hJ]
  exact (conjOp_isHilbertSchmidt hJ hS₂).adjoint.comp_mem_traceClass
    (conjOp_isHilbertSchmidt hJ hS₁)

/-- For every trace-class operator `T`, conjugating by `J` conjugates its canonical operator
trace: `tr(J T J) = conj (tr T)`. -/
theorem operatorTrace_conjOp (hJ : IsConjugation J) {T : H →L[ℂ] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    (conjOp J T).operatorTrace = starRingEnd ℂ T.operatorTrace := by
  obtain ⟨w, b, hb, -⟩ := exists_hilbertBasis_fixed_of_isConjugation hJ
  rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass (conjOp_mem_traceClass hJ hT) b,
    ← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hT b, ← RCLike.star_def, tsum_star]
  refine tsum_congr fun i ↦ ?_
  calc ⟪b i, conjOp J T (b i)⟫_ℂ = ⟪J (b i), J (T (b i))⟫_ℂ := by simp only [conjOp_apply, hb i]
    _ = ⟪T (b i), b i⟫_ℂ := inner_conjLinearIsometryEquiv J (b i) (T (b i))
    _ = star ⟪b i, T (b i)⟫_ℂ := by rw [RCLike.star_def, inner_conj_symm]

/-- **General real-linear continuous functional calculus intertwining.** If `A, B : H →L[ℂ] H` are
self-adjoint and a continuous `ℝ`-linear map `T : H →L[ℝ] H` satisfies `B (T x) = T (A x)` for all
`x`, then `cfc f B (T x) = T (cfc f A x)` for every `f : ℝ → ℝ` continuous on
`spectrum ℝ A ∪ spectrum ℝ B`. -/
theorem cfc_intertwine_of_intertwine {A B : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (T : H →L[ℝ] H) (hT : ∀ x, B (T x) = T (A x))
    (f : ℝ → ℝ) (hf : ContinuousOn f (spectrum ℝ A ∪ spectrum ℝ B)) (x : H) :
    cfc f B (T x) = T (cfc f A x) := by
  let K : Set ℝ := spectrum ℝ A ∪ spectrum ℝ B
  have : CompactSpace K := isCompact_iff_compactSpace.mp <|
    (isCompact_iff_compactSpace.mpr (ContinuousFunctionalCalculus.compactSpace_spectrum A)).union
      (isCompact_iff_compactSpace.mpr (ContinuousFunctionalCalculus.compactSpace_spectrum B))
  have hAK : spectrum ℝ A ⊆ K := Set.subset_union_left
  have hBK : spectrum ℝ B ⊆ K := Set.subset_union_right
  have hhom : ∀ g : C(K, ℝ), ∀ y : H,
      cfcHomSuperset hB hBK g (T y) = T (cfcHomSuperset hA hAK g y) := by
    intro g; induction g using ContinuousMap.induction_on_of_compact with
    | const r =>
      intro y
      have hc (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) (hXK : spectrum ℝ X ⊆ K) :
          cfcHomSuperset hX hXK (ContinuousMap.const K r) = algebraMap ℝ (H →L[ℂ] H) r :=
        AlgHomClass.commutes (cfcHomSuperset hX hXK) r
      rw [hc B hB hBK, hc A hA hAK, Algebra.algebraMap_eq_smul_one, smul_apply, smul_apply,
        one_def, id_apply, id_apply, T.map_smul]
    | id => intro y; rw [cfcHomSuperset_id hB hBK, cfcHomSuperset_id hA hAK]; exact hT y
    | star_id =>
      intro y
      rw [map_star, map_star, cfcHomSuperset_id hB hBK, cfcHomSuperset_id hA hAK,
        hB.star_eq, hA.star_eq]; exact hT y
    | add _ _ ih₁ ih₂ =>
      intro y; rw [map_add, map_add, add_apply, add_apply, T.map_add, ih₁ y, ih₂ y]
    | mul _ _ ih₁ ih₂ =>
      intro y; rw [map_mul, map_mul, mul_def, mul_def, comp_apply, comp_apply, ih₂ y, ih₁ _]
    | frequently g hfreq =>
      have hclosed : IsClosed {u : C(K, ℝ) |
          ∀ y, cfcHomSuperset hB hBK u (T y) = T (cfcHomSuperset hA hAK u y)} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun y ↦ isClosed_eq
          ((ContinuousLinearMap.apply ℂ H (T y)).continuous.comp
            (cfcHomSuperset_continuous hB hBK))
          (T.continuous.comp ((ContinuousLinearMap.apply ℂ H y).continuous.comp
            (cfcHomSuperset_continuous hA hAK)))
      have hmem : g ∈ closure {u : C(K, ℝ) |
          ∀ y, cfcHomSuperset hB hBK u (T y) = T (cfcHomSuperset hA hAK u y)} :=
        mem_closure_of_frequently_of_tendsto hfreq tendsto_id
      rwa [hclosed.closure_eq] at hmem
  have hA_eq : cfc f A = cfcHomSuperset hA hAK ⟨K.domRestrict f, hf.domRestrict⟩ := by
    rw [cfc_apply f A hA (hf.mono hAK), cfcHomSuperset_apply]; rfl
  have hB_eq : cfc f B = cfcHomSuperset hB hBK ⟨K.domRestrict f, hf.domRestrict⟩ := by
    rw [cfc_apply f B hB (hf.mono hBK), cfcHomSuperset_apply]; rfl
  rw [hA_eq, hB_eq]; exact hhom ⟨K.domRestrict f, hf.domRestrict⟩ x

private theorem sqrt_intertwine_of_intertwine {A B : H →L[ℂ] H}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (T : H →L[ℝ] H) (hT : ∀ x, B (T x) = T (A x)) (x : H) :
    CFC.sqrt B (T x) = T (CFC.sqrt A x) := by
  rw [CFC.sqrt_eq_real_sqrt A hA, CFC.sqrt_eq_real_sqrt B hB,
    cfcₙ_eq_cfc (f := Real.sqrt), cfcₙ_eq_cfc (f := Real.sqrt)]
  exact cfc_intertwine_of_intertwine (nonneg_iff_isPositive.mp hA).isSelfAdjoint
    (nonneg_iff_isPositive.mp hB).isSelfAdjoint T hT Real.sqrt Real.continuous_sqrt.continuousOn x

end ConjOpComplete

/-! ### 2. Symplectic Bogoliubov generator matrices and polar factorization -/

/-- A bosonic **Bogoliubov generator matrix** relative to an antiunitary conjugation
`J : H ≃ₗᵢ⋆[ℂ] H` (`hJ : IsConjugation J`) consists of bounded operators `U, V : H →L[ℂ] H`
with `V` Hilbert–Schmidt (the Shale–Stinespring condition) satisfying the canonical symplectic
relations ensuring that `[[U, J V J], [V, J U J]]` preserves `diag(1, -1)`. -/
@[ext]
structure BogoliubovMap {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : PaperLib.InnerProductSpace.IsConjugation J) where
  /-- The linear (particle-preserving) block `U`. -/
  U : H →L[ℂ] H
  /-- The antilinear (pair-creating) block `V`. -/
  V : H →L[ℂ] H
  /-- Shale–Stinespring condition: `V` is Hilbert–Schmidt. -/
  isHilbertSchmidt_V : V.IsHilbertSchmidt
  /-- Left diagonal symplectic relation `U† U - V† V = 1`. -/
  adjoint_U_comp_U_sub : U† ∘L U - V† ∘L V = 1
  /-- Left off-diagonal symplectic relation `U† (J V J) = V† (J U J)`. -/
  adjoint_U_comp_conj_V :
    U† ∘L PaperLib.InnerProductSpace.conjOp J V = V† ∘L PaperLib.InnerProductSpace.conjOp J U
  /-- Right diagonal symplectic relation `U U† - J (V V†) J = 1`. -/
  U_comp_adjoint_U_sub : U ∘L U† - PaperLib.InnerProductSpace.conjOp J (V ∘L V†) = 1
  /-- Right off-diagonal symplectic relation `U V† = J (V U†) J`. -/
  U_comp_adjoint_V : U ∘L V† = PaperLib.InnerProductSpace.conjOp J (V ∘L U†)

namespace BogoliubovMap

section BasicAPI

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}

private theorem nonneg_Vstar_V (B : BogoliubovMap J hJ) : 0 ≤ B.V† ∘L B.V :=
  nonneg_iff_isPositive.mpr B.V.isPositive_adjoint_comp_self

private theorem nonneg_V_Vstar (B : BogoliubovMap J hJ) : 0 ≤ B.V ∘L B.V† := by
  have h := B.V†.isPositive_adjoint_comp_self; rw [adjoint_adjoint] at h
  exact nonneg_iff_isPositive.mpr h

/-- The `2 × 2` symplectic block operator `[[U, J V J], [V, J U J]]` on `WithLp 2 (H × H)`. -/
def toBlockOp (B : BogoliubovMap J hJ) : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
  ContinuousLinearMap.blockOp B.U (conjOp J B.V) B.V (conjOp J B.U)

/-- Definitional formula for `BogoliubovMap.toBlockOp`. -/
theorem toBlockOp_def (B : BogoliubovMap J hJ) :
    B.toBlockOp = ContinuousLinearMap.blockOp B.U (conjOp J B.V) B.V (conjOp J B.U) := by rfl

/-- Pointwise evaluation of `BogoliubovMap.toBlockOp`. -/
@[simp] theorem toBlockOp_apply (B : BogoliubovMap J hJ) (x : WithLp 2 (H × H)) :
    B.toBlockOp x =
      WithLp.toLp 2 (B.U x.fst + conjOp J B.V x.snd, B.V x.fst + conjOp J B.U x.snd) := by rfl

/-- `BogoliubovMap.toBlockOp` is injective. -/
theorem toBlockOp_injective : Function.Injective (toBlockOp (J := J) (hJ := hJ)) := by
  intro B₁ B₂ h; rw [toBlockOp_def, toBlockOp_def, blockOp_eq_iff] at h
  exact BogoliubovMap.ext h.1 h.2.2.1

/-- Left symplectic form preservation: `M† diag(1, -1) M = diag(1, -1)`. -/
theorem toBlockOp_symplectic_left (B : BogoliubovMap J hJ) :
    B.toBlockOp† ∘L blockOp (1 : H →L[ℂ] H) 0 0 (-1) ∘L B.toBlockOp =
      blockOp (1 : H →L[ℂ] H) 0 0 (-1) := by
  rw [toBlockOp_def, adjoint_blockOp, blockOp_comp_blockOp, blockOp_comp_blockOp, blockOp_eq_iff]
  have h11 : B.U† ∘L B.U + (-B.V†) ∘L B.V = 1 := by
    simpa [sub_eq_add_neg] using B.adjoint_U_comp_U_sub
  have h12 : B.U† ∘L conjOp J B.V + (-B.V†) ∘L conjOp J B.U = 0 := by
    simp [B.adjoint_U_comp_conj_V]
  have h21 : (conjOp J B.V)† ∘L B.U + (-(conjOp J B.U)†) ∘L B.V = 0 := by
    simpa [conjOp_add, conjOp_neg, conjOp_zero, conjOp_comp hJ, conjOp_conjOp hJ,
      conjOp_adjoint hJ, neg_comp, add_comm] using congrArg (fun X ↦ -conjOp J X) h12
  have h22 : (conjOp J B.V)† ∘L conjOp J B.V + (-(conjOp J B.U)†) ∘L conjOp J B.U = -1 := by
    simpa [conjOp_add, conjOp_neg, hJ.conjOp_one, conjOp_comp hJ, conjOp_adjoint hJ,
      neg_comp, add_comm] using congrArg (fun X ↦ -conjOp J X) h11
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simpa [one_def, neg_comp, comp_neg] using ‹_›

/-- Right symplectic form preservation: `M diag(1, -1) M† = diag(1, -1)`. -/
theorem toBlockOp_symplectic_right (B : BogoliubovMap J hJ) :
    B.toBlockOp ∘L blockOp (1 : H →L[ℂ] H) 0 0 (-1) ∘L B.toBlockOp† =
      blockOp (1 : H →L[ℂ] H) 0 0 (-1) := by
  rw [toBlockOp_def, adjoint_blockOp, blockOp_comp_blockOp, blockOp_comp_blockOp, blockOp_eq_iff]
  have h11 : B.U ∘L B.U† + (-conjOp J B.V) ∘L (conjOp J B.V)† = 1 := by
    rw [neg_comp, conjOp_adjoint hJ, ← conjOp_comp hJ, ← sub_eq_add_neg]
    exact B.U_comp_adjoint_U_sub
  have h12 : B.U ∘L B.V† + (-conjOp J B.V) ∘L (conjOp J B.U)† = 0 := by
    rw [neg_comp, conjOp_adjoint hJ, ← conjOp_comp hJ, B.U_comp_adjoint_V, add_neg_cancel]
  have h21 : B.V ∘L B.U† + (-conjOp J B.U) ∘L (conjOp J B.V)† = 0 := by
    simpa [conjOp_add, conjOp_neg, conjOp_zero, conjOp_comp hJ, conjOp_conjOp hJ,
      conjOp_adjoint hJ, neg_comp, add_comm] using congrArg (fun X ↦ -conjOp J X) h12
  have h22 : B.V ∘L B.V† + (-conjOp J B.U) ∘L (conjOp J B.U)† = -1 := by
    simpa [conjOp_add, conjOp_neg, hJ.conjOp_one, conjOp_comp hJ, conjOp_conjOp hJ,
      conjOp_adjoint hJ, neg_comp, add_comm] using congrArg (fun X ↦ -conjOp J X) h11
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simpa [one_def, neg_comp, comp_neg] using ‹_›

/-- `U† U = 1 + V† V`. -/
theorem adjoint_U_comp_U_eq (B : BogoliubovMap J hJ) : B.U† ∘L B.U = 1 + B.V† ∘L B.V :=
  sub_eq_iff_eq_add.mp B.adjoint_U_comp_U_sub

/-- `U U† = 1 + J (V V†) J`. -/
theorem U_comp_adjoint_U_eq (B : BogoliubovMap J hJ) :
    B.U ∘L B.U† = 1 + conjOp J (B.V ∘L B.V†) :=
  sub_eq_iff_eq_add.mp B.U_comp_adjoint_U_sub

/-- Pointwise left off-diagonal identity: `U† (J (V x)) = V† (J (U x))`. -/
theorem adjoint_U_comp_J_V_apply (B : BogoliubovMap J hJ) (x : H) :
    (B.U†) (J (B.V x)) = (B.V†) (J (B.U x)) := by
  simpa [comp_apply, conjOp_apply, hJ.apply_apply] using
    congrArg (fun T : H →L[ℂ] H ↦ T (J x)) B.adjoint_U_comp_conj_V

/-- Pointwise right off-diagonal identity: `V (U† x) = J (U (V† (J x)))`. -/
theorem V_comp_adjoint_U_apply (B : BogoliubovMap J hJ) (x : H) :
    B.V ((B.U†) x) = J (B.U ((B.V†) (J x))) := by
  simpa [comp_apply, conjOp_apply, hJ.apply_apply] using
    (congrArg (fun T : H →L[ℂ] H ↦ J (T (J x))) B.U_comp_adjoint_V).symm

/-- The particle-preserving block `U` of every Bogoliubov map is boundedly invertible. -/
theorem isUnit_U (B : BogoliubovMap J hJ) : IsUnit B.U := by
  obtain ⟨uL, huL⟩ := (B.adjoint_U_comp_U_eq ▸
    isStrictlyPositive_one.add_nonneg B.nonneg_Vstar_V).isUnit
  obtain ⟨uR, huR⟩ := (B.U_comp_adjoint_U_eq ▸
    isStrictlyPositive_one.add_nonneg (conjOp_isPositive hJ B.nonneg_V_Vstar)).isUnit
  rw [← mul_def] at huL huR
  let L : H →L[ℂ] H := (↑uL⁻¹ : H →L[ℂ] H) * B.U†
  let R : H →L[ℂ] H := B.U† * (↑uR⁻¹ : H →L[ℂ] H)
  have hLU : L * B.U = 1 := by dsimp only [L]; rw [mul_assoc, ← huL, uL.inv_mul]
  have hUR : B.U * R = 1 := by dsimp only [R]; rw [← mul_assoc, ← huR, uR.mul_inv]
  have hLR : L = R := by rw [← mul_one L, ← hUR, ← mul_assoc, hLU, one_mul]
  exact isUnit_iff_exists.mpr ⟨L, hLR ▸ hUR, hLU⟩

/-- The unitary polar factor `W_U : H ≃ₗᵢ[ℂ] H` of `B.U`, satisfying
`B.U = W_U ∘ √(1 + V† V)`. -/
def polarUnitaryU (B : BogoliubovMap J hJ) : H ≃ₗᵢ[ℂ] H :=
  have hu := B.isUnit_U
  have hleft : B.U.polarFactor† ∘L B.U.polarFactor = 1 := by
    obtain ⟨u, hu'⟩ := hu
    obtain ⟨m, hm⟩ := (B.U.isStrictlyPositive_modulus_of_isInvertible
      ⟨ContinuousLinearEquiv.unitsEquiv ℂ H u, hu' ▸ rfl⟩).isUnit
    have h1 : (B.U.polarFactor† * B.U.polarFactor) * B.U.modulus = 1 * B.U.modulus := by
      rw [mul_assoc, mul_def B.U.polarFactor, B.U.polarFactor_comp_modulus, mul_def,
        B.U.adjoint_polarFactor_comp, one_mul]
    rw [← mul_def]; simpa [mul_assoc, ← hm] using congrArg (· * (↑m⁻¹ : H →L[ℂ] H)) h1
  have hright : B.U.polarFactor ∘L B.U.polarFactor† = 1 := by
    obtain ⟨u, hu'⟩ := hu
    have h1 : (B.U.polarFactor * B.U.polarFactor†) * B.U = 1 * B.U := by
      rw [mul_assoc, mul_def (B.U.polarFactor†), B.U.adjoint_polarFactor_comp, mul_def,
        B.U.polarFactor_comp_modulus, one_mul]
    rw [← mul_def]; simpa [mul_assoc, ← hu'] using congrArg (· * (↑u⁻¹ : H →L[ℂ] H)) h1
  have hinj : Function.Injective B.U := fun x y hxy ↦ by
    obtain ⟨u, hu'⟩ := hu
    have hinv (z : H) : (↑u⁻¹ : H →L[ℂ] H) (B.U z) = z := by
      have h := congrArg (fun T : H →L[ℂ] H ↦ T z) u.inv_mul
      rwa [hu', mul_def, comp_apply, one_def, id_apply] at h
    rw [← hinv x, ← hinv y, hxy]
  { toLinearMap := B.U.polarFactor.toLinearMap, invFun := B.U.polarFactor†
    left_inv x := congrArg (fun T : H →L[ℂ] H ↦ T x) hleft
    right_inv x := congrArg (fun T : H →L[ℂ] H ↦ T x) hright
    norm_map' := B.U.norm_polarFactor_apply_of_injective hinj }

/-- The underlying bounded operator of `B.polarUnitaryU` is `B.U.polarFactor`. -/
@[simp] theorem polarUnitaryU_toContinuousLinearMap (B : BogoliubovMap J hJ) :
    (B.polarUnitaryU : H →L[ℂ] H) = B.U.polarFactor := by rfl

/-- The underlying bounded operator of `B.polarUnitaryU.symm` is `B.U.polarFactor†`. -/
theorem polarUnitaryU_symm_toContinuousLinearMap (B : BogoliubovMap J hJ) :
    (B.polarUnitaryU.symm : H →L[ℂ] H) = B.U.polarFactor† := by rfl

/-- **Unitary polar factorization of `U`**: `B.U = W_U ∘ √(1 + V† V)`. -/
theorem U_eq_polarUnitaryU_comp_sqrt (B : BogoliubovMap J hJ) :
    B.U = (B.polarUnitaryU : H →L[ℂ] H) ∘L CFC.sqrt (1 + B.V† ∘L B.V) := by
  rw [polarUnitaryU_toContinuousLinearMap, ← B.adjoint_U_comp_U_eq, ← B.U.modulus_eq_sqrt,
    B.U.polarFactor_comp_modulus]

end BasicAPI

/-! ### 3. Group operations and canonical constructors -/

section GroupAndConstructors

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (J : H ≃ₗᵢ⋆[ℂ] H) (hJ : IsConjugation J)

private def ofBlockSymplectic (U V : H →L[ℂ] H) (hV : V.IsHilbertSchmidt)
    (hL : (blockOp U (conjOp J V) V (conjOp J U))† ∘L blockOp (1 : H →L[ℂ] H) 0 0 (-1) ∘L
      blockOp U (conjOp J V) V (conjOp J U) = blockOp (1 : H →L[ℂ] H) 0 0 (-1))
    (hR : blockOp U (conjOp J V) V (conjOp J U) ∘L blockOp (1 : H →L[ℂ] H) 0 0 (-1) ∘L
      (blockOp U (conjOp J V) V (conjOp J U))† = blockOp (1 : H →L[ℂ] H) 0 0 (-1)) :
    BogoliubovMap J hJ where
  U := U; V := V; isHilbertSchmidt_V := hV
  adjoint_U_comp_U_sub := by
    rw [adjoint_blockOp, blockOp_comp_blockOp, blockOp_comp_blockOp, blockOp_eq_iff] at hL
    simpa [one_def, neg_comp, sub_eq_add_neg] using hL.1
  adjoint_U_comp_conj_V := by
    rw [adjoint_blockOp, blockOp_comp_blockOp, blockOp_comp_blockOp, blockOp_eq_iff] at hL
    exact sub_eq_zero.mp (by simpa [one_def, neg_comp, sub_eq_add_neg] using hL.2.1)
  U_comp_adjoint_U_sub := by
    rw [adjoint_blockOp, blockOp_comp_blockOp, blockOp_comp_blockOp, blockOp_eq_iff] at hR
    have h11 : U ∘L U† + -(conjOp J V ∘L (conjOp J V)†) = 1 := by
      simpa [one_def, neg_comp] using hR.1
    rwa [conjOp_adjoint hJ, ← conjOp_comp hJ, ← sub_eq_add_neg] at h11
  U_comp_adjoint_V := by
    rw [adjoint_blockOp, blockOp_comp_blockOp, blockOp_comp_blockOp, blockOp_eq_iff] at hR
    have h12 : U ∘L V† + -(conjOp J V ∘L (conjOp J U)†) = 0 := by
      simpa [one_def, neg_comp] using hR.2.1
    rw [conjOp_adjoint hJ, ← conjOp_comp hJ, ← sub_eq_add_neg] at h12; exact sub_eq_zero.mp h12

/-- The identity Bogoliubov map `(U = 1, V = 0)`. -/
def one : BogoliubovMap J hJ where
  U := 1; V := 0; isHilbertSchmidt_V := isHilbertSchmidt_zero
  adjoint_U_comp_U_sub := by simp [one_def, adjoint_id]
  adjoint_U_comp_conj_V := by simp
  U_comp_adjoint_U_sub := by simp [one_def, adjoint_id]
  U_comp_adjoint_V := by simp

@[simp] theorem one_U : (one J hJ).U = 1 := by rfl

@[simp] theorem one_V : (one J hJ).V = 0 := by rfl

/-- The block operator of `BogoliubovMap.one` is the identity `1`. -/
@[simp] theorem toBlockOp_one : (one J hJ).toBlockOp = 1 := by
  rw [toBlockOp_def, one_U, one_V, conjOp_zero, hJ.conjOp_one, blockOp_one]

variable {J hJ}

omit [CompleteSpace H] in
private theorem sigma_comp_sigma :
    blockOp (1 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (-1 : H →L[ℂ] H) ∘L
      blockOp (1 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (-1 : H →L[ℂ] H) = 1 := by
  simp [blockOp_comp_blockOp, one_def]

private theorem adjoint_sigma :
    (blockOp (1 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (-1 : H →L[ℂ] H))† =
      blockOp (1 : H →L[ℂ] H) (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (-1 : H →L[ℂ] H) := by
  rw [adjoint_blockOp]; simp [one_def, adjoint_id]

/-- The inverse of a Bogoliubov map: `(U, V)⁻¹ = (U†, -J V† J)`. -/
def inv (B : BogoliubovMap J hJ) : BogoliubovMap J hJ :=
  let σ : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) := blockOp 1 0 0 (-1)
  have hσ (X Y : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) (hXY : X ∘L σ ∘L Y = σ) :
      (σ ∘L X ∘L σ) ∘L σ ∘L σ ∘L Y ∘L σ = σ := by
    calc (σ ∘L X ∘L σ) ∘L σ ∘L σ ∘L Y ∘L σ
        = σ ∘L (X ∘L (σ ∘L σ) ∘L (σ ∘L Y)) ∘L σ := by simp only [comp_assoc]
      _ = σ ∘L (X ∘L σ ∘L Y) ∘L σ := by rw [sigma_comp_sigma, one_def, id_comp]
      _ = σ := by rw [hXY, sigma_comp_sigma, one_def, comp_id]
  have hblock :
      blockOp (B.U†) (conjOp J (-conjOp J (B.V†))) (-conjOp J (B.V†)) (conjOp J (B.U†)) =
        σ ∘L B.toBlockOp† ∘L σ := by
    rw [toBlockOp_def, adjoint_blockOp, blockOp_comp_blockOp, blockOp_comp_blockOp]
    simp [conjOp_adjoint hJ, conjOp_neg, conjOp_conjOp hJ, one_def]
  ofBlockSymplectic J hJ (B.U†) (-conjOp J (B.V†))
    (conjOp_isHilbertSchmidt hJ B.isHilbertSchmidt_V.adjoint).neg
    (by
      rw [hblock, adjoint_comp, adjoint_comp, adjoint_sigma, adjoint_adjoint]
      exact hσ B.toBlockOp (B.toBlockOp†) B.toBlockOp_symplectic_right)
    (by
      rw [hblock, adjoint_comp, adjoint_comp, adjoint_sigma, adjoint_adjoint]
      exact hσ (B.toBlockOp†) B.toBlockOp B.toBlockOp_symplectic_left)

@[simp] theorem inv_U (B : BogoliubovMap J hJ) : B.inv.U = B.U† := by rfl

@[simp] theorem inv_V (B : BogoliubovMap J hJ) : B.inv.V = -conjOp J (B.V†) := by rfl

/-- The block operator of `B.inv` is `diag(1, -1) ∘L B.toBlockOp† ∘L diag(1, -1)`. -/
theorem toBlockOp_inv (B : BogoliubovMap J hJ) :
    B.inv.toBlockOp =
      blockOp (1 : H →L[ℂ] H) 0 0 (-1) ∘L B.toBlockOp† ∘L blockOp (1 : H →L[ℂ] H) 0 0 (-1) := by
  rw [toBlockOp_def, inv_U, inv_V, toBlockOp_def, adjoint_blockOp, blockOp_comp_blockOp,
    blockOp_comp_blockOp]; simp [conjOp_adjoint hJ, conjOp_neg, conjOp_conjOp hJ, one_def]

/-- Composition of Bogoliubov maps, matching composition of their `2 × 2` block operators. -/
def comp (B₁ B₂ : BogoliubovMap J hJ) : BogoliubovMap J hJ :=
  let U₃ := B₁.U ∘L B₂.U + conjOp J B₁.V ∘L B₂.V
  let V₃ := B₁.V ∘L B₂.U + conjOp J B₁.U ∘L B₂.V
  have hblock : blockOp U₃ (conjOp J V₃) V₃ (conjOp J U₃) = B₁.toBlockOp ∘L B₂.toBlockOp := by
    rw [toBlockOp_def, toBlockOp_def, blockOp_comp_blockOp, blockOp_eq_iff]
    refine ⟨rfl, ?_, rfl, ?_⟩ <;> simp [U₃, V₃, conjOp_add, conjOp_comp hJ, conjOp_conjOp hJ,
      add_comm]
  ofBlockSymplectic J hJ U₃ V₃
    ((B₁.isHilbertSchmidt_V.comp_right B₂.U).add
      (B₂.isHilbertSchmidt_V.comp_left (conjOp J B₁.U)))
    (by
      rw [hblock, adjoint_comp]
      calc (B₂.toBlockOp† ∘L B₁.toBlockOp†) ∘L blockOp 1 0 0 (-1) ∘L
            (B₁.toBlockOp ∘L B₂.toBlockOp)
          = B₂.toBlockOp† ∘L (B₁.toBlockOp† ∘L blockOp 1 0 0 (-1) ∘L B₁.toBlockOp) ∘L
              B₂.toBlockOp := by simp only [comp_assoc]
        _ = blockOp 1 0 0 (-1) := by
            rw [B₁.toBlockOp_symplectic_left, B₂.toBlockOp_symplectic_left])
    (by
      rw [hblock, adjoint_comp]
      calc (B₁.toBlockOp ∘L B₂.toBlockOp) ∘L blockOp 1 0 0 (-1) ∘L
            (B₂.toBlockOp† ∘L B₁.toBlockOp†)
          = B₁.toBlockOp ∘L (B₂.toBlockOp ∘L blockOp 1 0 0 (-1) ∘L B₂.toBlockOp†) ∘L
              B₁.toBlockOp† := by simp only [comp_assoc]
        _ = blockOp 1 0 0 (-1) := by
            rw [B₂.toBlockOp_symplectic_right, B₁.toBlockOp_symplectic_right])

@[simp] theorem comp_U (B₁ B₂ : BogoliubovMap J hJ) :
    (B₁.comp B₂).U = B₁.U ∘L B₂.U + conjOp J B₁.V ∘L B₂.V := by rfl

@[simp] theorem comp_V (B₁ B₂ : BogoliubovMap J hJ) :
    (B₁.comp B₂).V = B₁.V ∘L B₂.U + conjOp J B₁.U ∘L B₂.V := by rfl

/-- `BogoliubovMap.toBlockOp` is multiplicative under `BogoliubovMap.comp`. -/
@[simp] theorem toBlockOp_comp (B₁ B₂ : BogoliubovMap J hJ) :
    (B₁.comp B₂).toBlockOp = B₁.toBlockOp ∘L B₂.toBlockOp := by
  rw [toBlockOp_def, comp_U, comp_V, toBlockOp_def, toBlockOp_def, blockOp_comp_blockOp,
    blockOp_eq_iff]
  refine ⟨rfl, ?_, rfl, ?_⟩ <;> simp [conjOp_add, conjOp_comp hJ, conjOp_conjOp hJ, add_comm]

/-- Right inverse law: `B ∘ B⁻¹ = 1`. -/
@[simp] theorem comp_inv (B : BogoliubovMap J hJ) : B.comp B.inv = one J hJ := by
  apply toBlockOp_injective; rw [toBlockOp_comp, toBlockOp_inv, toBlockOp_one]
  calc B.toBlockOp ∘L blockOp 1 0 0 (-1) ∘L B.toBlockOp† ∘L blockOp 1 0 0 (-1)
      = (B.toBlockOp ∘L blockOp 1 0 0 (-1) ∘L B.toBlockOp†) ∘L blockOp 1 0 0 (-1) := by
        simp only [comp_assoc]
    _ = 1 := by rw [B.toBlockOp_symplectic_right, sigma_comp_sigma]

/-- Left inverse law: `B⁻¹ ∘ B = 1`. -/
@[simp] theorem inv_comp (B : BogoliubovMap J hJ) : B.inv.comp B = one J hJ := by
  apply toBlockOp_injective; rw [toBlockOp_comp, toBlockOp_inv, toBlockOp_one]
  calc (blockOp 1 0 0 (-1) ∘L B.toBlockOp† ∘L blockOp 1 0 0 (-1)) ∘L B.toBlockOp
      = blockOp 1 0 0 (-1) ∘L (B.toBlockOp† ∘L blockOp 1 0 0 (-1) ∘L B.toBlockOp) := by
        simp only [comp_assoc]
    _ = 1 := by rw [B.toBlockOp_symplectic_left, sigma_comp_sigma]

/-- Associativity of `BogoliubovMap.comp`. -/
theorem comp_assoc (B₁ B₂ B₃ : BogoliubovMap J hJ) :
    (B₁.comp B₂).comp B₃ = B₁.comp (B₂.comp B₃) :=
  toBlockOp_injective (by simp [ContinuousLinearMap.comp_assoc])

/-- Left identity law for `BogoliubovMap.comp`. -/
@[simp] theorem one_comp (B : BogoliubovMap J hJ) : (one J hJ).comp B = B :=
  toBlockOp_injective (by simp [one_def])

/-- Right identity law for `BogoliubovMap.comp`. -/
@[simp] theorem comp_one (B : BogoliubovMap J hJ) : B.comp (one J hJ) = B :=
  toBlockOp_injective (by simp [one_def])

variable (J hJ)

/-- Embedding of a unitary operator `W : H ≃ₗᵢ[ℂ] H` as the gauge Bogoliubov map `(W, 0)`. -/
def ofUnitary (W : H ≃ₗᵢ[ℂ] H) : BogoliubovMap J hJ where
  U := (W : H →L[ℂ] H); V := 0; isHilbertSchmidt_V := isHilbertSchmidt_zero
  adjoint_U_comp_U_sub := by rw [LinearIsometryEquiv.adjoint_eq_symm]; ext x; simp
  adjoint_U_comp_conj_V := by simp
  U_comp_adjoint_U_sub := by rw [LinearIsometryEquiv.adjoint_eq_symm]; ext x; simp
  U_comp_adjoint_V := by simp

@[simp] theorem ofUnitary_U (W : H ≃ₗᵢ[ℂ] H) : (ofUnitary J hJ W).U = (W : H →L[ℂ] H) := by rfl

@[simp] theorem ofUnitary_V (W : H ≃ₗᵢ[ℂ] H) : (ofUnitary J hJ W).V = 0 := by rfl

/-- `ofUnitary` maps the identity unitary to `BogoliubovMap.one`. -/
@[simp] theorem ofUnitary_refl : ofUnitary J hJ (LinearIsometryEquiv.refl ℂ H) = one J hJ := by
  ext x <;> simp

/-- `ofUnitary` is a homomorphism from unitaries into Bogoliubov maps. -/
theorem ofUnitary_trans (W₁ W₂ : H ≃ₗᵢ[ℂ] H) :
    (ofUnitary J hJ W₁).comp (ofUnitary J hJ W₂) = ofUnitary J hJ (W₂.trans W₁) := by
  ext x <;> simp

/-- `ofUnitary` maps inverse unitaries to inverse Bogoliubov maps. -/
theorem ofUnitary_symm (W : H ≃ₗᵢ[ℂ] H) : (ofUnitary J hJ W).inv = ofUnitary J hJ W.symm := by
  ext x <;> simp [LinearIsometryEquiv.adjoint_eq_symm]

private def ofPosCommAux (U V : H →L[ℂ] H) (hV_hs : V.IsHilbertSchmidt) (hV_sa : V† = V)
    (hV_comm : conjOp J V = V) (hU_sa : U† = U) (hU_sq : U ∘L U = 1 + V ∘L V)
    (hU_conj : conjOp J U = U) (hUV_comm : U ∘L V = V ∘L U) : BogoliubovMap J hJ where
  U := U; V := V; isHilbertSchmidt_V := hV_hs
  adjoint_U_comp_U_sub := by rw [hU_sa, hV_sa, hU_sq, add_sub_cancel_right]
  adjoint_U_comp_conj_V := by rw [hU_sa, hV_sa, hV_comm, hU_conj, hUV_comm]
  U_comp_adjoint_U_sub := by
    rw [hU_sa, hV_sa, hU_sq, conjOp_comp hJ, hV_comm, add_sub_cancel_right]
  U_comp_adjoint_V := by rw [hU_sa, hV_sa, conjOp_comp hJ, hV_comm, hU_conj, hUV_comm]

private theorem ofPosComm_nonneg_one_add_sq {V : H →L[ℂ] H} (hV_nn : 0 ≤ V) :
    0 ≤ (1 : H →L[ℂ] H) + V ∘L V := by
  have h := V.isPositive_adjoint_comp_self
  rw [(nonneg_iff_isPositive.mp hV_nn).isSelfAdjoint.adjoint_eq] at h
  exact add_nonneg zero_le_one (nonneg_iff_isPositive.mpr h)

include hJ in
private theorem ofPosComm_conj_sqrt {V : H →L[ℂ] H} (hV_nn : 0 ≤ V) (hV_comm : conjOp J V = V) :
    conjOp J (CFC.sqrt ((1 : H →L[ℂ] H) + V ∘L V)) = CFC.sqrt ((1 : H →L[ℂ] H) + V ∘L V) :=
  (conjOp_sqrt hJ (ofPosComm_nonneg_one_add_sq hV_nn)).trans <|
    congrArg CFC.sqrt (by rw [conjOp_add, hJ.conjOp_one, conjOp_comp hJ, hV_comm])

private theorem ofPosComm_comm_sqrt {V : H →L[ℂ] H} (hV_nn : 0 ≤ V) :
    CFC.sqrt ((1 : H →L[ℂ] H) + V ∘L V) ∘L V = V ∘L CFC.sqrt ((1 : H →L[ℂ] H) + V ∘L V) := by
  have h1 := ofPosComm_nonneg_one_add_sq hV_nn
  ext x; exact sqrt_intertwine_of_intertwine h1 h1 (V.restrictScalars ℝ)
    (fun y ↦ by simp [add_apply, comp_apply]) x

/-- Positive `J`-real squeezing Bogoliubov map: given a positive `J`-real Hilbert–Schmidt
operator `V` (`0 ≤ V`, `conjOp J V = V`), pairs `U = √(1 + V²)` with `V`. -/
def ofPosComm (V : H →L[ℂ] H) (hV_hs : V.IsHilbertSchmidt) (hV_nn : 0 ≤ V)
    (hV_comm : conjOp J V = V) : BogoliubovMap J hJ :=
  ofPosCommAux J hJ (CFC.sqrt ((1 : H →L[ℂ] H) + V ∘L V)) V hV_hs
    (nonneg_iff_isPositive.mp hV_nn).isSelfAdjoint.adjoint_eq hV_comm
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg _)).isSelfAdjoint.adjoint_eq
    (CFC.sqrt_mul_sqrt_self _ (ofPosComm_nonneg_one_add_sq hV_nn))
    (ofPosComm_conj_sqrt J hJ hV_nn hV_comm) (ofPosComm_comm_sqrt hV_nn)

@[simp] theorem ofPosComm_U (V : H →L[ℂ] H) (hV_hs : V.IsHilbertSchmidt) (hV_nn : 0 ≤ V)
    (hV_comm : conjOp J V = V) :
    (ofPosComm J hJ V hV_hs hV_nn hV_comm).U = CFC.sqrt (1 + V ∘L V) := by rfl

@[simp] theorem ofPosComm_V (V : H →L[ℂ] H) (hV_hs : V.IsHilbertSchmidt) (hV_nn : 0 ≤ V)
    (hV_comm : conjOp J V = V) : (ofPosComm J hJ V hV_hs hV_nn hV_comm).V = V := by rfl

private def diagSeq {ι : Type u} (a : ι → ℝ) (ha : ∃ C : ℝ, ∀ i, |a i| ≤ C) : ℓ^∞(ι, ℂ) :=
  ⟨fun i ↦ (a i : ℂ), memℓp_infty <| by
    obtain ⟨C, hC⟩ := ha; exact ⟨C, by rintro _ ⟨i, rfl⟩; simpa [Complex.norm_real] using hC i⟩⟩

private def diagOp {ι : Type u} (b : HilbertBasis ι ℂ H) (a : ι → ℝ)
    (ha : ∃ C : ℝ, ∀ i, |a i| ≤ C) : H →L[ℂ] H :=
  (b.repr.symm : ℓ²(ι, ℂ) →L[ℂ] H) ∘L lp.diagonalCLM (p := 2) (diagSeq a ha) ∘L
    (b.repr : H →L[ℂ] ℓ²(ι, ℂ))

omit [CompleteSpace H] in
private theorem diagOp_apply_basis {ι : Type u} (b : HilbertBasis ι ℂ H) (a : ι → ℝ)
    (ha : ∃ C : ℝ, ∀ i, |a i| ≤ C) (i : ι) : diagOp b a ha (b i) = (a i : ℂ) • b i := by
  classical
  have hs : lp.single (E := fun _ : ι ↦ ℂ) 2 i ((a i : ℂ) * 1) =
      (a i : ℂ) • lp.single (E := fun _ : ι ↦ ℂ) 2 i (1 : ℂ) := by
    rw [← smul_eq_mul, lp.single_smul]
  change b.repr.symm (lp.diagonalCLM (p := 2) (diagSeq a ha) (b.repr (b i))) = (a i : ℂ) • b i
  rw [b.repr_self, lp.diagonalCLM_single]
  change b.repr.symm (lp.single (E := fun _ : ι ↦ ℂ) 2 i ((a i : ℂ) * 1)) = (a i : ℂ) • b i
  rw [hs, map_smul, b.repr_symm_single]

private theorem diagOp_nonneg {ι : Type u} (b : HilbertBasis ι ℂ H) (a : ι → ℝ)
    (ha : ∃ C : ℝ, ∀ i, |a i| ≤ C) (hnn : ∀ i, 0 ≤ a i) : 0 ≤ diagOp b a ha := by
  rw [nonneg_iff_isPositive]
  have hd : (lp.diagonalCLM (p := 2) (diagSeq a ha)).IsPositive :=
    (lp.isPositive_diagonalCLM_iff _).2 fun i ↦ RCLike.ofReal_nonneg.mpr (hnn i)
  have h := hd.conj_adjoint (b.repr.symm : ℓ²(ι, ℂ) →L[ℂ] H)
  rwa [LinearIsometryEquiv.adjoint_eq_symm, LinearIsometryEquiv.symm_symm] at h

omit [CompleteSpace H] in
private theorem diagOp_ext {ι : Type u} (b : HilbertBasis ι ℂ H) {A B : H →L[ℂ] H}
    (h : ∀ i, A (b i) = B (b i)) : A = B := b.ext_inner_apply b fun _ j ↦ by rw [h j]

private theorem sqrt_one_add_apply_of_diag_sq {ι : Type u} (b : HilbertBasis ι ℂ H)
    (s : ι → ℝ) (hs_sum : Summable fun i ↦ s i ^ 2) {T : H →L[ℂ] H}
    (hT : ∀ i, T (b i) = (s i ^ 2 : ℂ) • b i) (i : ι) :
    CFC.sqrt (1 + T) (b i) = (√(1 + s i ^ 2) : ℂ) • b i := by
  have hc_bdd : ∃ C : ℝ, ∀ j, |√(1 + s j ^ 2)| ≤ C :=
    ⟨√(1 + ∑' k, s k ^ 2), fun j ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (add_le_add_right (hs_sum.le_tsum j fun k _ ↦ sq_nonneg (s k)) 1)⟩
  let C := diagOp b (fun j ↦ √(1 + s j ^ 2)) hc_bdd
  have hC_sq : C * C = 1 + T := diagOp_ext b fun j ↦ by
    rw [mul_def, comp_apply, add_apply, one_def, id_apply, hT j]
    dsimp only [C]; rw [diagOp_apply_basis, map_smul, diagOp_apply_basis, smul_smul]
    have hsq : ((√(1 + s j ^ 2) : ℂ) * (√(1 + s j ^ 2) : ℂ)) = (1 : ℂ) + (s j : ℂ) ^ 2 := by
      norm_cast; exact Real.mul_self_sqrt (by positivity)
    rw [hsq, add_smul, one_smul]
  rw [CFC.sqrt_unique hC_sq (diagOp_nonneg b _ hc_bdd fun _ ↦ Real.sqrt_nonneg _)]
  exact diagOp_apply_basis b _ hc_bdd i

/-- Diagonal squeezing Bogoliubov map in a `J`-fixed Hilbert basis `b`:
`U (b i) = √(1 + s i ^ 2) • b i` and `V (b i) = s i • b i`. -/
def ofDiag {ι : Type u} (b : HilbertBasis ι ℂ H) (hb : ∀ i, J (b i) = b i)
    (s : ι → ℝ) (hs_nn : ∀ i, 0 ≤ s i) (hs_sum : Summable fun i ↦ s i ^ 2) :
    BogoliubovMap J hJ :=
  have hs_bdd : ∃ C : ℝ, ∀ i, |s i| ≤ C :=
    ⟨√(∑' j, s j ^ 2), fun i ↦ by
      rw [abs_of_nonneg (hs_nn i), ← Real.sqrt_sq (hs_nn i)]
      exact Real.sqrt_le_sqrt (hs_sum.le_tsum i fun j _ ↦ sq_nonneg (s j))⟩
  let V := diagOp b s hs_bdd
  have hV_hs : V.IsHilbertSchmidt := by
    rw [V.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b,
      V.hilbertSchmidtEnergy_ne_top_iff_summable b]
    exact hs_sum.congr fun i ↦ by
      rw [diagOp_apply_basis, norm_smul, Complex.norm_real, Real.norm_eq_abs, b.orthonormal.1 i,
        mul_one, sq_abs]
  have hV_comm : conjOp J V = V := diagOp_ext b fun i ↦ by
    rw [conjOp_apply, hb i, diagOp_apply_basis, map_smulₛₗ, Complex.conj_ofReal, hb i]
  ofPosComm J hJ V hV_hs (diagOp_nonneg b s hs_bdd hs_nn) hV_comm

/-- Action of `(ofDiag ...).V` on the basis vectors `b i`. -/
@[simp] theorem ofDiag_V_apply {ι : Type u} (b : HilbertBasis ι ℂ H) (hb : ∀ i, J (b i) = b i)
    (s : ι → ℝ) (hs_nn : ∀ i, 0 ≤ s i) (hs_sum : Summable fun i ↦ s i ^ 2) (i : ι) :
    (ofDiag J hJ b hb s hs_nn hs_sum).V (b i) = (s i : ℂ) • b i := by
  simp only [ofDiag, ofPosComm_V]; exact diagOp_apply_basis b s _ i

/-- Action of `(ofDiag ...).U` on the basis vectors `b i`. -/
@[simp] theorem ofDiag_U_apply {ι : Type u} (b : HilbertBasis ι ℂ H) (hb : ∀ i, J (b i) = b i)
    (s : ι → ℝ) (hs_nn : ∀ i, 0 ≤ s i) (hs_sum : Summable fun i ↦ s i ^ 2) (i : ι) :
    (ofDiag J hJ b hb s hs_nn hs_sum).U (b i) = (√(1 + s i ^ 2) : ℂ) • b i := by
  change CFC.sqrt (1 + (ofDiag J hJ b hb s hs_nn hs_sum).V ∘L
      (ofDiag J hJ b hb s hs_nn hs_sum).V) (b i) = _
  exact sqrt_one_add_apply_of_diag_sq b s hs_sum (fun j ↦ by
    rw [comp_apply, ofDiag_V_apply, map_smul, ofDiag_V_apply, smul_smul, sq]) i

end GroupAndConstructors

/-! ### 4. Functional-calculus intertwining identities -/

section Intertwining

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}

/-- Base intertwining identity: `(V V†) (J (U x)) = J (U ((V† V) x))`. -/
theorem comp_V_Vstar_J_U (B : BogoliubovMap J hJ) (x : H) :
    (B.V ∘L B.V†) (J (B.U x)) = J (B.U ((B.V† ∘L B.V) x)) := by
  rw [comp_apply, ← B.adjoint_U_comp_J_V_apply x, B.V_comp_adjoint_U_apply, hJ.apply_apply,
    comp_apply]

/-- Continuous functional calculus intertwining for `J ∘ U`:
`cfc f (V V†) (J (U x)) = J (U (cfc f (V† V) x))`. -/
theorem cfc_V_Vstar_J_U (B : BogoliubovMap J hJ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (spectrum ℝ (B.V† ∘L B.V) ∪ spectrum ℝ (B.V ∘L B.V†))) (x : H) :
    cfc f (B.V ∘L B.V†) (J (B.U x)) = J (B.U (cfc f (B.V† ∘L B.V) x)) :=
  cfc_intertwine_of_intertwine (nonneg_iff_isPositive.mp B.nonneg_Vstar_V).isSelfAdjoint
    (nonneg_iff_isPositive.mp B.nonneg_V_Vstar).isSelfAdjoint
    ((conjToRealCLM J).comp (B.U.restrictScalars ℝ)) B.comp_V_Vstar_J_U f hf x

/-- Continuous functional calculus intertwining for `V`:
`cfc f (V V†) (V x) = V (cfc f (V† V) x)`. -/
theorem cfc_V_Vstar_V (B : BogoliubovMap J hJ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (spectrum ℝ (B.V† ∘L B.V) ∪ spectrum ℝ (B.V ∘L B.V†))) (x : H) :
    cfc f (B.V ∘L B.V†) (B.V x) = B.V (cfc f (B.V† ∘L B.V) x) :=
  cfc_intertwine_of_intertwine (nonneg_iff_isPositive.mp B.nonneg_Vstar_V).isSelfAdjoint
    (nonneg_iff_isPositive.mp B.nonneg_V_Vstar).isSelfAdjoint
    (B.V.restrictScalars ℝ) (fun _ ↦ rfl) f hf x

/-- Shifted intertwining: `(r • 1 + V V†) (J (U x)) = J (U ((r • 1 + V† V) x))`. -/
theorem add_smul_V_Vstar_J_U (B : BogoliubovMap J hJ) (r : ℝ) (x : H) :
    (r • (1 : H →L[ℂ] H) + B.V ∘L B.V†) (J (B.U x)) =
      J (B.U ((r • (1 : H →L[ℂ] H) + B.V† ∘L B.V) x)) := by
  simp only [add_apply, smul_apply, one_def, id_apply, map_add, B.comp_V_Vstar_J_U x]
  change (r : ℂ) • J (B.U x) + _ = J (B.U ((r : ℂ) • x)) + _
  rw [map_smul, map_smulₛₗ, Complex.conj_ofReal]

/-- For `r > 0`, `r • 1 + V† V` is strictly positive, hence invertible. -/
theorem isStrictlyPositive_smul_one_add_Vstar_V (B : BogoliubovMap J hJ) {r : ℝ} (hr : 0 < r) :
    IsStrictlyPositive (r • (1 : H →L[ℂ] H) + B.V† ∘L B.V) :=
  (IsStrictlyPositive.smul hr isStrictlyPositive_one).add_nonneg B.nonneg_Vstar_V

/-- For `r > 0`, `r • 1 + V V†` is strictly positive, hence invertible. -/
theorem isStrictlyPositive_smul_one_add_V_Vstar (B : BogoliubovMap J hJ) {r : ℝ} (hr : 0 < r) :
    IsStrictlyPositive (r • (1 : H →L[ℂ] H) + B.V ∘L B.V†) :=
  (IsStrictlyPositive.smul hr isStrictlyPositive_one).add_nonneg B.nonneg_V_Vstar

/-- For `r > 0`, `r • 1 + V† V` is a unit in `H →L[ℂ] H`. -/
theorem isUnit_smul_one_add_Vstar_V (B : BogoliubovMap J hJ) {r : ℝ} (hr : 0 < r) :
    IsUnit (r • (1 : H →L[ℂ] H) + B.V† ∘L B.V) :=
  (B.isStrictlyPositive_smul_one_add_Vstar_V hr).isUnit

/-- For `r > 0`, `r • 1 + V V†` is a unit in `H →L[ℂ] H`. -/
theorem isUnit_smul_one_add_V_Vstar (B : BogoliubovMap J hJ) {r : ℝ} (hr : 0 < r) :
    IsUnit (r • (1 : H →L[ℂ] H) + B.V ∘L B.V†) :=
  (B.isStrictlyPositive_smul_one_add_V_Vstar hr).isUnit

omit [CompleteSpace H] in
private theorem inv_intertwine_of_intertwine {A C : H →L[ℂ] H} (hA : IsUnit A) (hC : IsUnit C)
    (T : H → H) (hT : ∀ y, C (T y) = T (A y)) (x : H) :
    Ring.inverse C (T x) = T (Ring.inverse A x) := by
  have hmulA : A (Ring.inverse A x) = x := by
    simpa [mul_def, comp_apply, one_def] using
      congrArg (fun M : H →L[ℂ] H ↦ M x) (Ring.mul_inverse_cancel A hA)
  have h2 := congrArg (fun v : H ↦ Ring.inverse C v) (show C (T (Ring.inverse A x)) = T x by
    rw [hT, hmulA])
  have hmulC : Ring.inverse C (C (T (Ring.inverse A x))) = T (Ring.inverse A x) := by
    simpa [mul_def, comp_apply, one_def] using
      congrArg (fun M : H →L[ℂ] H ↦ M (T (Ring.inverse A x))) (Ring.inverse_mul_cancel C hC)
  rw [hmulC] at h2; exact h2.symm

/-- Inverse intertwining (`r > 0`): `(r • 1 + V V†)⁻¹ (J (U x)) = J (U ((r • 1 + V† V)⁻¹ x))`. -/
theorem inv_add_smul_V_Vstar_J_U (B : BogoliubovMap J hJ) {r : ℝ} (hr : 0 < r) (x : H) :
    Ring.inverse (r • (1 : H →L[ℂ] H) + B.V ∘L B.V†) (J (B.U x)) =
      J (B.U (Ring.inverse (r • (1 : H →L[ℂ] H) + B.V† ∘L B.V) x)) :=
  inv_intertwine_of_intertwine (B.isUnit_smul_one_add_Vstar_V hr)
    (B.isUnit_smul_one_add_V_Vstar hr) (fun y ↦ J (B.U y)) (B.add_smul_V_Vstar_J_U r) x

/-- Inverse intertwining for `V` (`r > 0`): `(r • 1 + V V†)⁻¹ (V x) = V ((r • 1 + V† V)⁻¹ x)`. -/
theorem inv_add_smul_V_Vstar_V (B : BogoliubovMap J hJ) {r : ℝ} (hr : 0 < r) (x : H) :
    Ring.inverse (r • (1 : H →L[ℂ] H) + B.V ∘L B.V†) (B.V x) =
      B.V (Ring.inverse (r • (1 : H →L[ℂ] H) + B.V† ∘L B.V) x) :=
  inv_intertwine_of_intertwine (B.isUnit_smul_one_add_Vstar_V hr)
    (B.isUnit_smul_one_add_V_Vstar hr) B.V (fun y ↦ by simp [add_apply, smul_apply, comp_apply]) x

/-- Square-root intertwining (`r ≥ 0`):
`√(r • 1 + V V†) (J (U x)) = J (U (√(r • 1 + V† V) x))`. -/
theorem sqrt_add_smul_V_Vstar_J_U (B : BogoliubovMap J hJ) {r : ℝ} (hr : 0 ≤ r) (x : H) :
    CFC.sqrt (r • (1 : H →L[ℂ] H) + B.V ∘L B.V†) (J (B.U x)) =
      J (B.U (CFC.sqrt (r • (1 : H →L[ℂ] H) + B.V† ∘L B.V) x)) :=
  sqrt_intertwine_of_intertwine (add_nonneg (smul_nonneg hr zero_le_one) B.nonneg_Vstar_V)
    (add_nonneg (smul_nonneg hr zero_le_one) B.nonneg_V_Vstar)
    ((conjToRealCLM J).comp (B.U.restrictScalars ℝ)) (B.add_smul_V_Vstar_J_U r) x

/-- Square-root intertwining for `V` (`r ≥ 0`):
`√(r • 1 + V V†) (V x) = V (√(r • 1 + V† V) x)`. -/
theorem sqrt_add_smul_V_Vstar_V (B : BogoliubovMap J hJ) {r : ℝ} (hr : 0 ≤ r) (x : H) :
    CFC.sqrt (r • (1 : H →L[ℂ] H) + B.V ∘L B.V†) (B.V x) =
      B.V (CFC.sqrt (r • (1 : H →L[ℂ] H) + B.V† ∘L B.V) x) :=
  sqrt_intertwine_of_intertwine (add_nonneg (smul_nonneg hr zero_le_one) B.nonneg_Vstar_V)
    (add_nonneg (smul_nonneg hr zero_le_one) B.nonneg_V_Vstar)
    (B.V.restrictScalars ℝ) (fun y ↦ by simp [add_apply, smul_apply, comp_apply]) x

/-- Inverse square-root intertwining (`r > 0`):
`√((r • 1 + V V†)⁻¹) (J (U x)) = J (U (√((r • 1 + V† V)⁻¹) x))`. -/
theorem sqrt_inv_add_smul_V_Vstar_J_U (B : BogoliubovMap J hJ) {r : ℝ} (hr : 0 < r) (x : H) :
    CFC.sqrt (Ring.inverse (r • (1 : H →L[ℂ] H) + B.V ∘L B.V†)) (J (B.U x)) =
      J (B.U (CFC.sqrt (Ring.inverse (r • (1 : H →L[ℂ] H) + B.V† ∘L B.V)) x)) :=
  sqrt_intertwine_of_intertwine
    (B.isStrictlyPositive_smul_one_add_Vstar_V hr).ringInverse.nonneg
    (B.isStrictlyPositive_smul_one_add_V_Vstar hr).ringInverse.nonneg
    ((conjToRealCLM J).comp (B.U.restrictScalars ℝ)) (B.inv_add_smul_V_Vstar_J_U hr) x

/-- Real-power intertwining (`r > 0`, `s : ℝ`):
`((r • 1 + V V†) ^ s) (J (U x)) = J (U (((r • 1 + V† V) ^ s) x))`. -/
theorem rpow_add_smul_V_Vstar_J_U (B : BogoliubovMap J hJ) {r : ℝ} (hr : 0 < r) (s : ℝ) (x : H) :
    ((r • (1 : H →L[ℂ] H) + B.V ∘L B.V†) ^ s) (J (B.U x)) =
      J (B.U (((r • (1 : H →L[ℂ] H) + B.V† ∘L B.V) ^ s) x)) := by
  have hA_sp := B.isStrictlyPositive_smul_one_add_Vstar_V hr
  have hB_sp := B.isStrictlyPositive_smul_one_add_V_Vstar hr
  rw [CFC.rpow_eq_cfc_real hA_sp.nonneg, CFC.rpow_eq_cfc_real hB_sp.nonneg]
  exact cfc_intertwine_of_intertwine (nonneg_iff_isPositive.mp hA_sp.nonneg).isSelfAdjoint
    (nonneg_iff_isPositive.mp hB_sp.nonneg).isSelfAdjoint
    ((conjToRealCLM J).comp (B.U.restrictScalars ℝ)) (B.add_smul_V_Vstar_J_U r)
    (fun t : ℝ ↦ t ^ s) (continuousOn_id.rpow_const fun _ ht ↦ Or.inl <|
      ht.elim (fun h ↦ (hA_sp.spectrum_pos h).ne') (fun h ↦ (hB_sp.spectrum_pos h).ne')) x

end Intertwining

/-! ### 5. Bloch–Messiah / Autonne–Takagi canonical decomposition -/

section BlochMessiah

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem hilbertBasis_nonempty_equiv {ι κ : Type u}
    (u : HilbertBasis ι ℂ H) (b : HilbertBasis κ ℂ H) : Nonempty (ι ≃ κ) := by
  classical
  have hle : ∀ {α β : Type u} (_ : Infinite α) (f : HilbertBasis α ℂ H)
      (g : HilbertBasis β ℂ H), #β ≤ #α := fun {α β} _ f g ↦ by
    let S : α → Set β := fun i ↦ {k : β | ⟪g k, f i⟫_ℂ ≠ 0}
    have hS_cnt (i : α) : (S i).Countable := by
      have hsum : Summable fun k : β ↦ ‖g.repr (f i) k‖ ^ 2 := by
        simpa using (g.repr (f i)).2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      refine hsum.countable_support.mono fun k hk ↦ ?_
      change ‖g.repr (f i) k‖ ^ 2 ≠ 0
      rw [g.repr_apply_apply]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
    have hcover : (Set.univ : Set β) ⊆ ⋃ i : α, S i := fun k _ ↦ by
      by_contra hnot
      simp only [Set.mem_iUnion, S, Set.mem_ofPred_eq, not_exists, not_not] at hnot
      have hrepr : f.repr (g k) = 0 := by
        ext i; rw [f.repr_apply_apply, ← inner_conj_symm, hnot i, map_zero, lp.coeFn_zero,
          Pi.zero_apply]
      have hgk0 : g k = 0 := f.repr.injective (by simpa using hrepr)
      have hnorm := g.orthonormal.1 k; rw [hgk0, norm_zero] at hnorm; norm_num at hnorm
    calc #β = #(Set.univ : Set β) := Cardinal.mk_univ.symm
      _ ≤ #(⋃ i : α, S i) := Cardinal.mk_le_mk_of_subset hcover
      _ ≤ #α * ⨆ i : α, #(S i) := Cardinal.mk_iUnion_le S
      _ ≤ #α * ℵ₀ := mul_le_mul_right
            (ciSup_le' fun i ↦ Cardinal.mk_le_aleph0_iff.mpr (hS_cnt i)) #α
      _ = #α := Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk α)
  by_cases hι : Finite ι
  · cases nonempty_fintype ι
    have : FiniteDimensional ℂ H := Module.Finite.of_basis u.toOrthonormalBasis.toBasis
    have : Finite κ := b.orthonormal.linearIndependent.finite; cases nonempty_fintype κ
    exact ⟨Fintype.equivOfCardEq <| by
      rw [← Module.finrank_eq_card_basis u.toOrthonormalBasis.toBasis,
        Module.finrank_eq_card_basis b.toOrthonormalBasis.toBasis]⟩
  · have : Infinite ι := not_finite_iff_infinite.mp hι
    have : Infinite κ := by
      by_contra hfin; rw [not_infinite_iff_finite] at hfin; cases nonempty_fintype κ
      have : FiniteDimensional ℂ H := Module.Finite.of_basis b.toOrthonormalBasis.toBasis
      exact hι u.orthonormal.linearIndependent.finite
    exact Cardinal.eq.mp (le_antisymm (hle inferInstance b u) (hle inferInstance u b))

private theorem isCSymmetric_V_of_nonneg_U {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) (hU : 0 ≤ B.U) : IsCSymmetric J B.V := by
  have hU_sa : B.U† = B.U := (nonneg_iff_isPositive.mp hU).isSelfAdjoint.adjoint_eq
  have hU_sq1 : B.U ∘L B.U = 1 + B.V† ∘L B.V := by simpa [hU_sa] using B.adjoint_U_comp_U_eq
  have hU_sq2 : B.U ∘L B.U = 1 + conjOp J (B.V ∘L B.V†) := by
    simpa [hU_sa] using B.U_comp_adjoint_U_eq
  have hVV_conj : conjOp J (B.V† ∘L B.V) = B.V ∘L B.V† := by
    have h2 := congrArg (conjOp J) (add_left_cancel (hU_sq1.symm.trans hU_sq2))
    rwa [conjOp_conjOp hJ] at h2
  have hU_eq_sqrt : B.U = CFC.sqrt (1 + B.V† ∘L B.V) := (CFC.sqrt_unique hU_sq1 hU).symm
  have hconjU : conjOp J B.U = CFC.sqrt (1 + B.V ∘L B.V†) := by
    rw [hU_eq_sqrt, conjOp_sqrt hJ (add_nonneg zero_le_one B.nonneg_Vstar_V), conjOp_add,
      hJ.conjOp_one, hVV_conj]
  have hinter : B.U ∘L B.V† = B.V† ∘L conjOp J B.U := by
    ext x; rw [comp_apply, comp_apply, hconjU, hU_eq_sqrt]
    exact sqrt_intertwine_of_intertwine (add_nonneg zero_le_one B.nonneg_V_Vstar)
      (add_nonneg zero_le_one B.nonneg_Vstar_V) (B.V†.restrictScalars ℝ)
      (fun y ↦ by simp [add_apply, comp_apply]) x
  have hUV : B.U ∘L conjOp J B.V = B.U ∘L B.V† :=
    (by rw [hU_sa] : B.U ∘L conjOp J B.V = B.U† ∘L conjOp J B.V).trans
      (B.adjoint_U_comp_conj_V.trans hinter.symm)
  obtain ⟨u, hu⟩ := B.isUnit_U
  have hVadj : conjOp J B.V = B.V† := by
    have h := congrArg (fun X : H →L[ℂ] H ↦ (↑u⁻¹ : H →L[ℂ] H) * X) hUV
    change ((↑u⁻¹ : H →L[ℂ] H) * B.U) * conjOp J B.V = ((↑u⁻¹ : H →L[ℂ] H) * B.U) * B.V† at h
    rwa [← hu, u.inv_mul, one_mul, one_mul] at h
  exact isCSymmetric_iff.mpr fun x ↦ by
    simpa [conjOp_conjOp hJ] using congrArg (fun X : H →L[ℂ] H ↦ conjOp J X x) hVadj

/-- **Bloch–Messiah / Autonne–Takagi canonical decomposition.** Every bosonic Bogoliubov
generator matrix `B : BogoliubovMap J hJ` on a complex Hilbert space `H` factors as
`B = ofUnitary W₁ ∘ ofDiag b hb s ∘ ofUnitary W₂`, where `W₁, W₂ : H ≃ₗᵢ[ℂ] H` are unitaries,
`b : HilbertBasis ι ℂ H` is a pointwise `J`-fixed orthonormal Hilbert basis, and
`s : ι → ℝ` is a nonnegative square-summable family of squeezing parameters. -/
theorem exists_blochMessiah_decomp {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ H) (hb : ∀ i, J (b i) = b i)
      (s : ι → ℝ) (hs_nn : ∀ i, 0 ≤ s i) (hs_sum : Summable fun i ↦ s i ^ 2)
      (W₁ W₂ : H ≃ₗᵢ[ℂ] H),
      B = (BogoliubovMap.ofUnitary J hJ W₁).comp
        ((BogoliubovMap.ofDiag J hJ b hb s hs_nn hs_sum).comp
          (BogoliubovMap.ofUnitary J hJ W₂)) := by
  classical
  -- Step 1: Polar factor `B = ofUnitary W_U ∘ B'` so `B'.U = |B.U| ≥ 0`.
  let W_U : H ≃ₗᵢ[ℂ] H := B.polarUnitaryU
  let B' : BogoliubovMap J hJ := (ofUnitary J hJ W_U.symm).comp B
  have hB_fac : B = (ofUnitary J hJ W_U).comp B' := by
    rw [← comp_assoc, ofUnitary_trans, LinearIsometryEquiv.symm_trans_self, ofUnitary_refl,
      one_comp]
  have hB'_U_nn : 0 ≤ B'.U := by
    have hEq : B'.U = B.U.modulus := by
      simp only [B', W_U, comp_U, ofUnitary_U, ofUnitary_V, conjOp_zero, zero_comp, add_zero,
        polarUnitaryU_symm_toContinuousLinearMap, adjoint_polarFactor_comp]
    exact hEq ▸ B.U.modulus_nonneg
  -- Step 2: `B'.V` is `J`-complex-symmetric.
  have hV_sym : IsCSymmetric J B'.V := isCSymmetric_V_of_nonneg_U B' hB'_U_nn
  have hV_inter (x : H) : B'.V (J x) = J ((B'.V†) x) :=
    (hJ.isCSymmetric_iff_intertwine.mp hV_sym) x
  have hVadj_inter (x : H) : (B'.V†) (J x) = J (B'.V x) := by
    simpa [adjoint_adjoint] using (hJ.isCSymmetric_iff_intertwine.mp (hV_sym.adjoint hJ)) x
  -- Step 3: Compact positive spectral decomposition of `T := B'.V† B'.V`.
  let T : H →L[ℂ] H := B'.V† ∘L B'.V
  have hT_sa : T† = T := (nonneg_iff_isPositive.mp B'.nonneg_Vstar_V).isSelfAdjoint.adjoint_eq
  obtain ⟨κ₀, e₀, ev, -, -, hev_pos, -, hev_eq, -, hT_sum, -, -⟩ :=
    exists_countable_orthonormal_hasSum_rankOne_of_isCompact_nonneg B'.nonneg_Vstar_V
      (isCompactOperator_of_nuclearENorm_ne_top
        (B'.isHilbertSchmidt_V.adjoint.nuclearENorm_comp_lt_top B'.isHilbertSchmidt_V).ne)
  -- Step 4: Build an orthonormal Hilbert basis `u` of `H` with `B'.V (u i) = s i • J (u i)`.
  let Λ : Set ℝ := Set.range ev
  have hΛ_pos (μ : Λ) : 0 < (μ : ℝ) := by obtain ⟨r, hr⟩ := μ.2; exact hr ▸ hev_pos r
  let E : Λ → Submodule ℂ H := fun μ ↦
    LinearMap.ker (T - ((μ : ℝ) : ℂ) • (1 : H →L[ℂ] H)).toLinearMap
  let E₀ : Submodule ℂ H := LinearMap.ker T.toLinearMap
  have hE_mem (μ : Λ) (x : H) : x ∈ E μ ↔ T x = ((μ : ℝ) : ℂ) • x := by
    simp [E, LinearMap.mem_ker, sub_eq_zero]
  have hE_basis (μ : Λ) :
      ∃ (w : Set (E μ)) (bμ : HilbertBasis w ℂ (E μ)),
        ∀ j : w, B'.V (bμ j : H) = (√(μ : ℝ) : ℂ) • J (bμ j : H) := by
    have : CompleteSpace (E μ) :=
      (isClosed_singleton.preimage
        (T - ((μ : ℝ) : ℂ) • (1 : H →L[ℂ] H)).continuous).completeSpace_coe
    have hμ_pos : 0 < (μ : ℝ) := hΛ_pos μ
    have hsq_pos : 0 < √(μ : ℝ) := Real.sqrt_pos.mpr hμ_pos
    let c : ℂ := ((√(μ : ℝ))⁻¹ : ℝ)
    have hmap (x : E μ) : c • J (B'.V (x : H)) ∈ E μ := by
      rw [hE_mem]; have hx : T (x : H) = ((μ : ℝ) : ℂ) • (x : H) := (hE_mem μ x).mp x.2
      have h1 : T (J (B'.V (x : H))) = ((μ : ℝ) : ℂ) • J (B'.V (x : H)) := by
        change (B'.V†) (B'.V (J (B'.V (x : H)))) = _
        rw [hV_inter, show (B'.V†) (B'.V (x : H)) = T (x : H) from rfl, hx,
          map_smulₛₗ, Complex.conj_ofReal, map_smul, hVadj_inter]
      rw [map_smul, h1, smul_comm]
    let Kμ : E μ →ₗ⋆[ℂ] E μ :=
      { toFun x := ⟨c • J (B'.V (x : H)), hmap x⟩
        map_add' x y := Subtype.ext <| by simp [map_add, smul_add]
        map_smul' a x := Subtype.ext <| by
          change c • J (B'.V (a • (x : H))) = (starRingEnd ℂ a) • (c • J (B'.V (x : H)))
          rw [map_smul, map_smulₛₗ, smul_comm] }
    have hKμ_inv : Function.Involutive Kμ := fun x ↦ Subtype.ext <| by
      have hx : T (x : H) = ((μ : ℝ) : ℂ) • (x : H) := (hE_mem μ x).mp x.2
      change c • J (B'.V (c • J (B'.V (x : H)))) = (x : H)
      rw [map_smul, map_smulₛₗ, show (starRingEnd ℂ) c = c from Complex.conj_ofReal _, smul_smul,
        hV_inter, hJ.apply_apply, show (B'.V†) (B'.V (x : H)) = T (x : H) from rfl, hx, smul_smul]
      have hprod : c * c * ((μ : ℝ) : ℂ) = 1 := by
        dsimp only [c]; norm_cast
        rw [← mul_inv, Real.mul_self_sqrt hμ_pos.le, inv_mul_cancel₀ hμ_pos.ne']
      rw [hprod, one_smul]
    have hKμ_norm (x : E μ) : ‖Kμ x‖ = ‖x‖ := by
      have hx : T (x : H) = ((μ : ℝ) : ℂ) • (x : H) := (hE_mem μ x).mp x.2
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      change ‖c • J (B'.V (x : H))‖ ^ 2 = ‖(x : H)‖ ^ 2
      have hVnorm : ‖B'.V (x : H)‖ ^ 2 = (μ : ℝ) * ‖(x : H)‖ ^ 2 := by
        have hre : RCLike.re ⟪B'.V (x : H), B'.V (x : H)⟫_ℂ =
            RCLike.re ⟪(x : H), T (x : H)⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right]; rfl
        rw [inner_self_eq_norm_sq, hx, inner_smul_right, inner_self_eq_norm_sq_to_K,
          RCLike.mul_re] at hre
        simpa [RCLike.ofReal_re, RCLike.ofReal_im, ← Complex.ofReal_pow] using hre
      have hc_norm : ‖c‖ ^ 2 = (μ : ℝ)⁻¹ := by
        dsimp only [c]; rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hsq_pos.le),
          inv_pow, Real.sq_sqrt hμ_pos.le]
      rw [norm_smul, J.norm_map, mul_pow, hVnorm, hc_norm, ← mul_assoc,
        inv_mul_cancel₀ hμ_pos.ne', one_mul]
    obtain ⟨w, bμ, hfix, -⟩ := exists_hilbertBasis_fixed_of_isConjugation
      (isConjugation_conjugationOfInvolutiveIsometry Kμ hKμ_inv hKμ_norm)
    refine ⟨w, bμ, fun j ↦ ?_⟩
    have hj : c • J (B'.V (bμ j : H)) = (bμ j : H) := congrArg Subtype.val (hfix j)
    have hj2 := congrArg (fun v : H ↦ (√(μ : ℝ) : ℂ) • v) hj
    have hmul : (√(μ : ℝ) : ℂ) * c = 1 := by
      dsimp only [c]; norm_cast; exact mul_inv_cancel₀ hsq_pos.ne'
    rw [smul_smul, hmul, one_smul] at hj2
    have hj3 := congrArg J hj2; rwa [hJ.apply_apply, map_smulₛₗ, Complex.conj_ofReal] at hj3
  choose wE bE hbE using hE_basis
  have : CompleteSpace E₀ := (isClosed_singleton.preimage T.continuous).completeSpace_coe
  obtain ⟨w₀, b₀, -⟩ := exists_hilbertBasis ℂ E₀
  let ι : Type u := w₀ ⊕ Σ μ : Λ, wE μ
  let u : ι → H := fun i ↦ match i with | Sum.inl j => (b₀ j : H) | Sum.inr ⟨μ, j⟩ => (bE μ j : H)
  let s : ι → ℝ := fun i ↦ match i with | Sum.inl _ => 0 | Sum.inr ⟨μ, _⟩ => √(μ : ℝ)
  have horth_eig (μ₁ μ₂ : ℝ) (hμ : μ₁ ≠ μ₂) {x y : H}
      (hx : T x = (μ₁ : ℂ) • x) (hy : T y = (μ₂ : ℂ) • y) : ⟪x, y⟫_ℂ = 0 := by
    have h1 : (μ₁ : ℂ) * ⟪x, y⟫_ℂ = (μ₂ : ℂ) * ⟪x, y⟫_ℂ := by
      calc (μ₁ : ℂ) * ⟪x, y⟫_ℂ = ⟪(μ₁ : ℂ) • x, y⟫_ℂ := by
            rw [inner_smul_left, Complex.conj_ofReal]
        _ = ⟪T x, y⟫_ℂ := by rw [hx]
        _ = ⟪x, T y⟫_ℂ := by rw [← ContinuousLinearMap.adjoint_inner_right, hT_sa]
        _ = (μ₂ : ℂ) * ⟪x, y⟫_ℂ := by rw [hy, inner_smul_right]
    exact (mul_eq_mul_right_iff.mp h1).resolve_left (Complex.ofReal_injective.ne hμ)
  have hu_ortho : Orthonormal ℂ u := ⟨fun i ↦ match i with
      | Sum.inl j => b₀.orthonormal.1 j
      | Sum.inr ⟨μ, j⟩ => (bE μ).orthonormal.1 j, by
    rintro (j₁ | ⟨μ₁, j₁⟩) (j₂ | ⟨μ₂, j₂⟩) hne
    · exact b₀.orthonormal.2 fun h ↦ hne (congrArg Sum.inl h)
    · exact horth_eig 0 μ₂ (hΛ_pos μ₂).ne
        (by rw [show T (b₀ j₁ : H) = 0 from (b₀ j₁).2, Complex.ofReal_zero, zero_smul])
        ((hE_mem μ₂ _).mp (bE μ₂ j₂).2)
    · exact horth_eig μ₁ 0 (hΛ_pos μ₁).ne' ((hE_mem μ₁ _).mp (bE μ₁ j₁).2)
        (by rw [show T (b₀ j₂ : H) = 0 from (b₀ j₂).2, Complex.ofReal_zero, zero_smul])
    · by_cases hμ : μ₁ = μ₂
      · subst hμ; exact (bE μ₁).orthonormal.2 fun h ↦ hne (by subst h; rfl)
      · exact horth_eig μ₁ μ₂ (fun h ↦ hμ (Subtype.ext h))
          ((hE_mem μ₁ _).mp (bE μ₁ j₁).2) ((hE_mem μ₂ _).mp (bE μ₂ j₂).2)⟩
  have hu_complete : (Submodule.span ℂ (Set.range u))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    have hinner (i : ι) : ⟪x, u i⟫_ℂ = 0 := by
      rw [← inner_conj_symm, (Submodule.mem_orthogonal _ _).mp hx (u i)
        (Submodule.subset_span ⟨i, rfl⟩), map_zero]
    have hx_ker : x ∈ E₀ := by
      rw [LinearMap.mem_ker]
      have hzero : HasSum (fun _ : κ₀ ↦ (0 : H)) (T x) := by
        refine (hT_sum.mapL (ContinuousLinearMap.apply ℂ H x)).congr_fun fun r ↦ ?_
        let μr : Λ := ⟨ev r, ⟨r, rfl⟩⟩
        have horth_r : ⟪e₀ r, x⟫_ℂ = 0 := by
          rw [← inner_conj_symm, (bE μr).inner_eq_zero_of_forall_inner_eq_zero
            (fun j ↦ hinner (Sum.inr ⟨μr, j⟩)) ((hE_mem μr (e₀ r)).mpr (hev_eq r)), map_zero]
        simp [rankOne_apply, horth_r]
      exact hzero.unique hasSum_zero
    exact inner_self_eq_zero.mp <|
      b₀.inner_eq_zero_of_forall_inner_eq_zero (fun j ↦ hinner (Sum.inl j)) hx_ker
  let uHB : HilbertBasis ι ℂ H := HilbertBasis.mkOfOrthogonalEqBot hu_ortho hu_complete
  have huHB_apply (i : ι) : uHB i = u i := by rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  have hs_nn (i : ι) : 0 ≤ s i := by
    cases i with | inl _ => exact le_rfl | inr _ => exact Real.sqrt_nonneg _
  have hB'V_u (i : ι) : B'.V (uHB i) = (s i : ℂ) • J (uHB i) := by
    rw [huHB_apply]; cases i with
    | inl j =>
      simp only [u, s, Complex.ofReal_zero, zero_smul]
      have hre : RCLike.re ⟪B'.V (b₀ j : H), B'.V (b₀ j : H)⟫_ℂ =
          RCLike.re ⟪(b₀ j : H), T (b₀ j : H)⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right]; rfl
      rw [inner_self_eq_norm_sq, show T (b₀ j : H) = 0 from (b₀ j).2,
        inner_zero_right, map_zero] at hre
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hre)
    | inr p => exact hbE p.1 p.2
  have hs_sum : Summable fun i ↦ s i ^ 2 :=
    (B'.isHilbertSchmidt_V.summable_norm_sq_apply uHB).congr fun i ↦ by
      rw [hB'V_u i, norm_smul, Complex.norm_real, Real.norm_eq_abs, J.norm_map,
        uHB.orthonormal.1 i, mul_one, sq_abs]
  have hT_u (i : ι) : T (uHB i) = (s i ^ 2 : ℂ) • uHB i := by
    rw [huHB_apply]; cases i with
    | inl j => simp [u, s, show T (b₀ j : H) = 0 from (b₀ j).2]
    | inr p =>
      simp only [u, s]; rw [← Complex.ofReal_pow, Real.sq_sqrt (hΛ_pos p.1).le]
      exact (hE_mem p.1 (bE p.1 p.2 : H)).mp (bE p.1 p.2).2
  have hB'U_u (i : ι) : B'.U (uHB i) = (√(1 + s i ^ 2) : ℂ) • uHB i := by
    have hB'U_sq : B'.U * B'.U = 1 + T := by
      have hsa : B'.U† = B'.U := (nonneg_iff_isPositive.mp hB'_U_nn).isSelfAdjoint.adjoint_eq
      calc B'.U * B'.U = B'.U† ∘L B'.U := by rw [mul_def, hsa]
        _ = 1 + T := B'.adjoint_U_comp_U_eq
    rw [← CFC.sqrt_unique hB'U_sq hB'_U_nn]
    exact sqrt_one_add_apply_of_diag_sq uHB s hs_sum hT_u i
  -- Step 5: Match `uHB` with a `J`-fixed Hilbert basis `b` via unitaries `W₁, W₂`.
  obtain ⟨wJ, bJ, hbJ, -⟩ := exists_hilbertBasis_fixed_of_isConjugation hJ
  obtain ⟨e⟩ := hilbertBasis_nonempty_equiv uHB bJ
  let b : HilbertBasis ι ℂ H := HilbertBasis.mk (bJ.orthonormal.comp e e.injective) <| by
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]; exact bJ.dense_span.ge
  have hb_fix (i : ι) : J (b i) = b i := by
    have hbi : b i = bJ (e i) := by rw [HilbertBasis.coe_mk]; rfl
    rw [hbi, hbJ (e i)]
  let W₂ : H ≃ₗᵢ[ℂ] H := uHB.repr.trans b.repr.symm
  let W₁ : H ≃ₗᵢ[ℂ] H := W₂.symm.trans W_U
  have hW₂_u (i : ι) : W₂ (uHB i) = b i := by
    rw [LinearIsometryEquiv.trans_apply, uHB.repr_self, b.repr_symm_single]
  have hW₁_b (i : ι) : W₁ (b i) = W_U (uHB i) := by
    rw [LinearIsometryEquiv.trans_apply, W₂.symm_apply_eq.mpr (hW₂_u i).symm]
  have hcoe (W : H ≃ₗᵢ[ℂ] H) (x : H) : (W : H →L[ℂ] H) x = W x := rfl
  refine ⟨ι, b, hb_fix, s, hs_nn, hs_sum, W₁, W₂, ?_⟩
  ext : 1
  · refine diagOp_ext uHB fun i ↦ ?_; rw [hB_fac]
    simp only [comp_U, ofUnitary_U, ofUnitary_V, conjOp_zero, zero_comp, comp_zero, add_zero,
      comp_apply, hcoe, hW₂_u i, ofDiag_U_apply, map_smul, hW₁_b i, hB'U_u i]
  · refine diagOp_ext uHB fun i ↦ ?_; rw [hB_fac]
    simp only [comp_V, comp_U, ofUnitary_U, ofUnitary_V, zero_comp, comp_zero, zero_add, add_zero,
      comp_apply, conjOp_apply, hcoe, hW₂_u i, ofDiag_V_apply, map_smulₛₗ, hb_fix i, hW₁_b i,
      hB'V_u i, hJ.apply_apply]

end BlochMessiah

end BogoliubovMap

/-! ### 6. Non-vacuity witnesses -/

section Witnesses

/-- Nontrivial Bogoliubov map witness on `ℂ` with `s = 1` and `c = √2`. -/
theorem exists_nontrivial_bogoliubovMap_complex :
    ∃ B : BogoliubovMap complexConjEquiv isConjugation_complexConjEquiv,
      B.U 1 = (√2 : ℂ) ∧ B.V 1 = 1 ∧ B.V ≠ 0 := by
  let B := BogoliubovMap.ofPosComm complexConjEquiv isConjugation_complexConjEquiv
    (1 : ℂ →L[ℂ] ℂ) (isHilbertSchmidt_complex 1) zero_le_one
    isConjugation_complexConjEquiv.conjOp_one
  have hU_eq : B.U = (√2 : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
    rw [BogoliubovMap.ofPosComm_U]
    refine CFC.sqrt_unique ?_ (nonneg_iff_isPositive.mpr <|
      (isPositive_one (𝕜 := ℂ) (E := ℂ)).smul_of_nonneg
        (RCLike.ofReal_nonneg.mpr (Real.sqrt_nonneg 2)))
    ext; simp only [mul_def, add_apply, comp_apply, one_def, id_apply, smul_apply, smul_eq_mul,
      mul_one]; norm_cast; rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  exact ⟨B, by rw [hU_eq]; simp, by simp [B], by
    rw [BogoliubovMap.ofPosComm_V]; exact one_ne_zero⟩

/-- Nontrivial Bogoliubov map witness on `EuclideanSpace ℂ (Fin 2)` with a non-diagonal
pair-creation block `V` (`⟪e₀, V e₁⟫ = 1 ≠ 0`). -/
theorem exists_nontrivial_bogoliubovMap_fin2 :
    let e := EuclideanSpace.basisFun (Fin 2) ℂ
    ∃ B : BogoliubovMap e.conjugation (isConjugation_orthonormalBasis e),
      ⟪e 0, B.V (e 1)⟫_ℂ = 1 ∧ B.V ≠ 0 := by
  intro e; let J := e.conjugation
  have hJ : IsConjugation J := isConjugation_orthonormalBasis e
  let w : EuclideanSpace ℂ (Fin 2) := e 0 + e 1
  have hJw : J w = w := by simp [J, w, map_add, e.conjugation_basis]
  let V : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := rankOne ℂ w w
  have hV_comm : conjOp J V = V := by
    ext x : 1; simp only [conjOp_apply, V, rankOne_apply, map_smulₛₗ, hJw]
    congr 1; rw [inner_conj_symm]
    conv_rhs => rw [← hJw]
    exact (hJ.inner_left w x).symm
  let B := BogoliubovMap.ofPosComm J hJ V (isHilbertSchmidt_of_finiteDimensional V)
    (nonneg_iff_isPositive.mpr (isPositive_rankOne_self w)) hV_comm
  have h01 : ⟪e 0, B.V (e 1)⟫_ℂ = 1 := by
    simp [B, V, w, rankOne_apply, inner_add_right, orthonormal_iff_ite.mp e.orthonormal]
  exact ⟨B, h01, fun h0 ↦ zero_ne_one (by rwa [h0, zero_apply, inner_zero_right] at h01)⟩

end Witnesses

end SymmetricFock
