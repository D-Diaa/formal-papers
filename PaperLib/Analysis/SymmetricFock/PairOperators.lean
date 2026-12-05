/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.BogoliubovMatrix
public import PaperLib.Analysis.SymmetricFock.GeneralizedField

import Mathlib.Analysis.Normed.Lp.lpHolder
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic

/-!
# Admissible Doubled-Space Operators and Bosonic Pair Creation/Annihilation

Foundations for quadratic bosonic operators on `SymmetricFock.SymFock H` over a complex Hilbert
space `H` equipped with an antiunitary operator `J : H ≃ₗᵢ⋆[ℂ] H`:

1. **Antiunitary conjugation, `qMapAdjoint`, and admissible block operators
   (`IsGenSecondQuantAdmissible`)**: operators
   $T = \begin{pmatrix} T_{11} & T_{12} \\ T_{21} & T_{22} \end{pmatrix}$ on $H \oplus_2 H$ with
   $T_{12}, T_{21}$ Hilbert–Schmidt and $T_{22}$ trace class, closed under linear combinations,
   adjoints, rank-one operators, trace-class operators, and Bogoliubov conjugation.
2. **Pair creation and annihilation (`pairCreateOp`, `pairAnnihilOp`)**: basis-independent sector
   and Fock-space operators for Hilbert–Schmidt kernels $K$, sharp
   $\sqrt{(n+1)(n+2)}\|K\|_{\mathrm{HS}}$ sector bounds and number-operator relative bounds,
   stability of higher number domains $\mathcal{D}(\mathcal{N}^{k/2})$, coherent-vector matrix
   elements, formal adjointness, linearity, rank-one reduction, and concrete witnesses on `ℂ`.

## Main declarations

* `SymmetricFock.antiConjOp`, `SymmetricFock.qMapAdjoint`, `SymmetricFock.re_inner_qMap_eq`,
  `SymmetricFock.swapConj_toBlockOp`, `SymmetricFock.isHilbertSchmidt_rankOne`
* `SymmetricFock.IsGenSecondQuantAdmissible`,
  `SymmetricFock.isGenSecondQuantAdmissible_blockOp_iff`,
  `SymmetricFock.isGenSecondQuantAdmissible_block11`,
  `SymmetricFock.isGenSecondQuantAdmissible_rankOne`,
  `SymmetricFock.isGenSecondQuantAdmissible_of_mem_traceClass`,
  `SymmetricFock.isGenSecondQuantAdmissible_bogoliubovConj`
* `SymmetricFock.pairAnnihilSector`, `SymmetricFock.pairCreateSector`,
  `SymmetricFock.norm_pairAnnihilSector_le`, `SymmetricFock.norm_pairCreateSector_le`,
  `SymmetricFock.pairAnnihilSector_rankOne`, `SymmetricFock.pairCreateSector_rankOne`
* `SymmetricFock.pairAnnihilOpLinear`, `SymmetricFock.pairAnnihilOp`,
  `SymmetricFock.pairCreateOpLinear`, `SymmetricFock.pairCreateOp`,
  `SymmetricFock.norm_pairAnnihilOp_le`, `SymmetricFock.norm_pairCreateOp_le`,
  `SymmetricFock.pairAnnihilOp_mem_numberOpPowDomain`,
  `SymmetricFock.pairCreateOp_mem_numberOpPowDomain`,
  `SymmetricFock.inner_pairCreateOp_eq_inner_pairAnnihilOp`,
  `SymmetricFock.inner_pairAnnihilOp_eq_inner_pairCreateOp`,
  `SymmetricFock.pairAnnihilOp_expVec`, `SymmetricFock.inner_expVec_pairAnnihilOp_expVec`,
  `SymmetricFock.inner_expVec_pairCreateOp_expVec`,
  `SymmetricFock.pairAnnihilOp_rankOne`, `SymmetricFock.pairCreateOp_rankOne`,
  `SymmetricFock.pairOp_complex_witness`
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter InnerProductSpace Set Submodule Topology
open PaperLib.InnerProductSpace
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace lp TensorProduct Topology

namespace SymmetricFock

open PaperLib.SymmetricFock

universe u

/-! ### 1. Antiunitary Conjugation, `qMapAdjoint`, and Admissible Block Operators -/

section AntiConjAndQMapAdjoint
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Conjugating `A : H →L[ℂ] H` by an antiunitary `J : H ≃ₗᵢ⋆[ℂ] H`: `x ↦ J (A (J.symm x))`. -/
def antiConjOp (J : H ≃ₗᵢ⋆[ℂ] H) (A : H →L[ℂ] H) : H →L[ℂ] H where
  toFun x := J (A (J.symm x))
  map_add' _ _ := by simp
  map_smul' _ _ := by simp only [map_smulₛₗ, RingHomCompTriple.comp_apply, RingHom.id_apply]
  cont := J.continuous.comp (A.continuous.comp J.symm.continuous)

theorem antiConjOp_def (J : H ≃ₗᵢ⋆[ℂ] H) (A : H →L[ℂ] H) (x : H) :
    antiConjOp J A x = J (A (J.symm x)) := by rfl

@[simp, grind =] theorem antiConjOp_apply (J : H ≃ₗᵢ⋆[ℂ] H) (A : H →L[ℂ] H) (x : H) :
    antiConjOp J A x = J (A (J.symm x)) := by rfl

/-- When `J` is an involution (`IsConjugation J`), `antiConjOp J A = conjOp J A`. -/
theorem antiConjOp_eq_conjOp {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J) (A : H →L[ℂ] H) :
    antiConjOp J A = conjOp J A := by ext x; simp [hJ.symm_eq]

@[simp] theorem antiConjOp_zero (J : H ≃ₗᵢ⋆[ℂ] H) : antiConjOp J (0 : H →L[ℂ] H) = 0 := by
  ext x; simp

@[simp] theorem antiConjOp_add (J : H ≃ₗᵢ⋆[ℂ] H) (A B : H →L[ℂ] H) :
    antiConjOp J (A + B) = antiConjOp J A + antiConjOp J B := by ext x; simp

@[simp] theorem antiConjOp_smul (J : H ≃ₗᵢ⋆[ℂ] H) (c : ℂ) (A : H →L[ℂ] H) :
    antiConjOp J (c • A) = starRingEnd ℂ c • antiConjOp J A := by ext x; simp [map_smulₛₗ]

@[simp] theorem norm_antiConjOp (J : H ≃ₗᵢ⋆[ℂ] H) (A : H →L[ℂ] H) : ‖antiConjOp J A‖ = ‖A‖ :=
  le_antisymm
    (opNorm_le_bound _ (norm_nonneg A) fun x ↦ by
      rw [antiConjOp_apply, J.norm_map]; simpa [J.symm.norm_map] using A.le_opNorm (J.symm x))
    (opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      have h := (antiConjOp J A).le_opNorm (J x)
      rwa [antiConjOp_apply, J.symm_apply_apply, J.norm_map, J.norm_map] at h)

@[simp] theorem antiConjOp_adjoint [CompleteSpace H] (J : H ≃ₗᵢ⋆[ℂ] H) (A : H →L[ℂ] H) :
    (antiConjOp J A)† = antiConjOp J (A†) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  simp only [antiConjOp_apply]
  calc ⟪J ((A†) (J.symm x)), y⟫_ℂ = ⟪J ((A†) (J.symm x)), J (J.symm y)⟫_ℂ := by
        rw [J.apply_symm_apply]
    _ = ⟪J.symm y, (A†) (J.symm x)⟫_ℂ := inner_conjLinearIsometryEquiv J _ _
    _ = ⟪A (J.symm y), J.symm x⟫_ℂ := ContinuousLinearMap.adjoint_inner_right A _ _
    _ = ⟪J (J.symm x), J (A (J.symm y))⟫_ℂ := (inner_conjLinearIsometryEquiv J _ _).symm
    _ = ⟪x, J (A (J.symm y))⟫_ℂ := by rw [J.apply_symm_apply]

/-- The real-linear adjoint `q_J^* : (f, g) ↦ f + J g` of the diagonal embedding `qMap J`. -/
def qMapAdjoint (J : H ≃ₗᵢ⋆[ℂ] H) : WithLp 2 (H × H) →ₗ[ℝ] H where
  toFun F := F.fst + J F.snd
  map_add' _ _ := by simp [WithLp.add_fst, WithLp.add_snd]; abel
  map_smul' r F := by
    change ((r : ℂ) • F.fst) + J ((r : ℂ) • F.snd) = (r : ℂ) • (F.fst + J F.snd)
    rw [map_smulₛₗ, Complex.conj_ofReal, smul_add]

theorem qMapAdjoint_def (J : H ≃ₗᵢ⋆[ℂ] H) (F : WithLp 2 (H × H)) :
    qMapAdjoint J F = F.fst + J F.snd := by rfl

@[simp, grind =] theorem qMapAdjoint_apply (J : H ≃ₗᵢ⋆[ℂ] H) (F : WithLp 2 (H × H)) :
    qMapAdjoint J F = F.fst + J F.snd := by rfl

/-- Real inner-product adjointness between `qMap J` and `qMapAdjoint J`. -/
theorem re_inner_qMap_eq {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J) (x : H)
    (F : WithLp 2 (H × H)) : (⟪qMap J x, F⟫_ℂ).re = (⟪x, qMapAdjoint J F⟫_ℂ).re := by
  rw [qMap_apply, qMapAdjoint_apply, WithLp.prod_inner_apply, inner_add_right]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, Complex.add_re]
  rw [hJ.inner_left x F.snd, ← inner_conj_symm x (J F.snd), Complex.conj_re]

theorem qMapAdjoint_qMap {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J) (x : H) :
    qMapAdjoint J (qMap J x) = (2 : ℂ) • x := by
  rw [qMapAdjoint_apply, qMap_apply, WithLp.toLp_fst, WithLp.toLp_snd, hJ.apply_apply, two_smul]

theorem qMap_qMapAdjoint {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J) (F : WithLp 2 (H × H)) :
    qMap J (qMapAdjoint J F) = F + swapConj J F :=
  WithLp.ofLp_injective 2 <| Prod.ext
    (by simp [qMap_apply, qMapAdjoint_apply, swapConj_apply])
    (by simp [qMap_apply, qMapAdjoint_apply, swapConj_apply, hJ.apply_apply, add_comm])

theorem qMap_half_qMapAdjoint_of_swapConj_eq {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : IsConjugation J)
    {F : WithLp 2 (H × H)} (hF : swapConj J F = F) :
    qMap J ((1 / 2 : ℂ) • qMapAdjoint J F) = F := by
  have hhalf : ((1 / 2 : ℂ) • qMapAdjoint J F) = ((1 / 2 : ℝ) • qMapAdjoint J F) := by
    change ((1 / 2 : ℂ) • qMapAdjoint J F) = (((1 / 2 : ℝ) : ℂ) • qMapAdjoint J F)
    push_cast; rfl
  rw [hhalf, (qMap J).map_smul, qMap_qMapAdjoint hJ, hF]
  change (((1 / 2 : ℝ) : ℂ) • (F + F)) = F
  rw [← two_smul ℂ F, smul_smul]; norm_num

/-- Every Bogoliubov block operator commutes with `swapConj J`. -/
theorem swapConj_toBlockOp [CompleteSpace H] {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) (F : WithLp 2 (H × H)) :
    swapConj J (B.toBlockOp F) = B.toBlockOp (swapConj J F) :=
  WithLp.ofLp_injective 2 <| Prod.ext
    (by simp [swapConj_apply, BogoliubovMap.toBlockOp_apply, conjOp_apply, hJ.apply_apply,
      add_comm])
    (by simp [swapConj_apply, BogoliubovMap.toBlockOp_apply, conjOp_apply, hJ.apply_apply,
      add_comm])

theorem qMap_half_qMapAdjoint_toBlockOp_qMap [CompleteSpace H] {J : H ≃ₗᵢ⋆[ℂ] H}
    {hJ : IsConjugation J} (B : BogoliubovMap J hJ) (y : H) :
    qMap J ((1 / 2 : ℂ) • qMapAdjoint J (B.toBlockOp (qMap J y))) = B.toBlockOp (qMap J y) :=
  qMap_half_qMapAdjoint_of_swapConj_eq hJ <| by rw [swapConj_toBlockOp, swapConj_qMap hJ]

private lemma blockEntry12_add (S T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (S + T).blockEntry12 = S.blockEntry12 + T.blockEntry12 := by ext x; simp

private lemma blockEntry21_add (S T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (S + T).blockEntry21 = S.blockEntry21 + T.blockEntry21 := by ext x; simp

private lemma blockEntry22_add (S T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (S + T).blockEntry22 = S.blockEntry22 + T.blockEntry22 := by ext x; simp

private lemma blockEntry12_smul (c : ℂ) (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (c • T).blockEntry12 = c • T.blockEntry12 := by ext x; simp

private lemma blockEntry21_smul (c : ℂ) (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (c • T).blockEntry21 = c • T.blockEntry21 := by ext x; simp

private lemma blockEntry22_smul (c : ℂ) (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (c • T).blockEntry22 = c • T.blockEntry22 := by ext x; simp

private lemma blockEntry12_rankOne (F G : WithLp 2 (H × H)) :
    (rankOne ℂ F G).blockEntry12 = rankOne ℂ F.fst G.snd := by
  ext x; simp [rankOne_apply, WithLp.prod_inner_apply]

private lemma blockEntry21_rankOne (F G : WithLp 2 (H × H)) :
    (rankOne ℂ F G).blockEntry21 = rankOne ℂ F.snd G.fst := by
  ext x; simp [rankOne_apply, WithLp.prod_inner_apply]

private lemma blockEntry22_rankOne (F G : WithLp 2 (H × H)) :
    (rankOne ℂ F G).blockEntry22 = rankOne ℂ F.snd G.snd := by
  ext x; simp [rankOne_apply, WithLp.prod_inner_apply]
end AntiConjAndQMapAdjoint

section Admissible
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isHilbertSchmidt_of_mem_traceClass {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {T : E →L[ℂ] F}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge E F).finiteSubmodule) :
    T.IsHilbertSchmidt := by
  obtain ⟨S₁, S₂, hS₁, _, hfac, -, -, -⟩ :=
    exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hT
  exact hfac ▸ IsHilbertSchmidt.comp_left (S₂†) hS₁

/-- Every rank-one operator `rankOne ℂ v u` between complete complex Hilbert spaces is
Hilbert–Schmidt. -/
theorem isHilbertSchmidt_rankOne {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (v : F) (u : E) : (rankOne ℂ v u).IsHilbertSchmidt :=
  isHilbertSchmidt_of_mem_traceClass (rankOne_mem_traceClass v u)

private lemma adjoint_mem_traceClass {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {T : E →L[ℂ] F}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge E F).finiteSubmodule) :
    T† ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge F E).finiteSubmodule := by
  obtain ⟨S₁, S₂, hS₁, hS₂, hfac, -, -, -⟩ :=
    exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hT
  rw [hfac, adjoint_comp, adjoint_adjoint]; exact hS₁.adjoint.comp_mem_traceClass hS₂

private lemma comp_left_mem_traceClass {E F G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (A : F →L[ℂ] G) {T : E →L[ℂ] F}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge E F).finiteSubmodule) :
    A ∘L T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge E G).finiteSubmodule := by
  obtain ⟨S₁, S₂, hS₁, hS₂, hfac, -, -, -⟩ :=
    exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hT
  rw [hfac, ← comp_assoc]; exact (hS₂.adjoint.comp_left A).comp_mem_traceClass hS₁

private lemma comp_right_mem_traceClass {E F G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {T : F →L[ℂ] G}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge F G).finiteSubmodule)
    (B : E →L[ℂ] F) :
    T ∘L B ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge E G).finiteSubmodule := by
  obtain ⟨S₁, S₂, hS₁, hS₂, hfac, -, -, -⟩ :=
    exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hT
  rw [hfac, comp_assoc]; exact hS₂.adjoint.comp_mem_traceClass (hS₁.comp_right B)

private lemma blockEntry12_adjoint (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (T†).blockEntry12 = T.blockEntry21† := by
  conv_lhs => rw [← blockOp_blockEntries T, adjoint_blockOp, blockEntry12_blockOp]

private lemma blockEntry21_adjoint (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (T†).blockEntry21 = T.blockEntry12† := by
  conv_lhs => rw [← blockOp_blockEntries T, adjoint_blockOp, blockEntry21_blockOp]

private lemma blockEntry22_adjoint (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (T†).blockEntry22 = T.blockEntry22† := by
  conv_lhs => rw [← blockOp_blockEntries T, adjoint_blockOp, blockEntry22_blockOp]

/-- Sharp infinite-dimensional admissibility condition for $\mathrm{d}\Gamma_J[T, y]$ on
$\mathcal{D}(\mathcal{N})$: $T_{12}, T_{21}$ are Hilbert–Schmidt and $T_{22}$ is trace class. -/
structure IsGenSecondQuantAdmissible (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) : Prop where
  /-- The upper-right `(1, 2)` block is Hilbert–Schmidt. -/
  isHilbertSchmidt_blockEntry12 : T.blockEntry12.IsHilbertSchmidt
  /-- The lower-left `(2, 1)` block is Hilbert–Schmidt. -/
  isHilbertSchmidt_blockEntry21 : T.blockEntry21.IsHilbertSchmidt
  /-- The lower-right `(2, 2)` block is trace class. -/
  mem_traceClass_blockEntry22 :
    T.blockEntry22 ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule

theorem isGenSecondQuantAdmissible_blockOp_iff (T₁₁ T₁₂ T₂₁ T₂₂ : H →L[ℂ] H) :
    IsGenSecondQuantAdmissible (blockOp T₁₁ T₁₂ T₂₁ T₂₂) ↔
      T₁₂.IsHilbertSchmidt ∧ T₂₁.IsHilbertSchmidt ∧
        T₂₂ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
  ⟨fun ⟨h12, h21, h22⟩ ↦ ⟨by simpa using h12, by simpa using h21, by simpa using h22⟩,
    fun ⟨h12, h21, h22⟩ ↦ ⟨by simpa using h12, by simpa using h21, by simpa using h22⟩⟩

theorem isGenSecondQuantAdmissible_zero :
    IsGenSecondQuantAdmissible (0 : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) := by
  rw [show (0 : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) = blockOp 0 0 0 0 from
    blockOp_zero.symm]
  exact (isGenSecondQuantAdmissible_blockOp_iff ..).mpr
    ⟨isHilbertSchmidt_zero, isHilbertSchmidt_zero, Submodule.zero_mem _⟩

theorem isGenSecondQuantAdmissible_block11 (A : H →L[ℂ] H) :
    IsGenSecondQuantAdmissible (blockOp A 0 0 0) :=
  (isGenSecondQuantAdmissible_blockOp_iff ..).mpr
    ⟨isHilbertSchmidt_zero, isHilbertSchmidt_zero, Submodule.zero_mem _⟩

theorem isGenSecondQuantAdmissible_rankOne (F G : WithLp 2 (H × H)) :
    IsGenSecondQuantAdmissible (rankOne ℂ F G) :=
  ⟨by rw [blockEntry12_rankOne]; exact isHilbertSchmidt_rankOne F.fst G.snd,
   by rw [blockEntry21_rankOne]; exact isHilbertSchmidt_rankOne F.snd G.fst,
   by rw [blockEntry22_rankOne]; exact rankOne_mem_traceClass F.snd G.snd⟩

theorem isGenSecondQuantAdmissible_of_mem_traceClass
    {T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (WithLp 2 (H × H)) (WithLp 2 (H × H))).finiteSubmodule) :
    IsGenSecondQuantAdmissible T :=
  ⟨isHilbertSchmidt_of_mem_traceClass (comp_left_mem_traceClass _ (comp_right_mem_traceClass hT _)),
   isHilbertSchmidt_of_mem_traceClass (comp_left_mem_traceClass _ (comp_right_mem_traceClass hT _)),
   comp_left_mem_traceClass _ (comp_right_mem_traceClass hT _)⟩

theorem IsGenSecondQuantAdmissible.add {S T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)}
    (hS : IsGenSecondQuantAdmissible S) (hT : IsGenSecondQuantAdmissible T) :
    IsGenSecondQuantAdmissible (S + T) :=
  ⟨by rw [blockEntry12_add]
      exact hS.isHilbertSchmidt_blockEntry12.add hT.isHilbertSchmidt_blockEntry12,
   by rw [blockEntry21_add]
      exact hS.isHilbertSchmidt_blockEntry21.add hT.isHilbertSchmidt_blockEntry21,
   by rw [blockEntry22_add]
      exact Submodule.add_mem _ hS.mem_traceClass_blockEntry22 hT.mem_traceClass_blockEntry22⟩

theorem IsGenSecondQuantAdmissible.smul {T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)}
    (hT : IsGenSecondQuantAdmissible T) (c : ℂ) : IsGenSecondQuantAdmissible (c • T) :=
  ⟨by rw [blockEntry12_smul]; exact hT.isHilbertSchmidt_blockEntry12.smul c,
   by rw [blockEntry21_smul]; exact hT.isHilbertSchmidt_blockEntry21.smul c,
   by rw [blockEntry22_smul]; exact Submodule.smul_mem _ c hT.mem_traceClass_blockEntry22⟩

theorem IsGenSecondQuantAdmissible.neg {T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)}
    (hT : IsGenSecondQuantAdmissible T) : IsGenSecondQuantAdmissible (-T) := by
  rw [← neg_one_smul ℂ T]; exact hT.smul (-1 : ℂ)

theorem IsGenSecondQuantAdmissible.sub {S T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)}
    (hS : IsGenSecondQuantAdmissible S) (hT : IsGenSecondQuantAdmissible T) :
    IsGenSecondQuantAdmissible (S - T) := by rw [sub_eq_add_neg]; exact hS.add hT.neg

theorem IsGenSecondQuantAdmissible.adjoint {T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)}
    (hT : IsGenSecondQuantAdmissible T) : IsGenSecondQuantAdmissible (T†) :=
  ⟨by rw [blockEntry12_adjoint]; exact hT.isHilbertSchmidt_blockEntry21.adjoint,
   by rw [blockEntry21_adjoint]; exact hT.isHilbertSchmidt_blockEntry12.adjoint,
   by rw [blockEntry22_adjoint]; exact adjoint_mem_traceClass hT.mem_traceClass_blockEntry22⟩

/-- Admissibility is preserved under conjugation `T ↦ B.toBlockOp ∘L T ∘L B.toBlockOp†`. -/
theorem isGenSecondQuantAdmissible_bogoliubovConj {J : H ≃ₗᵢ⋆[ℂ] H} {hJ : IsConjugation J}
    (B : BogoliubovMap J hJ) {T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)}
    (hT : IsGenSecondQuantAdmissible T) :
    IsGenSecondQuantAdmissible (B.toBlockOp ∘L T ∘L B.toBlockOp†) := by
  rw [← blockOp_blockEntries T, BogoliubovMap.toBlockOp_def, adjoint_blockOp,
    blockOp_comp_blockOp, blockOp_comp_blockOp, isGenSecondQuantAdmissible_blockOp_iff]
  have hV := B.isHilbertSchmidt_V
  have h12 := hT.isHilbertSchmidt_blockEntry12
  have h21 := hT.isHilbertSchmidt_blockEntry21
  have h22 := hT.mem_traceClass_blockEntry22
  have h22_hs := isHilbertSchmidt_of_mem_traceClass h22
  refine ⟨?_, ?_, ?_⟩
  · exact IsHilbertSchmidt.add
      (IsHilbertSchmidt.comp_left B.U
        (IsHilbertSchmidt.add (hV.adjoint.comp_left T.blockEntry11)
          (h12.comp_right ((conjOp J B.U)†))))
      (IsHilbertSchmidt.comp_left (conjOp J B.V)
        (IsHilbertSchmidt.add (h21.comp_right (B.V†)) (h22_hs.comp_right ((conjOp J B.U)†))))
  · simp_rw [comp_add]
    exact IsHilbertSchmidt.add
      (IsHilbertSchmidt.add ((hV.comp_right T.blockEntry11).comp_right (B.U†))
        ((h12.comp_left B.V).comp_right ((conjOp J B.V)†)))
      (IsHilbertSchmidt.add ((h21.comp_left (conjOp J B.U)).comp_right (B.U†))
        ((h22_hs.comp_left (conjOp J B.U)).comp_right ((conjOp J B.V)†)))
  · simp_rw [comp_add]
    exact Submodule.add_mem _
      (Submodule.add_mem _
        ((hV.comp_right T.blockEntry11).comp_mem_traceClass hV.adjoint)
        (hV.comp_mem_traceClass (h12.comp_right ((conjOp J B.U)†))))
      (Submodule.add_mem _
        ((h21.comp_left (conjOp J B.U)).comp_mem_traceClass hV.adjoint)
        (comp_left_mem_traceClass (conjOp J B.U) (comp_right_mem_traceClass h22 ((conjOp J B.U)†))))
end Admissible

/-! ### 2. Sector and Fock-Space Pair Creation and Pair Annihilation Operators -/

section PairOperators
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def basisTensorMap {ι : Type*} (b : HilbertBasis ι ℂ H) (n : ℕ) :
    H →ₗ[ℂ] TensorPow H n →ₗ[ℂ] ℓ²(ι, TensorPow H n) where
  toFun v :=
    { toFun ψ := ⟨fun i ↦ ⟪b i, v⟫_ℂ • ψ, by
        change Memℓp (fun i ↦ ⟪b i, v⟫_ℂ • ψ) 2
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, mul_pow]
        have hv : Summable fun i ↦ ‖⟪b i, v⟫_ℂ‖ ^ 2 := by
          simpa [b.repr_apply_apply, ENNReal.toReal_ofNat, Real.rpow_two] using
            (lp.memℓp (b.repr v)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        exact hv.mul_right (‖ψ‖ ^ 2)⟩
      map_add' ψ₁ ψ₂ := lp.ext <| funext fun i ↦ by
        rw [lp.coeFn_add, Pi.add_apply]
        exact smul_add ⟪b i, v⟫_ℂ ψ₁ ψ₂
      map_smul' c ψ := lp.ext <| funext fun i ↦ by
        rw [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
        exact smul_comm ⟪b i, v⟫_ℂ c ψ }
  map_add' v₁ v₂ := LinearMap.ext fun ψ ↦ lp.ext <| funext fun i ↦ by
    rw [LinearMap.add_apply, lp.coeFn_add, Pi.add_apply]
    change ⟪b i, v₁ + v₂⟫_ℂ • ψ = ⟪b i, v₁⟫_ℂ • ψ + ⟪b i, v₂⟫_ℂ • ψ
    rw [inner_add_right, add_smul]
  map_smul' c v := LinearMap.ext fun ψ ↦ lp.ext <| funext fun i ↦ by
    rw [LinearMap.smul_apply, RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply]
    change ⟪b i, c • v⟫_ℂ • ψ = c • (⟪b i, v⟫_ℂ • ψ)
    rw [inner_smul_right, mul_smul]

omit [CompleteSpace H] in
private lemma inner_basisTensorLift {ι : Type*} (b : HilbertBasis ι ℂ H) (n : ℕ)
    (x y : H ⊗[ℂ] TensorPow H n) :
    ⟪TensorProduct.lift (basisTensorMap b n) x,
      TensorProduct.lift (basisTensorMap b n) y⟫_ℂ = ⟪x, y⟫_ℂ := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ ih₁ ih₂ => rw [map_add, inner_add_left, inner_add_left, ih₁, ih₂]
  | tmul v₁ ψ₁ =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ ih₁ ih₂ => rw [map_add, inner_add_right, inner_add_right, ih₁, ih₂]
    | tmul v₂ ψ₂ =>
      rw [lp.inner_eq_tsum, TensorProduct.inner_tmul]
      have hterm : (fun i : ι ↦
          ⟪(TensorProduct.lift (basisTensorMap b n) (v₁ ⊗ₜ[ℂ] ψ₁)) i,
            (TensorProduct.lift (basisTensorMap b n) (v₂ ⊗ₜ[ℂ] ψ₂)) i⟫_ℂ) =
          fun i : ι ↦ (⟪v₁, b i⟫_ℂ * ⟪b i, v₂⟫_ℂ) * ⟪ψ₁, ψ₂⟫_ℂ := funext fun i ↦ by
        change ⟪⟪b i, v₁⟫_ℂ • ψ₁, ⟪b i, v₂⟫_ℂ • ψ₂⟫_ℂ = _
        rw [inner_smul_left, inner_smul_right, inner_conj_symm]; ring
      rw [hterm, tsum_mul_right, b.tsum_inner_mul_inner v₁ v₂]

private def contractBasis {ι : Type*} (b : HilbertBasis ι ℂ H) (n : ℕ) :
    TensorPow H (n + 1) →L[ℂ] ℓ²(ι, TensorPow H n) :=
  let iso : H ⊗[ℂ] TensorPow H n →ₗᵢ[ℂ] ℓ²(ι, TensorPow H n) :=
    { toLinearMap := TensorProduct.lift (basisTensorMap b n)
      norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        have hsq (z : ℓ²(ι, TensorPow H n)) : ((‖z‖ ^ 2 : ℝ) : ℂ) = ⟪z, z⟫_ℂ := by
          simp [Complex.ofReal_pow]
        have hsq' (z : H ⊗[ℂ] TensorPow H n) : ((‖z‖ ^ 2 : ℝ) : ℂ) = ⟪z, z⟫_ℂ := by
          simp [Complex.ofReal_pow]
        rw [← Complex.ofReal_inj, hsq, hsq', inner_basisTensorLift] }
  TensorPow.liftSucc n iso.toContinuousLinearMap

omit [CompleteSpace H] in
private lemma norm_contractBasis {ι : Type*} (b : HilbertBasis ι ℂ H) (n : ℕ)
    (x : TensorPow H (n + 1)) : ‖contractBasis b n x‖ = ‖x‖ :=
  (TensorPow.denseRange_succIncl (H := H) n).induction_on x
    (isClosed_eq (contractBasis b n).continuous.norm continuous_norm) fun u ↦ by
      rw [contractBasis, TensorPow.liftSucc_succIncl, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometry.norm_map, LinearIsometry.norm_map]

omit [CompleteSpace H] in
private lemma contractBasis_apply_coord {ι : Type*} (b : HilbertBasis ι ℂ H) (n : ℕ)
    (x : TensorPow H (n + 1)) (i : ι) :
    contractBasis b n x i = TensorPow.contractFirst n (b i) x := by
  have hclm : (lp.evalCLM (E := fun _ : ι ↦ TensorPow H n) ℂ 2 i) ∘L contractBasis b n =
      TensorPow.contractFirst n (b i) := ContinuousLinearMap.ext fun z ↦
    (TensorPow.denseRange_succIncl (H := H) n).induction_on z
      (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | add u₁ u₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | tmul v ψ =>
        change (contractBasis b n (TensorPow.succIncl n (v ⊗ₜ[ℂ] ψ))) i =
          TensorPow.contractFirst n (b i) (TensorPow.succIncl n (v ⊗ₜ[ℂ] ψ))
        rw [contractBasis, TensorPow.liftSucc_succIncl, TensorPow.contractFirst_tmul]; rfl
  exact DFunLike.congr_fun hclm x

omit [CompleteSpace H] in
private lemma memℓp_annihilSector_basis {ι : Type*} (b : HilbertBasis ι ℂ H) (n : ℕ)
    (ψ : SymSector H (n + 1)) : Memℓp (fun i : ι ↦ annihilSector n (b i) ψ) 2 := by
  have h1 := lp.memℓp (contractBasis b n (ψ : TensorPow H (n + 1)))
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at h1 ⊢
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 ⊢
  refine (h1.mul_left ((n : ℝ) + 1)).congr fun i ↦ ?_
  rw [contractBasis_apply_coord, show ‖annihilSector n (b i) ψ‖ =
      ‖((annihilSector n (b i) ψ : SymSector H n) : TensorPow H n)‖ from rfl,
    annihilSector_def, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (by positivity)]

omit [CompleteSpace H] in
private lemma norm_annihilSector_basis {ι : Type*} (b : HilbertBasis ι ℂ H) (n : ℕ)
    (ψ : SymSector H (n + 1)) :
    ‖(⟨fun i : ι ↦ annihilSector n (b i) ψ, memℓp_annihilSector_basis b n ψ⟩ :
      ℓ²(ι, SymSector H n))‖ = Real.sqrt (n + 1 : ℝ) * ‖ψ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    (⟨fun i : ι ↦ annihilSector n (b i) ψ, memℓp_annihilSector_basis b n ψ⟩ :
      ℓ²(ι, SymSector H n))
  have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    (contractBasis b n (ψ : TensorPow H (n + 1)))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  rw [h1, mul_pow, Real.sq_sqrt (by positivity),
    show ‖ψ‖ = ‖(ψ : TensorPow H (n + 1))‖ from rfl, ← norm_contractBasis b n, h2, ← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  change ‖((annihilSector n (b i) ψ : SymSector H n) : TensorPow H n)‖ ^ 2 = _
  rw [annihilSector_def, contractBasis_apply_coord, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]

omit [CompleteSpace H] in
private lemma pairAnnihilTerm_le {ι : Type*} (b : HilbertBasis ι ℂ H) (n : ℕ)
    (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H) (ψ : SymSector H (n + 2)) (i : ι) :
    ‖annihilSector n (J (K (b i))) (annihilSector (n + 1) (b i) ψ)‖ ≤
      Real.sqrt (n + 1 : ℝ) * (‖K (b i)‖ * ‖annihilSector (n + 1) (b i) ψ‖) := by
  calc ‖annihilSector n (J (K (b i))) (annihilSector (n + 1) (b i) ψ)‖
      ≤ ‖annihilSector n (J (K (b i)))‖ * ‖annihilSector (n + 1) (b i) ψ‖ :=
        (annihilSector n _).le_opNorm _
    _ ≤ (Real.sqrt (n + 1 : ℝ) * ‖J (K (b i))‖) * ‖annihilSector (n + 1) (b i) ψ‖ :=
        mul_le_mul_of_nonneg_right (norm_annihilSector_le n _) (norm_nonneg _)
    _ = Real.sqrt (n + 1 : ℝ) * (‖K (b i)‖ * ‖annihilSector (n + 1) (b i) ψ‖) := by
        rw [J.norm_map, mul_assoc]

private lemma pairAnnihilTerm_sum_le {ι : Type*} (b : HilbertBasis ι ℂ H) (n : ℕ)
    (J : H ≃ₗᵢ⋆[ℂ] H) {K : H →L[ℂ] H} (hK : K.IsHilbertSchmidt) (ψ : SymSector H (n + 2)) :
    (Summable fun i : ι ↦ ‖annihilSector n (J (K (b i))) (annihilSector (n + 1) (b i) ψ)‖) ∧
      ‖∑' i : ι, annihilSector n (J (K (b i))) (annihilSector (n + 1) (b i) ψ)‖ ≤
        Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) * K.hilbertSchmidtNorm * ‖ψ‖ := by
  let fK : ℓ²(ι, H) := ⟨fun i ↦ K (b i), hK.memℓp_apply b⟩
  let fψ : ℓ²(ι, SymSector H (n + 1)) :=
    ⟨fun i ↦ annihilSector (n + 1) (b i) ψ, memℓp_annihilSector_basis b (n + 1) ψ⟩
  have hmul : Summable fun i : ι ↦ ‖K (b i)‖ * ‖annihilSector (n + 1) (b i) ψ‖ := by
    simpa [fK, fψ] using lp.summable_mul (p := 2) (q := 2)
      (by simpa using Real.HolderConjugate.two_two) (lp.toNorm fK) (lp.toNorm fψ)
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (pairAnnihilTerm_le b n J K ψ)
    (hmul.mul_left (Real.sqrt (n + 1 : ℝ)))
  refine ⟨hsum, ?_⟩
  have hcs : (∑' i : ι, ‖K (b i)‖ * ‖annihilSector (n + 1) (b i) ψ‖) ≤ ‖fK‖ * ‖fψ‖ := by
    simpa [fK, fψ, lp.norm_toNorm] using lp.tsum_mul_le_mul_norm' (p := 2) (q := 2)
      (by simpa using Real.HolderConjugate.two_two) (lp.toNorm fK) (lp.toNorm fψ)
  have hfK : ‖fK‖ = K.hilbertSchmidtNorm := by
    rw [← b.hilbertSchmidtNorm_columnOperator fK, b.columnOperator_mk _ _]
  have hfψ : ‖fψ‖ = Real.sqrt ((n + 1 : ℕ) + 1 : ℝ) * ‖ψ‖ := norm_annihilSector_basis b (n + 1) ψ
  calc ‖∑' i : ι, annihilSector n (J (K (b i))) (annihilSector (n + 1) (b i) ψ)‖
      ≤ ∑' i : ι, ‖annihilSector n (J (K (b i))) (annihilSector (n + 1) (b i) ψ)‖ :=
        norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' i : ι, Real.sqrt (n + 1 : ℝ) * (‖K (b i)‖ * ‖annihilSector (n + 1) (b i) ψ‖) :=
        Summable.tsum_le_tsum (pairAnnihilTerm_le b n J K ψ) hsum (hmul.mul_left _)
    _ = Real.sqrt (n + 1 : ℝ) * ∑' i : ι, ‖K (b i)‖ * ‖annihilSector (n + 1) (b i) ψ‖ :=
        tsum_mul_left
    _ ≤ Real.sqrt (n + 1 : ℝ) * (‖fK‖ * ‖fψ‖) :=
        mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
    _ = Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) * K.hilbertSchmidtNorm * ‖ψ‖ := by
        rw [hfK, hfψ, Real.sqrt_mul (by positivity)]; push_cast
        rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]; ring

/-- Sector pair-annihilation operator
$\sum_{i,j} \langle e_i, K e_j \rangle a_n(J e_i) a_{n+1}(e_j)$ from `SymSector H (n + 2)` to
`SymSector H n` for a Hilbert–Schmidt kernel `K`. -/
def pairAnnihilSector (n : ℕ) (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H) (hK : K.IsHilbertSchmidt) :
    SymSector H (n + 2) →L[ℂ] SymSector H n :=
  let b := (exists_hilbertBasis ℂ H).choose_spec.choose
  LinearMap.mkContinuous
    { toFun ψ := ∑' i, annihilSector n (J (K (b i))) (annihilSector (n + 1) (b i) ψ)
      map_add' ψ₁ ψ₂ := by
        simp_rw [map_add]
        exact (pairAnnihilTerm_sum_le b n J hK ψ₁).1.of_norm.tsum_add
          (pairAnnihilTerm_sum_le b n J hK ψ₂).1.of_norm
      map_smul' _ _ := by simp_rw [map_smul, RingHom.id_apply, tsum_const_smul''] }
    (Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) * K.hilbertSchmidtNorm)
    (fun ψ ↦ (pairAnnihilTerm_sum_le b n J hK ψ).2)

@[simp, grind =] theorem pairAnnihilSector_symPow (n : ℕ) (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H)
    (hK : K.IsHilbertSchmidt) (u : H) :
    pairAnnihilSector n J K hK (symPow (n + 2) u) =
      ((Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) : ℂ) * ⟪J.symm u, K u⟫_ℂ) • symPow n u := by
  let b := (exists_hilbertBasis ℂ H).choose_spec.choose
  change ∑' i, annihilSector n (J (K (b i))) (annihilSector (n + 1) (b i) (symPow (n + 2) u)) = _
  have hterm : (fun i ↦
      annihilSector n (J (K (b i))) (annihilSector (n + 1) (b i) (symPow (n + 2) u))) =
      fun i ↦ ((Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) : ℂ) *
        (⟪(K†) (J.symm u), b i⟫_ℂ * ⟪b i, u⟫_ℂ)) • symPow n u := funext fun i ↦ by
    rw [annihilSector_symPow (n + 1) (b i) u, map_smul, annihilSector_symPow n (J (K (b i))) u,
      smul_smul]; congr 1
    have hJ : ⟪J (K (b i)), u⟫_ℂ = ⟪(K†) (J.symm u), b i⟫_ℂ := by
      calc ⟪J (K (b i)), u⟫_ℂ = ⟪J (K (b i)), J (J.symm u)⟫_ℂ := by rw [J.apply_symm_apply]
        _ = ⟪J.symm u, K (b i)⟫_ℂ := inner_conjLinearIsometryEquiv J _ _
        _ = ⟪(K†) (J.symm u), b i⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left K _ _).symm
    rw [hJ, Real.sqrt_mul (by positivity)]; push_cast
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]; ring
  have hs := (b.hasSum_inner_mul_inner ((K†) (J.symm u)) u).summable
  rw [hterm, (hs.mul_left _).tsum_smul_const (symPow n u), tsum_mul_left,
    b.tsum_inner_mul_inner ((K†) (J.symm u)) u, ContinuousLinearMap.adjoint_inner_left]

theorem norm_pairAnnihilSector_le (n : ℕ) (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H)
    (hK : K.IsHilbertSchmidt) :
    ‖pairAnnihilSector n J K hK‖ ≤
      Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) * K.hilbertSchmidtNorm :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (Real.sqrt_nonneg _) K.hilbertSchmidtNorm_nonneg)
    (fun ψ ↦ (pairAnnihilTerm_sum_le _ n J hK ψ).2)

@[simp] theorem pairAnnihilSector_zero (n : ℕ) (J : H ≃ₗᵢ⋆[ℂ] H) :
    pairAnnihilSector n J (0 : H →L[ℂ] H) isHilbertSchmidt_zero = 0 :=
  ext_symSector_clm fun _ ↦ by simp

theorem pairAnnihilSector_add (n : ℕ) (J : H ≃ₗᵢ⋆[ℂ] H) {K₁ K₂ : H →L[ℂ] H}
    (h₁ : K₁.IsHilbertSchmidt) (h₂ : K₂.IsHilbertSchmidt) :
    pairAnnihilSector n J (K₁ + K₂) (h₁.add h₂) =
      pairAnnihilSector n J K₁ h₁ + pairAnnihilSector n J K₂ h₂ :=
  ext_symSector_clm fun _ ↦ by simp [mul_add, add_smul]

theorem pairAnnihilSector_smul (n : ℕ) (J : H ≃ₗᵢ⋆[ℂ] H) (c : ℂ) {K : H →L[ℂ] H}
    (hK : K.IsHilbertSchmidt) :
    pairAnnihilSector n J (c • K) (hK.smul c) = c • pairAnnihilSector n J K hK :=
  ext_symSector_clm fun _ ↦ by simp [smul_smul]; ring_nf

theorem pairAnnihilSector_rankOne (n : ℕ) (J : H ≃ₗᵢ⋆[ℂ] H) (a b : H) :
    pairAnnihilSector n J (rankOne ℂ a b) (isHilbertSchmidt_rankOne a b) =
      annihilSector n (J a) ∘L annihilSector (n + 1) b := ext_symSector_clm fun u ↦ by
  rw [pairAnnihilSector_symPow, comp_apply, annihilSector_symPow, map_smul, annihilSector_symPow,
    smul_smul, rankOne_apply, inner_smul_right]
  have hJ : ⟪J.symm u, a⟫_ℂ = ⟪J a, u⟫_ℂ := by
    calc ⟪J.symm u, a⟫_ℂ = ⟪J a, J (J.symm u)⟫_ℂ := (inner_conjLinearIsometryEquiv J _ _).symm
      _ = ⟪J a, u⟫_ℂ := by rw [J.apply_symm_apply]
  rw [hJ, Real.sqrt_mul (by positivity)]; push_cast
  rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]; congr 1; ring

/-- Sector pair-creation operator from `SymSector H n` to `SymSector H (n + 2)`, defined as the
adjoint of `pairAnnihilSector n J K†`. -/
def pairCreateSector (n : ℕ) (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H) (hK : K.IsHilbertSchmidt) :
    SymSector H n →L[ℂ] SymSector H (n + 2) :=
  (pairAnnihilSector n J (K†) hK.adjoint).adjoint

theorem pairCreateSector_def (n : ℕ) (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H) (hK : K.IsHilbertSchmidt) :
    pairCreateSector n J K hK = (pairAnnihilSector n J (K†) hK.adjoint).adjoint := by rfl

@[simp, grind =] theorem pairCreateSector_adjoint (n : ℕ) (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H)
    (hK : K.IsHilbertSchmidt) :
    (pairCreateSector n J K hK).adjoint = pairAnnihilSector n J (K†) hK.adjoint :=
  ContinuousLinearMap.adjoint_adjoint _

@[simp, grind =] theorem pairAnnihilSector_adjoint (n : ℕ) (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H)
    (hK : K.IsHilbertSchmidt) :
    (pairAnnihilSector n J K hK).adjoint = pairCreateSector n J (K†) hK.adjoint := by
  have heq : ∀ {A B : H →L[ℂ] H} (hA : A.IsHilbertSchmidt) (hB : B.IsHilbertSchmidt),
      A = B → pairAnnihilSector n J A hA = pairAnnihilSector n J B hB := by
    rintro _ _ _ _ rfl; rfl
  rw [pairCreateSector_def,
    heq hK.adjoint.adjoint hK (ContinuousLinearMap.adjoint_adjoint K)]

theorem norm_pairCreateSector_le (n : ℕ) (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H)
    (hK : K.IsHilbertSchmidt) :
    ‖pairCreateSector n J K hK‖ ≤
      Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) * K.hilbertSchmidtNorm := by
  rw [pairCreateSector_def, ContinuousLinearMap.adjoint.norm_map, ← K.hilbertSchmidtNorm_adjoint]
  exact norm_pairAnnihilSector_le n J (K†) hK.adjoint

@[simp] theorem pairCreateSector_zero (n : ℕ) (J : H ≃ₗᵢ⋆[ℂ] H) :
    pairCreateSector n J (0 : H →L[ℂ] H) isHilbertSchmidt_zero = 0 := by
  rw [pairCreateSector_def]; have h0 : (0 : H →L[ℂ] H)† = 0 := map_zero _; simp [h0]

theorem pairCreateSector_add (n : ℕ) (J : H ≃ₗᵢ⋆[ℂ] H) {K₁ K₂ : H →L[ℂ] H}
    (h₁ : K₁.IsHilbertSchmidt) (h₂ : K₂.IsHilbertSchmidt) :
    pairCreateSector n J (K₁ + K₂) (h₁.add h₂) =
      pairCreateSector n J K₁ h₁ + pairCreateSector n J K₂ h₂ := by
  rw [pairCreateSector_def, pairCreateSector_def, pairCreateSector_def, ← map_add]
  congr 1; simpa [map_add] using pairAnnihilSector_add n J h₁.adjoint h₂.adjoint

theorem pairCreateSector_smul (n : ℕ) (J : H ≃ₗᵢ⋆[ℂ] H) (c : ℂ) {K : H →L[ℂ] H}
    (hK : K.IsHilbertSchmidt) :
    pairCreateSector n J (c • K) (hK.smul c) = c • pairCreateSector n J K hK := by
  rw [pairCreateSector_def, pairCreateSector_def]
  have h1 : pairAnnihilSector n J ((c • K)†) (hK.smul c).adjoint =
      starRingEnd ℂ c • pairAnnihilSector n J (K†) hK.adjoint := by
    simpa [map_smulₛₗ] using pairAnnihilSector_smul n J (starRingEnd ℂ c) hK.adjoint
  rw [h1, ContinuousLinearMap.adjoint.map_smulₛₗ, Complex.conj_conj]

theorem pairCreateSector_rankOne (n : ℕ) (J : H ≃ₗᵢ⋆[ℂ] H) (a b : H) :
    pairCreateSector n J (rankOne ℂ a b) (isHilbertSchmidt_rankOne a b) =
      createSector (n + 1) a ∘L createSector n (J b) := by
  have hadj : (rankOne ℂ a b)† = rankOne ℂ b a :=
    ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun _ _ ↦ by
      simp [rankOne_apply, inner_smul_left, inner_smul_right, mul_comm]).symm
  rw [pairCreateSector_def]
  have h1 : pairAnnihilSector n J ((rankOne ℂ a b)†) (isHilbertSchmidt_rankOne a b).adjoint =
      annihilSector n (J b) ∘L annihilSector (n + 1) a := by
    simpa [hadj] using pairAnnihilSector_rankOne n J b a
  rw [h1, ContinuousLinearMap.adjoint_comp, annihilSector_adjoint, annihilSector_adjoint]

private lemma norm_sq_pairAnnihilSector_le (n : ℕ) (J : H ≃ₗᵢ⋆[ℂ] H) {K : H →L[ℂ] H}
    (hK : K.IsHilbertSchmidt) (ψ : SymSector H (n + 2)) :
    ‖pairAnnihilSector n J K hK ψ‖ ^ 2 ≤
      ((n : ℝ) + 1) * ((n : ℝ) + 2) * K.hilbertSchmidtNorm ^ 2 * ‖ψ‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (((pairAnnihilSector n J K hK).le_opNorm ψ).trans
    (mul_le_mul_of_nonneg_right (norm_pairAnnihilSector_le n J K hK) (norm_nonneg _))) 2
  rwa [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq

private lemma norm_sq_pairCreateSector_le (n : ℕ) (J : H ≃ₗᵢ⋆[ℂ] H) {K : H →L[ℂ] H}
    (hK : K.IsHilbertSchmidt) (ψ : SymSector H n) :
    ‖pairCreateSector n J K hK ψ‖ ^ 2 ≤
      ((n : ℝ) + 1) * ((n : ℝ) + 2) * K.hilbertSchmidtNorm ^ 2 * ‖ψ‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (((pairCreateSector n J K hK).le_opNorm ψ).trans
    (mul_le_mul_of_nonneg_right (norm_pairCreateSector_le n J K hK) (norm_nonneg _))) 2
  rwa [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq

omit [CompleteSpace H] in
private lemma summable_fock_norm_sq (Ψ : SymFock H) : Summable fun n : ℕ ↦ ‖Ψ n‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.memℓp Ψ).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

private lemma memℓp_pairAnnihilOp (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H)
    (hK : K.IsHilbertSchmidt) (Ψ : (numberOp (H := H)).domain) :
    Memℓp (fun n : ℕ ↦ pairAnnihilSector n J K hK ((Ψ : SymFock H) (n + 2))) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    (((summable_nat_add_iff 2).mpr ((mem_numberOp_domain_iff _).mp Ψ.2)).mul_left
      (K.hilbertSchmidtNorm ^ 2))
  have hn : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by
    push_cast; nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  nlinarith [norm_sq_pairAnnihilSector_le n J hK ((Ψ : SymFock H) (n + 2)),
    mul_le_mul_of_nonneg_right hn (mul_nonneg (sq_nonneg K.hilbertSchmidtNorm)
      (sq_nonneg ‖(Ψ : SymFock H) (n + 2)‖))]

/-- Linear map on `(numberOp (H := H)).domain` underlying `pairAnnihilOp`. -/
def pairAnnihilOpLinear (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H) (hK : K.IsHilbertSchmidt) :
    (numberOp (H := H)).domain →ₗ[ℂ] SymFock H where
  toFun Ψ :=
    ⟨fun n ↦ pairAnnihilSector n J K hK ((Ψ : SymFock H) (n + 2)),
      memℓp_pairAnnihilOp J K hK Ψ⟩
  map_add' _ _ := lp.ext <| funext fun n ↦ map_add (pairAnnihilSector n J K hK) _ _
  map_smul' c _ := lp.ext <| funext fun n ↦ map_smul (pairAnnihilSector n J K hK) c _

/-- Unbounded pair-annihilation operator on `SymFock H` with domain
`(numberOp (H := H)).domain`. -/
@[expose] def pairAnnihilOp (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H) (hK : K.IsHilbertSchmidt) :
    SymFock H →ₗ.[ℂ] SymFock H :=
  ⟨(numberOp (H := H)).domain, pairAnnihilOpLinear J K hK⟩

theorem pairAnnihilOp_def (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H) (hK : K.IsHilbertSchmidt) :
    pairAnnihilOp J K hK = ⟨(numberOp (H := H)).domain, pairAnnihilOpLinear J K hK⟩ := by rfl

@[simp, grind =] theorem pairAnnihilOp_domain (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H)
    (hK : K.IsHilbertSchmidt) :
    (pairAnnihilOp J K hK).domain = (numberOp (H := H)).domain := by rfl

@[simp, grind =] theorem pairAnnihilOp_apply (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H)
    (hK : K.IsHilbertSchmidt) (Ψ : (numberOp (H := H)).domain) (n : ℕ) :
    pairAnnihilOp J K hK Ψ n = pairAnnihilSector n J K hK ((Ψ : SymFock H) (n + 2)) := by rfl

theorem norm_pairAnnihilOp_le (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H) (hK : K.IsHilbertSchmidt)
    (Ψ : (numberOp (H := H)).domain) :
    ‖pairAnnihilOp J K hK Ψ‖ ≤ K.hilbertSchmidtNorm * ‖numberOp Ψ‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg K.hilbertSchmidtNorm_nonneg (norm_nonneg _))]
  have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    (pairAnnihilOp J K hK Ψ)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
  have hs_full := (mem_numberOp_domain_iff _).mp Ψ.2
  have hbd : ∀ n : ℕ, ‖pairAnnihilOp J K hK Ψ n‖ ^ 2 ≤
      K.hilbertSchmidtNorm ^ 2 * (((n + 2 : ℕ) : ℝ) ^ 2 * ‖(Ψ : SymFock H) (n + 2)‖ ^ 2) :=
    fun n ↦ by
      have hn : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      rw [pairAnnihilOp_apply]
      nlinarith [norm_sq_pairAnnihilSector_le n J hK ((Ψ : SymFock H) (n + 2)),
        mul_le_mul_of_nonneg_right hn (mul_nonneg (sq_nonneg K.hilbertSchmidtNorm)
          (sq_nonneg ‖(Ψ : SymFock H) (n + 2)‖))]
  have hshift : (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 2 * ‖(Ψ : SymFock H) (n + 2)‖ ^ 2) ≤
      ∑' n : ℕ, (n : ℝ) ^ 2 * ‖(Ψ : SymFock H) n‖ ^ 2 := by
    rw [hs_full.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs_full).tsum_eq_zero_add]
    have h0 : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) ^ 2 * ‖(Ψ : SymFock H) 0‖ ^ 2 := by positivity
    have h1' : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) ^ 2 * ‖(Ψ : SymFock H) 1‖ ^ 2 := by positivity
    linarith
  have hNsq : ‖numberOp Ψ‖ ^ 2 = ∑' n : ℕ, (n : ℝ) ^ 2 * ‖(Ψ : SymFock H) n‖ ^ 2 := by
    simpa [numberOp_def, Complex.norm_natCast] using norm_sq_fockWeightOp (fun n : ℕ ↦ (n : ℂ)) Ψ
  calc ‖pairAnnihilOp J K hK Ψ‖ ^ 2 = ∑' n : ℕ, ‖pairAnnihilOp J K hK Ψ n‖ ^ 2 := h1
    _ ≤ ∑' n : ℕ, K.hilbertSchmidtNorm ^ 2 *
          (((n + 2 : ℕ) : ℝ) ^ 2 * ‖(Ψ : SymFock H) (n + 2)‖ ^ 2) :=
        Summable.tsum_le_tsum hbd (summable_fock_norm_sq _)
          (((summable_nat_add_iff 2).mpr hs_full).mul_left _)
    _ = K.hilbertSchmidtNorm ^ 2 *
          ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ 2 * ‖(Ψ : SymFock H) (n + 2)‖ ^ 2 := tsum_mul_left
    _ ≤ K.hilbertSchmidtNorm ^ 2 * ∑' n : ℕ, (n : ℝ) ^ 2 * ‖(Ψ : SymFock H) n‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hshift (sq_nonneg _)
    _ = (K.hilbertSchmidtNorm * ‖numberOp Ψ‖) ^ 2 := by rw [← hNsq, mul_pow]

theorem pairAnnihilOp_mem_numberOpPowDomain (k : ℕ) (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H)
    (hK : K.IsHilbertSchmidt) {Ψ : SymFock H} (hΨ : Ψ ∈ numberOpPowDomain (k + 2)) :
    pairAnnihilOp J K hK ⟨Ψ, numberOpPowDomain_le_numberOp (by omega) hΨ⟩ ∈
      numberOpPowDomain k := by
  rw [mem_numberOpPowDomain_iff]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (((summable_nat_add_iff 2).mpr ((mem_numberOpPowDomain_iff (k + 2) Ψ).mp hΨ)).mul_left
      (K.hilbertSchmidtNorm ^ 2))
  have hpow : (n : ℝ) ^ k * (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ ((n + 2 : ℕ) : ℝ) ^ (k + 2) := by
    rw [pow_add, sq]; push_cast
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) k) (by gcongr; linarith)
      (by positivity) (by positivity)
  change (n : ℝ) ^ k * ‖pairAnnihilSector n J K hK (Ψ (n + 2))‖ ^ 2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_left (norm_sq_pairAnnihilSector_le n J hK (Ψ (n + 2)))
      (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) k),
    mul_le_mul_of_nonneg_right hpow
      (mul_nonneg (sq_nonneg K.hilbertSchmidtNorm) (sq_nonneg ‖Ψ (n + 2)‖))]

@[simp, grind =] theorem pairAnnihilOp_expVec (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H)
    (hK : K.IsHilbertSchmidt) (u : H) :
    pairAnnihilOp J K hK ⟨expVec u, expVec_mem_numberOp_domain u⟩ =
      ⟪J.symm u, K u⟫_ℂ • expVec u := lp.ext <| funext fun n ↦ by
  change pairAnnihilSector n J K hK (expVec u (n + 2)) = (⟪J.symm u, K u⟫_ℂ • expVec u) n
  rw [expVec_apply, map_smul, pairAnnihilSector_symPow, smul_smul, lp.coeFn_smul, Pi.smul_apply,
    expVec_apply, smul_smul]; congr 1
  have hfac : ((n + 2).factorial : ℝ) = (n.factorial : ℝ) * (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hsqrt : (Real.sqrt ((n + 2).factorial : ℝ))⁻¹ *
      Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 2)) = (Real.sqrt (n.factorial : ℝ))⁻¹ := by
    rw [hfac, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv, mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', mul_one]
  rw [← mul_assoc, ← Complex.ofReal_mul, hsqrt]; ring

theorem inner_expVec_pairAnnihilOp_expVec (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H)
    (hK : K.IsHilbertSchmidt) (v u : H) :
    ⟪expVec v, pairAnnihilOp J K hK ⟨expVec u, expVec_mem_numberOp_domain u⟩⟫_ℂ =
      ⟪J.symm u, K u⟫_ℂ * Complex.exp ⟪v, u⟫_ℂ := by
  rw [pairAnnihilOp_expVec, inner_smul_right, inner_expVec]

private def pairCreateSeq (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H) (hK : K.IsHilbertSchmidt)
    (Ψ : SymFock H) : ∀ n : ℕ, SymSector H n
  | 0 => 0
  | 1 => 0
  | n + 2 => pairCreateSector n J K hK (Ψ n)

private lemma memℓp_pairCreateOp (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H)
    (hK : K.IsHilbertSchmidt) (Ψ : (numberOp (H := H)).domain) :
    Memℓp (pairCreateSeq J K hK (Ψ : SymFock H)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← summable_nat_add_iff 2]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    ((((mem_numberOp_domain_iff _).mp Ψ.2).mul_left 2 |>.add
      ((summable_fock_norm_sq Ψ.1).mul_left 8)).mul_left (K.hilbertSchmidtNorm ^ 2))
  have hn : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ 2 * (n : ℝ) ^ 2 + 8 := by
    nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n), sq_nonneg ((n : ℝ) - 2)]
  change ‖pairCreateSector n J K hK ((Ψ : SymFock H) n)‖ ^ 2 ≤ _
  nlinarith [norm_sq_pairCreateSector_le n J hK ((Ψ : SymFock H) n),
    mul_le_mul_of_nonneg_right hn (mul_nonneg (sq_nonneg K.hilbertSchmidtNorm)
      (sq_nonneg ‖(Ψ : SymFock H) n‖))]

/-- Linear map on `(numberOp (H := H)).domain` underlying `pairCreateOp`. -/
def pairCreateOpLinear (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H) (hK : K.IsHilbertSchmidt) :
    (numberOp (H := H)).domain →ₗ[ℂ] SymFock H where
  toFun Ψ := ⟨pairCreateSeq J K hK (Ψ : SymFock H), memℓp_pairCreateOp J K hK Ψ⟩
  map_add' Ψ Φ := lp.ext <| funext fun n ↦ by
    match n with
    | 0 | 1 => exact (add_zero (0 : SymSector H _)).symm
    | m + 2 =>
      rw [lp.coeFn_add, Pi.add_apply]
      exact map_add (pairCreateSector m J K hK) ((Ψ : SymFock H) m) ((Φ : SymFock H) m)
  map_smul' c Ψ := lp.ext <| funext fun n ↦ by
    match n with
    | 0 | 1 => exact (smul_zero c).symm
    | m + 2 =>
      rw [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply]
      exact map_smul (pairCreateSector m J K hK) c ((Ψ : SymFock H) m)

/-- Unbounded pair-creation operator on `SymFock H` with domain `(numberOp (H := H)).domain`. -/
@[expose] def pairCreateOp (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H) (hK : K.IsHilbertSchmidt) :
    SymFock H →ₗ.[ℂ] SymFock H :=
  ⟨(numberOp (H := H)).domain, pairCreateOpLinear J K hK⟩

theorem pairCreateOp_def (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H) (hK : K.IsHilbertSchmidt) :
    pairCreateOp J K hK = ⟨(numberOp (H := H)).domain, pairCreateOpLinear J K hK⟩ := by rfl

@[simp, grind =] theorem pairCreateOp_domain (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H)
    (hK : K.IsHilbertSchmidt) :
    (pairCreateOp J K hK).domain = (numberOp (H := H)).domain := by rfl

@[simp, grind =] theorem pairCreateOp_apply_zero (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H)
    (hK : K.IsHilbertSchmidt) (Ψ : (numberOp (H := H)).domain) :
    pairCreateOp J K hK Ψ 0 = 0 := by rfl

@[simp, grind =] theorem pairCreateOp_apply_one (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H)
    (hK : K.IsHilbertSchmidt) (Ψ : (numberOp (H := H)).domain) :
    pairCreateOp J K hK Ψ 1 = 0 := by rfl

@[simp, grind =] theorem pairCreateOp_apply_add_two (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H)
    (hK : K.IsHilbertSchmidt) (Ψ : (numberOp (H := H)).domain) (n : ℕ) :
    pairCreateOp J K hK Ψ (n + 2) = pairCreateSector n J K hK ((Ψ : SymFock H) n) := by rfl

theorem norm_pairCreateOp_le (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H) (hK : K.IsHilbertSchmidt)
    (Ψ : (numberOp (H := H)).domain) :
    ‖pairCreateOp J K hK Ψ‖ ≤ 3 * K.hilbertSchmidtNorm * (‖numberOp Ψ‖ + ‖(Ψ : SymFock H)‖) := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) K.hilbertSchmidtNorm_nonneg)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
  have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    (pairCreateOp J K hK Ψ)
  have hΨ := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (Ψ : SymFock H)
  have hN : ‖numberOp Ψ‖ ^ 2 = ∑' n : ℕ, (n : ℝ) ^ 2 * ‖(Ψ : SymFock H) n‖ ^ 2 := by
    simpa [numberOp_def, Complex.norm_natCast] using norm_sq_fockWeightOp (fun n : ℕ ↦ (n : ℂ)) Ψ
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 hΨ
  have hs_cr := summable_fock_norm_sq (pairCreateOp J K hK Ψ)
  have hs1 := (mem_numberOp_domain_iff _).mp Ψ.2
  have hs2 := summable_fock_norm_sq (Ψ : SymFock H)
  have hbd : ∀ n : ℕ, ‖pairCreateOp J K hK Ψ (n + 2)‖ ^ 2 ≤ K.hilbertSchmidtNorm ^ 2 *
      (9 * ((n : ℝ) ^ 2 * ‖(Ψ : SymFock H) n‖ ^ 2) + 9 * ‖(Ψ : SymFock H) n‖ ^ 2) := fun n ↦ by
    have hn : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ 9 * (n : ℝ) ^ 2 + 9 := by
      nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n), sq_nonneg ((n : ℝ) - 1)]
    rw [pairCreateOp_apply_add_two]
    nlinarith [norm_sq_pairCreateSector_le n J hK ((Ψ : SymFock H) n),
      mul_le_mul_of_nonneg_right hn
        (mul_nonneg (sq_nonneg K.hilbertSchmidtNorm) (sq_nonneg ‖(Ψ : SymFock H) n‖))]
  have h01 : ∑' n : ℕ, ‖pairCreateOp J K hK Ψ n‖ ^ 2 =
      ∑' n : ℕ, ‖pairCreateOp J K hK Ψ (n + 2)‖ ^ 2 := by
    rw [hs_cr.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs_cr).tsum_eq_zero_add]
    have z0 : ‖pairCreateOp J K hK Ψ 0‖ ^ 2 = 0 := by
      rw [pairCreateOp_apply_zero, norm_zero, zero_pow two_ne_zero]
    have z1 : ‖pairCreateOp J K hK Ψ 1‖ ^ 2 = 0 := by
      rw [pairCreateOp_apply_one, norm_zero, zero_pow two_ne_zero]
    rw [z0, z1, zero_add, zero_add]
  calc ‖pairCreateOp J K hK Ψ‖ ^ 2 = ∑' n : ℕ, ‖pairCreateOp J K hK Ψ (n + 2)‖ ^ 2 := by
        rw [h1, h01]
    _ ≤ ∑' n : ℕ, K.hilbertSchmidtNorm ^ 2 *
          (9 * ((n : ℝ) ^ 2 * ‖(Ψ : SymFock H) n‖ ^ 2) + 9 * ‖(Ψ : SymFock H) n‖ ^ 2) :=
        Summable.tsum_le_tsum hbd ((summable_nat_add_iff 2).mpr hs_cr)
          (((hs1.mul_left 9).add (hs2.mul_left 9)).mul_left _)
    _ = K.hilbertSchmidtNorm ^ 2 * (9 * ‖numberOp Ψ‖ ^ 2 + 9 * ‖(Ψ : SymFock H)‖ ^ 2) := by
        rw [tsum_mul_left, (hs1.mul_left 9).tsum_add (hs2.mul_left 9), tsum_mul_left,
          tsum_mul_left, ← hN, ← hΨ]
    _ ≤ (3 * K.hilbertSchmidtNorm * (‖numberOp Ψ‖ + ‖(Ψ : SymFock H)‖)) ^ 2 := by
        nlinarith [sq_nonneg K.hilbertSchmidtNorm,
          mul_nonneg (norm_nonneg (numberOp Ψ)) (norm_nonneg (Ψ : SymFock H))]

theorem pairCreateOp_mem_numberOpPowDomain (k : ℕ) (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H)
    (hK : K.IsHilbertSchmidt) {Ψ : SymFock H} (hΨ : Ψ ∈ numberOpPowDomain (k + 2)) :
    pairCreateOp J K hK ⟨Ψ, numberOpPowDomain_le_numberOp (by omega) hΨ⟩ ∈
      numberOpPowDomain k := by
  rw [mem_numberOpPowDomain_iff, ← summable_nat_add_iff 2]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((((mem_numberOpPowDomain_iff (k + 2) Ψ).mp hΨ).add (summable_fock_norm_sq Ψ)).mul_left
      ((3 : ℝ) ^ (k + 2) * K.hilbertSchmidtNorm ^ 2))
  have hpow : ((n : ℝ) + 2) ^ (k + 2) ≤ (3 : ℝ) ^ (k + 2) * ((n : ℝ) ^ (k + 2) + 1) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp only [Nat.cast_zero, zero_add, zero_pow (Nat.succ_ne_zero (k + 1)), mul_one]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) (k + 2)
    · have h3 : (n : ℝ) + 2 ≤ 3 * (n : ℝ) := by linarith [Nat.one_le_cast (α := ℝ).mpr hn]
      exact (pow_le_pow_left₀ (by positivity) h3 (k + 2)).trans <|
        (mul_pow 3 (n : ℝ) (k + 2)).le.trans (by gcongr; linarith)
  have hprod :
      ((n + 2 : ℕ) : ℝ) ^ k * (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ ((n : ℝ) + 2) ^ (k + 2) := by
    rw [pow_add, sq]; push_cast
    exact mul_le_mul_of_nonneg_left (by gcongr; linarith) (by positivity)
  change ((n + 2 : ℕ) : ℝ) ^ k * ‖pairCreateSector n J K hK (Ψ n)‖ ^ 2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_left (norm_sq_pairCreateSector_le n J hK (Ψ n))
      (pow_nonneg (Nat.cast_nonneg (α := ℝ) (n + 2)) k),
    mul_le_mul_of_nonneg_right (hprod.trans hpow)
      (mul_nonneg (sq_nonneg K.hilbertSchmidtNorm) (sq_nonneg ‖Ψ n‖))]

theorem inner_pairCreateOp_eq_inner_pairAnnihilOp (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H)
    (hK : K.IsHilbertSchmidt) (Ψ Φ : (numberOp (H := H)).domain) :
    ⟪pairCreateOp J K hK Ψ, (Φ : SymFock H)⟫_ℂ =
      ⟪(Ψ : SymFock H), pairAnnihilOp J (K†) hK.adjoint Φ⟫_ℂ := by
  have hs := lp.summable_inner (𝕜 := ℂ) (pairCreateOp J K hK Ψ) (Φ : SymFock H)
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, hs.tsum_eq_zero_add,
    ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add, pairCreateOp_apply_zero,
    pairCreateOp_apply_one, inner_zero_left, inner_zero_left, zero_add, zero_add]
  exact tsum_congr fun n ↦ by
    rw [pairCreateOp_apply_add_two, pairAnnihilOp_apply, pairCreateSector_def]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _

private lemma pairAnnihilOp_congr_op {J : H ≃ₗᵢ⋆[ℂ] H} {A B : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) (hB : B.IsHilbertSchmidt) (h : A = B)
    (Ψ : (numberOp (H := H)).domain) : pairAnnihilOp J A hA Ψ = pairAnnihilOp J B hB Ψ := by
  subst h; rfl

private lemma pairCreateOp_congr_op {J : H ≃ₗᵢ⋆[ℂ] H} {A B : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) (hB : B.IsHilbertSchmidt) (h : A = B)
    (Ψ : (numberOp (H := H)).domain) : pairCreateOp J A hA Ψ = pairCreateOp J B hB Ψ := by
  subst h; rfl

theorem inner_pairAnnihilOp_eq_inner_pairCreateOp (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H)
    (hK : K.IsHilbertSchmidt) (Ψ Φ : (numberOp (H := H)).domain) :
    ⟪pairAnnihilOp J K hK Ψ, (Φ : SymFock H)⟫_ℂ =
      ⟪(Ψ : SymFock H), pairCreateOp J (K†) hK.adjoint Φ⟫_ℂ := by
  have h1 : ⟪pairCreateOp J (K†) hK.adjoint Φ, (Ψ : SymFock H)⟫_ℂ =
      ⟪(Φ : SymFock H), pairAnnihilOp J K hK Ψ⟫_ℂ := by
    rw [inner_pairCreateOp_eq_inner_pairAnnihilOp,
      pairAnnihilOp_congr_op hK.adjoint.adjoint hK (ContinuousLinearMap.adjoint_adjoint K) Ψ]
  calc ⟪pairAnnihilOp J K hK Ψ, (Φ : SymFock H)⟫_ℂ
      = starRingEnd ℂ ⟪(Φ : SymFock H), pairAnnihilOp J K hK Ψ⟫_ℂ := (inner_conj_symm _ _).symm
    _ = starRingEnd ℂ ⟪pairCreateOp J (K†) hK.adjoint Φ, (Ψ : SymFock H)⟫_ℂ := congrArg _ h1.symm
    _ = ⟪(Ψ : SymFock H), pairCreateOp J (K†) hK.adjoint Φ⟫_ℂ := inner_conj_symm _ _

theorem inner_expVec_pairCreateOp_expVec (J : H ≃ₗᵢ⋆[ℂ] H) (K : H →L[ℂ] H)
    (hK : K.IsHilbertSchmidt) (v u : H) :
    ⟪expVec v, pairCreateOp J K hK ⟨expVec u, expVec_mem_numberOp_domain u⟩⟫_ℂ =
      ⟪v, K (J.symm v)⟫_ℂ * Complex.exp ⟪v, u⟫_ℂ := by
  have h1 : ⟪expVec v, pairCreateOp J K hK ⟨expVec u, expVec_mem_numberOp_domain u⟩⟫_ℂ =
      ⟪pairAnnihilOp J (K†) hK.adjoint ⟨expVec v, expVec_mem_numberOp_domain v⟩, expVec u⟫_ℂ := by
    have h2 := (inner_pairAnnihilOp_eq_inner_pairCreateOp J (K†) hK.adjoint
      ⟨expVec v, expVec_mem_numberOp_domain v⟩ ⟨expVec u, expVec_mem_numberOp_domain u⟩).symm
    rwa [pairCreateOp_congr_op hK.adjoint.adjoint hK (ContinuousLinearMap.adjoint_adjoint K)] at h2
  rw [h1, pairAnnihilOp_expVec, inner_smul_left, inner_expVec, inner_conj_symm,
    ContinuousLinearMap.adjoint_inner_left]

@[simp] theorem pairAnnihilOp_zero (J : H ≃ₗᵢ⋆[ℂ] H) (Ψ : (numberOp (H := H)).domain) :
    pairAnnihilOp J (0 : H →L[ℂ] H) isHilbertSchmidt_zero Ψ = 0 :=
  lp.ext <| funext fun n ↦ by change pairAnnihilSector n J 0 _ _ = 0; simp

theorem pairAnnihilOp_add (J : H ≃ₗᵢ⋆[ℂ] H) {K₁ K₂ : H →L[ℂ] H} (h₁ : K₁.IsHilbertSchmidt)
    (h₂ : K₂.IsHilbertSchmidt) (Ψ : (numberOp (H := H)).domain) :
    pairAnnihilOp J (K₁ + K₂) (h₁.add h₂) Ψ =
      pairAnnihilOp J K₁ h₁ Ψ + pairAnnihilOp J K₂ h₂ Ψ :=
  lp.ext <| funext fun n ↦ by
    change pairAnnihilSector n J (K₁ + K₂) _ _ =
      pairAnnihilSector n J K₁ h₁ _ + pairAnnihilSector n J K₂ h₂ _
    rw [pairAnnihilSector_add, add_apply]

theorem pairAnnihilOp_smul (J : H ≃ₗᵢ⋆[ℂ] H) (c : ℂ) {K : H →L[ℂ] H} (hK : K.IsHilbertSchmidt)
    (Ψ : (numberOp (H := H)).domain) :
    pairAnnihilOp J (c • K) (hK.smul c) Ψ = c • pairAnnihilOp J K hK Ψ :=
  lp.ext <| funext fun n ↦ by
    change pairAnnihilSector n J (c • K) _ _ = c • pairAnnihilSector n J K hK _
    rw [pairAnnihilSector_smul, smul_apply]

@[simp] theorem pairCreateOp_zero (J : H ≃ₗᵢ⋆[ℂ] H) (Ψ : (numberOp (H := H)).domain) :
    pairCreateOp J (0 : H →L[ℂ] H) isHilbertSchmidt_zero Ψ = 0 :=
  lp.ext <| funext fun n ↦ by
    match n with
    | 0 | 1 => rfl
    | m + 2 => change pairCreateSector m J 0 _ _ = 0; simp

theorem pairCreateOp_add (J : H ≃ₗᵢ⋆[ℂ] H) {K₁ K₂ : H →L[ℂ] H} (h₁ : K₁.IsHilbertSchmidt)
    (h₂ : K₂.IsHilbertSchmidt) (Ψ : (numberOp (H := H)).domain) :
    pairCreateOp J (K₁ + K₂) (h₁.add h₂) Ψ =
      pairCreateOp J K₁ h₁ Ψ + pairCreateOp J K₂ h₂ Ψ :=
  lp.ext <| funext fun n ↦ by
    match n with
    | 0 | 1 => exact (add_zero (0 : SymSector H _)).symm
    | m + 2 =>
      change pairCreateSector m J (K₁ + K₂) _ _ =
        pairCreateSector m J K₁ h₁ _ + pairCreateSector m J K₂ h₂ _
      rw [pairCreateSector_add, add_apply]

theorem pairCreateOp_smul (J : H ≃ₗᵢ⋆[ℂ] H) (c : ℂ) {K : H →L[ℂ] H} (hK : K.IsHilbertSchmidt)
    (Ψ : (numberOp (H := H)).domain) :
    pairCreateOp J (c • K) (hK.smul c) Ψ = c • pairCreateOp J K hK Ψ :=
  lp.ext <| funext fun n ↦ by
    match n with
    | 0 | 1 => exact (smul_zero c).symm
    | m + 2 =>
      change pairCreateSector m J (c • K) _ _ = c • pairCreateSector m J K hK _
      rw [pairCreateSector_smul, smul_apply]

theorem pairAnnihilOp_rankOne (J : H ≃ₗᵢ⋆[ℂ] H) (a b : H) (Ψ : (numberOp (H := H)).domain) :
    pairAnnihilOp J (rankOne ℂ a b) (isHilbertSchmidt_rankOne a b) Ψ =
      annihilOp (J a) ⟨annihilOp b ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩,
        annihilOp_mem_numberOpSqrt_domain b Ψ.2⟩ :=
  lp.ext <| funext fun n ↦ by
    change pairAnnihilSector n J (rankOne ℂ a b) _ ((Ψ : SymFock H) (n + 2)) =
      annihilSector n (J a) (annihilSector (n + 1) b ((Ψ : SymFock H) (n + 2)))
    rw [pairAnnihilSector_rankOne, comp_apply]

theorem pairCreateOp_rankOne (J : H ≃ₗᵢ⋆[ℂ] H) (a b : H) (Ψ : (numberOp (H := H)).domain) :
    pairCreateOp J (rankOne ℂ a b) (isHilbertSchmidt_rankOne a b) Ψ =
      createOp a ⟨createOp (J b) ⟨Ψ.1, numberOp_domain_le_numberOpSqrt_domain Ψ.2⟩,
        createOp_mem_numberOpSqrt_domain (J b) Ψ.2⟩ :=
  lp.ext <| funext fun n ↦ by
    match n with
    | 0 => rfl
    | 1 => change (0 : SymSector H 1) = createSector 0 a 0; exact (map_zero _).symm
    | m + 2 =>
      change pairCreateSector m J (rankOne ℂ a b) _ ((Ψ : SymFock H) m) =
        createSector (m + 1) a (createSector m (J b) ((Ψ : SymFock H) m))
      rw [pairCreateSector_rankOne, comp_apply]
end PairOperators

/-! ### 3. Concrete Non-Vacuity Witness on `ℂ` -/

section ConcreteWitness
/-- Concrete pair-operator witness on `H = ℂ`: for `K = rankOne ℂ 1 1` and coherent vector
`expVec 1`, pair annihilation fixes `expVec 1` and the pair-creation matrix element is `exp 1`. -/
theorem pairOp_complex_witness :
    let K : ℂ →L[ℂ] ℂ := rankOne ℂ (1 : ℂ) (1 : ℂ)
    let hK : K.IsHilbertSchmidt := isHilbertSchmidt_rankOne (1 : ℂ) (1 : ℂ)
    pairAnnihilOp complexConjEquiv K hK ⟨expVec 1, expVec_mem_numberOp_domain 1⟩ = expVec 1 ∧
      ⟪expVec 1, pairCreateOp complexConjEquiv K hK ⟨expVec 1, expVec_mem_numberOp_domain 1⟩⟫_ℂ =
        Complex.exp 1 := by
  intro K hK
  exact ⟨by rw [pairAnnihilOp_expVec]; simp [K], by rw [inner_expVec_pairCreateOp_expVec]; simp [K]⟩
end ConcreteWitness

end SymmetricFock

end
