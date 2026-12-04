/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_2.ApproximationProperty
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_2.BanachDiskPermanence
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_2.NuclearOperator
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass

import TauCeti.Analysis.OperatorIdeal.Carrier

/-!
# Nuclear Trace and Picking Up Nuclear Traces from Subspaces

This module defines the representation-independent **nuclear trace**
`LocallyConvex.nuclearTrace` for nuclear endomorphisms on locally convex topological vector spaces
over `[RCLike 𝕜]` (in particular over `ℂ`) satisfying the locally convex approximation property
(`LocallyConvex.HasApproximationProperty`), establishes its invariance under conjugation by
continuous linear equivalences, proves the general cyclicity and subspace trace-pickup theorems for
continuous linear maps and injections, and bridges `LocallyConvex.nuclearTrace` directly to
`LocallyConvex.finiteRankTrace` on finite-rank operators and to
`ContinuousLinearMap.operatorTrace` on trace-class Hilbert-space operators.

## Main declarations

- `LocallyConvex.nuclearTrace`, `LocallyConvex.nuclearTrace_eq_tsum`,
  `LocallyConvex.nuclearTrace_of_not_isNuclearOperator`: well-defined nuclear trace of a nuclear
  endomorphism on a space with `LocallyConvex.HasApproximationProperty`.
- `LocallyConvex.nuclearTrace_zero`, `LocallyConvex.nuclearTrace_add`,
  `LocallyConvex.nuclearTrace_sub`, `LocallyConvex.nuclearTrace_neg`,
  `LocallyConvex.nuclearTrace_smul`, `LocallyConvex.nuclearTrace_sum`,
  `LocallyConvex.nuclearTrace_smulRight`, `LocallyConvex.nuclearTrace_eq_finiteRankTrace`,
  `LocallyConvex.nuclearTraceLinearMap`: linearity of `nuclearTrace` on
  `nuclearOperatorSubmodule 𝕜 E E` and agreement with `finiteRankTrace` on finite-rank operators.
- `LocallyConvex.nuclearTrace_conj_equiv`, `LocallyConvex.nuclearTrace_conj`: invariance of the
  nuclear trace under conjugation by a continuous linear equivalence `T : E₁ ≃L[𝕜] E₂` (and
  automorphisms `T : E ≃L[𝕜] E`).
- `LocallyConvex.nuclearTrace_comp_comm`, `LocallyConvex.nuclearTrace_pickup_of_comp`,
  `LocallyConvex.exists_finiteRank_approx_comp_trace`: cyclicity, trace pickup across continuous
  linear maps `T : E₁ →L[𝕜] E₂` and nuclear maps `A₀ : E₂ →L[𝕜] E₁`, and simultaneous finite-rank
  precompact-uniform approximation with matching traces.
- `LocallyConvex.isNuclearOperator_iff_mem_traceClass`,
  `LocallyConvex.nuclearTrace_eq_operatorTrace`: exact coincidence of `LocallyConvex.nuclearTrace`
  with `ContinuousLinearMap.operatorTrace` for trace-class (equivalently nuclear) operators on
  complete Hilbert spaces.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace LocallyConvex

/-! ### Section 1: Definition and well-posedness of the nuclear trace -/

section NuclearTraceCore

variable {𝕜 E : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [TopologicalSpace E]

/-- The **nuclear trace** of a continuous endomorphism `A : E →L[𝕜] E`, defined as
`∑' m, lam m * φ m (x m)` for a nuclear presentation `(lam, φ, x)` of `A`, and `0` when `A` is not
nuclear. On any space satisfying `LocallyConvex.HasApproximationProperty 𝕜 E`, this value is
independent of the chosen nuclear presentation (`LocallyConvex.nuclearTrace_eq_tsum`). -/
noncomputable def nuclearTrace (A : E →L[𝕜] E) : 𝕜 := by
  classical
  exact if h : IsNuclearOperator A then
    ∑' m, h.choose m * h.choose_spec.choose m (h.choose_spec.choose_spec.choose m)
  else 0

/-- Outside the ideal of nuclear operators, `LocallyConvex.nuclearTrace` defaults to `0`. -/
theorem nuclearTrace_of_not_isNuclearOperator {A : E →L[𝕜] E} (hA : ¬ IsNuclearOperator A) :
    nuclearTrace A = 0 := by
  classical
  simp [nuclearTrace, hA]

end NuclearTraceCore

section NuclearTraceProperties

variable {𝕜 E : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]

/-- **Well-posedness of the nuclear trace**: on any space `E` with
`LocallyConvex.HasApproximationProperty 𝕜 E`, every nuclear presentation `(lam, φ, x)` of
`A : E →L[𝕜] E` computes `LocallyConvex.nuclearTrace A` as the absolutely convergent series
`∑' m, lam m * φ m (x m)`. -/
theorem nuclearTrace_eq_tsum [HasApproximationProperty 𝕜 E]
    {A : E →L[𝕜] E} {lam : ℕ → 𝕜} {φ : ℕ → StrongDual 𝕜 E} {x : ℕ → E}
    (h : IsNuclearPresentation A lam φ x) :
    nuclearTrace A = ∑' m, lam m * φ m (x m) := by
  classical
  have hA : IsNuclearOperator A := h.isNuclearOperator
  simp only [nuclearTrace, dite_eq_left hA]
  exact hA.choose_spec.choose_spec.choose_spec.tsum_trace_eq_of_eq h

/-- The nuclear trace of the zero operator is `0`. -/
@[simp, grind =]
theorem nuclearTrace_zero [HasApproximationProperty 𝕜 E] :
    nuclearTrace (0 : E →L[𝕜] E) = 0 := by
  rw [nuclearTrace_eq_tsum (IsNuclearPresentation.zero (𝕜 := 𝕜) (E := E) (F := E))]
  simp

/-- The nuclear trace of a rank-one operator `φ.smulRight x` is `φ x`. -/
@[simp, grind =]
theorem nuclearTrace_smulRight [HasApproximationProperty 𝕜 E]
    (φ : StrongDual 𝕜 E) (x : E) :
    nuclearTrace (φ.smulRight x) = φ x := by
  rw [nuclearTrace_eq_tsum (IsNuclearPresentation.smulRight φ x)]
  rw [tsum_eq_single 0]
  · simp
  · intro m hm
    simp [hm]

/-- **Additivity of the nuclear trace** on nuclear endomorphisms. -/
theorem nuclearTrace_add [HasApproximationProperty 𝕜 E] {A B : E →L[𝕜] E}
    (hA : IsNuclearOperator A) (hB : IsNuclearOperator B) :
    nuclearTrace (A + B) = nuclearTrace A + nuclearTrace B := by
  obtain ⟨lam₁, φ₁, x₁, h₁⟩ := hA
  obtain ⟨lam₂, φ₂, x₂, h₂⟩ := hB
  rw [nuclearTrace_eq_tsum (h₁.add h₂), nuclearTrace_eq_tsum h₁, nuclearTrace_eq_tsum h₂]
  have hterm :
      (fun m ↦
        (if m % 2 = 0 then lam₁ (m / 2) else lam₂ (m / 2)) *
          (if m % 2 = 0 then φ₁ (m / 2) else φ₂ (m / 2))
            (if m % 2 = 0 then x₁ (m / 2) else x₂ (m / 2))) =
        fun m ↦
          if m % 2 = 0 then lam₁ (m / 2) * φ₁ (m / 2) (x₁ (m / 2))
          else lam₂ (m / 2) * φ₂ (m / 2) (x₂ (m / 2)) := by
    ext m
    split_ifs <;> rfl
  rw [hterm]
  let e : ℕ ⊕ ℕ ≃ ℕ :=
    { toFun := Sum.elim (fun k ↦ 2 * k) (fun k ↦ 2 * k + 1)
      invFun := fun m ↦ if m % 2 = 0 then Sum.inl (m / 2) else Sum.inr (m / 2)
      left_inv := fun z ↦ by
        cases z with
        | inl k => simp
        | inr k => simp [Nat.add_mod, Nat.mul_add_div]
      right_inv := fun m ↦ by
        dsimp only
        split_ifs <;> simp <;> omega }
  have hcomp :
      (fun m ↦
        if m % 2 = 0 then lam₁ (m / 2) * φ₁ (m / 2) (x₁ (m / 2))
        else lam₂ (m / 2) * φ₂ (m / 2) (x₂ (m / 2))) =
        Sum.elim (fun k ↦ lam₁ k * φ₁ k (x₁ k)) (fun k ↦ lam₂ k * φ₂ k (x₂ k)) ∘ e.symm := by
    ext m
    change (if m % 2 = 0 then lam₁ (m / 2) * φ₁ (m / 2) (x₁ (m / 2))
      else lam₂ (m / 2) * φ₂ (m / 2) (x₂ (m / 2))) =
      Sum.elim (fun k ↦ lam₁ k * φ₁ k (x₁ k)) (fun k ↦ lam₂ k * φ₂ k (x₂ k))
        (if m % 2 = 0 then Sum.inl (m / 2) else Sum.inr (m / 2))
    split_ifs <;> rfl
  have hsum :
      HasSum
        (fun m ↦
          if m % 2 = 0 then lam₁ (m / 2) * φ₁ (m / 2) (x₁ (m / 2))
          else lam₂ (m / 2) * φ₂ (m / 2) (x₂ (m / 2)))
        ((∑' k, lam₁ k * φ₁ k (x₁ k)) + ∑' k, lam₂ k * φ₂ k (x₂ k)) := by
    rw [hcomp, e.symm.hasSum_iff]
    exact HasSum.sum h₁.summable_trace.hasSum h₂.summable_trace.hasSum
  exact hsum.tsum_eq

/-- **Homogeneity of the nuclear trace** under scalar multiplication. -/
theorem nuclearTrace_smul [HasApproximationProperty 𝕜 E] (c : 𝕜) {A : E →L[𝕜] E}
    (hA : IsNuclearOperator A) :
    nuclearTrace (c • A) = c * nuclearTrace A := by
  obtain ⟨lam, φ, x, h⟩ := hA
  rw [nuclearTrace_eq_tsum (h.smul c), nuclearTrace_eq_tsum h, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  ring

/-- Negation law for `LocallyConvex.nuclearTrace`. -/
theorem nuclearTrace_neg [HasApproximationProperty 𝕜 E] {A : E →L[𝕜] E}
    (hA : IsNuclearOperator A) :
    nuclearTrace (-A) = -nuclearTrace A := by
  simpa using nuclearTrace_smul (-1 : 𝕜) hA

/-- Subtractivity of `LocallyConvex.nuclearTrace` on nuclear endomorphisms. -/
theorem nuclearTrace_sub [HasApproximationProperty 𝕜 E] {A B : E →L[𝕜] E}
    (hA : IsNuclearOperator A) (hB : IsNuclearOperator B) :
    nuclearTrace (A - B) = nuclearTrace A - nuclearTrace B := by
  rw [sub_eq_add_neg, nuclearTrace_add hA hB.neg, nuclearTrace_neg hB, sub_eq_add_neg]

/-- Finite sums of nuclear endomorphisms preserve `LocallyConvex.nuclearTrace`. -/
theorem nuclearTrace_sum [HasApproximationProperty 𝕜 E] {ι : Type*} (s : Finset ι)
    {A : ι → E →L[𝕜] E} (hA : ∀ i ∈ s, IsNuclearOperator (A i)) :
    nuclearTrace (∑ i ∈ s, A i) = ∑ i ∈ s, nuclearTrace (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hAi : IsNuclearOperator (A i) := hA i (Finset.mem_insert_self i s)
    have hAs : ∀ j ∈ s, IsNuclearOperator (A j) :=
      fun j hj ↦ hA j (Finset.mem_insert_of_mem hj)
    have hsum_nuc : IsNuclearOperator (∑ j ∈ s, A j) := by
      have hmem : ∑ j ∈ s, A j ∈ nuclearOperatorSubmodule 𝕜 E E :=
        Submodule.sum_mem _ fun j hj ↦ mem_nuclearOperatorSubmodule.2 (hAs j hj)
      exact mem_nuclearOperatorSubmodule.1 hmem
    rw [nuclearTrace_add hAi hsum_nuc, ih hAs]

/-- On every finite-rank continuous linear endomorphism `A ∈ finiteRankCLM 𝕜 E E`, the nuclear
trace coincides with the algebraic finite-rank trace `LocallyConvex.finiteRankTrace 𝕜 A`. -/
theorem nuclearTrace_eq_finiteRankTrace [HasApproximationProperty 𝕜 E] {A : E →L[𝕜] E}
    (hA : A ∈ finiteRankCLM 𝕜 E E) :
    nuclearTrace A = finiteRankTrace 𝕜 A := by
  obtain ⟨n, φ, y, rfl⟩ := mem_finiteRankCLM_iff_exists_sum.1 hA
  rw [finiteRankTrace_eq_sum,
    nuclearTrace_sum Finset.univ fun i _ ↦ isNuclearOperator_smulRight (φ i) (y i)]
  simp only [nuclearTrace_smulRight]

variable (𝕜 E) in
/-- The nuclear trace packaged as a `𝕜`-linear functional on the submodule
`nuclearOperatorSubmodule 𝕜 E E`. -/
@[expose]
noncomputable def nuclearTraceLinearMap [HasApproximationProperty 𝕜 E] :
    nuclearOperatorSubmodule 𝕜 E E →ₗ[𝕜] 𝕜 where
  toFun A := nuclearTrace (A : E →L[𝕜] E)
  map_add' A B := nuclearTrace_add (mem_nuclearOperatorSubmodule.1 A.2)
    (mem_nuclearOperatorSubmodule.1 B.2)
  map_smul' c A := by
    simpa [smul_eq_mul] using nuclearTrace_smul c (mem_nuclearOperatorSubmodule.1 A.2)

/-- Evaluation of `LocallyConvex.nuclearTraceLinearMap`. -/
@[simp, grind =]
theorem nuclearTraceLinearMap_apply [HasApproximationProperty 𝕜 E]
    (A : nuclearOperatorSubmodule 𝕜 E E) :
    nuclearTraceLinearMap 𝕜 E A = nuclearTrace (A : E →L[𝕜] E) :=
  rfl

end NuclearTraceProperties

/-! ### Section 2: Conjugation invariance and subspace trace pickup -/

section ConjugationAndPickup

variable {𝕜 E₁ E₂ : Type*} [RCLike 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [Module ℝ E₁] [IsScalarTower ℝ 𝕜 E₁]
  [TopologicalSpace E₁] [IsTopologicalAddGroup E₁] [ContinuousSMul 𝕜 E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [Module ℝ E₂] [IsScalarTower ℝ 𝕜 E₂]
  [TopologicalSpace E₂] [IsTopologicalAddGroup E₂] [ContinuousSMul 𝕜 E₂]

/-- **Similarity invariance of the nuclear trace across continuous linear equivalences**: if
`T : E₁ ≃L[𝕜] E₂` is a continuous linear equivalence, `E₂` has the approximation property (hence
so does `E₁`), and `A : E₂ →L[𝕜] E₂` is nuclear, then `T⁻¹ ∘ A ∘ T : E₁ →L[𝕜] E₁` is nuclear and
has the same nuclear trace as `A`. -/
theorem nuclearTrace_conj_equiv [HasApproximationProperty 𝕜 E₂]
    (T : E₁ ≃L[𝕜] E₂) {A : E₂ →L[𝕜] E₂} (hA : IsNuclearOperator A) :
    IsNuclearOperator (T.symm.toContinuousLinearMap.comp (A.comp T.toContinuousLinearMap)) ∧
      nuclearTrace (T.symm.toContinuousLinearMap.comp (A.comp T.toContinuousLinearMap)) =
        nuclearTrace A := by
  have : HasApproximationProperty 𝕜 E₁ := HasApproximationProperty.of_continuousLinearEquiv T
  obtain ⟨lam, φ, x, hpres⟩ := hA
  have hconj := hpres.conj T
  refine ⟨hconj.isNuclearOperator, ?_⟩
  rw [nuclearTrace_eq_tsum hconj, nuclearTrace_eq_tsum hpres]
  refine tsum_congr fun m ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]

/-- **Conjugation invariance of the nuclear trace** (automorphism case): if `T : E₂ ≃L[𝕜] E₂` is a
continuous linear automorphism of a space with the approximation property and `A : E₂ →L[𝕜] E₂` is
nuclear, then `T⁻¹ ∘ A ∘ T` is nuclear and `nuclearTrace (T⁻¹ ∘ A ∘ T) = nuclearTrace A`. -/
theorem nuclearTrace_conj [HasApproximationProperty 𝕜 E₂]
    (T : E₂ ≃L[𝕜] E₂) {A : E₂ →L[𝕜] E₂} (hA : IsNuclearOperator A) :
    IsNuclearOperator (T.symm.toContinuousLinearMap.comp (A.comp T.toContinuousLinearMap)) ∧
      nuclearTrace (T.symm.toContinuousLinearMap.comp (A.comp T.toContinuousLinearMap)) =
        nuclearTrace A :=
  nuclearTrace_conj_equiv T hA

/-- **General cyclicity of the nuclear trace**: if `E₁` and `E₂` both have the approximation
property, `T : E₁ →L[𝕜] E₂` is continuous linear, and `A₀ : E₂ →L[𝕜] E₁` is nuclear, then both
`A₀ ∘L T : E₁ →L[𝕜] E₁` and `T ∘L A₀ : E₂ →L[𝕜] E₂` are nuclear and satisfy
`nuclearTrace (A₀.comp T) = nuclearTrace (T.comp A₀)`. -/
theorem nuclearTrace_comp_comm [HasApproximationProperty 𝕜 E₁] [HasApproximationProperty 𝕜 E₂]
    (T : E₁ →L[𝕜] E₂) {A₀ : E₂ →L[𝕜] E₁} (hA₀ : IsNuclearOperator A₀) :
    IsNuclearOperator (A₀.comp T) ∧ IsNuclearOperator (T.comp A₀) ∧
      nuclearTrace (A₀.comp T) = nuclearTrace (T.comp A₀) := by
  obtain ⟨lam, φ, y, hpres⟩ := hA₀
  have h₁ : IsNuclearPresentation (A₀.comp T) lam (fun m ↦ (φ m).comp T) y := hpres.comp_right T
  have h₂ : IsNuclearPresentation (T.comp A₀) lam φ (fun m ↦ T (y m)) := hpres.comp_left T
  refine ⟨h₁.isNuclearOperator, h₂.isNuclearOperator, ?_⟩
  rw [nuclearTrace_eq_tsum h₁, nuclearTrace_eq_tsum h₂]
  rfl

/-- **Picking up nuclear traces through continuous linear maps**: if `E₁` and `E₂` both have the
approximation property, `T : E₁ →L[𝕜] E₂` and `A₀ : E₂ →L[𝕜] E₁` are continuous linear with `A₀`
nuclear, and `A = T.comp A₀`, `A₁ = A₀.comp T`, then `A₁` and `A` are nuclear and
`nuclearTrace A₁ = nuclearTrace A`. This applies in particular whenever `T` is a continuous linear
injection witnessing `E₁` as a subspace of `E₂`. -/
theorem nuclearTrace_pickup_of_comp [HasApproximationProperty 𝕜 E₁] [HasApproximationProperty 𝕜 E₂]
    (T : E₁ →L[𝕜] E₂) {A : E₂ →L[𝕜] E₂} {A₁ : E₁ →L[𝕜] E₁} {A₀ : E₂ →L[𝕜] E₁}
    (hA : A = T.comp A₀) (hA₁ : A₁ = A₀.comp T) (hA₀ : IsNuclearOperator A₀) :
    IsNuclearOperator A₁ ∧ IsNuclearOperator A ∧ nuclearTrace A₁ = nuclearTrace A := by
  subst hA
  subst hA₁
  exact nuclearTrace_comp_comm T hA₀

end ConjugationAndPickup

section FiniteRankApproxComp

variable {𝕜 E₁ E₂ : Type*} [RCLike 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [IsTopologicalAddGroup E₁] [ContinuousSMul 𝕜 E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
  [IsTopologicalAddGroup E₂] [ContinuousSMul 𝕜 E₂]

/-- **Precompact-convergence approximation of `A₀`, `A₁ = A₀ ∘ T`, and `A = T ∘ A₀` with
matching finite-rank traces**: when `E₂` has the approximation property, any continuous linear map
`A₀ : E₂ →L[𝕜] E₁` can be approximated uniformly on precompact sets together with its compositions
`A₀ ∘ T` and `T ∘ A₀` by a finite-rank operator `R ∈ finiteRankCLM 𝕜 E₂ E₁` whose compositions
satisfy `finiteRankTrace 𝕜 (R.comp T) = finiteRankTrace 𝕜 (T.comp R)`. -/
theorem exists_finiteRank_approx_comp_trace [HasApproximationProperty 𝕜 E₂]
    (T : E₁ →L[𝕜] E₂) (A₀ : E₂ →L[𝕜] E₁)
    {K₁ : Set E₁} (hK₁ : IsPrecompactSet K₁) {K₂ : Set E₂} (hK₂ : IsPrecompactSet K₂)
    {U₁ : Set E₁} (hU₁ : U₁ ∈ 𝓝 (0 : E₁)) {U₂ : Set E₂} (hU₂ : U₂ ∈ 𝓝 (0 : E₂)) :
    ∃ R ∈ finiteRankCLM 𝕜 E₂ E₁,
      (∀ x ∈ K₁, (R.comp T) x - (A₀.comp T) x ∈ U₁) ∧
      (∀ y ∈ K₂, (T.comp R) y - (T.comp A₀) y ∈ U₂) ∧
      finiteRankTrace 𝕜 (R.comp T) = finiteRankTrace 𝕜 (T.comp R) := by
  have hK : IsPrecompactSet ((T '' K₁) ∪ K₂) := (hK₁.image_continuousLinearMap T).union hK₂
  have hV : U₁ ∩ T ⁻¹' U₂ ∈ 𝓝 (0 : E₁) :=
    Filter.inter_mem hU₁ (T.continuous.tendsto' 0 0 (map_zero T) hU₂)
  obtain ⟨R, hR_fin, hRK⟩ :=
    (inferInstance : HasApproximationProperty 𝕜 E₂).exists_mem_finiteRankCLM_sub_mem A₀ hK hV
  refine ⟨R, hR_fin, fun x hx ↦ ?_, fun y hy ↦ ?_, finiteRankTrace_comp_comm hR_fin T⟩
  · exact (hRK (T x) (Set.mem_union_left _ ⟨x, hx, rfl⟩)).1
  · have hy' := (hRK y (Set.mem_union_right _ hy)).2
    simpa only [Set.mem_preimage, ContinuousLinearMap.comp_apply, map_sub] using hy'

end FiniteRankApproxComp

/-! ### Section 3: Exact bridge to `ContinuousLinearMap.operatorTrace` on Hilbert spaces -/

section HilbertBridge

/-- Every trace-class operator on a complete Hilbert space over `[RCLike 𝕜]` is nuclear in the
sense of `LocallyConvex.IsNuclearOperator`, and conversely. -/
theorem isNuclearOperator_iff_mem_traceClass {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [CompleteSpace H]
    {A : H →L[𝕜] H} :
    IsNuclearOperator A ↔
      A ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule := by
  rw [isNuclearOperator_iff_mem_tauCeti_nuclearOperators,
    TauCeti.mem_nuclearOperators_iff_mem_traceClass]

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
  [CompleteSpace H]

/-- **Agreement of nuclear trace and Hilbert-space operator trace**: on any complete Hilbert space
`H` over `[RCLike 𝕜]`, for every nuclear (equivalently trace-class) operator `A : H →L[𝕜] H`,
`LocallyConvex.nuclearTrace A = A.operatorTrace`. -/
theorem nuclearTrace_eq_operatorTrace {A : H →L[𝕜] H} (hA : IsNuclearOperator A) :
    nuclearTrace A = A.operatorTrace := by
  have : HasApproximationProperty 𝕜 H := HasApproximationProperty.of_innerProductSpace
  obtain ⟨lam, φ, x, hpres⟩ := hA
  obtain ⟨B, hB, -, hxB⟩ := hpres.2.2.1
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_bound_of_equicontinuous_isVonNBounded hpres.2.1
    ((NormedSpace.isVonNBounded_iff ℝ).2 (Metric.isBounded_closedBall (x := (0 : H)) (r := 1)))
  have hφ_norm : ∀ m, ‖φ m‖ ≤ Cφ := fun m ↦
    ContinuousLinearMap.opNorm_le_bound _ hCφ0 fun v ↦ by
      by_cases hv : v = 0
      · simp [hv]
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
        have hu : (‖v‖⁻¹ : ℝ) • v ∈ Metric.closedBall (0 : H) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.2 hv_pos), inv_mul_cancel₀ hv_pos.ne']
        have hle := hCφ m _ hu
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, norm_smul, RCLike.norm_ofReal,
          abs_of_pos (inv_pos.2 hv_pos), inv_mul_eq_div, div_le_iff₀ hv_pos] at hle
        exact hle
  obtain ⟨Cx, hCx⟩ := (Metric.isBounded_iff_subset_closedBall (0 : H)).1
    ((NormedSpace.isVonNBounded_iff ℝ).1 hB.isBoundedDisk.isVonNBounded)
  have hCx0 : 0 ≤ Cx := by
    have h0 := hCx hB.isBoundedDisk.zero_mem
    simpa [Metric.mem_closedBall] using h0
  have hx_norm : ∀ m, ‖x m‖ ≤ Cx := fun m ↦ by
    have hm := hCx (hxB m)
    simpa [Metric.mem_closedBall, dist_zero_right] using hm
  let T : ℕ → H →L[𝕜] H := fun m ↦ (lam m • φ m).smulRight (x m)
  have hT_enorm : ∀ m, (T m).nuclearENorm ≤ ENNReal.ofReal (‖lam m‖ * (Cφ * Cx)) := fun m ↦ by
    rw [ContinuousLinearMap.nuclearENorm_smulRight, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _), norm_smul]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      ‖lam m‖ * ‖φ m‖ * ‖x m‖ ≤ ‖lam m‖ * Cφ * Cx := by
        gcongr
        · exact hφ_norm m
        · exact hx_norm m
      _ = ‖lam m‖ * (Cφ * Cx) := by ring
  have hT_tc : ∀ m,
      T m ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule :=
    fun m ↦ by
      rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
        TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass]
      exact (hT_enorm m).trans_lt ENNReal.ofReal_lt_top
  let Tc : ℕ → ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).Carrier :=
    fun m ↦ ⟨T m, hT_tc m⟩
  have hTc_norm : ∀ m, ‖Tc m‖ ≤ ‖lam m‖ * (Cφ * Cx) := fun m ↦ by
    rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hT_enorm m)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hTc_sum : Summable Tc :=
    Summable.of_norm_bounded (hpres.1.mul_right (Cφ * Cx)) hTc_norm
  let S : ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).Carrier := ∑' m, Tc m
  have hS_eq : S.toContinuousLinearMap = A := by
    have hclm :=
      (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
        ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H)).hasSum hTc_sum.hasSum
    ext v
    have hv := (ContinuousLinearMap.apply 𝕜 H v).hasSum hclm
    have hv' : HasSum (fun m ↦ lam m • φ m v • x m) (S.toContinuousLinearMap v) := by
      simpa only [ContinuousLinearMap.apply_apply,
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply, S, Tc, T,
        ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, smul_smul] using hv
    exact hv'.unique (hpres.2.2.2 v)
  have htr_sum := (TauCeti.traceClassTraceCLM 𝕜 H).hasSum hTc_sum.hasSum
  have htr_term : ∀ m, TauCeti.traceClassTraceCLM 𝕜 H (Tc m) = lam m * φ m (x m) := fun m ↦ by
    rw [TauCeti.traceClassTraceCLM_apply]
    change (T m).operatorTrace = lam m * φ m (x m)
    let u : H := (InnerProductSpace.toDual 𝕜 H).symm (lam m • φ m)
    have hTm : T m = InnerProductSpace.rankOne 𝕜 (x m) u := by
      ext v
      simp [T, u, InnerProductSpace.rankOne_apply, InnerProductSpace.toDual_symm_apply]
    rw [hTm, ContinuousLinearMap.operatorTrace_rankOne]
    simp [u, smul_eq_mul]
  simp_rw [htr_term] at htr_sum
  rw [nuclearTrace_eq_tsum hpres, htr_sum.tsum_eq, TauCeti.traceClassTraceCLM_apply]
  exact congr_arg ContinuousLinearMap.operatorTrace hS_eq

end HilbertBridge

end LocallyConvex
