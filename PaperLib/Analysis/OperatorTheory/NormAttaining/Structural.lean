module

public import PaperLib.Analysis.OperatorTheory.NormAttaining.Closure
public import PaperLib.Analysis.NormaloidOperator.Basic

import PaperLib.Analysis.NormaloidOperator.Hyponormal
import TauCeti.Analysis.Fredholm.Adjoint
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive

/-!
# Structural Consequences of the Canonical Positive Closure Decomposition

This module proves the structural consequences of the canonical positive decomposition
`T = α • 1 - K₁ + K₂` for operators in `closure 𝒜𝒩` on complex Hilbert spaces, together with a
nontrivial positive non-vacuity witness on `ℓ²(ℕ, ℂ)`.

## Main declarations

In `PaperLib.ContinuousLinearMap`:
* Kernel, compactness, Weyl, and Fredholm consequences:
  `ker_le_ker_of_eq_smul_sub_add`, `apply_eq_smul_of_mem_ker_of_eq_smul_sub_add`,
  `ker_ne_bot_iff_norm_eq_of_eq_smul_sub_add`, `not_isCompactOperator_iff_pos_of_eq_smul_sub_add`,
  `isWeyl_of_not_isCompactOperator_of_eq_smul_sub_add`,
  `finiteDimensional_ker_and_isClosed_range_of_mem_closure_an`.
* Reducing decomposition and adjoint criterion:
  `isReducing_ker_of_eq_smul_sub_add`, `restrict_eq_of_eq_smul_sub_add`,
  `adjoint_mem_closure_isAbsolutelyNormAttaining_iff`.
* Non-vacuity witness on `ℓ²(ℕ, ℂ)`:
  `exists_canonicalPositiveClosureWitness_l2`.

In `PaperLib`:
* Invertibility and imaginary shifts:
  `PaperLib.Units.inv_mem_closure_isAbsolutelyNormAttaining`,
  `PaperLib.IsSelfAdjoint.add_smul_I_mem_closure_isAbsolutelyNormAttaining`.
-/

public section

open Filter Set Submodule Topology _root_.ContinuousLinearMap
open scoped InnerProduct InnerProductSpace NNReal

namespace PaperLib

namespace ContinuousLinearMap

/-! ### Section 1: Kernel, compactness, Weyl, and Fredholm structural consequences -/

section StructuralProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private local instance instStructuralCalkinCFC :
    ContinuousFunctionalCalculus ℂ (CalkinAlgebra ℂ H) IsStarNormal :=
  IsStarNormal.instContinuousFunctionalCalculus

private lemma isSelfAdjoint_real_smul_one_clm' (c : ℝ) :
    IsSelfAdjoint ((c : ℂ) • (1 : H →L[ℂ] H)) := by
  rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, star_one]

private lemma calkinMk_eq_smul_of_ess {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {α : ℝ}
    (hess : essentialSpectrum ℂ T = {(α : ℂ)}) :
    calkinMk ℂ H T = (α : ℂ) • (1 : CalkinAlgebra ℂ H) := by
  rw [← calkinStarAlgHom_apply]
  have hspec : spectrum ℂ (calkinStarAlgHom H T) ⊆ {(α : ℂ)} := by
    rw [calkinStarAlgHom_apply, ← essentialSpectrum_eq_spectrum_calkinMk, hess]
  have := hT.isStarNormal.map (calkinStarAlgHom H)
  have heq := CFC.eq_algebraMap_of_spectrum_subset_singleton (calkinStarAlgHom H T) (α : ℂ) hspec
  simpa [Algebra.algebraMap_eq_smul_one] using heq

private lemma ker_mem_smul_of_eq_smul_sub_add {T K₁ K₂ : H →L[ℂ] H} {α : ℝ} (hα : 0 ≤ α)
    (hK₁ : K₁.IsPositive) (hK₂ : K₂.IsPositive) (hK₁K₂ : K₁ ∘L K₂ = 0)
    (hT_eq : T = (α : ℂ) • (1 : H →L[ℂ] H) - K₁ + K₂) {x : H} (hx : x ∈ T.ker) :
    K₂ x = 0 ∧ K₁ x = (α : ℂ) • x := by
  have hK₂K₁ : K₂ ∘L K₁ = 0 := by
    have h := congrArg adjoint hK₁K₂
    rwa [adjoint_comp, hK₂.isSelfAdjoint.adjoint_eq, hK₁.isSelfAdjoint.adjoint_eq, map_zero] at h
  have hTx : (α : ℂ) • x - K₁ x + K₂ x = 0 := by
    have hx0 : T x = 0 := LinearMap.mem_ker.mp hx
    simpa only [hT_eq, add_apply, sub_apply, smul_apply, one_apply_eq_self] using hx0
  have hK₂_eq : (α : ℂ) • K₂ x + K₂ (K₂ x) = 0 := by
    have h := congrArg K₂ hTx
    have hK₂K₁x : K₂ (K₁ x) = 0 := congrArg (fun S : H →L[ℂ] H ↦ S x) hK₂K₁
    simp only [map_add, map_sub, map_smul, map_zero, hK₂K₁x, sub_zero] at h
    exact h
  have hinn : α * (⟪K₂ x, x⟫_ℂ).re + ‖K₂ x‖ ^ 2 = 0 := by
    have hre := congrArg (fun z : H ↦ (⟪z, x⟫_ℂ).re) hK₂_eq
    simp only [inner_add_left, Complex.add_re, inner_smul_left, Complex.conj_ofReal,
      Complex.re_ofReal_mul, inner_zero_left, Complex.zero_re] at hre
    have hsym : (⟪K₂ (K₂ x), x⟫_ℂ).re = ‖K₂ x‖ ^ 2 := by
      have h1 : ⟪K₂ (K₂ x), x⟫_ℂ = ⟪K₂ x, K₂ x⟫_ℂ := hK₂.isSymmetric (K₂ x) x
      rw [h1]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (K₂ x)
    rw [hsym] at hre
    exact hre
  have hK₂x0 : K₂ x = 0 := by
    have h1 : 0 ≤ α * (⟪K₂ x, x⟫_ℂ).re := mul_nonneg hα (hK₂.re_inner_nonneg_left x)
    have h2 : 0 ≤ ‖K₂ x‖ ^ 2 := sq_nonneg _
    have hsq : ‖K₂ x‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  refine ⟨hK₂x0, ?_⟩
  rw [hK₂x0, add_zero, sub_eq_zero] at hTx
  exact hTx.symm

/-- If `T = α • 1 - K₁ + K₂` with `α ≥ 0`, `K₁, K₂` positive, and `K₁ ∘L K₂ = 0`, then
`ker T ≤ ker K₂`. -/
theorem ker_le_ker_of_eq_smul_sub_add {T K₁ K₂ : H →L[ℂ] H} {α : ℝ} (hα : 0 ≤ α)
    (hK₁ : K₁.IsPositive) (hK₂ : K₂.IsPositive) (hK₁K₂ : K₁ ∘L K₂ = 0)
    (hT_eq : T = (α : ℂ) • (1 : H →L[ℂ] H) - K₁ + K₂) :
    T.ker ≤ K₂.ker := fun _ hx ↦
  (ker_mem_smul_of_eq_smul_sub_add hα hK₁ hK₂ hK₁K₂ hT_eq hx).1

/-- If `T = α • 1 - K₁ + K₂` with `α ≥ 0`, `K₁, K₂` positive, and `K₁ ∘L K₂ = 0`, then every
`x ∈ ker T` satisfies `K₁ x = (α : ℂ) • x`. -/
theorem apply_eq_smul_of_mem_ker_of_eq_smul_sub_add {T K₁ K₂ : H →L[ℂ] H} {α : ℝ} (hα : 0 ≤ α)
    (hK₁ : K₁.IsPositive) (hK₂ : K₂.IsPositive) (hK₁K₂ : K₁ ∘L K₂ = 0)
    (hT_eq : T = (α : ℂ) • (1 : H →L[ℂ] H) - K₁ + K₂) {x : H} (hx : x ∈ T.ker) :
    K₁ x = (α : ℂ) • x :=
  (ker_mem_smul_of_eq_smul_sub_add hα hK₁ hK₂ hK₁K₂ hT_eq hx).2

/-- For a canonical positive decomposition `T = α • 1 - K₁ + K₂` with `α > 0` and `K₁ ≤ α • 1`,
`T` has nontrivial kernel iff `‖K₁‖ = α`. -/
theorem ker_ne_bot_iff_norm_eq_of_eq_smul_sub_add {T K₁ K₂ : H →L[ℂ] H} {α : ℝ}
    (hα : 0 < α) (hK₁ : K₁.IsPositive) (hK₂ : K₂.IsPositive) (hK₁_c : IsCompactOperator K₁)
    (hK₁K₂ : K₁ ∘L K₂ = 0) (hK₁_le : K₁ ≤ (α : ℂ) • (1 : H →L[ℂ] H))
    (hT_eq : T = (α : ℂ) • (1 : H →L[ℂ] H) - K₁ + K₂) :
    T.ker ≠ ⊥ ↔ ‖K₁‖ = α := by
  have hK₁_norm_le : ‖K₁‖ ≤ α :=
    (CStarAlgebra.norm_le_norm_of_le_of_nonneg hK₁_le (nonneg_iff_isPositive.mpr hK₁)).trans
      ((norm_smul_le (α : ℂ) (1 : H →L[ℂ] H)).trans (by
        rw [Complex.norm_real, Real.norm_of_nonneg hα.le]
        exact mul_le_of_le_one_right hα.le _root_.ContinuousLinearMap.norm_id_le))
  constructor
  · intro hne
    obtain ⟨x, hx_ker, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hK₁x := apply_eq_smul_of_mem_ker_of_eq_smul_sub_add hα.le hK₁ hK₂ hK₁K₂ hT_eq hx_ker
    have hge : α ≤ ‖K₁‖ := by
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have h1 : α * ‖x‖ = ‖K₁ x‖ := by
        rw [hK₁x, norm_smul, Complex.norm_real, Real.norm_of_nonneg hα.le]
      have h2 := K₁.le_opNorm x
      nlinarith
    exact le_antisymm hK₁_norm_le hge
  · intro hnorm
    have hN : Nontrivial H := by
      by_contra h
      have : Subsingleton H := not_nontrivial_iff_subsingleton.mp h
      rw [Subsingleton.elim K₁ 0, norm_zero] at hnorm
      linarith
    have hNA : IsNormAttaining K₁ := PaperLib.IsCompactOperator.isNormAttaining hK₁_c
    rw [IsPositive.isNormAttaining_iff_ker_sub_norm_ne_bot hK₁, hnorm] at hNA
    obtain ⟨x, hx_ker, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNA
    have hK₁x : K₁ x = (α : ℂ) • x := sub_eq_zero.mp hx_ker
    have hK₂K₁ : K₂ ∘L K₁ = 0 := by
      have h := congrArg adjoint hK₁K₂
      rwa [adjoint_comp, hK₂.isSelfAdjoint.adjoint_eq, hK₁.isSelfAdjoint.adjoint_eq,
        map_zero] at h
    have hK₂x : K₂ x = 0 := by
      have h1 : (α : ℂ) • K₂ x = 0 := by
        have h := congrArg (fun S : H →L[ℂ] H ↦ S x) hK₂K₁
        simpa only [comp_apply, zero_apply, hK₁x, map_smul] using h
      exact (smul_eq_zero_iff_right (Complex.ofReal_ne_zero.mpr hα.ne')).mp h1
    have hTx : T x = 0 := by
      rw [hT_eq, add_apply, sub_apply, smul_apply, one_apply_eq_self, hK₁x, hK₂x, sub_self,
        zero_add]
    exact fun hbot ↦ hx0 ((Submodule.mem_bot ℂ).mp (hbot ▸ hTx))

omit [CompleteSpace H] in
/-- On an infinite-dimensional complex Hilbert space, for `T = α • 1 - K₁ + K₂` with `K₁, K₂`
compact and `0 ≤ α`, `T` is non-compact iff `0 < α`. -/
theorem not_isCompactOperator_iff_pos_of_eq_smul_sub_add (hH : ¬ FiniteDimensional ℂ H)
    {T K₁ K₂ : H →L[ℂ] H} {α : ℝ} (hα : 0 ≤ α)
    (hK₁_c : IsCompactOperator K₁) (hK₂_c : IsCompactOperator K₂)
    (hT_eq : T = (α : ℂ) • (1 : H →L[ℂ] H) - K₁ + K₂) :
    ¬ IsCompactOperator T ↔ 0 < α := by
  have hdiff : IsCompactOperator (T - (α : ℂ) • (1 : H →L[ℂ] H)) := by
    have heq : T - (α : ℂ) • (1 : H →L[ℂ] H) = K₂ - K₁ := by rw [hT_eq]; abel
    rw [heq]; exact hK₂_c.sub hK₁_c
  constructor
  · intro hnc
    refine lt_of_le_of_ne hα fun h0 ↦ hnc ?_
    subst h0; simpa using hdiff
  · intro hpos hTc
    have h1 : IsCompactOperator ((1 : H →L[ℂ] H)) := by
      have hsm : IsCompactOperator ((α : ℂ) • (1 : H →L[ℂ] H)) := by
        have heq : (α : ℂ) • (1 : H →L[ℂ] H) = T - (T - (α : ℂ) • (1 : H →L[ℂ] H)) := by abel
        rw [heq]; exact hTc.sub hdiff
      have hsm' : IsCompactOperator (((α : ℂ)⁻¹ • ((α : ℂ) • (1 : H →L[ℂ] H))) : H →L[ℂ] H) :=
        hsm.smul (α : ℂ)⁻¹
      have heq1 : ((α : ℂ)⁻¹ • ((α : ℂ) • (1 : H →L[ℂ] H))) = (1 : H →L[ℂ] H) := by
        rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'), one_smul]
      rwa [heq1] at hsm'
    exact hH (FiniteDimensional.of_isCompactOperator_id h1)

/-- For `T = α • 1 - K₁ + K₂` with `K₁, K₂` compact and `0 ≤ α`, if `T` is not compact on an
infinite-dimensional complex Hilbert space `H`, then `T` is Weyl (`IsFredholm` of index `0`). -/
theorem isWeyl_of_not_isCompactOperator_of_eq_smul_sub_add (hH : ¬ FiniteDimensional ℂ H)
    {T K₁ K₂ : H →L[ℂ] H} {α : ℝ} (hα : 0 ≤ α)
    (hK₁_c : IsCompactOperator K₁) (hK₂_c : IsCompactOperator K₂)
    (hT_eq : T = (α : ℂ) • (1 : H →L[ℂ] H) - K₁ + K₂) (hnc : ¬ IsCompactOperator T) :
    T.IsWeyl := by
  have hpos := (not_isCompactOperator_iff_pos_of_eq_smul_sub_add hH hα hK₁_c hK₂_c hT_eq).mp hnc
  have hunit : IsUnit ((α : ℂ) • (1 : H →L[ℂ] H)) := by
    refine ⟨⟨(α : ℂ) • (1 : H →L[ℂ] H), ((α⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H), ?_, ?_⟩, rfl⟩
    · rw [smul_mul_smul_comm, mul_one, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne',
        Complex.ofReal_one, one_smul]
    · rw [smul_mul_smul_comm, mul_one, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne',
        Complex.ofReal_one, one_smul]
  have heq : T = (α : ℂ) • (1 : H →L[ℂ] H) + (K₂ - K₁) := by rw [hT_eq]; abel
  rw [heq]
  exact hunit.isWeyl.add_of_isCompactOperator (hK₂_c.sub hK₁_c)

/-- Any non-compact operator `S ∈ closure 𝒜𝒩(H)` has finite-dimensional kernel and closed range. -/
theorem finiteDimensional_ker_and_isClosed_range_of_mem_closure_an
    (hH : ¬ FiniteDimensional ℂ H) {S : H →L[ℂ] H}
    (hS : S ∈ closure {R : H →L[ℂ] H | IsAbsolutelyNormAttaining R})
    (hnc : ¬ IsCompactOperator S) :
    FiniteDimensional ℂ S.ker ∧ IsClosed (S.range : Set H) := by
  have hmod : S.modulus ∈ closure {R : H →L[ℂ] H | IsAbsolutelyNormAttaining R} :=
    (mem_closure_isAbsolutelyNormAttaining_iff_modulus S).mp hS
  obtain ⟨α, K₁, K₂, hα, _, _, hK₁_c, hK₂_c, _, _, hmod_eq⟩ :=
    (IsPositive.mem_closure_an_iff_exists_compact_sub_compact hH S.isPositive_modulus).mp hmod
  have hmod_nc : ¬ IsCompactOperator S.modulus := fun hc ↦ hnc (by
    rw [← S.polarFactor_comp_modulus]; exact hc.clm_comp S.polarFactor)
  have hweyl := isWeyl_of_not_isCompactOperator_of_eq_smul_sub_add hH hα hK₁_c hK₂_c hmod_eq hmod_nc
  have hfred : S.modulus.IsFredholm := hweyl.isFredholm
  have hker_fin : FiniteDimensional ℂ S.ker := by rw [← S.ker_modulus]; exact hfred.finite_ker
  refine ⟨hker_fin, ?_⟩
  have hmod_closed : IsClosed (S.modulus.range : Set H) := hfred.isClosed_range
  have hmod_rng : (S.modulus.range : Set H) = (S.kerᗮ : Set H) := by
    have hsub : S.modulus.range = S.kerᗮ := by
      rw [← S.topologicalClosure_range_modulus, hmod_closed.submodule_topologicalClosure_eq]
    exact congrArg SetLike.coe hsub
  have hS_rng : (S.range : Set H) = Set.range (S.polarFactor ∘L S.kerᗮ.subtypeL) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have hx_orth : S.modulus x ∈ S.kerᗮ := by
        have h : S.modulus x ∈ S.modulus.range := ⟨x, rfl⟩
        rwa [← SetLike.mem_coe, hmod_rng, SetLike.mem_coe] at h
      refine ⟨⟨S.modulus x, hx_orth⟩, ?_⟩
      exact S.polarFactor_modulus_apply x
    · rintro ⟨⟨z, hz⟩, rfl⟩
      have hz_rng : z ∈ S.modulus.range := by
        rw [← SetLike.mem_coe, hmod_rng]; exact hz
      obtain ⟨x, rfl⟩ := hz_rng
      exact ⟨x, (S.polarFactor_modulus_apply x).symm⟩
  rw [hS_rng]
  have : CompleteSpace S.kerᗮ := (Submodule.isClosed_orthogonal S.ker).completeSpace_coe
  have hisom : Isometry (S.polarFactor ∘L S.kerᗮ.subtypeL) := by
    refine AddMonoidHomClass.isometry_of_norm _ fun x ↦ ?_
    change ‖S.polarFactor (x : H)‖ = ‖x‖
    exact S.norm_polarFactor_apply x.2
  exact hisom.isClosedEmbedding.isClosed_range

/-! ### Section 2: Reducing decomposition, invertibility, imaginary shifts, and adjoints -/

/-- For a canonical positive decomposition `T = α • 1 - K₁ + K₂`, `M := K₁.ker` reduces `K₁`, `K₂`,
and `T`. -/
theorem isReducing_ker_of_eq_smul_sub_add {T K₁ K₂ : H →L[ℂ] H} {α : ℝ}
    (hK₁ : K₁.IsPositive) (hK₂ : K₂.IsPositive) (hK₁K₂ : K₁ ∘L K₂ = 0)
    (hT_eq : T = (α : ℂ) • (1 : H →L[ℂ] H) - K₁ + K₂) :
    K₁.ker.IsReducing (K₁ : Module.End ℂ H) ∧
      K₁.ker.IsReducing (K₂ : Module.End ℂ H) ∧
      K₁.ker.IsReducing (T : Module.End ℂ H) := by
  have hK₁_inv : K₁.ker ∈ Module.End.invtSubmodule (K₁ : Module.End ℂ H) := by
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro x hx
    change K₁ (K₁ x) = 0
    rw [show K₁ x = 0 from LinearMap.mem_ker.mp hx, map_zero]
  have hK₂_inv : K₁.ker ∈ Module.End.invtSubmodule (K₂ : Module.End ℂ H) := by
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro x hx
    change K₁ (K₂ x) = 0
    exact congrArg (fun S : H →L[ℂ] H ↦ S x) hK₁K₂
  have hT_sa : IsSelfAdjoint T := by
    rw [hT_eq]
    exact ((isSelfAdjoint_real_smul_one_clm' α).sub hK₁.isSelfAdjoint).add hK₂.isSelfAdjoint
  have hK₁_red := (hK₁.isSymmetric.isReducing_iff_mem_invtSubmodule K₁.ker).mpr hK₁_inv
  have hK₂_red := (hK₂.isSymmetric.isReducing_iff_mem_invtSubmodule K₁.ker).mpr hK₂_inv
  have hT_inv : K₁.ker ∈ Module.End.invtSubmodule (T : Module.End ℂ H) := by
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro x hx
    have h1 := (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp hK₁_inv x hx
    have h2 := (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp hK₂_inv x hx
    have heq : T x = (α : ℂ) • x - K₁ x + K₂ x := by rw [hT_eq]; rfl
    change T x ∈ K₁.ker
    rw [heq]
    exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hx) h1) h2
  have hT_red := (hT_sa.isSymmetric.isReducing_iff_mem_invtSubmodule K₁.ker).mpr hT_inv
  exact ⟨hK₁_red, hK₂_red, hT_red⟩

/-- Restriction formulas on `M := K₁.ker` and `Mᗮ` for a canonical positive decomposition
`T = α • 1 - K₁ + K₂`. -/
theorem restrict_eq_of_eq_smul_sub_add {T K₁ K₂ : H →L[ℂ] H} {α : ℝ}
    (hK₁ : K₁.IsPositive) (hK₂ : K₂.IsPositive) (hK₁K₂ : K₁ ∘L K₂ = 0)
    (hT_eq : T = (α : ℂ) • (1 : H →L[ℂ] H) - K₁ + K₂) :
    let hred := isReducing_ker_of_eq_smul_sub_add hK₁ hK₂ hK₁K₂ hT_eq
    K₁.restrict hred.1.mapsTo = 0 ∧
      K₂.restrict hred.2.1.orthogonal_mapsTo = 0 ∧
      T.restrict hred.2.2.mapsTo =
        (α : ℂ) • (1 : K₁.ker →L[ℂ] K₁.ker) + K₂.restrict hred.2.1.mapsTo ∧
      T.restrict hred.2.2.orthogonal_mapsTo =
        (α : ℂ) • (1 : K₁.kerᗮ →L[ℂ] K₁.kerᗮ) - K₁.restrict hred.1.orthogonal_mapsTo := by
  intro hred
  have hK₂_orth_zero : ∀ x ∈ K₁.kerᗮ, K₂ x = 0 := by
    have hK₂K₁ : K₂ ∘L K₁ = 0 := by
      have h := congrArg adjoint hK₁K₂
      rwa [adjoint_comp, hK₂.isSelfAdjoint.adjoint_eq, hK₁.isSelfAdjoint.adjoint_eq,
        map_zero] at h
    have hcl : K₁.kerᗮ = K₁.range.topologicalClosure := by
      have hker_adj : K₁.ker = (K₁†).ker := by rw [hK₁.isSelfAdjoint.adjoint_eq]
      rw [hker_adj, ← K₁.orthogonal_range, Submodule.orthogonal_orthogonal_eq_closure]
    intro x hx
    rw [hcl] at hx
    have hzero_on : K₁.range ≤ K₂.ker := by
      rintro _ ⟨y, rfl⟩
      exact congrArg (fun S : H →L[ℂ] H ↦ S y) hK₂K₁
    have hcl_sub : K₁.range.topologicalClosure ≤ K₂.ker :=
      Submodule.topologicalClosure_minimal K₁.range hzero_on K₂.isClosed_ker
    exact hcl_sub hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨x, hx⟩; exact LinearMap.mem_ker.mp hx
  · ext ⟨x, hx⟩; exact hK₂_orth_zero x hx
  · ext ⟨x, hx⟩
    have hKx : K₁ x = 0 := LinearMap.mem_ker.mp hx
    have h1 : (T.restrict hred.2.2.mapsTo ⟨x, hx⟩ : H) = T x := rfl
    have h2 : (((α : ℂ) • (1 : K₁.ker →L[ℂ] K₁.ker) + K₂.restrict hred.2.1.mapsTo) ⟨x, hx⟩ : H) =
        (α : ℂ) • x + K₂ x := rfl
    rw [h1, h2, hT_eq]
    simp [hKx]
  · ext ⟨x, hx⟩
    have hK₂x : K₂ x = 0 := hK₂_orth_zero x hx
    have h1 : (T.restrict hred.2.2.orthogonal_mapsTo ⟨x, hx⟩ : H) = T x := rfl
    have h2 : (((α : ℂ) • (1 : K₁.kerᗮ →L[ℂ] K₁.kerᗮ) -
        K₁.restrict hred.1.orthogonal_mapsTo) ⟨x, hx⟩ : H) = (α : ℂ) • x - K₁ x := rfl
    rw [h1, h2, hT_eq]
    simp [hK₂x]

end StructuralProperties

end ContinuousLinearMap

section InvertibleAndSelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `u : (H →L[ℂ] H)ˣ` lies in `closure 𝒜𝒩(H)`, then so does its inverse `↑u⁻¹`. -/
theorem Units.inv_mem_closure_isAbsolutelyNormAttaining (u : (H →L[ℂ] H)ˣ)
    (hu : (u : H →L[ℂ] H) ∈
      closure {S : H →L[ℂ] H | ContinuousLinearMap.IsAbsolutelyNormAttaining S}) :
    (↑u⁻¹ : H →L[ℂ] H) ∈
      closure {S : H →L[ℂ] H | ContinuousLinearMap.IsAbsolutelyNormAttaining S} := by
  by_cases hH : FiniteDimensional ℂ H
  · exact ContinuousLinearMap.mem_closure_isAbsolutelyNormAttaining_of_finiteDimensional _
  · let S : H →L[ℂ] H := u
    have hS_unit : IsUnit S := u.isUnit
    have hmod_an : S.modulus ∈
        closure {R : H →L[ℂ] H | ContinuousLinearMap.IsAbsolutelyNormAttaining R} :=
      (ContinuousLinearMap.mem_closure_isAbsolutelyNormAttaining_iff_modulus S).mp hu
    obtain ⟨α, hα_nn, hess⟩ :=
      (ContinuousLinearMap.IsPositive.mem_closure_an_iff_essentialSpectrum_eq_singleton hH
        S.isPositive_modulus).mp hmod_an
    have hmod_unit : IsUnit S.modulus := by
      have h1 : IsUnit (S† ∘L S) := (isUnit_star.mpr hS_unit).mul hS_unit
      rw [← S.modulus_comp_modulus] at h1
      change IsUnit (S.modulus * S.modulus) at h1
      exact ((Commute.refl S.modulus).isUnit_mul_iff.mp h1).1
    have hα_pos : 0 < α := by
      refine lt_of_le_of_ne hα_nn fun h0 ↦ ?_
      have h0ess : (0 : ℂ) ∈ essentialSpectrum ℂ S.modulus := by rw [hess, ← h0]; simp
      have hnot : (0 : ℂ) ∉ essentialSpectrum ℂ S.modulus := by
        rw [mem_essentialSpectrum_iff, not_not, zero_smul, sub_zero]
        exact hmod_unit.isBrowder.isFredholm
      exact hnot h0ess
    obtain ⟨v, hv⟩ := hmod_unit
    have hv_inv : (↑v⁻¹ : H →L[ℂ] H) ∘L S.modulus = 1 := by rw [← hv]; exact v.inv_val
    have hv_val : S.modulus ∘L (↑v⁻¹ : H →L[ℂ] H) = 1 := by rw [← hv]; exact v.val_inv
    let U : H →L[ℂ] H := S.polarFactor
    have hUUa : U ∘L U† = 1 := by
      rw [polarFactor_comp_adjoint_polarFactor]
      have htop : S.range = ⊤ := eq_top_iff.mpr fun y _ ↦
        ⟨(↑u⁻¹ : H →L[ℂ] H) y, congrArg (fun R : H →L[ℂ] H ↦ R y) u.val_inv⟩
      ext x
      exact Submodule.starProjection_eq_self_iff.mpr
        (Submodule.le_topologicalClosure _ (htop ▸ Submodule.mem_top))
    have hUaU : U† ∘L U = 1 := by
      rw [adjoint_polarFactor_comp_polarFactor]
      have hbot : S.ker = ⊥ := LinearMap.ker_eq_bot.mpr fun x y hxy ↦ by
        have h1 : (↑u⁻¹ : H →L[ℂ] H) (S x) = (↑u⁻¹ : H →L[ℂ] H) (S y) := congrArg _ hxy
        simpa only [← comp_apply, show (↑u⁻¹ : H →L[ℂ] H) ∘L S = 1 from u.inv_val,
          one_apply_eq_self] using h1
      ext x
      exact Submodule.starProjection_eq_self_iff.mpr fun y hy ↦ by
        have hy0 : y = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ hy)
        simp [hy0]
    have hv_eq : (↑u⁻¹ : H →L[ℂ] H) = (↑v⁻¹ : H →L[ℂ] H) ∘L U† := by
      have hS_eq : S = U ∘L S.modulus := S.polarFactor_comp_modulus.symm
      have h1 : ((↑v⁻¹ : H →L[ℂ] H) ∘L U†) ∘L S = 1 := by
        calc ((↑v⁻¹ : H →L[ℂ] H) ∘L U†) ∘L S
            = ((↑v⁻¹ : H →L[ℂ] H) ∘L U†) ∘L (U ∘L S.modulus) := by conv_lhs => rhs; rw [hS_eq]
          _ = (↑v⁻¹ : H →L[ℂ] H) ∘L ((U† ∘L U) ∘L S.modulus) := by simp only [comp_assoc]
          _ = (↑v⁻¹ : H →L[ℂ] H) ∘L S.modulus := by
              rw [hUaU, ← _root_.ContinuousLinearMap.mul_def (1 : H →L[ℂ] H), one_mul]
          _ = 1 := hv_inv
      have h2 := congrArg (· ∘L (↑u⁻¹ : H →L[ℂ] H)) h1
      have hSu : S ∘L (↑u⁻¹ : H →L[ℂ] H) = 1 := u.val_inv
      rw [comp_assoc, hSu, ← _root_.ContinuousLinearMap.mul_def _ (1 : H →L[ℂ] H), mul_one,
        ← _root_.ContinuousLinearMap.mul_def (1 : H →L[ℂ] H), one_mul] at h2
      exact h2.symm
    have hvinv_sa : IsSelfAdjoint (↑v⁻¹ : H →L[ℂ] H) := by
      have h1 : (↑v⁻¹ : H →L[ℂ] H)† ∘L S.modulus = 1 := by
        have h := congrArg adjoint hv_val
        rwa [adjoint_comp, S.isSelfAdjoint_modulus.adjoint_eq, adjoint_one] at h
      rw [IsSelfAdjoint, star_eq_adjoint]
      calc (↑v⁻¹ : H →L[ℂ] H)†
          = (↑v⁻¹ : H →L[ℂ] H)† ∘L (S.modulus ∘L (↑v⁻¹ : H →L[ℂ] H)) := by
              rw [hv_val, ← _root_.ContinuousLinearMap.mul_def _ (1 : H →L[ℂ] H), mul_one]
        _ = ((↑v⁻¹ : H →L[ℂ] H)† ∘L S.modulus) ∘L (↑v⁻¹ : H →L[ℂ] H) := (comp_assoc _ _ _).symm
        _ = (↑v⁻¹ : H →L[ℂ] H) := by
              rw [h1, ← _root_.ContinuousLinearMap.mul_def (1 : H →L[ℂ] H), one_mul]
    have hvinv_pos : (↑v⁻¹ : H →L[ℂ] H).IsPositive := by
      have h1 : (↑v⁻¹ : H →L[ℂ] H) = (↑v⁻¹ : H →L[ℂ] H)† ∘L (S.modulus ∘L (↑v⁻¹ : H →L[ℂ] H)) := by
        rw [hvinv_sa.adjoint_eq, hv_val,
          ← _root_.ContinuousLinearMap.mul_def _ (1 : H →L[ℂ] H), mul_one]
      rw [h1, ← comp_assoc]
      exact S.isPositive_modulus.adjoint_conj _
    have hmod_inv : (↑u⁻¹ : H →L[ℂ] H).modulus = U ∘L (↑v⁻¹ : H →L[ℂ] H) ∘L U† := by
      have hpos_conj : (U ∘L (↑v⁻¹ : H →L[ℂ] H) ∘L U†).IsPositive := by
        simpa only [adjoint_adjoint] using hvinv_pos.adjoint_conj (U†)
      refine (eq_modulus_iff.mpr ⟨hpos_conj, ?_⟩).symm
      calc (U ∘L (↑v⁻¹ : H →L[ℂ] H) ∘L U†) ∘L (U ∘L (↑v⁻¹ : H →L[ℂ] H) ∘L U†)
          = U ∘L (↑v⁻¹ : H →L[ℂ] H) ∘L (U† ∘L U) ∘L (↑v⁻¹ : H →L[ℂ] H) ∘L U† := by
            simp only [comp_assoc]
        _ = U ∘L (↑v⁻¹ : H →L[ℂ] H) ∘L ((↑v⁻¹ : H →L[ℂ] H) ∘L U†) := by
            rw [hUaU]
            simp only [_root_.ContinuousLinearMap.one_def, _root_.ContinuousLinearMap.id_comp]
        _ = ((↑v⁻¹ : H →L[ℂ] H) ∘L U†)† ∘L ((↑v⁻¹ : H →L[ℂ] H) ∘L U†) := by
            rw [adjoint_comp, adjoint_adjoint, hvinv_sa.adjoint_eq, comp_assoc]
        _ = (↑u⁻¹ : H →L[ℂ] H)† ∘L (↑u⁻¹ : H →L[ℂ] H) := by rw [← hv_eq]
    have hc_S : calkinMk ℂ H S.modulus = (α : ℂ) • (1 : CalkinAlgebra ℂ H) :=
      ContinuousLinearMap.calkinMk_eq_smul_of_ess S.isSelfAdjoint_modulus hess
    have hc_vinv : calkinMk ℂ H (↑v⁻¹ : H →L[ℂ] H) =
        ((α⁻¹ : ℝ) : ℂ) • (1 : CalkinAlgebra ℂ H) := by
      have hmul : calkinMk ℂ H S.modulus * calkinMk ℂ H (↑v⁻¹ : H →L[ℂ] H) = 1 := by
        rw [← map_mul, _root_.ContinuousLinearMap.mul_def, hv_val, map_one]
      rw [hc_S, ← Algebra.algebraMap_eq_smul_one] at hmul
      have h2 := congrArg (algebraMap ℂ (CalkinAlgebra ℂ H) ((α⁻¹ : ℝ) : ℂ) * ·) hmul
      rw [← mul_assoc, ← map_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hα_pos.ne',
        Complex.ofReal_one, map_one, one_mul, mul_one,
        Algebra.algebraMap_eq_smul_one] at h2
      exact h2
    have hconj_c : calkinMk ℂ H (U ∘L (↑v⁻¹ : H →L[ℂ] H) ∘L U†) =
        ((α⁻¹ : ℝ) : ℂ) • (1 : CalkinAlgebra ℂ H) := by
      change calkinMk ℂ H (U * ((↑v⁻¹ : H →L[ℂ] H) * U†)) = _
      rw [map_mul, map_mul, hc_vinv, smul_mul_assoc, one_mul, mul_smul_comm, ← map_mul]
      change ((α⁻¹ : ℝ) : ℂ) • calkinMk ℂ H (U ∘L U†) = _
      rw [hUUa, map_one]
    have hmod_inv_pos : (↑u⁻¹ : H →L[ℂ] H).modulus.IsPositive := isPositive_modulus _
    rw [ContinuousLinearMap.mem_closure_isAbsolutelyNormAttaining_iff_modulus,
      ContinuousLinearMap.IsPositive.mem_closure_an_iff_essentialSpectrum_eq_singleton hH
        hmod_inv_pos]
    refine ⟨α⁻¹, inv_nonneg.mpr hα_pos.le, ?_⟩
    have hcomp : IsCompactOperator
        ((↑u⁻¹ : H →L[ℂ] H).modulus - ((α⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H)) := by
      rw [← calkinMk_eq_zero_iff, map_sub, map_smul, map_one, hmod_inv, hconj_c, sub_self]
    have heq : (↑u⁻¹ : H →L[ℂ] H).modulus = ((α⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H) +
        ((↑u⁻¹ : H →L[ℂ] H).modulus - ((α⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H)) := by abel
    rw [heq, essentialSpectrum_add_of_isCompactOperator _ hcomp,
      ← zero_add (((α⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H)),
      essentialSpectrum_add_smul (0 : H →L[ℂ] H) ((α⁻¹ : ℝ) : ℂ),
      essentialSpectrum_zero_of_not_finiteDimensional hH, Set.image_singleton, zero_add]

/-- If `A` is self-adjoint and `A ∈ closure 𝒜𝒩(H)`, then `A + (β * I) • 1` and `A - (β * I) • 1`
belong to `closure 𝒜𝒩(H)` for every `β : ℝ`. -/
theorem IsSelfAdjoint.add_smul_I_mem_closure_isAbsolutelyNormAttaining
    {A : H →L[ℂ] H} (hAsa : IsSelfAdjoint A)
    (hA : A ∈ closure {S : H →L[ℂ] H | ContinuousLinearMap.IsAbsolutelyNormAttaining S}) (β : ℝ) :
    A + ((β : ℂ) * Complex.I) • (1 : H →L[ℂ] H) ∈
        closure {S : H →L[ℂ] H | ContinuousLinearMap.IsAbsolutelyNormAttaining S} ∧
      A - ((β : ℂ) * Complex.I) • (1 : H →L[ℂ] H) ∈
        closure {S : H →L[ℂ] H | ContinuousLinearMap.IsAbsolutelyNormAttaining S} := by
  by_cases hH : FiniteDimensional ℂ H
  · exact ⟨ContinuousLinearMap.mem_closure_isAbsolutelyNormAttaining_of_finiteDimensional _,
      ContinuousLinearMap.mem_closure_isAbsolutelyNormAttaining_of_finiteDimensional _⟩
  · have hA2_mem : (A† ∘L A) ∈
        closure {S : H →L[ℂ] H | ContinuousLinearMap.IsAbsolutelyNormAttaining S} :=
      (ContinuousLinearMap.mem_closure_isAbsolutelyNormAttaining_iff_adjoint_comp_self A).mp hA
    have hA2_pos : (A† ∘L A).IsPositive := isPositive_adjoint_comp_self A
    obtain ⟨α', hα', hess'⟩ :=
      (ContinuousLinearMap.IsPositive.mem_closure_an_iff_essentialSpectrum_eq_singleton hH
        hA2_pos).mp hA2_mem
    have hgram : ∀ c : ℝ,
        (A + ((c : ℂ) * Complex.I) • (1 : H →L[ℂ] H))† ∘L
            (A + ((c : ℂ) * Complex.I) • (1 : H →L[ℂ] H)) =
          A† ∘L A + ((c ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := fun c ↦ by
      have hadj : (A + ((c : ℂ) * Complex.I) • (1 : H →L[ℂ] H))† =
          A - ((c : ℂ) * Complex.I) • (1 : H →L[ℂ] H) := by
        rw [← star_eq_adjoint, star_add, star_smul, star_one, star_eq_adjoint, hAsa.adjoint_eq,
          Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, mul_neg, neg_smul,
          ← sub_eq_add_neg]
      rw [hadj]
      ext x
      simp only [comp_apply, add_apply, sub_apply, smul_apply, one_apply_eq_self, map_add,
        map_smul, hAsa.adjoint_eq]
      rw [smul_sub, smul_smul]
      have hI : -((c : ℂ) * Complex.I * ((c : ℂ) * Complex.I)) = ((c ^ 2 : ℝ) : ℂ) := by
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [sub_eq_add_neg (((c : ℂ) * Complex.I) • A x), ← neg_smul, hI]
      abel
    have hshift : ∀ c : ℝ,
        (A† ∘L A + ((c ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)) ∈
          closure {S : H →L[ℂ] H | ContinuousLinearMap.IsAbsolutelyNormAttaining S} := fun c ↦ by
      have hpos : (A† ∘L A + ((c ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)).IsPositive :=
        hA2_pos.add (isPositive_one.smul_of_nonneg (Complex.zero_le_real.mpr (sq_nonneg c)))
      refine (ContinuousLinearMap.IsPositive.mem_closure_an_iff_essentialSpectrum_eq_singleton hH
          hpos).mpr
        ⟨α' + c ^ 2, add_nonneg hα' (sq_nonneg c), ?_⟩
      rw [essentialSpectrum_add_smul, hess', Set.image_singleton, Complex.ofReal_add,
        Complex.ofReal_pow]
    refine ⟨?_, ?_⟩
    · rw [ContinuousLinearMap.mem_closure_isAbsolutelyNormAttaining_iff_adjoint_comp_self, hgram β]
      exact hshift β
    · rw [sub_eq_add_neg, show -(((β : ℂ) * Complex.I) • (1 : H →L[ℂ] H)) =
        (((-β : ℝ) : ℂ) * Complex.I) • (1 : H →L[ℂ] H) by simp [neg_smul],
        ContinuousLinearMap.mem_closure_isAbsolutelyNormAttaining_iff_adjoint_comp_self,
        hgram (-β)]
      exact hshift (-β)

end InvertibleAndSelfAdjoint

namespace ContinuousLinearMap

section AdjointClosure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For `S ∈ closure 𝒜𝒩(H)`, `S† ∈ closure 𝒜𝒩(H)` iff
`essentialSpectrum ℂ (S ∘L S†) = essentialSpectrum ℂ (S† ∘L S)`. -/
theorem adjoint_mem_closure_isAbsolutelyNormAttaining_iff {S : H →L[ℂ] H}
    (hS : S ∈ closure {R : H →L[ℂ] H | IsAbsolutelyNormAttaining R}) :
    S† ∈ closure {R : H →L[ℂ] H | IsAbsolutelyNormAttaining R} ↔
      essentialSpectrum ℂ (S ∘L S†) = essentialSpectrum ℂ (S† ∘L S) := by
  by_cases hH : FiniteDimensional ℂ H
  · exact iff_of_true (mem_closure_isAbsolutelyNormAttaining_of_finiteDimensional _)
      (by rw [essentialSpectrum_eq_empty_of_finiteDimensional (E := H),
        essentialSpectrum_eq_empty_of_finiteDimensional (E := H)])
  · have hS2 : (S† ∘L S) ∈ closure {R : H →L[ℂ] H | IsAbsolutelyNormAttaining R} :=
      (mem_closure_isAbsolutelyNormAttaining_iff_adjoint_comp_self S).mp hS
    obtain ⟨β, hβ, hess_S2⟩ :=
      (IsPositive.mem_closure_an_iff_essentialSpectrum_eq_singleton hH
        (isPositive_adjoint_comp_self S)).mp hS2
    have hSS2_pos : (S ∘L S†).IsPositive := isPositive_self_comp_adjoint S
    have hcomm_diff : essentialSpectrum ℂ (S ∘L S†) \ {0} = {(β : ℂ)} \ {0} := by
      rw [← hess_S2]; exact essentialSpectrum_comp_diff_zero_comm S (S†)
    constructor
    · intro hSad
      have hSS2_mem : (S ∘L S†) ∈ closure {R : H →L[ℂ] H | IsAbsolutelyNormAttaining R} := by
        simpa only [adjoint_adjoint] using
          (mem_closure_isAbsolutelyNormAttaining_iff_adjoint_comp_self (S†)).mp hSad
      obtain ⟨γ, hγ, hess_SS2⟩ :=
        (IsPositive.mem_closure_an_iff_essentialSpectrum_eq_singleton hH hSS2_pos).mp hSS2_mem
      rw [hess_SS2, hess_S2]
      by_cases hβ0 : β = 0
      · subst hβ0
        have hdiff0 : ({(γ : ℂ)} \ {(0 : ℂ)} : Set ℂ) = ∅ := by
          rw [← hess_SS2, hcomm_diff]; simp
        by_contra hne
        have hγ0 : (γ : ℂ) ≠ 0 := fun h ↦ hne (by rw [h, Complex.ofReal_zero])
        have hmem : (γ : ℂ) ∈ ({(γ : ℂ)} \ {(0 : ℂ)} : Set ℂ) := ⟨rfl, hγ0⟩
        rw [hdiff0] at hmem; exact hmem
      · have hβ_mem : (β : ℂ) ∈ ({(β : ℂ)} \ {(0 : ℂ)} : Set ℂ) :=
          ⟨rfl, Complex.ofReal_ne_zero.mpr hβ0⟩
        rw [← hcomm_diff, hess_SS2, Set.mem_sdiff, Set.mem_singleton_iff] at hβ_mem
        rw [hβ_mem.1]
    · intro heq
      rw [mem_closure_isAbsolutelyNormAttaining_iff_adjoint_comp_self, adjoint_adjoint]
      exact (IsPositive.mem_closure_an_iff_essentialSpectrum_eq_singleton hH hSS2_pos).mpr
        ⟨β, hβ, heq.trans hess_S2⟩

end AdjointClosure

/-! ### Section 3: Non-vacuity witness on `ℓ²(ℕ, ℂ)` -/

section NonVacuity

/-- **Non-vacuity witness** on `ℓ²(ℕ, ℂ)`: there exists a positive operator `T ∈ closure 𝒜𝒩` with
a nontrivial canonical positive decomposition `T = 1 • 1 - K₁ + K₂` where both `K₁` and `K₂` are
nonzero positive compact operators satisfying `K₁ ∘L K₂ = 0` and `K₁ ≤ 1`. -/
theorem exists_canonicalPositiveClosureWitness_l2 :
    ∃ (T K₁ K₂ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      T.IsPositive ∧ K₁.IsPositive ∧ K₂.IsPositive ∧
        IsCompactOperator K₁ ∧ IsCompactOperator K₂ ∧ K₁ ≠ 0 ∧ K₂ ≠ 0 ∧
        K₁ ∘L K₂ = 0 ∧ K₁ ≤ (1 : ℂ) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∧
        T = (1 : ℂ) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) - K₁ + K₂ ∧
        T ∈ closure {S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 |
          IsAbsolutelyNormAttaining S} := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  let M : Submodule ℂ H := Submodule.span ℂ {(lp.single 2 (0 : ℕ) (1 : ℂ) : H)}
  have : CompleteSpace M := M.isClosed_of_finiteDimensional.completeSpace_coe
  let P₀ : H →L[ℂ] H := M.starProjection
  let K₁ : H →L[ℂ] H := ((1 / 2 : ℝ) : ℂ) • P₀
  let Q₀ : H →L[ℂ] H := 1 - P₀
  let K₂ : H →L[ℂ] H := Q₀ ∘L harmonicDiagOp
  let T : H →L[ℂ] H := (1 : ℂ) • (1 : H →L[ℂ] H) - K₁ + K₂
  have hP₀_sp : IsStarProjection P₀ := isStarProjection_starProjection
  have hQ₀_sp : IsStarProjection Q₀ := hP₀_sp.one_sub
  have hcomm_h : Commute P₀ harmonicDiagOp := by
    have hinv : M ∈ Module.End.invtSubmodule (harmonicDiagOp : Module.End ℂ H) := by
      rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
      intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have h0 : harmonicDiagOp (lp.single 2 (0 : ℕ) (1 : ℂ)) =
          (lp.single 2 (0 : ℕ) (1 : ℂ) : H) := by
        ext k
        rw [harmonicDiagOp_apply, lp.single_apply]
        by_cases hk : k = 0
        · subst hk; simp
        · simp [hk]
      change harmonicDiagOp (c • (lp.single 2 (0 : ℕ) (1 : ℂ) : H)) ∈ M
      rw [map_smul, h0]
      exact M.smul_mem _ (Submodule.subset_span (Set.mem_singleton _))
    have hharm_pos : harmonicDiagOp.IsPositive := by
      rw [harmonicDiagOp_def, lp.isPositive_diagonalCLM_iff]
      intro n; rw [harmonicDiagSeq_apply, Complex.zero_le_real]; positivity
    have hred := (hharm_pos.isSymmetric.isReducing_iff_mem_invtSubmodule M).mpr hinv
    have h1 : Commute P₀.toLinearMap (harmonicDiagOp : Module.End ℂ H) :=
      (M.isReducing_iff_commute_starProjection _).mp hred
    exact _root_.ContinuousLinearMap.ext fun x ↦ congrArg (fun f : H →ₗ[ℂ] H ↦ f x) h1.eq
  have hcomm_Q₀ : Commute Q₀ harmonicDiagOp := (Commute.one_left _).sub_left hcomm_h
  have hharm_pos : harmonicDiagOp.IsPositive := by
    rw [harmonicDiagOp_def, lp.isPositive_diagonalCLM_iff]
    intro n; rw [harmonicDiagSeq_apply, Complex.zero_le_real]; positivity
  have hP₀_pos : P₀.IsPositive := nonneg_iff_isPositive.mp hP₀_sp.nonneg
  have hQ₀_pos : Q₀.IsPositive := nonneg_iff_isPositive.mp hQ₀_sp.nonneg
  have hK₁_pos : K₁.IsPositive :=
    hP₀_pos.smul_of_nonneg (Complex.zero_le_real.mpr (by norm_num))
  have hK₂_pos : K₂.IsPositive := by
    have h1 : K₂ = Q₀† ∘L harmonicDiagOp ∘L Q₀ := by
      rw [hQ₀_sp.isSelfAdjoint.adjoint_eq]
      refine _root_.ContinuousLinearMap.ext fun x ↦ ?_
      have hcomm : Q₀ (harmonicDiagOp (Q₀ x)) = harmonicDiagOp (Q₀ (Q₀ x)) :=
        congrArg (fun S : H →L[ℂ] H ↦ S (Q₀ x)) hcomm_Q₀.eq
      have hidem : Q₀ (Q₀ x) = Q₀ x :=
        congrArg (fun S : H →L[ℂ] H ↦ S x) hQ₀_sp.isIdempotentElem.eq
      calc K₂ x = Q₀ (harmonicDiagOp x) := rfl
        _ = harmonicDiagOp (Q₀ x) := congrArg (fun S : H →L[ℂ] H ↦ S x) hcomm_Q₀.eq
        _ = harmonicDiagOp (Q₀ (Q₀ x)) := by rw [hidem]
        _ = Q₀ (harmonicDiagOp (Q₀ x)) := hcomm.symm
    rw [h1]
    exact hharm_pos.adjoint_conj Q₀
  have hK₁_fr : (K₁ : H →ₗ[ℂ] H).HasFiniteRange := by
    have hle : LinearMap.range (K₁ : H →ₗ[ℂ] H) ≤ M := by
      rintro _ ⟨x, rfl⟩
      exact M.smul_mem _ (M.starProjection_apply_mem x)
    have : FiniteDimensional ℂ (LinearMap.range (K₁ : H →ₗ[ℂ] H)) :=
      Submodule.finiteDimensional_of_le hle
    exact Module.Finite.iff_fg.mp inferInstance
  have hK₁_c : IsCompactOperator K₁ := hK₁_fr.isCompactOperator
  have hK₂_c : IsCompactOperator K₂ := isCompactOperator_harmonicDiagOp.clm_comp Q₀
  have hK₁_le : K₁ ≤ (1 : ℂ) • (1 : H →L[ℂ] H) := by
    have h1 : ((1 : ℂ) • (1 : H →L[ℂ] H) - K₁) =
        ((1 / 2 : ℝ) : ℂ) • P₀ + Q₀ := by
      refine _root_.ContinuousLinearMap.ext fun x ↦ ?_
      simp only [K₁, Q₀, sub_apply, add_apply, smul_apply, one_apply_eq_self, one_smul]
      have hP2 : ((1 / 2 : ℝ) : ℂ) • P₀ x + ((1 / 2 : ℝ) : ℂ) • P₀ x = P₀ x := by
        rw [← add_smul]; norm_num
      calc x - ((1 / 2 : ℝ) : ℂ) • P₀ x
          = (x - P₀ x) + P₀ x - ((1 / 2 : ℝ) : ℂ) • P₀ x := by abel
        _ = (x - P₀ x) + (((1 / 2 : ℝ) : ℂ) • P₀ x + ((1 / 2 : ℝ) : ℂ) • P₀ x) -
              ((1 / 2 : ℝ) : ℂ) • P₀ x := by rw [hP2]
        _ = ((1 / 2 : ℝ) : ℂ) • P₀ x + (x - P₀ x) := by abel
    rw [_root_.ContinuousLinearMap.le_def, h1]
    exact (hP₀_pos.smul_of_nonneg (Complex.zero_le_real.mpr (by norm_num))).add hQ₀_pos
  have hT_pos : T.IsPositive :=
    (nonneg_iff_isPositive.mp (sub_nonneg.mpr hK₁_le)).add hK₂_pos
  have hK₁K₂ : K₁ ∘L K₂ = 0 := by
    have hPQ : P₀ * Q₀ = 0 := by
      dsimp [Q₀]
      rw [mul_sub, mul_one, hP₀_sp.isIdempotentElem.eq, sub_self]
    change (((1 / 2 : ℝ) : ℂ) • P₀) * (Q₀ * harmonicDiagOp) = 0
    rw [smul_mul_assoc, ← mul_assoc P₀ Q₀, hPQ, zero_mul, smul_zero]
  have hK₁_ne : K₁ ≠ 0 := by
    intro h0
    have hval := congrArg (fun S : H →L[ℂ] H ↦ S (lp.single 2 (0 : ℕ) (1 : ℂ))) h0
    have hmem : (lp.single 2 (0 : ℕ) (1 : ℂ) : H) ∈ M :=
      Submodule.subset_span (Set.mem_singleton _)
    have hp : P₀ (lp.single 2 (0 : ℕ) (1 : ℂ)) = (lp.single 2 (0 : ℕ) (1 : ℂ) : H) :=
      M.starProjection_eq_self_iff.mpr hmem
    change ((1 / 2 : ℝ) : ℂ) • P₀ (lp.single 2 (0 : ℕ) (1 : ℂ)) = 0 at hval
    rw [hp] at hval
    have hcoord := congrArg (fun f : H ↦ f 0) hval
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply] at hcoord
    norm_num at hcoord
  have hK₂_ne : K₂ ≠ 0 := by
    intro h0
    have hval := congrArg (fun S : H →L[ℂ] H ↦ S (lp.single 2 (1 : ℕ) (1 : ℂ))) h0
    have horth : (lp.single 2 (1 : ℕ) (1 : ℂ) : H) ∈ Mᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      have h1 : ⟪(lp.single 2 (0 : ℕ) (1 : ℂ) : H), (lp.single 2 (1 : ℕ) (1 : ℂ) : H)⟫_ℂ = 0 := by
        rw [lp.inner_single_left]
        simp [lp.single_apply]
      rw [inner_smul_left, h1, mul_zero]
    have hp : P₀ (lp.single 2 (1 : ℕ) (1 : ℂ)) = 0 :=
      M.starProjection_apply_eq_zero_iff.mpr horth
    have hharm : harmonicDiagOp (lp.single 2 (1 : ℕ) (1 : ℂ)) =
        ((1 / 2 : ℝ) : ℂ) • (lp.single 2 (1 : ℕ) (1 : ℂ) : H) := by
      ext k
      rw [harmonicDiagOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
      by_cases hk : k = 1
      · subst hk; simp; norm_num
      · simp [hk]
    have hval' : (1 - P₀) (harmonicDiagOp (lp.single 2 (1 : ℕ) (1 : ℂ))) = 0 := hval
    rw [hharm, map_smul, sub_apply, one_apply_eq_self, hp, sub_zero] at hval'
    have hcoord := congrArg (fun f : H ↦ f 1) hval'
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply] at hcoord
    norm_num at hcoord
  have hH_inf : ¬ FiniteDimensional ℂ H :=
    nontrivial_calkinAlgebra_iff.mp instNontrivialCalkinAlgebraL2Complex
  have hT_mem : T ∈ closure {S : H →L[ℂ] H | IsAbsolutelyNormAttaining S} :=
    (IsPositive.mem_closure_an_iff_exists_compact_sub_compact hH_inf hT_pos).mpr
      ⟨1, K₁, K₂, zero_le_one, hK₁_pos, hK₂_pos, hK₁_c, hK₂_c, hK₁K₂, hK₁_le, rfl⟩
  exact ⟨T, K₁, K₂, hT_pos, hK₁_pos, hK₂_pos, hK₁_c, hK₂_c, hK₁_ne, hK₂_ne, hK₁K₂, hK₁_le, rfl,
    hT_mem⟩

end NonVacuity

end ContinuousLinearMap

end PaperLib
