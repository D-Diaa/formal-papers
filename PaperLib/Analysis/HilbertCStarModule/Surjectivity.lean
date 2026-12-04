/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.HilbertCStarModule.Basic

import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Orthogonal Complements, Arambašić Surjectivity, and Closed-Range Invertibility

This module develops orthogonal complements, Arambašić's surjectivity criterion, and closed-range
invertibility for adjointable maps `CStarModule.AdjointableMap A E F` between complete Hilbert
`C*`-modules:

* Orthogonal complements (`CStarModule.orthoCompl`) and orthogonal complementation
  (`CStarModule.IsOrthComplemented`).
* Arambašić's surjectivity criterion (`CStarModule.AdjointableMap.arambasic_surjective_tfae`),
  identifying surjectivity of `T` with norm and inner-product boundedness below of `T.adjoint`
  and invertibility of `T.comp T.symm`.
* Invertibility of closed-range injective adjointable endomorphisms with injective adjoint
  (`CStarModule.AdjointableEnd.isUnit_of_injective_of_isClosed_range` and
  `CStarModule.AdjointableEnd.isUnit_iff_bijective`).

## Main declarations

* `CStarModule.orthoCompl`, `CStarModule.IsOrthComplemented`.
* `CStarModule.AdjointableMap.arambasic_surjective_tfae`.
* `CStarModule.AdjointableEnd.isUnit_of_injective_of_isClosed_range`,
  `CStarModule.AdjointableEnd.isUnit_iff_bijective`.
-/

@[expose] public section

open scoped ComplexOrder CStarAlgebra InnerProductSpace NNReal
open Filter Topology

namespace CStarModule

section OrthComplement

section Defs

variable (A : Type*) {E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- The orthogonal complement `{n : E | ∀ y ∈ S, ⟪y, n⟫_A = 0}` of a subset `S : Set E`
as a closed complex submodule of `E`. -/
def orthoCompl (S : Set E) : Submodule ℂ E where
  carrier := {n : E | ∀ y ∈ S, ⟪y, n⟫_A = 0}
  add_mem' {x y} hx hy z hz := by rw [inner_add_right, hx z hz, hy z hz, add_zero]
  zero_mem' z _ := inner_zero_right
  smul_mem' c x hx z hz := by rw [inner_smul_right_complex, hx z hz, smul_zero]

lemma orthoCompl_def (S : Set E) :
    (orthoCompl A S : Set E) = {n : E | ∀ y ∈ S, ⟪y, n⟫_A = 0} := rfl

@[simp, grind =]
lemma mem_orthoCompl_iff {S : Set E} {n : E} :
    n ∈ orthoCompl A S ↔ ∀ y ∈ S, ⟪y, n⟫_A = 0 := Iff.rfl

/-- Orthogonal complementation of a submodule `M : Submodule ℂ E` in a Hilbert `C*`-module:
every `x : E` decomposes as `m + n` with `m ∈ M` and `n ∈ orthoCompl A (M : Set E)`. -/
def IsOrthComplemented (M : Submodule ℂ E) : Prop :=
  ∀ x : E, ∃ m ∈ M, ∃ n ∈ orthoCompl A (M : Set E), x = m + n

lemma isOrthComplemented_def (M : Submodule ℂ E) :
    IsOrthComplemented A M =
      ∀ x : E, ∃ m ∈ M, ∃ n ∈ orthoCompl A (M : Set E), x = m + n := rfl

@[simp, grind =]
lemma isOrthComplemented_iff {M : Submodule ℂ E} :
    IsOrthComplemented A M ↔ ∀ x : E, ∃ m ∈ M, ∃ n ∈ orthoCompl A (M : Set E), x = m + n :=
  Iff.rfl

end Defs

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

omit [StarOrderedRing A] in
lemma eq_zero_of_mem_inter_orthoCompl {S : Set E} {z : E}
    (hzS : z ∈ S) (hzO : z ∈ orthoCompl A S) : z = 0 :=
  inner_self.mp ((mem_orthoCompl_iff A).mp hzO z hzS)

lemma orthoCompl_closure (S : Set E) :
    orthoCompl A (closure S) = orthoCompl A S := by
  ext n
  refine ⟨fun h y hy ↦ h y (subset_closure hy), fun h y hy ↦ ?_⟩
  have hcont : Continuous fun w : E ↦ ⟪w, n⟫_A :=
    CStarModule.continuous_inner.comp (continuous_id.prodMk continuous_const)
  have hclosed : IsClosed {w : E | ⟪w, n⟫_A = 0} := isClosed_eq hcont continuous_const
  exact hclosed.closure_subset_iff.mpr (fun w hw ↦ h w hw) hy

end OrthComplement

namespace AdjointableMap

section BasicRangeOps

variable {A E F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

@[grind =]
lemma inner_comp_symm_self (T : AdjointableMap A E F) (x : F) :
    ⟪x, (T.comp T.symm) x⟫_A = ⟪T.adjoint x, T.adjoint x⟫_A := by
  rw [comp_apply, symm_apply, T.inner_map_right]

@[grind =]
lemma inner_symm_comp_self (T : AdjointableMap A E F) (x : E) :
    ⟪x, (T.symm.comp T) x⟫_A = ⟪T x, T x⟫_A := by
  rw [comp_apply, symm_apply, ← T.inner_map_left]

lemma mem_orthoCompl_range_adjoint_iff (T : AdjointableMap A E F) (n : E) :
    n ∈ orthoCompl A (Set.range T.adjoint) ↔ T n = 0 := by
  rw [mem_orthoCompl_iff]
  refine ⟨fun h ↦ eq_zero_of_forall_inner_left A fun x ↦ ?_, ?_⟩
  · rw [T.inner_map_right, h (T.adjoint x) ⟨x, rfl⟩]
  · intro hn y hy
    rcases hy with ⟨x, rfl⟩
    rw [← T.inner_map_right, hn, inner_zero_right]

lemma mem_orthoCompl_closure_range_adjoint_iff [StarOrderedRing A]
    (T : AdjointableMap A E F) (n : E) :
    n ∈ orthoCompl A ((LinearMap.range T.adjoint.toLinearMap).topologicalClosure : Set E) ↔
      T n = 0 := by
  have hcoe : ((LinearMap.range T.adjoint.toLinearMap).topologicalClosure : Set E) =
      closure (Set.range T.adjoint) := by
    rw [Submodule.topologicalClosure_coe]
    rfl
  rw [hcoe, orthoCompl_closure, mem_orthoCompl_range_adjoint_iff]

lemma comp_symm_nonneg [StarOrderedRing A] [CompleteSpace F]
    (T : AdjointableMap A E F) : 0 ≤ T.comp T.symm := by
  rw [AdjointableEnd.nonneg_iff_forall_inner_self_nonneg]
  intro x
  rw [inner_comp_symm_self]
  exact inner_self_nonneg

end BasicRangeOps

section Arambasic

variable {A E F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F] [CompleteSpace F]

private lemma norm_adjoint_bounded_below_of_surjective (T : AdjointableMap A E F)
    (hsurj : Function.Surjective T) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : F, m * ‖x‖ ≤ ‖T.adjoint x‖ := by
  obtain ⟨C, hC_pos, hC⟩ := T.toContinuousLinearMap.exists_preimage_norm_le hsurj
  refine ⟨C⁻¹, inv_pos.mpr hC_pos, fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · obtain ⟨y, hy_eq, hy_norm⟩ := hC x
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hsq : ‖x‖ ^ 2 ≤ C * ‖x‖ * ‖T.adjoint x‖ := by
      calc ‖x‖ ^ 2 = ‖⟪x, x⟫_A‖ := CStarModule.norm_sq_eq A
        _ = ‖⟪T y, x⟫_A‖ := by rw [← toContinuousLinearMap_apply T y, hy_eq]
        _ = ‖⟪y, T.adjoint x⟫_A‖ := by rw [T.inner_map_left]
        _ ≤ ‖y‖ * ‖T.adjoint x‖ := CStarModule.norm_inner_le E
        _ ≤ (C * ‖x‖) * ‖T.adjoint x‖ := by gcongr
        _ = C * ‖x‖ * ‖T.adjoint x‖ := by ring
    have hmul : ‖x‖ ≤ C * ‖T.adjoint x‖ := by nlinarith
    calc C⁻¹ * ‖x‖ ≤ C⁻¹ * (C * ‖T.adjoint x‖) := by gcongr
      _ = ‖T.adjoint x‖ := by field_simp

omit [CompleteSpace E] in
private lemma isUnit_comp_symm_of_norm_adjoint_bounded_below (T : AdjointableMap A E F)
    {m : ℝ} (hm : 0 < m) (hbd : ∀ x : F, m * ‖x‖ ≤ ‖T.adjoint x‖) :
    IsUnit (T.comp T.symm) := by
  by_contra hnot
  let S : AdjointableEnd A F := T.comp T.symm
  have hS_nn : 0 ≤ S := comp_symm_nonneg T
  have hS_sa : IsSelfAdjoint S := IsSelfAdjoint.of_nonneg hS_nn
  have h0_mem : (0 : ℝ) ∈ spectrum ℝ S := spectrum.zero_mem ℝ hnot
  have hnt : Nontrivial (AdjointableEnd A F) :=
    (subsingleton_or_nontrivial _).resolve_left fun _ ↦
      (spectrum.of_subsingleton (R := ℝ) S).subset h0_mem |>.elim
  let δ : ℝ := m ^ 2 / 4
  have hδ_pos : 0 < δ := by positivity
  let f : ℝ → ℝ := fun t ↦ max 0 (1 - |t| / δ)
  have hf_cont : Continuous f := by fun_prop
  let R : AdjointableEnd A F := cfc f S
  have hf0 : f 0 = 1 := by simp [f]
  have hR_norm_ge : 1 ≤ ‖R‖ := by
    simpa [R, hf0] using norm_apply_le_norm_cfc f S h0_mem hf_cont.continuousOn hS_sa
  have hR_ne : R ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hR_norm_ge
    linarith
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : F, R x₀ ≠ 0 := by
    by_contra hvan
    push Not at hvan
    exact hR_ne (AdjointableMap.ext hvan)
  let y : F := R x₀
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hx₀
  have hpt : ∀ t : ℝ, t * (f t) ^ 2 ≤ δ * (f t) ^ 2 := by
    intro t
    dsimp [f]
    by_cases hle : |t| ≤ δ
    · exact mul_le_mul_of_nonneg_right ((le_abs_self t).trans hle) (sq_nonneg _)
    · have hnonpos : 1 - |t| / δ ≤ 0 :=
        sub_nonpos.mpr ((one_le_div hδ_pos).mpr (lt_of_not_ge hle).le)
      simp [max_eq_left hnonpos]
  have hcfc_le : R * S * R ≤ δ • (R * R) := by
    have hL : R * S * R = cfc (fun t : ℝ ↦ t * (f t) ^ 2) S := by
      have h1 : cfc (fun t : ℝ ↦ t * (f t) ^ 2) S =
          cfc (fun t : ℝ ↦ f t * (t * f t)) S :=
        cfc_congr fun t _ ↦ by ring
      have h2 : cfc (fun t : ℝ ↦ t * f t) S = S * R := by
        rw [cfc_mul (fun t : ℝ ↦ t) f S continuousOn_id hf_cont.continuousOn]
        congr 1
        exact cfc_id' ℝ S
      rw [h1, cfc_mul f (fun t : ℝ ↦ t * f t) S hf_cont.continuousOn (by fun_prop), h2, mul_assoc]
    have hR : δ • (R * R) = cfc (fun t : ℝ ↦ δ * (f t) ^ 2) S := by
      have h1 : cfc (fun t : ℝ ↦ δ * (f t) ^ 2) S = δ • cfc (fun t : ℝ ↦ f t * f t) S := by
        rw [← cfc_const_mul δ (fun t : ℝ ↦ f t * f t) S]
        exact cfc_congr fun t _ ↦ by ring
      rw [h1, cfc_mul f f S hf_cont.continuousOn hf_cont.continuousOn]
    rw [hL, hR, cfc_le_iff _ _ S (by fun_prop) (by fun_prop)]
    intro t _
    exact hpt t
  have hR_sa : IsSelfAdjoint R := cfc_predicate f S
  have hR_adj : R.adjoint = R.toContinuousLinearMap :=
    congrArg AdjointableMap.toContinuousLinearMap hR_sa.star_eq
  have hinner_le : ⟪T.adjoint y, T.adjoint y⟫_A ≤ δ • ⟪y, y⟫_A := by
    have hpt_le := (AdjointableEnd.le_iff_forall_inner_self_le _ _).mp hcfc_le x₀
    have hlhs : ⟪x₀, (R * S * R) x₀⟫_A = ⟪T.adjoint y, T.adjoint y⟫_A := by
      calc ⟪x₀, (R * S * R) x₀⟫_A = ⟪x₀, R (S (R x₀))⟫_A := rfl
        _ = ⟪R.adjoint x₀, S y⟫_A := R.inner_map_right x₀ (S y)
        _ = ⟪y, S y⟫_A := by rw [hR_adj]; rfl
        _ = ⟪T.adjoint y, T.adjoint y⟫_A := inner_comp_symm_self T y
    have hrhs : ⟪x₀, (δ • (R * R)) x₀⟫_A = δ • ⟪y, y⟫_A := by
      have hsmul : (δ • (R * R)) x₀ = δ • R (R x₀) := by
        rw [← Complex.coe_smul, AdjointableMap.smul_apply', Complex.coe_smul]
        rfl
      calc ⟪x₀, (δ • (R * R)) x₀⟫_A = δ • ⟪x₀, R (R x₀)⟫_A := by
            rw [hsmul, CStarModule.inner_smul_right_real]
        _ = δ • ⟪R.adjoint x₀, R x₀⟫_A := by rw [R.inner_map_right]
        _ = δ • ⟪y, y⟫_A := by rw [hR_adj]; rfl
    rwa [hlhs, hrhs] at hpt_le
  have hnorm_sq : ‖T.adjoint y‖ ^ 2 ≤ δ * ‖y‖ ^ 2 := by
    rw [CStarModule.norm_sq_eq A, CStarModule.norm_sq_eq A]
    have hnn := CStarAlgebra.norm_le_norm_of_le_of_nonneg hinner_le inner_self_nonneg
    simpa [norm_smul, Real.norm_of_nonneg hδ_pos.le] using hnn
  have hlow_sq : m ^ 2 * ‖y‖ ^ 2 ≤ ‖T.adjoint y‖ ^ 2 := by
    calc m ^ 2 * ‖y‖ ^ 2 = (m * ‖y‖) ^ 2 := by ring
      _ ≤ ‖T.adjoint y‖ ^ 2 := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr (hbd y)
  have hcontra : m ^ 2 * ‖y‖ ^ 2 ≤ (m ^ 2 / 4) * ‖y‖ ^ 2 := hlow_sq.trans hnorm_sq
  have hpos : 0 < m ^ 2 * ‖y‖ ^ 2 := by positivity
  linarith

omit [CompleteSpace E] in
private lemma inner_adjoint_bounded_below_of_isUnit (T : AdjointableMap A E F)
    (hunit : IsUnit (T.comp T.symm)) :
    ∃ m' : ℝ, 0 < m' ∧ ∀ x : F, m' • ⟪x, x⟫_A ≤ ⟪T.adjoint x, T.adjoint x⟫_A := by
  rcases subsingleton_or_nontrivial F with _ | hnt
  · exact ⟨1, one_pos, fun x ↦ by rw [Subsingleton.elim x 0]; simp⟩
  · let S : AdjointableEnd A F := T.comp T.symm
    have hS_nn : 0 ≤ S := comp_symm_nonneg T
    have hS_sp : IsStrictlyPositive S := ⟨hS_nn, hunit⟩
    have hnt_end : Nontrivial (AdjointableEnd A F) := by
      obtain ⟨x, y, hxy⟩ := hnt
      have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
      exact ⟨⟨1, 0, fun h ↦ hsub
        (by simpa using congrArg (fun f : AdjointableEnd A F ↦ f (x - y)) h)⟩⟩
    obtain ⟨m', hm', hm'_le⟩ :=
      (CFC.exists_pos_algebraMap_le_iff S hS_sp.isSelfAdjoint).mpr
        fun r hr ↦ hS_sp.spectrum_pos hr
    refine ⟨m', hm', fun x ↦ ?_⟩
    have hpt := (AdjointableEnd.le_iff_forall_inner_self_le _ _).mp hm'_le x
    have halg : (algebraMap ℝ (AdjointableEnd A F) m') x = m' • x := by
      rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, AdjointableMap.smul_apply',
        AdjointableMap.one_apply, Complex.coe_smul]
    rw [halg, CStarModule.inner_smul_right_real, inner_comp_symm_self] at hpt
    exact hpt

/-- **Arambašić's surjectivity criterion**: for an adjointable operator
`T : AdjointableMap A E F` between complete Hilbert `C*`-modules, surjectivity of `T`,
norm boundedness below of `T.adjoint`, inner-product boundedness below of `T.adjoint`,
and invertibility of `T.comp T.symm` are all equivalent. -/
theorem arambasic_surjective_tfae (T : AdjointableMap A E F) :
    List.TFAE [
      Function.Surjective T,
      ∃ m : ℝ, 0 < m ∧ ∀ x : F, m * ‖x‖ ≤ ‖T.adjoint x‖,
      ∃ m' : ℝ, 0 < m' ∧ ∀ x : F, m' • ⟪x, x⟫_A ≤ ⟪T.adjoint x, T.adjoint x⟫_A,
      IsUnit (T.comp T.symm)
    ] := by
  tfae_have 1 → 2 := norm_adjoint_bounded_below_of_surjective T
  tfae_have 2 → 4 := by
    rintro ⟨m, hm, hbd⟩
    exact isUnit_comp_symm_of_norm_adjoint_bounded_below T hm hbd
  tfae_have 4 → 1 := by
    intro hunit y
    let inv : AdjointableEnd A F := ↑(hunit.unit⁻¹)
    refine ⟨T.adjoint (inv y), ?_⟩
    change ((T.comp T.symm) * inv) y = y
    have hmul : (T.comp T.symm) * inv = 1 := hunit.unit.mul_inv
    rw [hmul, AdjointableMap.one_apply]
  tfae_have 4 → 3 := inner_adjoint_bounded_below_of_isUnit T
  tfae_have 3 → 2 := by
    rintro ⟨m', hm', hbd⟩
    refine ⟨Real.sqrt m', Real.sqrt_pos.mpr hm', fun x ↦ ?_⟩
    have hnorm : ‖m' • ⟪x, x⟫_A‖ ≤ ‖⟪T.adjoint x, T.adjoint x⟫_A‖ :=
      CStarAlgebra.norm_le_norm_of_le_of_nonneg (hbd x) (smul_nonneg hm'.le inner_self_nonneg)
    rw [norm_smul, Real.norm_of_nonneg hm'.le, ← CStarModule.norm_sq_eq A,
      ← CStarModule.norm_sq_eq A] at hnorm
    have hsq : (Real.sqrt m' * ‖x‖) ^ 2 ≤ ‖T.adjoint x‖ ^ 2 := by
      calc (Real.sqrt m' * ‖x‖) ^ 2 = m' * ‖x‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hm'.le]
        _ ≤ ‖T.adjoint x‖ ^ 2 := hnorm
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq
  tfae_finish

end Arambasic

end AdjointableMap

namespace AdjointableEnd

section Invertibility

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]

/-- An injective closed-range adjointable endomorphism `U : AdjointableEnd A E` whose adjoint
`U.adjoint` is also injective is a unit in `AdjointableEnd A E`. -/
theorem isUnit_of_injective_of_isClosed_range (U : AdjointableEnd A E)
    (hU_inj : Function.Injective U) (hU_adj_inj : Function.Injective U.adjoint)
    (hU_closed : IsClosed (Set.range U)) : IsUnit U := by
  obtain ⟨K, hK⟩ :=
    U.toContinuousLinearMap.antilipschitz_of_injective_of_isClosed_range hU_inj hU_closed
  let M : ℝ := max (K : ℝ) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbd : ∀ x : E, M⁻¹ * ‖x‖ ≤ ‖U.symm.adjoint x‖ := by
    intro x
    have hanti := hK.le_mul_dist x 0
    simp only [dist_zero_right, map_zero, AdjointableMap.adjoint_symm,
      AdjointableMap.toContinuousLinearMap_apply] at hanti ⊢
    have hx_le : ‖x‖ ≤ M * ‖U x‖ :=
      hanti.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    calc M⁻¹ * ‖x‖ ≤ M⁻¹ * (M * ‖U x‖) := by gcongr
      _ = ‖U x‖ := by field_simp
  have hL_unit : IsUnit (U.symm.comp U.symm.symm) :=
    ((AdjointableMap.arambasic_surjective_tfae U.symm).out 2 4).mp
      (by refine ⟨M⁻¹, inv_pos.mpr hM_pos, hbd⟩)
  rw [AdjointableMap.symm_symm] at hL_unit
  let L : AdjointableEnd A E := (↑(hL_unit.unit⁻¹) : AdjointableEnd A E) * U.symm
  have hLU : L * U = 1 := by
    dsimp [L]
    rw [mul_assoc]
    change (↑(hL_unit.unit⁻¹) : AdjointableEnd A E) * (U.symm.comp U) = 1
    exact hL_unit.unit.inv_mul
  have hU_starL : U.symm * star L = 1 := by
    have hst := congrArg star hLU
    simpa [star_mul, AdjointableMap.star_def] using hst
  have hstarL_U : star L * U.symm = 1 := by
    ext x
    apply hU_adj_inj
    change U.symm ((star L * U.symm) x) = U.symm x
    have hcomp : U.symm ((star L * U.symm) x) = (U.symm * star L) (U.symm x) := rfl
    rw [hcomp, hU_starL, AdjointableMap.one_apply]
  have hUL : U * L = 1 := by
    have hst := congrArg star hstarL_U
    simpa [star_mul, AdjointableMap.star_def] using hst
  exact ⟨⟨U, L, hUL, hLU⟩, rfl⟩

/-- An adjointable endomorphism `U : AdjointableEnd A E` is a unit in `AdjointableEnd A E` if
and only if `U` is bijective. -/
theorem isUnit_iff_bijective (U : AdjointableEnd A E) : IsUnit U ↔ Function.Bijective U := by
  constructor
  · intro hunit
    let inv : AdjointableEnd A E := ↑(hunit.unit⁻¹)
    have hRL : U * inv = 1 := hunit.unit.mul_inv
    have hLR : inv * U = 1 := hunit.unit.inv_mul
    refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ⟨inv y, ?_⟩⟩
    · calc x₁ = (inv * U) x₁ := by rw [hLR, AdjointableMap.one_apply]
        _ = inv (U x₁) := rfl
        _ = inv (U x₂) := by rw [h]
        _ = (inv * U) x₂ := rfl
        _ = x₂ := by rw [hLR, AdjointableMap.one_apply]
    · change (U * inv) y = y
      rw [hRL, AdjointableMap.one_apply]
  · rintro ⟨hinj, hsurj⟩
    have hadj_inj : Function.Injective U.adjoint :=
      AdjointableMap.injective_adjoint_of_denseRange hsurj.denseRange
    have hclosed : IsClosed (Set.range U) := by
      rw [hsurj.range_eq]
      exact isClosed_univ
    exact isUnit_of_injective_of_isClosed_range U hinj hadj_inj hclosed

end Invertibility

end AdjointableEnd

end CStarModule
