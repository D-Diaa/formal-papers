/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ExtensibleCurrent.Basic
public import PaperLib.Analysis.ExtensibleCurrent.HalfSpaceDbar
public import PaperLib.Analysis.ExtensibleCurrent.HalfSpacePoincare

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Distribution.TestFunction.Pullback
import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
import TauCeti.Analysis.Normed.Module.Alternating.TopDegree

/-!
# Extensible de Rham Cohomology of Real and Complex Upper Half-Spaces

This module proves the vanishing of positive-degree extensible de Rham cohomology on the real
upper half-space `ℝ^{n+1}_+ = Distribution.realUpperHalfSpace n` and the complex upper half-space
`ℍ_n = Complex.complexUpperHalfSpace n hn` (`1 ≤ n`), together with Martineau's support
characterization for global extensions of currents and sharp degree-zero non-vanishing witnesses.

## Main declarations

* **Martineau support characterization**:
  `Distribution.exists_monoCLMℂ_eq_of_tsupport_subset`,
  `Distribution.currentRestrictCLM_eq_iff`,
  `Distribution.currentRestrictCLM_eq_zero_of_vanishOn_closedSupportTestForms`,
  `Distribution.apply_eq_zero_of_isExtensibleCurrent_of_forall_mem_closedSupportTestForms`.
* **Real upper half-space extensible de Rham resolution**:
  `Distribution.exists_extensible_currentExtDerivCLM_eq_realUpperHalfSpace`,
  `Distribution.subsingleton_extensibleDeRhamCohomology_realUpperHalfSpace`,
  `Distribution.not_subsingleton_extensibleDeRhamCohomology_realUpperHalfSpace_zero`.
* **Complex upper half-space specialization**:
  `Distribution.exists_extensible_currentExtDerivCLM_eq_complexUpperHalfSpace`,
  `Distribution.subsingleton_extensibleDeRhamCohomology_complexUpperHalfSpace`,
  `Distribution.not_subsingleton_extensibleDeRhamCohomology_complexUpperHalfSpace_zero`.
-/

public section

noncomputable section

namespace Distribution

open Set TopologicalSpace MeasureTheory ContinuousAlternatingMap
open scoped Distributions Topology

/-! ### 1. Martineau support characterization for global extensions -/

section MartineauSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E} {r : ℕ}

/-- Any global test function supported inside an open set `Ω` is the extension by zero
`TestFunction.monoCLMℂ` of a test function on `Ω`. -/
theorem exists_monoCLMℂ_eq_of_tsupport_subset {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F] {ψ : 𝓓((⊤ : Opens E), F)}
    (hψ : tsupport (ψ : E → F) ⊆ (Ω : Set E)) :
    ∃ φ : 𝓓(Ω, F), (TestFunction.monoCLMℂ φ : 𝓓((⊤ : Opens E), F)) = ψ :=
  ⟨⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hψ⟩,
    TestFunction.ext fun x ↦ TestFunction.monoCLMℂ_apply le_top _ x⟩

/-- **Martineau support characterization**: two global complex currents on `E` have the same
restriction to an open set `Ω` if and only if their difference vanishes on every global test form
whose topological support lies in `Ω`. -/
theorem currentRestrictCLM_eq_iff {T₁ T₂ : CurrentDim (⊤ : Opens E) r} :
    (currentRestrictCLM T₁ : CurrentDim Ω r) = currentRestrictCLM T₂ ↔
      ∀ ψ : 𝓓((⊤ : Opens E), E [⋀^Fin r]→L[ℝ] ℂ),
        tsupport (ψ : E → E [⋀^Fin r]→L[ℝ] ℂ) ⊆ (Ω : Set E) → (T₁ - T₂) ψ = 0 := by
  constructor
  · intro h ψ hψ
    obtain ⟨φ, rfl⟩ := exists_monoCLMℂ_eq_of_tsupport_subset hψ
    have hφ := ContinuousLinearMap.ext_iff.mp h φ
    simp only [currentRestrictCLM_apply] at hφ
    simp [hφ]
  · intro h
    ext φ
    have hsupp : tsupport ((TestFunction.monoCLMℂ φ :
        𝓓((⊤ : Opens E), E [⋀^Fin r]→L[ℝ] ℂ)) : E → E [⋀^Fin r]→L[ℝ] ℂ) ⊆ (Ω : Set E) := by
      have heq : ⇑(TestFunction.monoCLMℂ φ : 𝓓((⊤ : Opens E), E [⋀^Fin r]→L[ℝ] ℂ)) = ⇑φ :=
        funext fun x ↦ TestFunction.monoCLMℂ_apply le_top φ x
      rw [heq]
      exact φ.tsupport_subset
    have h0 := h (TestFunction.monoCLMℂ φ) hsupp
    simpa [sub_eq_zero] using h0

/-- A global complex current vanishing on `closedSupportTestForms Ω r` restricts to zero on `Ω`. -/
theorem currentRestrictCLM_eq_zero_of_vanishOn_closedSupportTestForms
    {T' : CurrentDim (⊤ : Opens E) r}
    (hT' : ∀ ψ ∈ closedSupportTestForms Ω r, T' ψ = 0) :
    (currentRestrictCLM T' : CurrentDim Ω r) = 0 := by
  rw [← map_zero (currentRestrictCLM : CurrentDim (⊤ : Opens E) r →L[ℂ] CurrentDim Ω r),
    currentRestrictCLM_eq_iff]
  intro ψ hψ
  simpa using hT' ψ (mem_closedSupportTestForms_iff.mpr (hψ.trans subset_closure))

/-- If a global extension `T'` of an extensible current `T` on `Ω` vanishes on all test forms
supported in `closure Ω`, then `T` evaluates to zero on every test form on `Ω`. -/
theorem apply_eq_zero_of_isExtensibleCurrent_of_forall_mem_closedSupportTestForms
    {T : CurrentDim Ω r} {T' : CurrentDim (⊤ : Opens E) r}
    (hext : currentRestrictCLM T' = T)
    (hvan : ∀ ψ ∈ closedSupportTestForms Ω r, T' ψ = 0)
    (φ : 𝓓(Ω, E [⋀^Fin r]→L[ℝ] ℂ)) :
    T φ = 0 := by
  rw [← hext, currentRestrictCLM_eq_zero_of_vanishOn_closedSupportTestForms hvan]
  rfl

end MartineauSupport

/-! ### 2. Extensible de Rham cohomology on `realUpperHalfSpace n` -/

section RealHalfSpaceDeRham

private theorem neg_one_pow_mul_self (k : ℕ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- **Extensible de Rham resolution on the real upper half-space**: for every `r ≤ n` and every
closed extensible current `T` of dimension `r` on `realUpperHalfSpace n`, there exists an
extensible current `S` of dimension `r + 1` on `realUpperHalfSpace n` with `dS = T`. -/
theorem exists_extensible_currentExtDerivCLM_eq_realUpperHalfSpace {n r : ℕ} (hr : r ≤ n)
    {T : CurrentDim (realUpperHalfSpace n) r}
    (hExt : IsExtensibleCurrent T) (hClosed : IsClosedCurrentDim T) :
    ∃ S : CurrentDim (realUpperHalfSpace n) (r + 1),
      IsExtensibleCurrent S ∧ currentExtDerivCLM (realUpperHalfSpace n) r S = T := by
  obtain ⟨T', hT'⟩ := (isExtensibleCurrent_iff T).mp hExt
  let d : ℕ := Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - r
  let S' : CurrentDim (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (r + 1) :=
    ((-1 : ℂ) ^ d) • (T'.comp (compactPoincareHomotopyCLMℂ (n + 1) r))
  refine ⟨currentRestrictCLM S', (isExtensibleCurrent_iff _).mpr ⟨S', rfl⟩, ?_⟩
  ext φ
  let φ' : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))),
      EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin r]→L[ℝ] ℂ) := TestFunction.monoCLMℂ φ
  have hφ'_supp :
      tsupport (φ' : EuclideanSpace ℝ (Fin (n + 1)) → _) ⊆
        (realUpperHalfSpace n : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    have heq : ⇑φ' = ⇑φ := funext fun x ↦ TestFunction.monoCLMℂ_apply le_top φ x
    rw [heq]
    exact φ.tsupport_subset
  have hLHS :
      currentExtDerivCLM (realUpperHalfSpace n) r (currentRestrictCLM S') φ =
        T' (compactPoincareHomotopyCLM (n + 1) ℂ r (TestFunction.extDerivCLM φ')) := by
    rw [currentExtDerivCLM_apply, currentRestrictCLM_apply, ← TestFunction.extDerivCLMℂ_monoCLMℂ]
    change (-1 : ℂ) ^ d * (((-1 : ℂ) ^ d) *
      T' (compactPoincareHomotopyCLMℂ (n + 1) r (TestFunction.extDerivCLMℂ φ'))) = _
    rw [← mul_assoc, neg_one_pow_mul_self, one_mul, compactPoincareHomotopyCLMℂ_def,
      TestFunction.extDerivCLMℂ_def]
  rw [hLHS]
  cases r with
  | zero =>
    rw [compactPoincareHomotopyCLM_extDeriv_zero]
    simpa [φ'] using ContinuousLinearMap.ext_iff.mp hT' φ
  | succ k =>
    have hhom := extDeriv_compactPoincareHomotopyCLM_add (n := n) (k := k) hr φ'
    have hKeq :
        compactPoincareHomotopyCLM (n + 1) ℂ (k + 1) (TestFunction.extDerivCLM φ') =
          φ' - TestFunction.extDerivCLM (compactPoincareHomotopyCLM (n + 1) ℂ k φ') :=
      eq_sub_of_add_eq' hhom
    rw [hKeq, _root_.map_sub]
    have hKsupp :
        tsupport (compactPoincareHomotopyCLM (n + 1) ℂ k φ' :
            EuclideanSpace ℝ (Fin (n + 1)) → _) ⊆
          (realUpperHalfSpace n : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
      tsupport_compactPoincareHomotopyCLM_subset_upperHalfSpace hφ'_supp
    obtain ⟨ψ, hψ⟩ := exists_monoCLMℂ_eq_of_tsupport_subset hKsupp
    have hclosed_eval : T (TestFunction.extDerivCLMℂ ψ) = 0 := by
      have h0 : currentExtDerivCLM (realUpperHalfSpace n) k T ψ = 0 := by
        rw [(isClosedCurrentDim_succ T).mp hClosed]
        rfl
      rw [currentExtDerivCLM_apply] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (by norm_num))
    have hvan :
        T' (TestFunction.extDerivCLM (compactPoincareHomotopyCLM (n + 1) ℂ k φ')) = 0 := by
      rw [← TestFunction.extDerivCLMℂ_def, ← hψ, TestFunction.extDerivCLMℂ_monoCLMℂ]
      have hTψ := ContinuousLinearMap.ext_iff.mp hT' (TestFunction.extDerivCLMℂ ψ)
      rw [currentRestrictCLM_apply] at hTψ
      rw [hTψ, hclosed_eval]
    rw [hvan, sub_zero]
    simpa [φ'] using ContinuousLinearMap.ext_iff.mp hT' φ

/-- **Vanishing of positive-degree extensible de Rham cohomology on `realUpperHalfSpace n`**:
`Ȟ^j(ℝ^{n+1}_+) = 0` for all `1 ≤ j ≤ n + 1`. -/
theorem subsingleton_extensibleDeRhamCohomology_realUpperHalfSpace (n j : ℕ)
    (hj1 : 1 ≤ j) (hj2 : j ≤ n + 1) :
    Subsingleton (ExtensibleDeRhamCohomology (realUpperHalfSpace n) j) := by
  rw [subsingleton_extensibleDeRhamCohomology_iff]
  intro T hExt hClosed
  have hr : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - j ≤ n := by
    rw [finrank_euclideanSpace_fin]
    omega
  exact exists_extensible_currentExtDerivCLM_eq_realUpperHalfSpace hr hExt hClosed

private theorem exists_extensible_of_subsingleton_cohomology {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Opens E} {p r : ℕ} (hr : Module.finrank ℝ E - p = r)
    (hsub : Subsingleton (ExtensibleDeRhamCohomology Ω p))
    {T : CurrentDim Ω r} (hExt : IsExtensibleCurrent T) (hClosed : IsClosedCurrentDim T) :
    ∃ S : CurrentDim Ω (r + 1), IsExtensibleCurrent S ∧ currentExtDerivCLM Ω r S = T := by
  subst hr
  exact (subsingleton_extensibleDeRhamCohomology_iff Ω p).mp hsub T hExt hClosed

private def evalTopBasisCLM (n : ℕ) :
    (EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1)]→L[ℝ] ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun α ↦ α (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun α ↦ by
      have hle := α.le_opNorm (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)
      have hprod : ∏ i : Fin (n + 1), ‖EuclideanSpace.basisFun (Fin (n + 1)) ℝ i‖ = 1 := by
        simp
      simpa [hprod] using hle)

/-- **Sharpness at degree `j = 0`**: the zeroth extensible de Rham cohomology of
`realUpperHalfSpace n` is nontrivial (witnessed by the top-degree integration current). -/
theorem not_subsingleton_extensibleDeRhamCohomology_realUpperHalfSpace_zero (n : ℕ) :
    ¬ Subsingleton (ExtensibleDeRhamCohomology (realUpperHalfSpace n) 0) := by
  intro hsub
  let E := EuclideanSpace ℝ (Fin (n + 1))
  have hdim : Module.finrank ℝ E - 0 = n + 1 := by
    simp [E]
  let B : (E [⋀^Fin (n + 1)]→L[ℝ] ℂ) →L[ℂ] ℂ →L[ℂ] ℂ :=
    (ContinuousLinearMap.mul ℂ ℂ).comp (evalTopBasisCLM n)
  have hg_loc : LocallyIntegrableOn (fun _ : E ↦ (1 : ℂ)) ((⊤ : Opens E) : Set E) volume :=
    continuousOn_const.locallyIntegrableOn MeasurableSet.univ
  let T' : CurrentDim (⊤ : Opens E) (n + 1) :=
    TestFunction.integralAgainstBilinCLM B volume (fun _ : E ↦ (1 : ℂ))
  let T : CurrentDim (realUpperHalfSpace n) (n + 1) := currentRestrictCLM T'
  have hT_ext : IsExtensibleCurrent T := (isExtensibleCurrent_iff T).mpr ⟨T', rfl⟩
  have hT_closed : IsClosedCurrentDim T := by
    rw [isClosedCurrentDim_succ]
    ext ω
    rw [currentExtDerivCLM_apply]
    have h0 : T (TestFunction.extDerivCLMℂ ω) = 0 := by
      rw [show T = currentRestrictCLM T' from rfl, currentRestrictCLM_apply,
        ← TestFunction.extDerivCLMℂ_monoCLMℂ]
      change TestFunction.integralAgainstBilinCLM B volume (fun _ : E ↦ (1 : ℂ))
        (TestFunction.extDerivCLMℂ (TestFunction.monoCLMℂ ω)) = 0
      rw [TestFunction.integralAgainstBilinCLM_eq_integral hg_loc]
      have hhaar := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).addHaar_eq_volume
      have hstokes := integral_extDerivCLMℂ_top_eq_zero
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (TestFunction.monoCLMℂ ω)
      rw [hhaar] at hstokes
      simpa [B, evalTopBasisCLM] using hstokes
    rw [h0, mul_zero]
    rfl
  obtain ⟨S, -, hST⟩ :=
    exists_extensible_of_subsingleton_cohomology hdim hsub hT_ext hT_closed
  have hT0 : T = 0 := by
    rw [← hST]
    ext ω
    rw [currentExtDerivCLM_apply]
    have hω0 : TestFunction.extDerivCLMℂ ω = 0 := by
      ext x : 1
      exact ContinuousAlternatingMap.eq_zero_of_finrank_lt _
        (by dsimp [E]; rw [finrank_euclideanSpace_fin]; simp)
    rw [hω0, _root_.map_zero, mul_zero]
    rfl
  -- Test `T` on the complexification of `topBumpForm n`, supported in `realUpperHalfSpace n`.
  let ιℂ : (E [⋀^Fin (n + 1)]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin (n + 1)]→L[ℝ] ℂ) :=
    Complex.ofRealCLM.compContinuousAlternatingMapCLM ℝ E ℝ ℂ (Fin (n + 1))
  let τ : 𝓓((⊤ : Opens E), E [⋀^Fin (n + 1)]→L[ℝ] ℂ) :=
    TestFunction.postcompCLM ιℂ (topBumpForm n)
  have hτ_supp :
      tsupport (τ : E → E [⋀^Fin (n + 1)]→L[ℝ] ℂ) ⊆ (realUpperHalfSpace n : Set E) :=
    (tsupport_comp_subset (_root_.map_zero ιℂ) _).trans
      (tsupport_topBumpForm_subset_upperHalfSpace n)
  obtain ⟨τ₀, hτ₀⟩ := exists_monoCLMℂ_eq_of_tsupport_subset hτ_supp
  have h1 : T τ₀ = 1 := by
    rw [show T = currentRestrictCLM T' from rfl, currentRestrictCLM_apply, hτ₀]
    change TestFunction.integralAgainstBilinCLM B volume (fun _ : E ↦ (1 : ℂ)) τ = 1
    rw [TestFunction.integralAgainstBilinCLM_eq_integral hg_loc]
    have hint : Integrable (fun x : E ↦ topBumpForm n x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ))
        volume :=
      ((ContinuousAlternatingMap.apply ℝ E ℝ
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)).continuous.comp
          (topBumpForm n).continuous).integrable_of_hasCompactSupport
        ((topBumpForm n).hasCompactSupport.comp_left
          (g := fun α : E [⋀^Fin (n + 1)]→L[ℝ] ℝ ↦
            α (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)) rfl)
    have hfun : (fun x : E ↦ B (τ x) (1 : ℂ)) =
        fun x : E ↦ Complex.ofRealCLM
          (topBumpForm n x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)) := by
      funext x
      simp [B, evalTopBasisCLM, τ, ιℂ]
    rw [hfun, Complex.ofRealCLM.integral_comp_comm hint, integral_topBumpForm_eq_one n]
    rfl
  rw [hT0] at h1
  exact zero_ne_one h1

end RealHalfSpaceDeRham

/-! ### 3. Transport across real-linear equivalences and complex upper half-space specialization -/

section ComplexHalfSpaceDeRham

section Transport

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

private lemma proper_of_cle_opens (e : E₁ ≃L[ℝ] E₂) {Ω₁ : Opens E₁} {Ω₂ : Opens E₂}
    (he : ∀ x, x ∈ Ω₁ ↔ e x ∈ Ω₂) (K : Set E₂) (hK : IsCompact K) (hKΩ : K ⊆ Ω₂) :
    IsCompact ((Ω₁ : Set E₁) ∩ e ⁻¹' K) := by
  rw [inter_eq_right.2 fun x hx ↦ (he x).2 (hKΩ hx)]
  exact e.toHomeomorph.isCompact_preimage.2 hK

private def pullbackCLEℂ (e : E₁ ≃L[ℝ] E₂) {Ω₁ : Opens E₁} {Ω₂ : Opens E₂}
    (he : ∀ x, x ∈ Ω₁ ↔ e x ∈ Ω₂) (r : ℕ) :
    𝓓(Ω₂, E₂ [⋀^Fin r]→L[ℝ] ℂ) →L[ℂ] 𝓓(Ω₁, E₁ [⋀^Fin r]→L[ℝ] ℂ) where
  toFun := TestFunction.pullbackCLM e e.contDiff.contDiffOn (proper_of_cle_opens e he)
  map_add' :=
    _root_.map_add (TestFunction.pullbackCLM e e.contDiff.contDiffOn (proper_of_cle_opens e he))
  map_smul' c ω := by
    ext x : 1
    by_cases hx : x ∈ Ω₁
    · simp only [TestFunction.pullbackCLM_apply_of_mem _ hx, FunLike.coe_smul, Pi.smul_apply]
      ext v
      simp
    · simp [TestFunction.pullbackCLM_apply_of_notMem _ hx]
  cont := (TestFunction.pullbackCLM e e.contDiff.contDiffOn (proper_of_cle_opens e he)).continuous

private theorem pullbackCLEℂ_apply_of_mem (e : E₁ ≃L[ℝ] E₂) {Ω₁ : Opens E₁} {Ω₂ : Opens E₂}
    (he : ∀ x, x ∈ Ω₁ ↔ e x ∈ Ω₂) {r : ℕ} (ω : 𝓓(Ω₂, E₂ [⋀^Fin r]→L[ℝ] ℂ)) {x : E₁}
    (hx : x ∈ Ω₁) :
    pullbackCLEℂ e he r ω x = (ω (e x)).compContinuousLinearMap (e : E₁ →L[ℝ] E₂) := by
  change TestFunction.pullbackCLM e e.contDiff.contDiffOn (proper_of_cle_opens e he) ω x = _
  rw [TestFunction.pullbackCLM_apply_of_mem _ hx, e.fderiv]

private theorem pullbackCLEℂ_apply_of_notMem (e : E₁ ≃L[ℝ] E₂) {Ω₁ : Opens E₁} {Ω₂ : Opens E₂}
    (he : ∀ x, x ∈ Ω₁ ↔ e x ∈ Ω₂) {r : ℕ} (ω : 𝓓(Ω₂, E₂ [⋀^Fin r]→L[ℝ] ℂ)) {x : E₁}
    (hx : x ∉ Ω₁) :
    pullbackCLEℂ e he r ω x = 0 :=
  TestFunction.pullbackCLM_apply_of_notMem ω hx

private theorem pullbackCLEℂ_symm_comp (e : E₁ ≃L[ℝ] E₂) {Ω₁ : Opens E₁} {Ω₂ : Opens E₂}
    (he : ∀ x, x ∈ Ω₁ ↔ e x ∈ Ω₂) {r : ℕ} (ω : 𝓓(Ω₁, E₁ [⋀^Fin r]→L[ℝ] ℂ)) :
    pullbackCLEℂ e he r
      (pullbackCLEℂ e.symm (fun y ↦ by simpa using (he (e.symm y)).symm) r ω) = ω := by
  ext x : 1
  by_cases hx : x ∈ Ω₁
  · rw [pullbackCLEℂ_apply_of_mem e he _ hx,
      pullbackCLEℂ_apply_of_mem e.symm _ ω ((he x).1 hx)]
    ext v
    simp only [compContinuousLinearMap_apply, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.coe_coe]
    congr 1
    funext i
    simp
  · rw [pullbackCLEℂ_apply_of_notMem e he _ hx,
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx (ω.tsupport_subset hm)]

private theorem extDerivCLMℂ_pullbackCLEℂ (e : E₁ ≃L[ℝ] E₂) {Ω₁ : Opens E₁} {Ω₂ : Opens E₂}
    (he : ∀ x, x ∈ Ω₁ ↔ e x ∈ Ω₂) {r : ℕ} (ω : 𝓓(Ω₂, E₂ [⋀^Fin r]→L[ℝ] ℂ)) :
    TestFunction.extDerivCLMℂ (pullbackCLEℂ e he r ω) =
      pullbackCLEℂ e he (r + 1) (TestFunction.extDerivCLMℂ ω) := by
  rw [TestFunction.extDerivCLMℂ_def, TestFunction.extDerivCLMℂ_def]
  exact TestFunction.extDerivCLM_pullbackCLM ω

private theorem monoCLMℂ_pullbackCLEℂ (e : E₁ ≃L[ℝ] E₂) {Ω₁ : Opens E₁} {Ω₂ : Opens E₂}
    (he : ∀ x, x ∈ Ω₁ ↔ e x ∈ Ω₂) {r : ℕ} (ω : 𝓓(Ω₂, E₂ [⋀^Fin r]→L[ℝ] ℂ)) :
    (TestFunction.monoCLMℂ (pullbackCLEℂ e he r ω) : 𝓓((⊤ : Opens E₁), E₁ [⋀^Fin r]→L[ℝ] ℂ)) =
      pullbackCLEℂ e (Ω₁ := ⊤) (Ω₂ := ⊤) (fun _ ↦ Iff.rfl) r (TestFunction.monoCLMℂ ω) := by
  ext x : 1
  rw [TestFunction.monoCLMℂ_apply le_top,
    pullbackCLEℂ_apply_of_mem e (Ω₁ := ⊤) (Ω₂ := ⊤) (fun _ ↦ Iff.rfl) _ trivial,
    TestFunction.monoCLMℂ_apply le_top]
  by_cases hx : x ∈ Ω₁
  · exact pullbackCLEℂ_apply_of_mem e he ω hx
  · rw [pullbackCLEℂ_apply_of_notMem e he ω hx,
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx ((he x).2 (ω.tsupport_subset hm))]
    ext v
    simp

private def pushforwardCurrentCLM (e : E₁ ≃L[ℝ] E₂) {Ω₁ : Opens E₁} {Ω₂ : Opens E₂}
    (he : ∀ x, x ∈ Ω₁ ↔ e x ∈ Ω₂) (r : ℕ) :
    CurrentDim Ω₁ r →L[ℂ] CurrentDim Ω₂ r :=
  (pullbackCLEℂ e he r).precomp ℂ

private theorem pushforwardCurrentCLM_apply (e : E₁ ≃L[ℝ] E₂) {Ω₁ : Opens E₁} {Ω₂ : Opens E₂}
    (he : ∀ x, x ∈ Ω₁ ↔ e x ∈ Ω₂) {r : ℕ} (T : CurrentDim Ω₁ r)
    (ω : 𝓓(Ω₂, E₂ [⋀^Fin r]→L[ℝ] ℂ)) :
    pushforwardCurrentCLM e he r T ω = T (pullbackCLEℂ e he r ω) := rfl

private theorem pushforwardCurrentCLM_symm_apply (e : E₁ ≃L[ℝ] E₂) {Ω₁ : Opens E₁} {Ω₂ : Opens E₂}
    (he : ∀ x, x ∈ Ω₁ ↔ e x ∈ Ω₂) {r : ℕ} (T : CurrentDim Ω₁ r) :
    pushforwardCurrentCLM e.symm (fun y ↦ by simpa using (he (e.symm y)).symm) r
      (pushforwardCurrentCLM e he r T) = T := by
  ext ω
  simp [pushforwardCurrentCLM_apply, pullbackCLEℂ_symm_comp]

private theorem isExtensibleCurrent_pushforwardCurrentCLM (e : E₁ ≃L[ℝ] E₂) {Ω₁ : Opens E₁}
    {Ω₂ : Opens E₂} (he : ∀ x, x ∈ Ω₁ ↔ e x ∈ Ω₂) {r : ℕ} {T : CurrentDim Ω₁ r}
    (hExt : IsExtensibleCurrent T) :
    IsExtensibleCurrent (pushforwardCurrentCLM e he r T) := by
  obtain ⟨T', rfl⟩ := (isExtensibleCurrent_iff T).mp hExt
  refine (isExtensibleCurrent_iff _).mpr
    ⟨pushforwardCurrentCLM e (Ω₁ := ⊤) (Ω₂ := ⊤) (fun _ ↦ Iff.rfl) r T', ?_⟩
  ext ω
  simp only [currentRestrictCLM_apply, pushforwardCurrentCLM_apply]
  exact congrArg T' (monoCLMℂ_pullbackCLEℂ e he ω).symm

private theorem currentExtDerivCLM_pushforwardCurrentCLM (e : E₁ ≃L[ℝ] E₂) {Ω₁ : Opens E₁}
    {Ω₂ : Opens E₂} (he : ∀ x, x ∈ Ω₁ ↔ e x ∈ Ω₂) {r : ℕ} (T : CurrentDim Ω₁ (r + 1)) :
    currentExtDerivCLM Ω₂ r (pushforwardCurrentCLM e he (r + 1) T) =
      pushforwardCurrentCLM e he r (currentExtDerivCLM Ω₁ r T) := by
  ext ω
  simp only [currentExtDerivCLM_apply, pushforwardCurrentCLM_apply, extDerivCLMℂ_pullbackCLEℂ,
    e.toLinearEquiv.finrank_eq]

private theorem isClosedCurrentDim_pushforwardCurrentCLM (e : E₁ ≃L[ℝ] E₂) {Ω₁ : Opens E₁}
    {Ω₂ : Opens E₂} (he : ∀ x, x ∈ Ω₁ ↔ e x ∈ Ω₂) {r : ℕ} {T : CurrentDim Ω₁ r}
    (hClosed : IsClosedCurrentDim T) :
    IsClosedCurrentDim (pushforwardCurrentCLM e he r T) := by
  cases r with
  | zero => exact isClosedCurrentDim_zero _
  | succ k =>
    rw [isClosedCurrentDim_succ, currentExtDerivCLM_pushforwardCurrentCLM,
      (isClosedCurrentDim_succ T).mp hClosed, _root_.map_zero]

end Transport

private def complexToRealLastCLE (n : ℕ) (hn : 1 ≤ n) :
    EuclideanSpace ℂ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin ((2 * n - 1) + 1)) :=
  ((TauCeti.complexEuclideanRealLinearIsometryEquiv n).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finCongr (by omega : 2 * n = (2 * n - 1) + 1)))).toContinuousLinearEquiv

private theorem mem_complexUpperHalfSpace_iff_mem_realUpperHalfSpace (n : ℕ) (hn : 1 ≤ n)
    (z : EuclideanSpace ℂ (Fin n)) :
    z ∈ Complex.complexUpperHalfSpace n hn ↔
      complexToRealLastCLE n hn z ∈ realUpperHalfSpace (2 * n - 1) := by
  have hlast :
      (complexToRealLastCLE n hn z).ofLp (Fin.last (2 * n - 1)) =
        (z.ofLp ⟨n - 1, by omega⟩).im := by
    have hidx :
        (finCongr (by omega : 2 * n = (2 * n - 1) + 1)).symm (Fin.last (2 * n - 1)) =
          Fin.cast (Nat.mul_comm n 2) (finProdFinEquiv (⟨n - 1, by omega⟩, (1 : Fin 2))) := by
      ext
      simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_last,
        finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_one]
      omega
    change (TauCeti.complexEuclideanRealLinearIsometryEquiv n z)
      ((finCongr (by omega : 2 * n = (2 * n - 1) + 1)).symm (Fin.last (2 * n - 1))) = _
    rw [hidx, TauCeti.complexEuclideanRealLinearIsometryEquiv_apply_im]
  rw [Complex.mem_complexUpperHalfSpace_iff hn, mem_realUpperHalfSpace, hlast]

/-- **Extensible de Rham resolution on the complex upper half-space `ℍ_n`**: for `1 ≤ n`,
`r < 2 * n`, and every closed extensible current `T` of dimension `r` on
`Complex.complexUpperHalfSpace n hn`, there exists an extensible current `S` of dimension `r + 1`
with `dS = T`. -/
theorem exists_extensible_currentExtDerivCLM_eq_complexUpperHalfSpace {n : ℕ} (hn : 1 ≤ n)
    {r : ℕ} (hr : r < 2 * n)
    {T : CurrentDim (Complex.complexUpperHalfSpace n hn) r}
    (hExt : IsExtensibleCurrent T) (hClosed : IsClosedCurrentDim T) :
    ∃ S : CurrentDim (Complex.complexUpperHalfSpace n hn) (r + 1),
      IsExtensibleCurrent S ∧
        currentExtDerivCLM (Complex.complexUpperHalfSpace n hn) r S = T := by
  let e := complexToRealLastCLE n hn
  have he : ∀ z, z ∈ Complex.complexUpperHalfSpace n hn ↔ e z ∈ realUpperHalfSpace (2 * n - 1) :=
    mem_complexUpperHalfSpace_iff_mem_realUpperHalfSpace n hn
  have he_symm : ∀ y, y ∈ realUpperHalfSpace (2 * n - 1) ↔
      e.symm y ∈ Complex.complexUpperHalfSpace n hn :=
    fun y ↦ by simpa using (he (e.symm y)).symm
  let Tℝ : CurrentDim (realUpperHalfSpace (2 * n - 1)) r := pushforwardCurrentCLM e he r T
  obtain ⟨Sℝ, hSℝ_ext, hSℝ_eq⟩ :=
    exists_extensible_currentExtDerivCLM_eq_realUpperHalfSpace (n := 2 * n - 1) (by omega)
      (isExtensibleCurrent_pushforwardCurrentCLM e he hExt)
      (isClosedCurrentDim_pushforwardCurrentCLM e he hClosed)
  refine ⟨pushforwardCurrentCLM e.symm he_symm (r + 1) Sℝ,
    isExtensibleCurrent_pushforwardCurrentCLM e.symm he_symm hSℝ_ext, ?_⟩
  rw [currentExtDerivCLM_pushforwardCurrentCLM, hSℝ_eq]
  exact pushforwardCurrentCLM_symm_apply e he T

/-- **Vanishing of positive-degree extensible de Rham cohomology on `ℍ_n`**:
`Ȟ^j(ℍ_n) = 0` for all `1 ≤ n` and `1 ≤ j ≤ 2n`. -/
theorem subsingleton_extensibleDeRhamCohomology_complexUpperHalfSpace (n : ℕ) (hn : 1 ≤ n)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * n) :
    Subsingleton (ExtensibleDeRhamCohomology (Complex.complexUpperHalfSpace n hn) j) := by
  rw [subsingleton_extensibleDeRhamCohomology_iff]
  intro T hExt hClosed
  have hfin : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
    rw [(complexToRealLastCLE n hn).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
    omega
  have hr : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) - j < 2 * n := by omega
  exact exists_extensible_currentExtDerivCLM_eq_complexUpperHalfSpace hn hr hExt hClosed

/-- **Sharpness at degree `j = 0` on `ℍ_n`**: the zeroth extensible de Rham cohomology of the
complex upper half-space is nontrivial. -/
theorem not_subsingleton_extensibleDeRhamCohomology_complexUpperHalfSpace_zero (n : ℕ)
    (hn : 1 ≤ n) :
    ¬ Subsingleton (ExtensibleDeRhamCohomology (Complex.complexUpperHalfSpace n hn) 0) := by
  intro hsub
  apply not_subsingleton_extensibleDeRhamCohomology_realUpperHalfSpace_zero (2 * n - 1)
  rw [subsingleton_extensibleDeRhamCohomology_iff]
  let e := complexToRealLastCLE n hn
  have he : ∀ z, z ∈ Complex.complexUpperHalfSpace n hn ↔ e z ∈ realUpperHalfSpace (2 * n - 1) :=
    mem_complexUpperHalfSpace_iff_mem_realUpperHalfSpace n hn
  have he_symm : ∀ y, y ∈ realUpperHalfSpace (2 * n - 1) ↔
      e.symm y ∈ Complex.complexUpperHalfSpace n hn :=
    fun y ↦ by simpa using (he (e.symm y)).symm
  have hfin : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) - 0 =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin ((2 * n - 1) + 1))) - 0 := by
    rw [e.toLinearEquiv.finrank_eq]
  intro Tℝ hExt hClosed
  obtain ⟨Sℂ, hSℂ_ext, hSℂ_eq⟩ :=
    exists_extensible_of_subsingleton_cohomology hfin hsub
      (isExtensibleCurrent_pushforwardCurrentCLM e.symm he_symm hExt)
      (isClosedCurrentDim_pushforwardCurrentCLM e.symm he_symm hClosed)
  refine ⟨pushforwardCurrentCLM e he _ Sℂ,
    isExtensibleCurrent_pushforwardCurrentCLM e he hSℂ_ext, ?_⟩
  rw [currentExtDerivCLM_pushforwardCurrentCLM, hSℂ_eq]
  exact pushforwardCurrentCLM_symm_apply e.symm he_symm Tℝ

end ComplexHalfSpaceDeRham

end Distribution

end
