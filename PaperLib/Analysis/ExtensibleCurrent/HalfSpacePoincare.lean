/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ExtensibleCurrent.ProductHomotopy
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Calculus.DifferentialForm.Integral
import TauCeti.Analysis.Distribution.TestFunction.Pullback
import TauCeti.Analysis.Normed.Module.Alternating.TopDegree

/-!
# Compactly Supported Poincaré Homotopy on Euclidean Half-Spaces

Inducting on dimension via `Distribution.productHomotopyCLM`, this module constructs the Bott–Tu
compactly supported Poincaré homotopy operator `Distribution.compactPoincareHomotopyCLM` (and its
complex-linear lift `Distribution.compactPoincareHomotopyCLMℂ`) on test differential forms over
`EuclideanSpace ℝ (Fin m)`. It establishes:

* the degree-zero and intermediate-degree homotopy identities (`K (d φ) = φ` for `0`-forms and
  `d (K φ) + K (d φ) = φ` for `1 ≤ k + 1 ≤ n` on `ℝ^{n+1}`),
* preservation of topological support in the closed and open real upper half-spaces,
* the top-degree bump form `Distribution.topBumpForm` supported in `realUpperHalfSpace n` with
  integral `1` and top-degree homotopy formula `d (K φ) = φ - (∫ φ) ⊗ τ_{n+1}`,
* the sharp exact-support Poincaré lemma on `realClosedUpperHalfSpace n` in degrees `1 ≤ p ≤ n`,
  the top-degree zero-integral characterization at `p = n + 1`, and the nonzero-mean top-degree
  counterexample.

## Main declarations

* `Distribution.compactPoincareHomotopyCLM`, `Distribution.compactPoincareHomotopyCLM_zero_dim`,
  `Distribution.compactPoincareHomotopyCLMℂ`, `Distribution.compactPoincareHomotopyCLMℂ_def`,
  `Distribution.compactPoincareHomotopyCLMℂ_apply`.
* `Distribution.compactPoincareHomotopyCLM_extDeriv_zero`,
  `Distribution.extDeriv_compactPoincareHomotopyCLM_add`,
  `Distribution.tsupport_compactPoincareHomotopyCLM_subset_closedUpperHalfSpace`,
  `Distribution.tsupport_compactPoincareHomotopyCLM_subset_upperHalfSpace`.
* `Distribution.topBumpForm`, `Distribution.tsupport_topBumpForm_subset_upperHalfSpace`,
  `Distribution.integral_topBumpForm_eq_one`, `Distribution.smulTopBumpForm`,
  `Distribution.smulTopBumpForm_apply`, `Distribution.extDeriv_compactPoincareHomotopyCLM_top`,
  `Distribution.extDeriv_compactPoincareHomotopyCLM_top_real`.
* `Distribution.exists_closedUpperHalfSpace_extDeriv_eq`,
  `Distribution.exists_closedUpperHalfSpace_top_extDeriv_eq_iff`,
  `Distribution.exists_closedUpperHalfSpace_top_not_extDeriv`.
-/

public section

noncomputable section

namespace Distribution

open Set TopologicalSpace MeasureTheory Filter ContinuousAlternatingMap
open scoped Distributions Topology Interval ContDiff

/-! ### 1. Inductive Bott–Tu Poincaré homotopy on `EuclideanSpace ℝ (Fin m)` -/

section CompactPoincare

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)

private abbrev TestForm (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℕ) :=
  𝓓((⊤ : Opens E), E [⋀^Fin r]→L[ℝ] F)

private lemma subset_coe_top {X : Type*} [TopologicalSpace X] (s : Set X) :
    s ⊆ ((⊤ : Opens X) : Set X) := fun _ _ ↦ trivial

private def splitLastLIE (n : ℕ) : Euc (n + 1) ≃ₗᵢ[ℝ] WithLp 2 (Euc n × ℝ) where
  toFun x := WithLp.toLp 2 (WithLp.toLp 2 (x.ofLp ∘ Fin.castSucc), x.ofLp (Fin.last n))
  invFun p := WithLp.toLp 2 (Fin.snoc p.ofLp.1.ofLp p.ofLp.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    ext i
    exact Fin.lastCases (by simp [Fin.snoc_last]) (fun j ↦ by simp [Fin.snoc_castSucc]) i
  right_inv p := by
    apply WithLp.ofLp_injective 2
    ext i <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
  norm_map' x := by
    let y : WithLp 2 (Euc n × ℝ) :=
      WithLp.toLp 2 (WithLp.toLp 2 (x.ofLp ∘ Fin.castSucc), x.ofLp (Fin.last n))
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_castSucc]
      rfl
    change ‖y‖ = ‖x‖
    nlinarith [norm_nonneg x, norm_nonneg y]

private def splitLastCLE (n : ℕ) : Euc (n + 1) ≃L[ℝ] Euc n × ℝ :=
  (splitLastLIE n).toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)

private theorem splitLastCLE_apply_fst (n : ℕ) (x : Euc (n + 1)) (i : Fin n) :
    (splitLastCLE n x).1.ofLp i = x.ofLp i.castSucc := rfl

@[simp]
private theorem splitLastCLE_apply_snd (n : ℕ) (x : Euc (n + 1)) :
    (splitLastCLE n x).2 = x.ofLp (Fin.last n) := rfl

private theorem splitLastCLE_symm_apply (n : ℕ) (p : Euc n × ℝ) :
    ((splitLastCLE n).symm p).ofLp = Fin.snoc p.1.ofLp p.2 := rfl

private theorem measurePreserving_splitLastCLE (n : ℕ) :
    MeasurePreserving (splitLastCLE n) volume volume :=
  (WithLp.volume_preserving_ofLp (Euc n) ℝ).comp (splitLastLIE n).measurePreserving

section PullbackCLE

variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]

private def pullbackCLE (e : E₁ ≃L[ℝ] E₂) (r : ℕ) : TestForm E₂ F r →L[ℝ] TestForm E₁ F r :=
  TestFunction.pullbackCLM e e.contDiff.contDiffOn fun K hK _ ↦ by
    simpa using e.toHomeomorph.isCompact_preimage.2 hK

private theorem pullbackCLE_apply (e : E₁ ≃L[ℝ] E₂) {r : ℕ} (φ : TestForm E₂ F r) (x : E₁) :
    pullbackCLE e r φ x = (φ (e x)).compContinuousLinearMap (e : E₁ →L[ℝ] E₂) := by
  simp [pullbackCLE, ContinuousLinearEquiv.fderiv]

private theorem pullbackCLE_symm_apply_pullbackCLE (e : E₁ ≃L[ℝ] E₂) {r : ℕ}
    (φ : TestForm E₁ F r) : pullbackCLE e r (pullbackCLE e.symm r φ) = φ := by
  ext x v : 2
  simp [pullbackCLE_apply]

private theorem extDerivCLM_pullbackCLE (e : E₁ ≃L[ℝ] E₂) {r : ℕ} (φ : TestForm E₂ F r) :
    TestFunction.extDerivCLM (pullbackCLE e r φ) =
      pullbackCLE e (r + 1) (TestFunction.extDerivCLM φ) :=
  TestFunction.extDerivCLM_pullbackCLM φ

private theorem tsupport_pullbackCLE_subset (e : E₁ ≃L[ℝ] E₂) {r : ℕ} (φ : TestForm E₂ F r) :
    tsupport (pullbackCLE e r φ : E₁ → _) ⊆ e ⁻¹' tsupport (φ : E₂ → _) :=
  (TestFunction.tsupport_pullbackCLM_subset φ).trans inter_subset_right

private theorem pullbackCLE_smul_complex (e : E₁ ≃L[ℝ] E₂) (r : ℕ) (c : ℂ)
    (ψ : TestForm E₂ ℂ r) :
    pullbackCLE e r (c • ψ) = c • pullbackCLE e r ψ := by
  ext x v : 2
  simp [pullbackCLE_apply]

end PullbackCLE

/-- **Bott–Tu compactly supported Poincaré homotopy operator** on `EuclideanSpace ℝ (Fin m)`.
Peeling off the last coordinate `Fin.last n` inductively via `splitLastCLE n` produces a continuous
`ℝ`-linear operator on test differential forms preserving closed and open upper half-spaces. -/
def compactPoincareHomotopyCLM : (m : ℕ) → (F : Type*) → [NormedAddCommGroup F] →
    [NormedSpace ℝ F] → [CompleteSpace F] → (k : ℕ) →
      𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))),
        EuclideanSpace ℝ (Fin m) [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ]
      𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))),
        EuclideanSpace ℝ (Fin m) [⋀^Fin k]→L[ℝ] F)
  | 0, _, _, _, _, _ => 0
  | n + 1, F, _, _, _, 0 => pullbackCLE (splitLastCLE n) 0 ∘L
      productHomotopyCLM (Euc n) F 0 ∘L pullbackCLE (splitLastCLE n).symm 1
  | n + 1, F, _, _, _, j + 1 => pullbackCLE (splitLastCLE n) (j + 1) ∘L
      (productHomotopyCLM (Euc n) F (j + 1) -
        wedgeBumpCLM (Euc n) F j ∘L compactPoincareHomotopyCLM n F j ∘L
        fiberIntCLM (Euc n) F (j + 1)) ∘L
      pullbackCLE (splitLastCLE n).symm (j + 1 + 1)

/-- On the zero-dimensional space `ℝ^0`, `compactPoincareHomotopyCLM 0 F k = 0`. -/
theorem compactPoincareHomotopyCLM_zero_dim (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (k : ℕ) : compactPoincareHomotopyCLM 0 F k = 0 := by rfl

private theorem compactPoincareHomotopyCLM_succ_zero (n : ℕ) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] :
    compactPoincareHomotopyCLM (n + 1) F 0 =
      pullbackCLE (splitLastCLE n) 0 ∘L productHomotopyCLM (Euc n) F 0 ∘L
        pullbackCLE (splitLastCLE n).symm 1 := rfl

private theorem compactPoincareHomotopyCLM_succ_succ (n : ℕ) (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (j : ℕ) :
    compactPoincareHomotopyCLM (n + 1) F (j + 1) =
      pullbackCLE (splitLastCLE n) (j + 1) ∘L
        (productHomotopyCLM (Euc n) F (j + 1) -
          wedgeBumpCLM (Euc n) F j ∘L compactPoincareHomotopyCLM n F j ∘L
          fiberIntCLM (Euc n) F (j + 1)) ∘L
        pullbackCLE (splitLastCLE n).symm (j + 1 + 1) := rfl

private theorem compactPoincareHomotopyCLM_smul_complex (m k : ℕ) (c : ℂ)
    (φ : TestForm (Euc m) ℂ (k + 1)) :
    compactPoincareHomotopyCLM m ℂ k (c • φ) = c • compactPoincareHomotopyCLM m ℂ k φ := by
  induction m generalizing k with
  | zero => simp [compactPoincareHomotopyCLM_zero_dim]
  | succ n ih =>
    cases k with
    | zero =>
      rw [compactPoincareHomotopyCLM_succ_zero]
      simp only [ContinuousLinearMap.comp_apply, pullbackCLE_smul_complex,
        productHomotopyCLM_smul_complex]
    | succ j =>
      rw [compactPoincareHomotopyCLM_succ_succ]
      simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply,
        pullbackCLE_smul_complex, productHomotopyCLM_smul_complex, fiberIntCLM_smul_complex, ih,
        wedgeBumpCLM_smul_complex]
      rw [← smul_sub, pullbackCLE_smul_complex]

/-- Complex-linear lift of `Distribution.compactPoincareHomotopyCLM` for `ℂ`-valued test forms. -/
def compactPoincareHomotopyCLMℂ (m k : ℕ) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))),
      EuclideanSpace ℝ (Fin m) [⋀^Fin (k + 1)]→L[ℝ] ℂ) →L[ℂ]
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))),
      EuclideanSpace ℝ (Fin m) [⋀^Fin k]→L[ℝ] ℂ) where
  toFun := compactPoincareHomotopyCLM m ℂ k
  map_add' := _root_.map_add (compactPoincareHomotopyCLM m ℂ k)
  map_smul' := compactPoincareHomotopyCLM_smul_complex m k
  cont := (compactPoincareHomotopyCLM m ℂ k).continuous

/-- Definitional unfolding of `compactPoincareHomotopyCLMℂ`. -/
theorem compactPoincareHomotopyCLMℂ_def (m k : ℕ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))),
      EuclideanSpace ℝ (Fin m) [⋀^Fin (k + 1)]→L[ℝ] ℂ)) :
    compactPoincareHomotopyCLMℂ m k φ = compactPoincareHomotopyCLM m ℂ k φ := by
  unfold compactPoincareHomotopyCLMℂ
  rfl

/-- Pointwise evaluation of `compactPoincareHomotopyCLMℂ`. -/
@[simp]
theorem compactPoincareHomotopyCLMℂ_apply (m k : ℕ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))),
      EuclideanSpace ℝ (Fin m) [⋀^Fin (k + 1)]→L[ℝ] ℂ))
    (x : EuclideanSpace ℝ (Fin m)) :
    compactPoincareHomotopyCLMℂ m k φ x = compactPoincareHomotopyCLM m ℂ k φ x := by
  rw [compactPoincareHomotopyCLMℂ_def]

/-- **Degree-zero homotopy identity**: on `ℝ^{n+1}`, `K (d φ) = φ` for a test `0`-form `φ`. -/
theorem compactPoincareHomotopyCLM_extDeriv_zero {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F]
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))),
      EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin 0]→L[ℝ] F)) :
    compactPoincareHomotopyCLM (n + 1) F 0 (TestFunction.extDerivCLM φ) = φ := by
  rw [compactPoincareHomotopyCLM_succ_zero]
  simp only [ContinuousLinearMap.comp_apply, ← extDerivCLM_pullbackCLE,
    productHomotopyCLM_extDerivCLM_zero, pullbackCLE_symm_apply_pullbackCLE]

private theorem extDeriv_compactPoincareHomotopyCLM_succ_lhs {m j : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (φ : TestForm (Euc (m + 1 + 1)) F (j + 1 + 1)) :
    let η := pullbackCLE (splitLastCLE (m + 1)).symm (j + 1 + 1) φ
    TestFunction.extDerivCLM (compactPoincareHomotopyCLM (m + 1 + 1) F (j + 1) φ) =
      pullbackCLE (splitLastCLE (m + 1)) (j + 1 + 1)
        (TestFunction.extDerivCLM (productHomotopyCLM (Euc (m + 1)) F (j + 1) η) +
          wedgeBumpCLM (Euc (m + 1)) F (j + 1) (TestFunction.extDerivCLM
            (compactPoincareHomotopyCLM (m + 1) F j (fiberIntCLM (Euc (m + 1)) F (j + 1) η)))) := by
  intro η
  rw [compactPoincareHomotopyCLM_succ_succ]
  simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply,
    extDerivCLM_pullbackCLE, _root_.map_sub, extDerivCLM_wedgeBumpCLM, _root_.map_neg,
    sub_neg_eq_add]
  exact (_root_.map_add _ _ _).symm

private theorem extDeriv_compactPoincareHomotopyCLM_succ_rhs {m j : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (φ : TestForm (Euc (m + 1 + 1)) F (j + 1 + 1)) :
    let η := pullbackCLE (splitLastCLE (m + 1)).symm (j + 1 + 1) φ
    compactPoincareHomotopyCLM (m + 1 + 1) F (j + 1 + 1) (TestFunction.extDerivCLM φ) =
      pullbackCLE (splitLastCLE (m + 1)) (j + 1 + 1)
        (productHomotopyCLM (Euc (m + 1)) F (j + 1 + 1) (TestFunction.extDerivCLM η) +
          wedgeBumpCLM (Euc (m + 1)) F (j + 1) (compactPoincareHomotopyCLM (m + 1) F (j + 1)
            (TestFunction.extDerivCLM (fiberIntCLM (Euc (m + 1)) F (j + 1) η)))) := by
  intro η
  have hdη :
      pullbackCLE (splitLastCLE (m + 1)).symm (j + 1 + 1 + 1) (TestFunction.extDerivCLM φ) =
        TestFunction.extDerivCLM η :=
    (extDerivCLM_pullbackCLE (splitLastCLE (m + 1)).symm φ).symm
  rw [compactPoincareHomotopyCLM_succ_succ]
  simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply]
  rw [hdη, eq_neg_of_add_eq_zero_right (extDerivCLM_fiberIntCLM_add η),
    _root_.map_neg, _root_.map_neg, sub_neg_eq_add]

private theorem extDeriv_compactPoincareHomotopyCLM_succ_step {m j : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (ih : ∀ ψ : TestForm (Euc (m + 1)) F (j + 1),
      TestFunction.extDerivCLM (compactPoincareHomotopyCLM (m + 1) F j ψ) +
        compactPoincareHomotopyCLM (m + 1) F (j + 1) (TestFunction.extDerivCLM ψ) = ψ)
    (φ : TestForm (Euc (m + 1 + 1)) F (j + 1 + 1)) :
    TestFunction.extDerivCLM (compactPoincareHomotopyCLM (m + 1 + 1) F (j + 1) φ) +
      compactPoincareHomotopyCLM (m + 1 + 1) F (j + 1 + 1) (TestFunction.extDerivCLM φ) = φ := by
  set η := pullbackCLE (splitLastCLE (m + 1)).symm (j + 1 + 1) φ
  set ψ := fiberIntCLM (Euc (m + 1)) F (j + 1) η
  rw [extDeriv_compactPoincareHomotopyCLM_succ_lhs φ,
    extDeriv_compactPoincareHomotopyCLM_succ_rhs φ, ← _root_.map_add]
  have hW :
      wedgeBumpCLM (Euc (m + 1)) F (j + 1)
          (TestFunction.extDerivCLM (compactPoincareHomotopyCLM (m + 1) F j ψ)) +
        wedgeBumpCLM (Euc (m + 1)) F (j + 1)
          (compactPoincareHomotopyCLM (m + 1) F (j + 1) (TestFunction.extDerivCLM ψ)) =
      wedgeBumpCLM (Euc (m + 1)) F (j + 1) ψ := by
    rw [← _root_.map_add, ih ψ]
  have hinner :
      (TestFunction.extDerivCLM (productHomotopyCLM (Euc (m + 1)) F (j + 1) η) +
          wedgeBumpCLM (Euc (m + 1)) F (j + 1)
            (TestFunction.extDerivCLM (compactPoincareHomotopyCLM (m + 1) F j ψ))) +
        (productHomotopyCLM (Euc (m + 1)) F (j + 1 + 1) (TestFunction.extDerivCLM η) +
          wedgeBumpCLM (Euc (m + 1)) F (j + 1)
            (compactPoincareHomotopyCLM (m + 1) F (j + 1) (TestFunction.extDerivCLM ψ))) = η := by
    rw [add_add_add_comm, extDerivCLM_productHomotopyCLM_add η, hW, sub_add_cancel]
  rw [hinner]
  exact pullbackCLE_symm_apply_pullbackCLE _ φ

/-- **Intermediate-degree Bott–Tu homotopy identity**: for `k + 1 ≤ n` on `ℝ^{n+1}`,
`d (K φ) + K (d φ) = φ`. -/
theorem extDeriv_compactPoincareHomotopyCLM_add {n k : ℕ} (hk : k + 1 ≤ n) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))),
      EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (k + 1)]→L[ℝ] F)) :
    TestFunction.extDerivCLM (compactPoincareHomotopyCLM (n + 1) F k φ) +
      compactPoincareHomotopyCLM (n + 1) F (k + 1) (TestFunction.extDerivCLM φ) = φ := by
  induction n generalizing k with
  | zero => omega
  | succ m ihm =>
    cases k with
    | zero =>
      set η := pullbackCLE (splitLastCLE (m + 1)).symm 1 φ
      have hdη :
          pullbackCLE (splitLastCLE (m + 1)).symm 2 (TestFunction.extDerivCLM φ) =
            TestFunction.extDerivCLM η :=
        (extDerivCLM_pullbackCLE (splitLastCLE (m + 1)).symm φ).symm
      rw [compactPoincareHomotopyCLM_succ_zero, compactPoincareHomotopyCLM_succ_succ]
      simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply,
        extDerivCLM_pullbackCLE, ← _root_.map_add]
      rw [hdη, ← add_sub_assoc, extDerivCLM_productHomotopyCLM_add η,
        eq_neg_of_add_eq_zero_right (extDerivCLM_fiberIntCLM_add η),
        _root_.map_neg, _root_.map_neg, sub_neg_eq_add, compactPoincareHomotopyCLM_extDeriv_zero,
        sub_add_cancel, pullbackCLE_symm_apply_pullbackCLE]
    | succ j => exact extDeriv_compactPoincareHomotopyCLM_succ_step (ihm (by omega)) φ

private theorem tsupport_compactPoincareHomotopyCLM_subset_halfSpace {n k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set ℝ} {φ : TestForm (Euc (n + 1)) F (k + 1)}
    (hS : ∀ η : TestForm (Euc n × ℝ) F (k + 1),
      tsupport (η : Euc n × ℝ → _) ⊆ univ ×ˢ s →
      tsupport (productHomotopyCLM (Euc n) F k η : Euc n × ℝ → _) ⊆ univ ×ˢ s)
    (hs1 : Ioo (1 : ℝ) 2 ⊆ s)
    (hφ : tsupport (φ : Euc (n + 1) → _) ⊆ {x | x.ofLp (Fin.last n) ∈ s}) :
    tsupport (compactPoincareHomotopyCLM (n + 1) F k φ : Euc (n + 1) → _) ⊆
      {x | x.ofLp (Fin.last n) ∈ s} := by
  have hη : tsupport (pullbackCLE (splitLastCLE n).symm (k + 1) φ : _ → _) ⊆ univ ×ˢ s :=
    (tsupport_pullbackCLE_subset _ φ).trans fun p hp ↦ ⟨trivial, by
      have h : ((splitLastCLE n).symm p).ofLp (Fin.last n) ∈ s := hφ hp
      rwa [← splitLastCLE_apply_snd, ContinuousLinearEquiv.apply_symm_apply] at h⟩
  cases k with
  | zero =>
    rw [compactPoincareHomotopyCLM_succ_zero]
    exact (tsupport_pullbackCLE_subset _ _).trans fun _ hx ↦ (hS _ hη hx).2
  | succ j =>
    rw [compactPoincareHomotopyCLM_succ_succ]
    exact (tsupport_pullbackCLE_subset _ _).trans fun _ hx ↦
      (tsupport_sub _ _ hx).elim (fun h1 ↦ (hS _ hη h1).2)
        (fun h2 ↦ hs1 (tsupport_wedgeBumpCLM_subset _ h2).2)

/-- **Closed half-space support preservation**: `K` maps test forms supported in
`realClosedUpperHalfSpace n` to test forms supported in `realClosedUpperHalfSpace n`. -/
theorem tsupport_compactPoincareHomotopyCLM_subset_closedUpperHalfSpace {n k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))),
      EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (k + 1)]→L[ℝ] F)}
    (hφ : tsupport (φ : EuclideanSpace ℝ (Fin (n + 1)) → _) ⊆ realClosedUpperHalfSpace n) :
    tsupport (compactPoincareHomotopyCLM (n + 1) F k φ :
        EuclideanSpace ℝ (Fin (n + 1)) → _) ⊆ realClosedUpperHalfSpace n := by
  intro x hx
  exact mem_realClosedUpperHalfSpace.mpr <|
    tsupport_compactPoincareHomotopyCLM_subset_halfSpace (s := Ici (0 : ℝ))
      (fun _ h ↦ tsupport_productHomotopyCLM_subset_Ici h)
      (fun _ ht ↦ le_of_lt (lt_trans zero_lt_one ht.1))
      (fun y hy ↦ mem_realClosedUpperHalfSpace.mp (hφ hy)) hx

/-- **Open half-space support preservation**: `K` maps test forms supported in
`realUpperHalfSpace n` to test forms supported in `realUpperHalfSpace n`. -/
theorem tsupport_compactPoincareHomotopyCLM_subset_upperHalfSpace {n k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))),
      EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (k + 1)]→L[ℝ] F)}
    (hφ : tsupport (φ : EuclideanSpace ℝ (Fin (n + 1)) → _) ⊆
      (realUpperHalfSpace n : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    tsupport (compactPoincareHomotopyCLM (n + 1) F k φ :
        EuclideanSpace ℝ (Fin (n + 1)) → _) ⊆
      (realUpperHalfSpace n : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  intro x hx
  exact mem_coe_realUpperHalfSpace.mpr <|
    tsupport_compactPoincareHomotopyCLM_subset_halfSpace (s := Ioi (0 : ℝ))
      (fun _ h ↦ tsupport_productHomotopyCLM_subset_Ioi h)
      (fun _ ht ↦ lt_trans zero_lt_one ht.1)
      (fun y hy ↦ mem_coe_realUpperHalfSpace.mp (hφ hy)) hx

end CompactPoincare

/-! ### 2. Top-degree bump form, exact-support half-space Poincaré lemma, and counterexample -/

section TopDegreeAndExactSupport

/-- Smooth compactly supported top-degree form `τ_{n+1}` on `EuclideanSpace ℝ (Fin (n + 1))`
supported in `realUpperHalfSpace n` with integral `1` against the standard basis. -/
def topBumpForm : (n : ℕ) →
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))),
      EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1)]→L[ℝ] ℝ)
  | 0 => pullbackCLE (splitLastCLE 0) 1
      (wedgeBumpCLM (Euc 0) ℝ 0
        ⟨fun _ ↦ constOfIsEmpty ℝ _ (Fin 0) 1, contDiff_const,
          HasCompactSupport.of_compactSpace _, subset_coe_top _⟩)
  | m + 1 => (-1 : ℝ) ^ (m + 1) • pullbackCLE (splitLastCLE (m + 1)) (m + 2)
      (wedgeBumpCLM (Euc (m + 1)) ℝ (m + 1) (topBumpForm m))

/-- Support of `topBumpForm n` lies inside the open upper half-space `realUpperHalfSpace n`. -/
theorem tsupport_topBumpForm_subset_upperHalfSpace (n : ℕ) :
    tsupport (topBumpForm n : EuclideanSpace ℝ (Fin (n + 1)) → _) ⊆
      (realUpperHalfSpace n : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  cases n with
  | zero =>
    exact (tsupport_pullbackCLE_subset _ _).trans fun _ hx ↦
      mem_coe_realUpperHalfSpace.mpr (lt_trans zero_lt_one (tsupport_wedgeBumpCLM_subset _ hx).2.1)
  | succ m =>
    rw [topBumpForm]
    exact (tsupport_smul_subset_right (fun _ ↦ (-1 : ℝ) ^ (m + 1)) _).trans <|
      (tsupport_pullbackCLE_subset _ _).trans fun _ hx ↦
        mem_coe_realUpperHalfSpace.mpr
          (lt_trans zero_lt_one (tsupport_wedgeBumpCLM_subset _ hx).2.1)

private theorem wedgeDtLeftCLM_apply_basis (n : ℕ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (β : Euc n [⋀^Fin n]→L[ℝ] F) :
    (wedgeDtLeftCLM (Euc n) F n β).compContinuousLinearMap
      (splitLastCLE n : Euc (n + 1) →L[ℝ] _) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) =
      (-1 : ℝ) ^ n • β (EuclideanSpace.basisFun (Fin n) ℝ) := by
  rw [compContinuousLinearMap_apply, wedgeDtLeftCLM_apply, alternatizeUncurryFin_apply,
    Finset.sum_eq_single (Fin.last n) (fun i _ hi ↦ by
      simp [ContinuousLinearMap.smulRight_apply, splitLastCLE_apply_snd,
        EuclideanSpace.basisFun_apply, EuclideanSpace.single, hi.symm]) (by simp)]
  have hrem : (⇑(ContinuousLinearMap.fst ℝ (Euc n) ℝ) ∘
      Fin.init (⇑(splitLastCLE n : Euc (n + 1) →L[ℝ] _) ∘
        ⇑(EuclideanSpace.basisFun (Fin (n + 1)) ℝ))) =
      ⇑(EuclideanSpace.basisFun (Fin n) ℝ) := by
    funext j; ext i
    simp [Fin.init, splitLastCLE_apply_fst, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  simp only [Fin.val_last, ContinuousLinearMap.smulRight_apply,
    show (ContinuousLinearMap.snd ℝ (Euc n) ℝ) ((⇑(splitLastCLE n : Euc (n + 1) →L[ℝ] _) ∘
      ⇑(EuclideanSpace.basisFun (Fin (n + 1)) ℝ)) (Fin.last n)) = 1 by
      simp [splitLastCLE_apply_snd, EuclideanSpace.basisFun_apply],
    one_smul, Fin.removeNth_last, compContinuousLinearMap_apply]
  rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg, Int.cast_one]
  exact congrArg ((-1 : ℝ) ^ n • ·) (congrArg β hrem)

private theorem contractInlCLM_pullback_basis (n : ℕ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (α : Euc (n + 1) [⋀^Fin (n + 1)]→L[ℝ] F) :
    contractInlCLM (Euc n) F n
      (α.compContinuousLinearMap ((splitLastCLE n).symm : _ →L[ℝ] _))
        (EuclideanSpace.basisFun (Fin n) ℝ) =
      (-1 : ℝ) ^ n • α (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hvec : ((splitLastCLE n).symm : _ →L[ℝ] _) ∘
      Matrix.vecCons ((0 : Euc n), (1 : ℝ))
        (ContinuousLinearMap.inl ℝ (Euc n) ℝ ∘ ⇑(EuclideanSpace.basisFun (Fin n) ℝ)) =
      Fin.cons (b (Fin.last n)) (fun j : Fin n ↦ b j.castSucc) := by
    funext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · ext r; refine Fin.lastCases ?_ (fun t ↦ ?_) r <;> simp [b, splitLastCLE_symm_apply]
    · ext r; refine Fin.lastCases ?_ (fun t ↦ ?_) r <;>
        simp [b, splitLastCLE_symm_apply, Pi.single_apply]
  have hperm : (Fin.cons (b (Fin.last n)) (fun j : Fin n ↦ b j.castSucc)) =
      b ∘ ⇑(Fin.cycleRange (Fin.last n)).symm := by
    funext i; refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact congrArg b ((Equiv.symm_apply_eq _).2 (Fin.cycleRange_self (Fin.last n)).symm).symm
    · have hj : (Fin.last n).cycleRange j.castSucc = j.succ := by
        rw [Fin.cycleRange_of_lt (Fin.castSucc_lt_last j)]
        exact Fin.ext (by rw [Fin.val_add_one_of_lt' (by simp [Fin.val_castSucc])]; rfl)
      exact congrArg b ((Equiv.symm_apply_eq _).2 hj.symm).symm
  rw [contractInlCLM_apply, compContinuousLinearMap_apply, curryLeft_apply_apply,
    compContinuousLinearMap_apply, hvec, hperm]
  change α.toAlternatingMap (b ∘ ⇑(Fin.cycleRange (Fin.last n)).symm) = _
  rw [α.toAlternatingMap.map_perm, show Equiv.Perm.sign (Fin.cycleRange (Fin.last n)).symm =
      Equiv.Perm.sign (Fin.cycleRange (Fin.last n)) from by
        change Equiv.Perm.sign (Fin.cycleRange (Fin.last n))⁻¹ = _; simp,
    Fin.sign_cycleRange, Fin.val_last, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ]
  simp [b]

private theorem integral_fiberIntCLM_top (n : ℕ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (φ : TestForm (Euc (n + 1)) F (n + 1)) :
    ∫ x, fiberIntCLM (Euc n) F n (pullbackCLE (splitLastCLE n).symm (n + 1) φ) x
        (EuclideanSpace.basisFun (Fin n) ℝ) =
      (-1 : ℝ) ^ n • ∫ y, φ y (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) := by
  set ψ := pullbackCLE (splitLastCLE n).symm (n + 1) φ
  have hint : Integrable (fun p : Euc n × ℝ ↦ contractInlCLM (Euc n) F n (ψ p)
      (EuclideanSpace.basisFun (Fin n) ℝ)) (volume.prod volume) :=
    ((ContinuousAlternatingMap.apply ℝ _ F (EuclideanSpace.basisFun (Fin n) ℝ)).continuous.comp
      ((contractInlCLM _ F n).continuous.comp ψ.continuous)).integrable_of_hasCompactSupport
      (ψ.hasCompactSupport.comp_left
        (g := fun α ↦ contractInlCLM _ F n α (EuclideanSpace.basisFun (Fin n) ℝ)) (by simp))
  have hslice : ∀ x : Euc n,
      fiberIntCLM (Euc n) F n ψ x (EuclideanSpace.basisFun (Fin n) ℝ) =
        ∫ s : ℝ, contractInlCLM (Euc n) F n (ψ (x, s)) (EuclideanSpace.basisFun (Fin n) ℝ) :=
    fun x ↦ by
      rw [fiberIntCLM_apply]
      exact ((ContinuousAlternatingMap.apply ℝ _ F
        (EuclideanSpace.basisFun (Fin n) ℝ)).integral_comp_comm
          (integrable_contractInlCLM_slice n ψ x)).symm
  simp_rw [hslice]
  rw [← integral_prod _ hint, ← Measure.volume_eq_prod,
    ← (measurePreserving_splitLastCLE n).integral_comp
      (splitLastCLE n).toHomeomorph.measurableEmbedding]
  simp_rw [ψ, pullbackCLE_apply, ContinuousLinearEquiv.symm_apply_apply,
    contractInlCLM_pullback_basis, integral_smul]

/-- The integral of `topBumpForm n` on `EuclideanSpace ℝ (Fin (n + 1))` equals `1`. -/
theorem integral_topBumpForm_eq_one (n : ℕ) :
    ∫ x, topBumpForm n x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) = 1 := by
  induction n with
  | zero =>
    have hpt : ∀ x : Euc 1, topBumpForm 0 x (EuclideanSpace.basisFun (Fin 1) ℝ) =
        verticalBump (splitLastCLE 0 x).2 := fun x ↦ by
      rw [topBumpForm, pullbackCLE_apply, wedgeBumpCLM_apply, TestFunction.coe_mk,
        compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply,
        ← compContinuousLinearMap_apply, wedgeDtLeftCLM_apply_basis]
      simp
    have hint0 : Integrable (fun p : Euc 0 × ℝ ↦ verticalBump p.2) (volume.prod volume) :=
      (contDiff_verticalBump.continuous.comp continuous_snd).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          (isCompact_univ.prod hasCompactSupport_verticalBump) fun _ hp ↦
            ⟨trivial, subset_tsupport _ hp⟩)
    simp_rw [hpt]
    rw [(measurePreserving_splitLastCLE 0).integral_comp
      (splitLastCLE 0).toHomeomorph.measurableEmbedding (fun p : Euc 0 × ℝ ↦ verticalBump p.2),
      Measure.volume_eq_prod, integral_prod _ hint0]
    simp [volume_euclideanSpace_eq_dirac, integral_verticalBump]
  | succ m ihm =>
    have hpt : ∀ x : Euc (m + 2),
        topBumpForm (m + 1) x (EuclideanSpace.basisFun (Fin (m + 2)) ℝ) =
          verticalBump (splitLastCLE (m + 1) x).2 *
            topBumpForm m (splitLastCLE (m + 1) x).1 (EuclideanSpace.basisFun (Fin (m + 1)) ℝ) :=
      fun x ↦ by
        rw [topBumpForm, FunLike.coe_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
          pullbackCLE_apply, wedgeBumpCLM_apply, compContinuousLinearMap_apply,
          ContinuousAlternatingMap.smul_apply, ← compContinuousLinearMap_apply,
          wedgeDtLeftCLM_apply_basis, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        have hsq : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        grind
    have hint : Integrable (fun p : Euc (m + 1) × ℝ ↦
        verticalBump p.2 * topBumpForm m p.1 (EuclideanSpace.basisFun (Fin (m + 1)) ℝ))
        (volume.prod volume) := by
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · exact (contDiff_verticalBump.continuous.comp continuous_snd).mul
          (((ContinuousAlternatingMap.apply ℝ _ ℝ
            (EuclideanSpace.basisFun (Fin (m + 1)) ℝ)).continuous.comp
              (topBumpForm m).continuous).comp continuous_fst)
      · exact HasCompactSupport.of_support_subset_isCompact
          ((topBumpForm m).hasCompactSupport.prod hasCompactSupport_verticalBump) fun p hp ↦
            ⟨subset_tsupport _ fun h0 ↦ hp (by simp [h0]),
             subset_tsupport _ fun h0 ↦ hp (by simp [h0])⟩
    simp_rw [hpt]
    rw [(measurePreserving_splitLastCLE (m + 1)).integral_comp
      (splitLastCLE (m + 1)).toHomeomorph.measurableEmbedding (fun p : Euc (m + 1) × ℝ ↦
        verticalBump p.2 * topBumpForm m p.1 (EuclideanSpace.basisFun (Fin (m + 1)) ℝ)),
      Measure.volume_eq_prod, integral_prod _ hint]
    simp_rw [integral_mul_const, integral_verticalBump, one_mul, ihm]

/-- Scale the scalar top bump form `topBumpForm n` by a vector `v : F` to obtain an `F`-valued test
`(n + 1)`-form on `EuclideanSpace ℝ (Fin (n + 1))`. -/
def smulTopBumpForm (n : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : F) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))),
      EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1)]→L[ℝ] F) :=
  TestFunction.postcompCLM
    ((ContinuousLinearMap.toSpanSingleton ℝ v).compContinuousAlternatingMapCLM ℝ _ ℝ F
      (Fin (n + 1))) (topBumpForm n)

/-- Pointwise evaluation of `smulTopBumpForm`. -/
@[simp]
theorem smulTopBumpForm_apply (n : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : F) (x : EuclideanSpace ℝ (Fin (n + 1)))
    (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) :
    smulTopBumpForm n v x w = topBumpForm n x w • v := by rfl

private theorem extDerivCLM_prod_top_eq_zero {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (η : TestForm (Euc n × ℝ) F (n + 1)) :
    TestFunction.extDerivCLM η = 0 := by
  ext p : 1
  exact ContinuousAlternatingMap.eq_zero_of_finrank_lt _
    (by rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]; simp)

private theorem integral_extDerivCLM_top_eq_zero {n : ℕ} (u : TestForm (Euc (n + 1)) ℝ n) :
    ∫ x, TestFunction.extDerivCLM u x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) = 0 := by
  have hhaar := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).addHaar_eq_volume
  simpa [hhaar] using ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.integral_extDeriv_eq_zero
    (u.contDiff.of_le (by simp)) u.hasCompactSupport).2

/-- **Top-degree Bott–Tu homotopy identity** for `F`-valued test `(n + 1)`-forms on `ℝ^{n+1}`:
`d (K φ) = φ - (∫ φ) ⊗ τ_{n+1}`. -/
theorem extDeriv_compactPoincareHomotopyCLM_top {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F]
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))),
      EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1)]→L[ℝ] F)) :
    TestFunction.extDerivCLM (compactPoincareHomotopyCLM (n + 1) F n φ) =
      φ - smulTopBumpForm n (∫ x, φ x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)) := by
  induction n with
  | zero =>
    rw [compactPoincareHomotopyCLM_succ_zero]
    set η := pullbackCLE (splitLastCLE 0).symm 1 φ
    have hstep := extDerivCLM_productHomotopyCLM_add η
    rw [extDerivCLM_prod_top_eq_zero η, _root_.map_zero, add_zero] at hstep
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, extDerivCLM_pullbackCLE,
      hstep, _root_.map_sub, pullbackCLE_symm_apply_pullbackCLE]
    congr 1
    ext x v : 2
    have hv0 : fiberIntCLM (Euc 0) F 0 η (splitLastCLE 0 x).1 =
        constOfIsEmpty ℝ _ (Fin 0) (∫ y, φ y (EuclideanSpace.basisFun (Fin 1) ℝ)) := by
      ext u
      rw [Subsingleton.elim u (EuclideanSpace.basisFun (Fin 0) ℝ), constOfIsEmpty_apply]
      have h0 := integral_fiberIntCLM_top 0 φ
      rw [volume_euclideanSpace_eq_dirac, integral_dirac] at h0
      simpa [Subsingleton.elim (splitLastCLE 0 x).1 0] using h0
    simp only [pullbackCLE_apply, wedgeBumpCLM_apply, smulTopBumpForm_apply, topBumpForm,
      compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply, hv0]
    simp [wedgeDtLeftCLM_apply, alternatizeUncurryFin_apply, smul_smul]
  | succ m ihm =>
    rw [compactPoincareHomotopyCLM_succ_succ]
    set η := pullbackCLE (splitLastCLE (m + 1)).symm (m + 2) φ
    have hstep := extDerivCLM_productHomotopyCLM_add η
    rw [extDerivCLM_prod_top_eq_zero η, _root_.map_zero, add_zero] at hstep
    simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply,
      extDerivCLM_pullbackCLE, _root_.map_sub, extDerivCLM_wedgeBumpCLM, _root_.map_neg,
      sub_neg_eq_add]
    let P := pullbackCLE (F := F) (splitLastCLE (m + 1)) (m + 2)
    change P (TestFunction.extDerivCLM (productHomotopyCLM _ F (m + 1) η)) +
      P (wedgeBumpCLM _ F (m + 1) (TestFunction.extDerivCLM
        (compactPoincareHomotopyCLM (m + 1) F m (fiberIntCLM _ F (m + 1) η)))) = _
    rw [← _root_.map_add P, hstep, ihm (fiberIntCLM _ F (m + 1) η), _root_.map_sub,
      sub_add_sub_cancel, _root_.map_sub, pullbackCLE_symm_apply_pullbackCLE]
    congr 1
    rw [integral_fiberIntCLM_top (m + 1) φ]
    ext x v : 2
    simp only [P, pullbackCLE_apply, wedgeBumpCLM_apply, smulTopBumpForm_apply, topBumpForm,
      FunLike.coe_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      compContinuousLinearMap_apply, wedgeDtLeftCLM_apply, alternatizeUncurryFin_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, Finset.smul_sum, Finset.mul_sum,
      Finset.sum_smul]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [smul_eq_mul, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]
      congr 1
      ring

/-- Scalar specialization of `extDeriv_compactPoincareHomotopyCLM_top` for `ℝ`-valued forms. -/
theorem extDeriv_compactPoincareHomotopyCLM_top_real {n : ℕ}
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))),
      EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1)]→L[ℝ] ℝ)) :
    TestFunction.extDerivCLM (compactPoincareHomotopyCLM (n + 1) ℝ n φ) =
      φ - (∫ x, φ x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)) • topBumpForm n := by
  rw [extDeriv_compactPoincareHomotopyCLM_top]
  congr 1
  ext x v : 2
  simp [mul_comm]

/-- **Sharp exact-support Poincaré lemma on `realClosedUpperHalfSpace n`** (`1 ≤ k + 1 ≤ n`):
every `d`-closed `F`-valued test `(k + 1)`-form supported in `realClosedUpperHalfSpace n` is
`d u` for a test `k`-form `u` supported in `realClosedUpperHalfSpace n`. -/
theorem exists_closedUpperHalfSpace_extDeriv_eq {n k : ℕ} (hk : k + 1 ≤ n) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))),
      EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (k + 1)]→L[ℝ] F)}
    (hsupp : tsupport (φ : EuclideanSpace ℝ (Fin (n + 1)) → _) ⊆ realClosedUpperHalfSpace n)
    (hclosed : TestFunction.extDerivCLM φ = 0) :
    ∃ u : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))),
      EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin k]→L[ℝ] F),
      tsupport (u : EuclideanSpace ℝ (Fin (n + 1)) → _) ⊆ realClosedUpperHalfSpace n ∧
      TestFunction.extDerivCLM u = φ := by
  refine ⟨compactPoincareHomotopyCLM (n + 1) F k φ,
    tsupport_compactPoincareHomotopyCLM_subset_closedUpperHalfSpace hsupp, ?_⟩
  have h := extDeriv_compactPoincareHomotopyCLM_add hk φ
  rwa [hclosed, _root_.map_zero, add_zero] at h

/-- **Sharp top-degree exact-support characterization on `realClosedUpperHalfSpace n`**
(`p = n + 1`): a real-valued test `(n + 1)`-form supported in `realClosedUpperHalfSpace n` is
`d u` for a test `n`-form supported in `realClosedUpperHalfSpace n` iff its integral vanishes. -/
theorem exists_closedUpperHalfSpace_top_extDeriv_eq_iff {n : ℕ}
    {φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))),
      EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1)]→L[ℝ] ℝ)}
    (hsupp : tsupport (φ : EuclideanSpace ℝ (Fin (n + 1)) → _) ⊆
      realClosedUpperHalfSpace n) :
    (∃ u : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))),
        EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin n]→L[ℝ] ℝ),
        tsupport (u : EuclideanSpace ℝ (Fin (n + 1)) → _) ⊆ realClosedUpperHalfSpace n ∧
        TestFunction.extDerivCLM u = φ) ↔
      (∫ x, φ x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)) = 0 := by
  constructor
  · rintro ⟨u, -, rfl⟩
    exact integral_extDerivCLM_top_eq_zero u
  · intro hint
    refine ⟨compactPoincareHomotopyCLM (n + 1) ℝ n φ,
      tsupport_compactPoincareHomotopyCLM_subset_closedUpperHalfSpace hsupp, ?_⟩
    rw [extDeriv_compactPoincareHomotopyCLM_top_real, hint, zero_smul, sub_zero]

/-- **Top-degree counterexample (witnessing the sharp `p ≤ n` bound)**: there exists a smooth
compactly supported `d`-closed top `(n + 1)`-form supported in `realUpperHalfSpace n` (hence in
`realClosedUpperHalfSpace n`) with integral `1` that is NOT `d u` for any test `n`-form `u`. -/
theorem exists_closedUpperHalfSpace_top_not_extDeriv (n : ℕ) :
    ∃ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))),
      EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1)]→L[ℝ] ℝ),
      tsupport (φ : EuclideanSpace ℝ (Fin (n + 1)) → _) ⊆
        (realUpperHalfSpace n : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      tsupport (φ : EuclideanSpace ℝ (Fin (n + 1)) → _) ⊆ realClosedUpperHalfSpace n ∧
      TestFunction.extDerivCLM φ = 0 ∧
      (∫ x, φ x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)) = 1 ∧
      ∀ u : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))),
        EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin n]→L[ℝ] ℝ),
        TestFunction.extDerivCLM u ≠ φ := by
  refine ⟨topBumpForm n, tsupport_topBumpForm_subset_upperHalfSpace n,
    (tsupport_topBumpForm_subset_upperHalfSpace n).trans
      (realUpperHalfSpace_subset_closedUpperHalfSpace n), ?_, integral_topBumpForm_eq_one n, ?_⟩
  · ext x : 1
    exact ContinuousAlternatingMap.eq_zero_of_finrank_lt _
      (by rw [finrank_euclideanSpace_fin]; simp)
  · intro u hu
    have h0 := integral_extDerivCLM_top_eq_zero u
    rw [hu] at h0
    linarith [integral_topBumpForm_eq_one n]

end TopDegreeAndExactSupport

end Distribution

end
