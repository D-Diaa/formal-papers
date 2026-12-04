/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.VariableMetricProx

import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Generalized Variable-Metric Moreau Decomposition and Step-Size Scaling

This module establishes step-size scaling (`lam > 0`) and the **generalized variable-metric Moreau
identity** for `TauCeti.variableMetricProx` on `EuclideanSpace ℝ ι`. All results are proved under
standard Lean axioms.

## Main results

* `Optimization.variableMetricProxSet_smul`, `Optimization.variableMetricProx_smul`: scaling
  invariance of `variableMetricProxSet` and `variableMetricProx` under `(lam • M, lam⁻¹ • φ)`.
* `Optimization.variableMetricProx_inv_fenchelConjugate`,
  `Optimization.eq_variableMetricProx_add_inv_fenchelConjugate`: unit-step conjugate-proximal
  identity and Moreau decomposition
  `y = prox M φ y + M⁻¹.toEuclideanLin (prox M⁻¹ (φ⋆) (M.toEuclideanLin y))`.
* `Optimization.variableMetricProx_fenchelConjugate_inv_step`,
  `Optimization.eq_variableMetricProx_fenchelConjugate_sub_inv_step`: scaled generalized Moreau
  identity `Prox^{T}_{lam⁻¹ φ⋆}(y) = y - lam⁻¹ T⁻¹ Prox^{T⁻¹}_{lam φ}(lam T y)`.
* `Optimization.variableMetricMoreau_diagonal_fin_two`,
  `Optimization.not_subsingleton_variableMetricProxSet_of_nonproper`: concrete anisotropic `Fin 2`
  positive witness and sharpness counterexample when properness fails.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, Cham, 2017 (`doi:10.1007/978-3-319-48311-5`).
* P. L. Combettes and B. C. Vũ, *Variable metric forward–backward splitting with applications to
  monotone inclusions in duality*, Optimization **63** (2014), 1289–1318
  (`doi:10.1080/02331934.2012.733883`).
* N. Parikh and S. Boyd, *Proximal Algorithms*, Foundations and Trends in Optimization **1**
  (2014), 127–239 (`doi:10.1561/2400000003`).
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer-Verlag, Berlin, 1998
  (`doi:10.1007/978-3-642-02431-3`).

## Tags

Moreau decomposition, variable-metric proximal operator, Fenchel conjugate, convex optimization
-/

public section

noncomputable section

open TauCeti
open scoped RealInnerProductSpace

namespace Optimization

section GeneralizedMoreau

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inv_toEuclideanLin_mul_apply {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (v : EuclideanSpace ℝ ι) :
    M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v := by
  rw [← Matrix.mul_toEuclideanLin_apply,
    Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM.isUnit)]
  simp [Matrix.toEuclideanLin]

private lemma weightedNorm_smul_sq {M : Matrix ι ι ℝ} {c : ℝ} (hc : 0 ≤ c)
    (v : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm (c • M) v ^ 2 = c * Matrix.weightedNorm M v ^ 2 := by
  rw [Matrix.weightedNorm_def, Matrix.weightedNorm_def, map_smul, LinearMap.smul_apply,
    real_inner_smul_right, Real.sqrt_mul hc, mul_pow, Real.sq_sqrt hc]

/-- Scaling the metric matrix by `0 < lam` rescales the proximal functional by `lam⁻¹`,
preserving the minimizer set `variableMetricProxSet`. -/
theorem variableMetricProxSet_smul {M : Matrix ι ι ℝ} {lam : ℝ} (hlam : 0 < lam)
    (φ : EuclideanSpace ℝ ι → EReal) (y : EuclideanSpace ℝ ι) :
    variableMetricProxSet (lam • M) φ y =
      variableMetricProxSet M (fun z ↦ ((lam⁻¹ : ℝ) : EReal) * φ z) y := by
  ext x
  simp only [mem_variableMetricProxSet_iff, variableMetricProxObj_def,
    weightedNorm_smul_sq hlam.le]
  have hterm (w : EuclideanSpace ℝ ι) :
      φ w + (((1 / 2 : ℝ) * (lam * Matrix.weightedNorm M (w - y) ^ 2) : ℝ) : EReal) =
        (lam : EReal) * (((lam⁻¹ : ℝ) : EReal) * φ w +
          (((1 / 2 : ℝ) * Matrix.weightedNorm M (w - y) ^ 2 : ℝ) : EReal)) := by
    induction hw : φ w using EReal.rec with
    | bot => simp [EReal.coe_mul_bot_of_pos hlam, EReal.coe_mul_bot_of_pos (inv_pos.mpr hlam)]
    | top =>
      rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.coe_mul_top_of_pos (inv_pos.mpr hlam),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.coe_mul_top_of_pos hlam]
    | coe r =>
      rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
      field_simp [hlam.ne']
  refine forall_congr' fun z ↦ ?_
  rw [hterm x, hterm z, EReal.coe_mul_le_coe_mul_iff hlam]

/-- Scaling invariance of the chosen variable-metric proximal operator for `0 < lam`. -/
theorem variableMetricProx_smul (M : Matrix ι ι ℝ) {lam : ℝ} (hlam : 0 < lam)
    (φ : EuclideanSpace ℝ ι → EReal) (y : EuclideanSpace ℝ ι) :
    variableMetricProx (lam • M) φ y =
      variableMetricProx M (fun z ↦ ((lam⁻¹ : ℝ) : EReal) * φ z) y := by
  classical
  rw [variableMetricProx_def, variableMetricProx_def]
  exact congrArg (fun s : Set (EuclideanSpace ℝ ι) ↦
    if h : s.Nonempty then h.choose else y) (variableMetricProxSet_smul hlam φ y)

/-- **Unit-step variable-metric Moreau conjugate relation.** For positive-definite `M`, proper
lower semicontinuous `φ` with convex real epigraph, and `y : EuclideanSpace ℝ ι`:
`variableMetricProx M⁻¹ (fenchelConjugate (innerₗ _) φ) (M.toEuclideanLin y) =
  M.toEuclideanLin (y - variableMetricProx M φ y)`. -/
theorem variableMetricProx_inv_fenchelConjugate {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {φ : EuclideanSpace ℝ ι → EReal} (hφ : IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (y : EuclideanSpace ℝ ι) :
    variableMetricProx M⁻¹ (fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) φ)
        (M.toEuclideanLin y) =
      M.toEuclideanLin (y - variableMetricProx M φ y) := by
  set x := variableMetricProx M φ y
  set u := M.toEuclideanLin (y - x)
  have hu_mem : u ∈ subdifferential (innerₗ (EuclideanSpace ℝ ι)) φ x :=
    toEuclideanLin_sub_variableMetricProx_mem_subdifferential hM hφ hconv hlsc y
  have hx_mem : x ∈ subdifferential (innerₗ (EuclideanSpace ℝ ι))
      (fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) φ) u :=
    (mem_subdifferential_iff_mem_subdifferential_fenchelConjugate hφ hconv hlsc).mp hu_mem
  have hM_mul_inv : M⁻¹.toEuclideanLin (M.toEuclideanLin y - u) = x := by
    have hdiff : M.toEuclideanLin y - u = M.toEuclideanLin x := by
      simp only [u, map_sub]
      abel
    rw [hdiff, inv_toEuclideanLin_mul_apply hM]
  symm
  rw [eq_variableMetricProx_iff_mem_subdifferential hM.inv
      (isProper_fenchelConjugate_innerₗ hφ hconv hlsc)
      (convex_epigraph_fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) φ)
      (lowerSemicontinuous_fenchelConjugate_innerₗ φ),
    hM_mul_inv]
  exact hx_mem

/-- **Unit-step variable-metric Moreau decomposition.** For positive-definite `M` and proper
lower semicontinuous `φ` with convex real epigraph:
`y = variableMetricProx M φ y +
  M⁻¹.toEuclideanLin (variableMetricProx M⁻¹ (φ⋆) (M.toEuclideanLin y))`. -/
theorem eq_variableMetricProx_add_inv_fenchelConjugate {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {φ : EuclideanSpace ℝ ι → EReal} (hφ : IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (y : EuclideanSpace ℝ ι) :
    y = variableMetricProx M φ y +
      M⁻¹.toEuclideanLin
        (variableMetricProx M⁻¹ (fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) φ)
          (M.toEuclideanLin y)) := by
  rw [variableMetricProx_inv_fenchelConjugate hM hφ hconv hlsc y,
    inv_toEuclideanLin_mul_apply hM, add_sub_cancel]

/-- **Step-size generalized variable-metric Moreau conjugate identity** matching
`Prox^{T}_{lam⁻¹ φ⋆}(y) = y - lam⁻¹ T⁻¹ Prox^{T⁻¹}_{lam φ}(lam T y)`:
for `T.PosDef`, `0 < lam`, proper convex l.s.c. `φ`,
`variableMetricProx T (fun z ↦ ((lam⁻¹ : ℝ) : EReal) * (φ⋆) z) y =
  y - lam⁻¹ • T⁻¹.toEuclideanLin
    (variableMetricProx T⁻¹ (fun z ↦ ((lam : ℝ) : EReal) * φ z) (lam • T.toEuclideanLin y))`. -/
theorem variableMetricProx_fenchelConjugate_inv_step {T : Matrix ι ι ℝ} (hT : T.PosDef)
    {lam : ℝ} (hlam : 0 < lam) {φ : EuclideanSpace ℝ ι → EReal} (hφ : IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (y : EuclideanSpace ℝ ι) :
    variableMetricProx T (fun z ↦ ((lam⁻¹ : ℝ) : EReal) *
        fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) φ z) y =
      y - lam⁻¹ • T⁻¹.toEuclideanLin
        (variableMetricProx T⁻¹ (fun z ↦ ((lam : ℝ) : EReal) * φ z)
          (lam • T.toEuclideanLin y)) := by
  set M : Matrix ι ι ℝ := lam⁻¹ • T⁻¹
  have hM_pd : M.PosDef := hT.inv.smul (inv_pos.mpr hlam)
  have hT_unit : IsUnit T.det := T.isUnit_iff_isUnit_det.mp hT.isUnit
  have hM_inv : M⁻¹ = lam • T := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul,
      Matrix.nonsing_inv_mul T hT_unit]
  have hMy : M.toEuclideanLin (lam • T.toEuclideanLin y) = y := by
    simp only [M, map_smul, LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul,
      inv_toEuclideanLin_mul_apply hT]
  have hdecomp :=
    eq_variableMetricProx_add_inv_fenchelConjugate hM_pd hφ hconv hlsc (lam • T.toEuclideanLin y)
  rw [hM_inv, hMy, variableMetricProx_smul T⁻¹ (inv_pos.mpr hlam) φ (lam • T.toEuclideanLin y),
    inv_inv, variableMetricProx_smul T hlam (fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) φ) y,
    map_smul, LinearMap.smul_apply] at hdecomp
  have hscaled := congrArg (fun w ↦ lam⁻¹ • T⁻¹.toEuclideanLin w) hdecomp
  simp only [map_add, map_smul, smul_add, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul,
    inv_toEuclideanLin_mul_apply hT] at hscaled
  exact eq_sub_of_add_eq (by rw [add_comm]; exact hscaled.symm)

/-- Equivalent addition form of `variableMetricProx_fenchelConjugate_inv_step`:
`y = variableMetricProx T (fun z ↦ ((lam⁻¹ : ℝ) : EReal) * (φ⋆) z) y +
  lam⁻¹ • T⁻¹.toEuclideanLin
    (variableMetricProx T⁻¹ (fun z ↦ ((lam : ℝ) : EReal) * φ z)
      (lam • T.toEuclideanLin y))`. -/
theorem eq_variableMetricProx_fenchelConjugate_sub_inv_step {T : Matrix ι ι ℝ} (hT : T.PosDef)
    {lam : ℝ} (hlam : 0 < lam) {φ : EuclideanSpace ℝ ι → EReal} (hφ : IsProper φ)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) (y : EuclideanSpace ℝ ι) :
    y = variableMetricProx T (fun z ↦ ((lam⁻¹ : ℝ) : EReal) *
        fenchelConjugate (innerₗ (EuclideanSpace ℝ ι)) φ z) y +
      lam⁻¹ • T⁻¹.toEuclideanLin
        (variableMetricProx T⁻¹ (fun z ↦ ((lam : ℝ) : EReal) * φ z)
          (lam • T.toEuclideanLin y)) := by
  rw [variableMetricProx_fenchelConjugate_inv_step hT hlam hφ hconv hlsc y, sub_add_cancel]

end GeneralizedMoreau

section Witnesses

/-- Active `Fin 2` anisotropic and step-size witness for generalized Moreau decomposition:
with `T = diag(1, 4)`, `lam = 2`, and `φ(z) = ‖z‖ ^ 2 / 2`,
the primal-dual pair satisfies `eq_variableMetricProx_fenchelConjugate_sub_inv_step` with
anisotropic scaling matrix `T`. -/
theorem variableMetricMoreau_diagonal_fin_two (y : EuclideanSpace ℝ (Fin 2)) :
    let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let φ : EuclideanSpace ℝ (Fin 2) → EReal := fun z ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)
    Nontrivial (Fin 2) ∧ T.PosDef ∧
      y = variableMetricProx T (fun z ↦ (((2⁻¹ : ℝ) : EReal) *
          fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) φ z)) y +
        (2⁻¹ : ℝ) • T⁻¹.toEuclideanLin
          (variableMetricProx T⁻¹ (fun z ↦ ((2 : ℝ) : EReal) * φ z)
            ((2 : ℝ) • T.toEuclideanLin y)) := by
  dsimp only
  let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let φ : EuclideanSpace ℝ (Fin 2) → EReal := fun z ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)
  have hT : T.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hφ_eq : φ = fun x : EuclideanSpace ℝ (Fin 2) ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal) := by
    ext x
    dsimp only [φ]
    congr 1
    ring
  have hprop : IsProper φ := hφ_eq ▸ isProper_half_norm_sq
  have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | φ p.1 ≤ p.2} :=
    hφ_eq ▸ convex_epigraph_half_norm_sq
  have hlsc : LowerSemicontinuous φ := hφ_eq ▸ lowerSemicontinuous_half_norm_sq
  exact ⟨inferInstance, hT,
    eq_variableMetricProx_fenchelConjugate_sub_inv_step hT (by norm_num : (0 : ℝ) < 2)
      hprop hconv hlsc y⟩

/-- Sharpness counterexample: dropping properness (`φ = ⊤`) causes
`variableMetricProxSet 1 φ 0` to contain every vector in `EuclideanSpace ℝ (Fin 2)`, violating
uniqueness. -/
theorem not_subsingleton_variableMetricProxSet_of_nonproper :
    ∃ (T : Matrix (Fin 2) (Fin 2) ℝ) (φ : EuclideanSpace ℝ (Fin 2) → EReal)
      (y : EuclideanSpace ℝ (Fin 2)),
      T.PosDef ∧ ¬ IsProper φ ∧ ¬ (variableMetricProxSet T φ y).Subsingleton := by
  refine ⟨1, ⊤, 0, Matrix.PosDef.one, not_isProper_top, fun hsub ↦ ?_⟩
  have hmem (x : EuclideanSpace ℝ (Fin 2)) :
      x ∈ variableMetricProxSet (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊤ 0 := by
    rw [mem_variableMetricProxSet_iff]
    intro z
    simp only [variableMetricProxObj_def, Pi.top_apply,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), le_refl]
  have heq : (0 : EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single 0 (1 : ℝ) :=
    hsub (hmem 0) (hmem (EuclideanSpace.single 0 1))
  have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  simp at hv

end Witnesses

end Optimization

end

end
