/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

import PaperLib.Geometry.IndexTheory.ParametrixDuhamel
public import PaperLib.Geometry.IndexTheory.NeumannSeries

/-!
# Exact Heat Kernel Construction and Kernel Regularity on Differential Forms

Constructs general integral form-kernel operators `PaperLib.Geometry.IndexTheory.formKernelOp` on
arbitrary smooth Riemannian manifolds and arbitrary form degree `p`, proves pointwise continuity of
`formNorm` for `C^0` `p`-forms
(`PaperLib.Geometry.IndexTheory.continuous_formNorm_of_isSmoothForm`),
establishes Hilbert–Schmidt stability of approximate identities on arbitrary `p`-forms
(`PaperLib.Geometry.IndexTheory.exists_approx_id_formKernelOp_of_hsNorm_sub`), and develops
general parametric `C^m` smoothness and Fréchet differentiation under weighted `L¹` Bochner
integrals (`PaperLib.Geometry.IndexTheory.contDiffOn_integral_kernelCLM_apply`,
`PaperLib.Geometry.IndexTheory.exists_bound_iteratedFDeriv_integral_kernelCLM_apply`).

Specializing to a finite normal frame cover `C : NormalFrameCover hdim o` on a closed oriented
`4 * k`-dimensional smooth Riemannian manifold, this module constructs the Levi–Volterra heat
kernel approximants
`PaperLib.Geometry.IndexTheory.heatKernelApprox C N` (defined as
`parametrix C N + formKernelConv (parametrix C N) (neumannKernel C N)`)
and the canonical heat kernel
`PaperLib.Geometry.IndexTheory.formHeatKernel C := heatKernelApprox C (2 * k + 3)`
together with the associated integral operators
`PaperLib.Geometry.IndexTheory.heatOpApprox` and `PaperLib.Geometry.IndexTheory.heatOp`, where
`N₀ = 2 * k + 3` is the canonical minimal truncation order satisfying `2 + 4 ≤ 2 * (N₀ - 2 * k)`
(shown independent of `N ≥ 2 * k + 3` in `PaperLib.Geometry.IndexTheory.HeatKernelProps`). All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

- `PaperLib.Geometry.IndexTheory.formKernelOp` and
  `PaperLib.Geometry.IndexTheory.exists_approx_id_formKernelOp_of_hsNorm_sub`: integral operators
  on rough `p`-forms on arbitrary smooth Riemannian manifolds and uniform approximate-identity
  stability under `O(t^r)` (`1 ≤ r`) Hilbert–Schmidt perturbations.
- `PaperLib.Geometry.IndexTheory.contDiffOn_integral_kernelCLM_apply` and
  `PaperLib.Geometry.IndexTheory.exists_bound_iteratedFDeriv_integral_kernelCLM_apply`:
  general `C^m` spatial smoothness, `iteratedFDeriv` commutation, and uniform `L¹` bounds for
  weighted operator-valued kernel integrals.
- `PaperLib.Geometry.IndexTheory.hasDerivAt_heatKernelApprox`: pointwise exact heat PDE
  `(∂_t + Δ_x) (heatKernelApprox C N t x y v_y) = 0` for `2 * k + 3 ≤ N` and `t > 0`.
- `PaperLib.Geometry.IndexTheory.exists_bound_hsNorm_heatKernelApprox_sub_parametrix`: uniform
  `O(t³)` Hilbert–Schmidt error bound between `heatKernelApprox C N` and `parametrix C N` on
  `(0, T]`.
- `PaperLib.Geometry.IndexTheory.exists_bound_iteratedFDeriv_heatKernelApprox_on_Icc`: uniform
  `C^m` spatial derivative bound on `[t₁, t₂] × Kx × Ky`.
- `PaperLib.Geometry.IndexTheory.exists_approx_id_heatOpApprox`: uniform approximate identity
  `heatOpApprox C N t α → α` as `t → 0⁺` for every `C^0` `2 * k`-form `α`.
- `PaperLib.Geometry.IndexTheory.contDiffOn_integral_kernelInFrame_heatKernelApprox` and
  `exists_bound_iteratedFDeriv_integral_kernelInFrame_heatKernelApprox`:
  `C^m` spatial smoothness and exact `iteratedFDeriv` commutation for Bochner integrals of
  `heatKernelApprox` against arbitrary `L¹` patch-supported `ExteriorSpace (4 * k)`-valued
  functions.

## References

* N. Berline, E. Getzler, and M. Vergne, *Heat Kernels and Dirac Operators*, Grundlehren der
  mathematischen Wissenschaften, vol. 298, Springer-Verlag, Berlin, 1992,
  `doi:10.1007/978-3-642-58088-8`.
* P. B. Gilkey, *Invariance Theory, the Heat Equation, and the Atiyah–Singer Index Theorem*,
  2nd ed., CRC Press, Boca Raton, FL, 1995.
* H. P. McKean Jr. and I. M. Singer, *Curvature and the eigenvalues of the Laplacian*,
  J. Differential Geom. **1** (1967), 43–69, `doi:10.4310/jdg/1214427880`.
* V. K. Patodi, *Curvature and the eigenforms of the Laplace operator*,
  J. Differential Geom. **5** (1971), 233–249, `doi:10.4310/jdg/1214429791`.
* S. Rosenberg, *The Laplacian on a Riemannian Manifold*, London Mathematical Society Student
  Texts, vol. 31, Cambridge University Press, 1997, `doi:10.1017/cbo9780511623783`.

## Tags

index theory, heat kernel, Levi-Volterra parametrix, Neumann series, differential forms
-/

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators

namespace PaperLib.Geometry.IndexTheory

/-! ### 1. General integral operators and approximate-identity stability on `p`-forms -/

section GeneralFormKernelOps

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Integral operator associated to a differential-form kernel
`K : ∀ x y : M, FormKernelFiber I p x y` for arbitrary manifold model `I` and form degree `p`. -/
@[expose] public def formKernelOp {p : ℕ} (K : ∀ x y : M, FormKernelFiber I p x y)
    (α : RoughForm I M ℝ p) : RoughForm I M ℝ p :=
  fun x ↦ ∫ y, K x y (α y) ∂riemannianVolume I M

@[simp]
public theorem formKernelOp_zero {p : ℕ} (K : ∀ x y : M, FormKernelFiber I p x y) :
    formKernelOp K 0 = 0 := by
  funext x
  change ∫ y, K x y 0 ∂riemannianVolume I M = 0
  simp

@[simp]
public theorem formKernelOp_smul {p : ℕ} (K : ∀ x y : M, FormKernelFiber I p x y)
    (c : ℝ) (α : RoughForm I M ℝ p) :
    formKernelOp K (c • α) = c • formKernelOp K α := by
  funext x
  change ∫ y, K x y (c • α y) ∂riemannianVolume I M =
    c • ∫ y, K x y (α y) ∂riemannianVolume I M
  simp_rw [map_smul, integral_smul]

public theorem formKernelOp_add {p : ℕ} (K : ∀ x y : M, FormKernelFiber I p x y)
    {α β : RoughForm I M ℝ p}
    (hα : ∀ x : M, Integrable (fun y ↦ K x y (α y)) (riemannianVolume I M))
    (hβ : ∀ x : M, Integrable (fun y ↦ K x y (β y)) (riemannianVolume I M)) :
    formKernelOp K (α + β) = formKernelOp K α + formKernelOp K β := by
  funext x
  rw [Pi.add_apply]
  dsimp only [formKernelOp]
  rw [← integral_add (hα x) (hβ x)]
  congr 1; funext y
  rw [Pi.add_apply, map_add]

public theorem formKernelOp_sub {p : ℕ} (K : ∀ x y : M, FormKernelFiber I p x y)
    {α β : RoughForm I M ℝ p}
    (hα : ∀ x : M, Integrable (fun y ↦ K x y (α y)) (riemannianVolume I M))
    (hβ : ∀ x : M, Integrable (fun y ↦ K x y (β y)) (riemannianVolume I M)) :
    formKernelOp K (α - β) = formKernelOp K α - formKernelOp K β := by
  funext x
  rw [Pi.sub_apply]
  dsimp only [formKernelOp]
  rw [← integral_sub (hα x) (hβ x)]
  congr 1; funext y
  rw [Pi.sub_apply, map_sub]

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [IsContinuousRiemannianBundle E
    (fun x : M ↦ TangentSpace I x)] in
/-- Continuity of the pointwise Riemannian norm `formNorm` of any `C^0` `p`-form on an arbitrary
smooth Riemannian manifold. -/
public theorem continuous_formNorm_of_isSmoothForm
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
    {p : ℕ} {α : RoughForm I M ℝ p} (hα : IsSmoothForm I 0 α) :
    Continuous (fun x ↦ formNorm (TangentSpace I x) p (α x)) := by
  have hEq : (fun x ↦ formNorm (TangentSpace I x) p (α x)) =
      fun x ↦ Real.sqrt (alternatingFormInner (TangentSpace I x) p (α x) (α x)) := by
    funext x
    rw [← formNorm_sq (V := TangentSpace I x) p (α x),
      Real.sqrt_sq (formNorm_nonneg p (α x))]
  rw [hEq]
  exact (continuous_alternatingFormInner hα hα).sqrt

/-- **Approximate-identity stability for `p`-form integral operators**: if `P(t)` is an
approximate identity on a `C^0` `p`-form `α` on a compact Riemannian manifold `M` and
`‖H(t, x, y) - P(t, x, y)‖_HS ≤ B * t ^ r` (`1 ≤ r`) on `(0, T]`, then `formKernelOp (H t) α`
converges uniformly to `α` as `t → 0⁺`. -/
public theorem exists_approx_id_formKernelOp_of_hsNorm_sub [CompactSpace M]
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
    (hfin : IsFiniteMeasure (riemannianVolume I M))
    {p : ℕ} {H P : ℝ → ∀ x y : M, FormKernelFiber I p x y}
    {α : RoughForm I M ℝ p} (hα : IsSmoothForm I 0 α)
    (hP_approx : ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, ∀ x : M,
      formNorm (TangentSpace I x) p (formKernelOp (P t) α x - α x) < ε)
    (hH_int : ∀ {t : ℝ}, 0 < t → ∀ x : M,
      Integrable (fun y ↦ H t x y (α y)) (riemannianVolume I M))
    (hP_int : ∀ {t : ℝ}, 0 < t → ∀ x : M,
      Integrable (fun y ↦ P t x y (α y)) (riemannianVolume I M))
    {T : ℝ} (hT : 0 < T) {r : ℕ} (hr : 1 ≤ r)
    (hHS : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ x y : M,
      formKernelHSNorm (H t x y - P t x y) ≤ B * t ^ r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, ∀ x : M,
      formNorm (TangentSpace I x) p (formKernelOp (H t) α x - α x) < ε := by
  let _ : IsFiniteMeasure (riemannianVolume I M) := hfin
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hP_approx (half_pos hε)
  obtain ⟨B, hB_nn, hB⟩ := hHS
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_formNorm_of_isSmoothForm hα).continuousOn
  let Mα : ℝ := max M₀ 0
  have hMα_nn : 0 ≤ Mα := le_max_right _ _
  have hα_le : ∀ y : M, formNorm (TangentSpace I y) p (α y) ≤ Mα := fun y ↦ by
    have h1 := hM₀ y (Set.mem_univ y)
    rw [Real.norm_of_nonneg (formNorm_nonneg _ _)] at h1
    exact h1.trans (le_max_left _ _)
  let V : ℝ := (riemannianVolume I M).real Set.univ
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  let c : ℝ := V * B * Mα + 1
  have hc_pos : 0 < c := by positivity
  let δ₂ : ℝ := min (min 1 T) ((ε / 2) / c)
  have hδ₂_pos : 0 < δ₂ := lt_min (lt_min one_pos hT) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t ht x ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  have ht_lt1 : t < δ₁ := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have ht_lt2 : t < δ₂ := lt_of_lt_of_le ht.2 (min_le_right _ _)
  have ht_le_min : t ≤ min 1 T := ht_lt2.le.trans (min_le_left _ _)
  have ht_le_one : t ≤ 1 := ht_le_min.trans (min_le_left _ _)
  have ht_le_T : t ≤ T := ht_le_min.trans (min_le_right _ _)
  have ht_lt_ratio : t < (ε / 2) / c := ht_lt2.trans_le (min_le_right _ _)
  have hint_h := hH_int ht_pos x
  have hint_p := hP_int ht_pos x
  have hsub_fun : (fun y ↦ (H t x y - P t x y) (α y)) =
      fun y ↦ H t x y (α y) - P t x y (α y) :=
    funext fun y ↦ sub_apply _ _ _
  have hint_diff : Integrable (fun y ↦ (H t x y - P t x y) (α y)) (riemannianVolume I M) := by
    rw [hsub_fun]; exact hint_h.sub hint_p
  have hsplit : formKernelOp (H t) α x - α x =
      (formKernelOp (P t) α x - α x) +
        ∫ y, (H t x y - P t x y) (α y) ∂riemannianVolume I M := by
    have hsub_eq : (∫ y, (H t x y - P t x y) (α y) ∂riemannianVolume I M) =
        formKernelOp (H t) α x - formKernelOp (P t) α x := by
      dsimp only [formKernelOp]
      rw [← integral_sub hint_h hint_p, hsub_fun]
    rw [hsub_eq]; abel
  have h1 : formNorm (TangentSpace I x) p (formKernelOp (P t) α x - α x) < ε / 2 :=
    hδ₁ t ⟨ht_pos, ht_lt1⟩ x
  let fE := (formToExtPow (TangentSpace I x) p).toContinuousLinearMap
  have h2 : formNorm (TangentSpace I x) p
      (∫ y, (H t x y - P t x y) (α y) ∂riemannianVolume I M) < ε / 2 := by
    rw [formNorm_eq_norm_formToExtPow]
    change ‖fE (∫ y, (H t x y - P t x y) (α y) ∂riemannianVolume I M)‖ < ε / 2
    rw [← fE.integral_comp_comm hint_diff]
    have hpt : ∀ y : M, ‖fE ((H t x y - P t x y) (α y))‖ ≤ (B * t ^ r) * Mα := fun y ↦ by
      change ‖formToExtPow (TangentSpace I x) p _‖ ≤ _
      rw [← formNorm_eq_norm_formToExtPow]
      exact (formNorm_apply_le _ _).trans (mul_le_mul (hB t ⟨ht_pos, ht_le_T⟩ x y)
        (hα_le y) (formNorm_nonneg _ _) (by positivity))
    have hpow : t ^ r ≤ t := by
      simpa using pow_le_pow_of_le_one ht_pos.le ht_le_one hr
    calc ‖∫ y, fE ((H t x y - P t x y) (α y)) ∂riemannianVolume I M‖
        ≤ ∫ y, ‖fE ((H t x y - P t x y) (α y))‖ ∂riemannianVolume I M :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : M, (B * t ^ r) * Mα ∂riemannianVolume I M :=
          integral_mono (fE.integrable_comp hint_diff).norm (integrable_const _) hpt
      _ = V * ((B * t ^ r) * Mα) := by rw [integral_const, smul_eq_mul]
      _ = (V * B * Mα) * t ^ r := by ring
      _ ≤ (V * B * Mα) * t := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ c * t := mul_le_mul_of_nonneg_right (by dsimp only [c]; linarith) ht_pos.le
      _ < c * ((ε / 2) / c) := mul_lt_mul_of_pos_left ht_lt_ratio hc_pos
      _ = ε / 2 := mul_div_cancel₀ _ hc_pos.ne'
  rw [hsplit]
  exact (formNorm_add_le p _ _).trans_lt (by linarith)

end GeneralFormKernelOps

open PaperLib (NormalFramePatch aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable
  continuousOn_iteratedFDeriv_snd_of_contDiffOn formKernelConv)

section HeatKernelDefs

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

/-- Order-`N` exact heat kernel `H_N(t, x, y) = P_N(t, x, y) + (P_N ⋆ Q_N)(t, x, y)` built from
the order-`N` parametrix and its Neumann resolvent kernel. -/
@[expose] public def heatKernelApprox (C : NormalFrameCover hdim o) (N : ℕ) (t : ℝ) (x y : M) :
    FormKernelFiber 𝓘(ℝ, E) (2 * k) x y :=
  parametrix C N t x y + formKernelConv (parametrix C N) (neumannKernel C N) t x y

/-- Canonical heat kernel `H(t, x, y) := heatKernelApprox C (2 * k + 3) t x y` (minimal order
satisfying `2 + 4 ≤ 2 * (N - 2 * k)`). Shown independent of `N` in
`PaperLib.Geometry.IndexTheory.HeatKernelProps`. -/
@[expose] public def formHeatKernel (C : NormalFrameCover hdim o) (t : ℝ) (x y : M) :
    FormKernelFiber 𝓘(ℝ, E) (2 * k) x y :=
  heatKernelApprox C (2 * k + 3) t x y

/-- Integral heat operator associated to `heatKernelApprox C N`. -/
@[expose] public def heatOpApprox (C : NormalFrameCover hdim o) (N : ℕ) (t : ℝ)
    (α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)) : RoughForm 𝓘(ℝ, E) M ℝ (2 * k) :=
  formKernelOp (heatKernelApprox C N t) α

/-- Canonical integral heat operator associated to `formHeatKernel C`. -/
@[expose] public def heatOp (C : NormalFrameCover hdim o) (t : ℝ)
    (α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)) : RoughForm 𝓘(ℝ, E) M ℝ (2 * k) :=
  heatOpApprox C (2 * k + 3) t α

@[simp]
public theorem heatKernelApprox_sub_parametrix (C : NormalFrameCover hdim o) (N : ℕ) (t : ℝ)
    (x y : M) :
    heatKernelApprox C N t x y - parametrix C N t x y =
      formKernelConv (parametrix C N) (neumannKernel C N) t x y := by
  dsimp only [heatKernelApprox]
  exact add_sub_cancel_left _ _

@[simp]
public theorem heatOpApprox_zero (C : NormalFrameCover hdim o) (N : ℕ) (t : ℝ) :
    heatOpApprox C N t 0 = 0 :=
  formKernelOp_zero _

@[simp]
public theorem heatOpApprox_smul (C : NormalFrameCover hdim o) (N : ℕ) (t : ℝ) (c : ℝ)
    (α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)) :
    heatOpApprox C N t (c • α) = c • heatOpApprox C N t α :=
  formKernelOp_smul _ c α

/-! ### 2. Frame regularity and uniform compact bounds -/

public theorem kernelInFrame_heatKernelApprox (C : NormalFrameCover hdim o) (N : ℕ) (t : ℝ)
    (Qx Py : NormalFramePatch hdim o) (u : EuclideanSpace ℝ (Fin (4 * k))) (y : M) :
    kernelInFrame Qx Py (heatKernelApprox C N t) u y =
      kernelInFrame Qx Py (parametrix C N t) u y +
        kernelInFrame Qx Py (formKernelConv (parametrix C N) (neumannKernel C N) t) u y := by
  by_cases h : u ∈ Qx.frameCoord ∧ y ∈ Py.frameSet
  · rw [kernelInFrame_of_mem Qx Py _ h.1 h.2, kernelInFrame_of_mem Qx Py _ h.1 h.2,
      kernelInFrame_of_mem Qx Py _ h.1 h.2]
    dsimp only [heatKernelApprox]
    rw [frameKernelCoord_add]
  · rw [not_and_or] at h
    rcases h with hu | hy
    · simp [kernelInFrame_of_not_mem, hu]
    · simp [kernelInFrame_of_not_mem, hy]

/-- `kernelInFrame` of `heatKernelApprox C N t` is `C^m` in `u` on `Qx.frameCoord`. -/
public theorem contDiffOn_kernelInFrame_heatKernelApprox_x (C : NormalFrameCover hdim o) {N m : ℕ}
    (hN : 2 * k ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * k)) {t : ℝ} (ht : 0 < t)
    (Qx Py : NormalFramePatch hdim o) {y : M} (hy : y ∈ Py.frameSet) :
    ContDiffOn ℝ (m : WithTop ℕ∞)
      (fun u ↦ kernelInFrame Qx Py (heatKernelApprox C N t) u y) Qx.frameCoord := by
  have hT : 0 < t + 1 := by linarith
  have hQ := isRegularKernelFamily_neumannKernel C hN hm hT
  have hPQ := isRegularKernelFamily_formKernelConv_parametrix C N hT hQ
  have hpar_joint := contDiffOn_kernelInFrame_parametrix_joint C N Qx Py
  have hpar_x : ContDiffOn ℝ (m : WithTop ℕ∞)
      (fun u ↦ kernelInFrame Qx Py (parametrix C N t) u y) Qx.frameCoord := by
    have hcomp : ContDiffOn ℝ ∞
        (fun u ↦ kernelInFrame Qx Py (parametrix C N t) u (Py.chartFromV (Py.chartToV y)))
        Qx.frameCoord := by
      refine hpar_joint.comp
        (contDiffOn_const.prodMk (contDiffOn_id.prodMk contDiffOn_const)) ?_
      intro u hu
      exact ⟨ht, hu, Py.chartToV_mem_frameCoord hy⟩
    have hcongr : (fun u ↦ kernelInFrame Qx Py (parametrix C N t) u
        (Py.chartFromV (Py.chartToV y))) =
        fun u ↦ kernelInFrame Qx Py (parametrix C N t) u y := by
      rw [Py.chartFromV_chartToV hy]
    rw [hcongr] at hcomp
    exact hcomp.of_le (by simp)
  have hconv_x := hPQ.contDiffOn_x_kernelInFrame ⟨ht, by linarith⟩ Qx Py hy
  have hEq : (fun u ↦ kernelInFrame Qx Py (heatKernelApprox C N t) u y) =
      fun u ↦ kernelInFrame Qx Py (parametrix C N t) u y +
        kernelInFrame Qx Py (formKernelConv (parametrix C N) (neumannKernel C N) t) u y :=
    funext fun u ↦ kernelInFrame_heatKernelApprox C N t Qx Py u y
  rw [hEq]
  exact hpar_x.add hconv_x

/-- Joint continuity of `heatKernelApprox C N` in `(t, u, w)` on `(0, T] × Qx × Py`. -/
public theorem continuousOn_kernelInFrame_heatKernelApprox_joint (C : NormalFrameCover hdim o)
    {N : ℕ} (hN : 2 * k ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * k)) {T : ℝ} (hT : 0 < T)
    (Qx Py : NormalFramePatch hdim o) :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
        kernelInFrame Qx Py (heatKernelApprox C N p.1) p.2.1 (Py.chartFromV p.2.2))
      (Set.Ioc (0 : ℝ) T ×ˢ Qx.frameCoord ×ˢ Py.frameCoord) := by
  have hQ := isRegularKernelFamily_neumannKernel C hN (m := 0) (by omega) hT
  have hPQ := isRegularKernelFamily_formKernelConv_parametrix C N hT hQ
  have hpar := (contDiffOn_kernelInFrame_parametrix_joint C N Qx Py).continuousOn.mono
    (show Set.Ioc (0 : ℝ) T ×ˢ Qx.frameCoord ×ˢ Py.frameCoord ⊆
      Set.Ioi (0 : ℝ) ×ˢ Qx.frameCoord ×ˢ Py.frameCoord from fun p hp ↦ ⟨hp.1.1, hp.2⟩)
  have hEq : (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * k)) × EuclideanSpace ℝ (Fin (4 * k)) ↦
        kernelInFrame Qx Py (heatKernelApprox C N p.1) p.2.1 (Py.chartFromV p.2.2)) =
      fun p ↦ kernelInFrame Qx Py (parametrix C N p.1) p.2.1 (Py.chartFromV p.2.2) +
        kernelInFrame Qx Py (formKernelConv (parametrix C N) (neumannKernel C N) p.1) p.2.1
          (Py.chartFromV p.2.2) :=
    funext fun p ↦ kernelInFrame_heatKernelApprox C N p.1 Qx Py p.2.1 _
  rw [hEq]
  exact hpar.add (hPQ.continuousOn_joint_kernelInFrame Qx Py)

/-- Uniform `C^m` spatial derivative bound for `heatKernelApprox C N` on `[t₁, t₂] × Kx × Ky`. -/
public theorem exists_bound_iteratedFDeriv_heatKernelApprox_on_Icc (C : NormalFrameCover hdim o)
    {N m : ℕ} (hN : 2 * k ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * k))
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂)
    (Qx Py : NormalFramePatch hdim o)
    {Kx Ky : Set (EuclideanSpace ℝ (Fin (4 * k)))}
    (hKx : IsCompact Kx) (hKx_sub : Kx ⊆ Qx.frameCoord)
    (hKy : IsCompact Ky) (hKy_sub : Ky ⊆ Py.frameCoord) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Set.Icc t₁ t₂, ∀ u ∈ Kx, ∀ w ∈ Ky, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (fun u' ↦ kernelInFrame Qx Py (heatKernelApprox C N t) u'
          (Py.chartFromV w)) u‖ ≤ B := by
  have ht₂_pos : 0 < t₂ := ht₁.trans_le ht₁₂
  have hQ := isRegularKernelFamily_neumannKernel C hN hm ht₂_pos
  have hPQ := isRegularKernelFamily_formKernelConv_parametrix C N ht₂_pos hQ
  obtain ⟨Bq, hBq_nn, hBq⟩ := hPQ.exists_bound_kernelInFrame Qx Py hKx hKx_sub
  let V := EuclideanSpace ℝ (Fin (4 * k))
  let Fswap : (ℝ × V) × V → (ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k)) :=
    fun q ↦ kernelInFrame Qx Py (parametrix C N q.1.1) q.2 (Py.chartFromV q.1.2)
  let Oswap : Set ((ℝ × V) × V) := (Set.Ioi (0 : ℝ) ×ˢ Py.frameCoord) ×ˢ Qx.frameCoord
  have hOswap : IsOpen Oswap := (isOpen_Ioi.prod Py.isOpen_frameCoord).prod Qx.isOpen_frameCoord
  have hFswap_cd : ContDiffOn ℝ ∞ Fswap Oswap := by
    let swap : (ℝ × V) × V → ℝ × V × V := fun q ↦ (q.1.1, q.2, q.1.2)
    have hswap_cd : ContDiff ℝ ∞ swap :=
      (contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    exact (contDiffOn_kernelInFrame_parametrix_joint C N Qx Py).comp hswap_cd.contDiffOn
      fun q hq ↦ ⟨hq.1.1, hq.2, hq.1.2⟩
  let Kswap : Set ((ℝ × V) × V) := (Set.Icc t₁ t₂ ×ˢ Ky) ×ˢ Kx
  have hKswap_cmp : IsCompact Kswap := (isCompact_Icc.prod hKy).prod hKx
  have hKswap_sub : Kswap ⊆ Oswap := fun q hq ↦
    ⟨⟨ht₁.trans_le hq.1.1.1, hKy_sub hq.1.2⟩, hKx_sub hq.2⟩
  have hpar_j : ∀ j : ℕ, ∃ Bp : ℝ, 0 ≤ Bp ∧
      ∀ t ∈ Set.Icc t₁ t₂, ∀ u ∈ Kx, ∀ w ∈ Ky,
        ‖iteratedFDeriv ℝ j (fun u' ↦ kernelInFrame Qx Py (parametrix C N t) u'
          (Py.chartFromV w)) u‖ ≤ Bp := fun j ↦ by
    have hcont := continuousOn_iteratedFDeriv_snd_of_contDiffOn hOswap hFswap_cd j
    obtain ⟨M_j, hM_j⟩ := hKswap_cmp.exists_bound_of_continuousOn (hcont.mono hKswap_sub)
    refine ⟨max M_j 0, le_max_right _ _, fun t ht u hu w hw ↦ ?_⟩
    exact (hM_j ((t, w), u) ⟨⟨ht, hw⟩, hu⟩).trans (le_max_left _ _)
  choose Bp hBp_nn hBp using hpar_j
  let Bsum : ℝ := ∑ j ∈ Finset.range (m + 1), Bp j
  refine ⟨Bsum + Bq * t₂ ^ 2,
    add_nonneg (Finset.sum_nonneg fun j _ ↦ hBp_nn j) (by positivity),
    fun t ht u hu w hw j hj ↦ ?_⟩
  have ht_pos : 0 < t := ht₁.trans_le ht.1
  have ht_Ioc : t ∈ Set.Ioc (0 : ℝ) t₂ := ⟨ht_pos, ht.2⟩
  have hy : Py.chartFromV w ∈ Py.frameSet := Py.chartFromV_mem_frameSet (hKy_sub hw)
  have hu_fr : u ∈ Qx.frameCoord := hKx_sub hu
  have hpar_cd : ContDiffAt ℝ (j : WithTop ℕ∞)
      (fun u' ↦ kernelInFrame Qx Py (parametrix C N t) u' (Py.chartFromV w)) u := by
    have h1 : ContDiffOn ℝ ∞
        (fun u' ↦ kernelInFrame Qx Py (parametrix C N t) u' (Py.chartFromV w)) Qx.frameCoord := by
      refine (contDiffOn_kernelInFrame_parametrix_joint C N Qx Py).comp
        (contDiffOn_const.prodMk (contDiffOn_id.prodMk contDiffOn_const)) ?_
      intro u' hu'
      exact ⟨ht_pos, hu', hKy_sub hw⟩
    exact (h1.contDiffAt (Qx.isOpen_frameCoord.mem_nhds hu_fr)).of_le (by simp)
  have hconv_cd : ContDiffAt ℝ (j : WithTop ℕ∞)
      (fun u' ↦ kernelInFrame Qx Py (formKernelConv (parametrix C N) (neumannKernel C N) t) u'
        (Py.chartFromV w)) u :=
    ((hPQ.contDiffOn_x_kernelInFrame ht_Ioc Qx Py hy).contDiffAt
      (Qx.isOpen_frameCoord.mem_nhds hu_fr)).of_le
      (by exact_mod_cast hj)
  have hfun : (fun u' ↦ kernelInFrame Qx Py (heatKernelApprox C N t) u' (Py.chartFromV w)) =
      (fun u' ↦ kernelInFrame Qx Py (parametrix C N t) u' (Py.chartFromV w)) +
      (fun u' ↦ kernelInFrame Qx Py (formKernelConv (parametrix C N) (neumannKernel C N) t) u'
        (Py.chartFromV w)) :=
    funext fun u' ↦ kernelInFrame_heatKernelApprox C N t Qx Py u' _
  rw [hfun, iteratedFDeriv_add_apply hpar_cd hconv_cd]
  calc ‖iteratedFDeriv ℝ j (fun u' ↦ kernelInFrame Qx Py (parametrix C N t) u'
          (Py.chartFromV w)) u +
        iteratedFDeriv ℝ j (fun u' ↦ kernelInFrame Qx Py
          (formKernelConv (parametrix C N) (neumannKernel C N) t) u' (Py.chartFromV w)) u‖
      ≤ ‖iteratedFDeriv ℝ j (fun u' ↦ kernelInFrame Qx Py (parametrix C N t) u'
            (Py.chartFromV w)) u‖ +
        ‖iteratedFDeriv ℝ j (fun u' ↦ kernelInFrame Qx Py
          (formKernelConv (parametrix C N) (neumannKernel C N) t) u' (Py.chartFromV w)) u‖ :=
        norm_add_le _ _
    _ ≤ Bp j + Bq * t ^ 2 :=
        add_le_add (hBp j t ht u hu w hw) (hBq t ht_Ioc _ hy u hu j hj)
    _ ≤ Bsum + Bq * t₂ ^ 2 := by
        refine add_le_add
          (Finset.single_le_sum (fun r _ ↦ hBp_nn r) (Finset.mem_range.mpr (by omega)))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le ht.2 2) hBq_nn)

/-- Uniform `O(t³)` Hilbert–Schmidt error bound between `heatKernelApprox C N` and
`parametrix C N` on `(0, T]`. -/
public theorem exists_bound_hsNorm_heatKernelApprox_sub_parametrix (C : NormalFrameCover hdim o)
    {N : ℕ} (hN : 2 * k ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * k)) {T : ℝ} (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ x y : M,
      formKernelHSNorm (heatKernelApprox C N t x y - parametrix C N t x y) ≤ B * t ^ 3 := by
  have hQ := isRegularKernelFamily_neumannKernel C hN (m := 0) (by omega) hT
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_hsNorm_formKernelConv_parametrix C N hT hQ
  refine ⟨B, hB_nn, fun t ht x y ↦ ?_⟩
  rw [heatKernelApprox_sub_parametrix]
  exact hB t ht x y

omit [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Helper: image of `tsupport (C.pou r)` in patch `r` is compact and inside `frameCoord`. -/
private theorem isCompact_tsupport_chartToV (C : NormalFrameCover hdim o) (r : Fin C.numPatches) :
    IsCompact ((C.patch r).chartToV '' tsupport (C.pou r)) :=
  (C.isCompact_tsupport r).image_of_continuousOn
    ((C.patch r).contMDiffOn_chartToV.continuousOn.mono
      ((C.tsupport_subset_baseSet r).trans (C.patch r).baseSet_subset_frameSet))

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
private theorem tsupport_chartToV_subset_frameCoord (C : NormalFrameCover hdim o)
    (r : Fin C.numPatches) :
    (C.patch r).chartToV '' tsupport (C.pou r) ⊆ (C.patch r).frameCoord := by
  rintro _ ⟨y, hy, rfl⟩
  exact (C.patch r).chartToV_mem_frameCoord
    ((C.patch r).baseSet_subset_frameSet (C.tsupport_subset_baseSet r hy))

/-- Global uniform Hilbert–Schmidt norm bound for `heatKernelApprox C N` on `[t₁, t₂] × M × M`. -/
public theorem exists_bound_hsNorm_heatKernelApprox_on_Icc (C : NormalFrameCover hdim o)
    {N : ℕ} (hN : 2 * k ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * k))
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc t₁ t₂, ∀ x y : M,
      formKernelHSNorm (heatKernelApprox C N t x y) ≤ B := by
  classical
  have hpair : ∀ i j : Fin C.numPatches, ∃ B_ij : ℝ, 0 ≤ B_ij ∧
      ∀ t ∈ Set.Icc t₁ t₂, ∀ x ∈ tsupport (C.pou i), ∀ y ∈ tsupport (C.pou j),
        ‖kernelInFrame (C.patch i) (C.patch j) (heatKernelApprox C N t)
          ((C.patch i).chartToV x) y‖ ≤ B_ij := fun i j ↦ by
    obtain ⟨B_ij, hB_ij_nn, hB_ij⟩ := exists_bound_iteratedFDeriv_heatKernelApprox_on_Icc C
      (m := 0) hN (by omega) ht₁ ht₁₂ (C.patch i) (C.patch j)
      (isCompact_tsupport_chartToV C i) (tsupport_chartToV_subset_frameCoord C i)
      (isCompact_tsupport_chartToV C j) (tsupport_chartToV_subset_frameCoord C j)
    refine ⟨B_ij, hB_ij_nn, fun t ht x hx y hy ↦ ?_⟩
    have hy_fr : y ∈ (C.patch j).frameSet :=
      (C.patch j).baseSet_subset_frameSet (C.tsupport_subset_baseSet j hy)
    have h0 := hB_ij t ht ((C.patch i).chartToV x) ⟨x, hx, rfl⟩
      ((C.patch j).chartToV y) ⟨y, hy, rfl⟩ 0 le_rfl
    rw [norm_iteratedFDeriv_zero, (C.patch j).chartFromV_chartToV hy_fr] at h0
    exact h0
  choose B_ij hB_ij_nn hB_ij using hpair
  let cdim : ℝ := Real.sqrt (Fintype.card (Set.powersetCard (Fin (4 * k)) (2 * k)))
  let Bmax : ℝ := ∑ i : Fin C.numPatches, ∑ j : Fin C.numPatches, B_ij i j
  refine ⟨cdim * Bmax, mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hB_ij_nn i j),
    fun t ht x y ↦ ?_⟩
  obtain ⟨i, hi⟩ := C.exists_mem_support x
  obtain ⟨j, hj⟩ := C.exists_mem_support y
  have hx_fr : x ∈ (C.patch i).frameSet :=
    (C.patch i).baseSet_subset_frameSet (C.support_subset_baseSet i hi)
  have hy_fr : y ∈ (C.patch j).frameSet :=
    (C.patch j).baseSet_subset_frameSet (C.support_subset_baseSet j hj)
  have h1 := formKernelHSNorm_le_of_frameKernelCoord (C.patch i) (C.patch j) hx_fr hy_fr
    (heatKernelApprox C N t x y)
  have hcoord : frameKernelCoord (C.patch i) (C.patch j) hx_fr hy_fr
      (heatKernelApprox C N t x y) =
      kernelInFrame (C.patch i) (C.patch j) (heatKernelApprox C N t)
        ((C.patch i).chartToV x) y := by
    rw [kernelInFrame_of_mem (C.patch i) (C.patch j) _
      ((C.patch i).chartToV_mem_frameCoord hx_fr) hy_fr]
    have hcongr : ∀ {x' : M} (hx' : x' ∈ (C.patch i).frameSet), x' = x →
        frameKernelCoord (C.patch i) (C.patch j) hx_fr hy_fr (heatKernelApprox C N t x y) =
        frameKernelCoord (C.patch i) (C.patch j) hx' hy_fr (heatKernelApprox C N t x' y) := by
      rintro _ _ rfl; rfl
    exact hcongr _ ((C.patch i).chartFromV_chartToV hx_fr)
  have h2 : ‖frameKernelCoord (C.patch i) (C.patch j) hx_fr hy_fr
      (heatKernelApprox C N t x y)‖ ≤ Bmax := by
    rw [hcoord]
    refine (hB_ij i j t ht x (subset_tsupport _ hi) y (subset_tsupport _ hj)).trans ?_
    exact (Finset.single_le_sum (f := fun j' ↦ B_ij i j') (fun j' _ ↦ hB_ij_nn i j')
      (Finset.mem_univ j)).trans (Finset.single_le_sum
        (f := fun i' ↦ ∑ j' : Fin C.numPatches, B_ij i' j')
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hB_ij_nn i' j') (Finset.mem_univ i))
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))

/-- At fixed `t > 0`, `y : M`, `v_y`, the map `x ↦ heatKernelApprox C N t x y v_y` is `C^m`. -/
public theorem isSmoothForm_heatKernelApprox_x (C : NormalFrameCover hdim o) {N m : ℕ}
    (hN : 2 * k ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * k)) {t : ℝ} (ht : 0 < t) (y : M)
    (v_y : TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    IsSmoothForm 𝓘(ℝ, E) (m : WithTop ℕ∞) (fun x ↦ heatKernelApprox C N t x y v_y) := by
  have hT : 0 < t + 1 := by linarith
  have hQ := isRegularKernelFamily_neumannKernel C hN hm hT
  have hPQ := isRegularKernelFamily_formKernelConv_parametrix C N hT hQ
  have h1 : IsSmoothForm 𝓘(ℝ, E) (m : WithTop ℕ∞) (fun x ↦ parametrix C N t x y v_y) :=
    (isSmoothForm_parametrix C N t y v_y).of_le (by simp)
  have h2 : IsSmoothForm 𝓘(ℝ, E) (m : WithTop ℕ∞)
      (fun x ↦ formKernelConv (parametrix C N) (neumannKernel C N) t x y v_y) :=
    hPQ.isSmoothForm_x C ⟨ht, by linarith⟩ y v_y
  have hEq : (fun x ↦ heatKernelApprox C N t x y v_y) =
      (fun x ↦ parametrix C N t x y v_y) +
      (fun x ↦ formKernelConv (parametrix C N) (neumannKernel C N) t x y v_y) :=
    funext fun x ↦ by dsimp only [heatKernelApprox]; rw [Pi.add_apply, add_apply]
  rw [hEq]
  exact h1.add h2

/-! ### 3. Exact pointwise heat equation for `heatKernelApprox` -/

/-- **Pointwise exact heat equation for `heatKernelApprox C N`**:
for `2 * k + 3 ≤ N` and `t₀ > 0`, `(∂_t + Δ_x) (heatKernelApprox C N t x y v_y) = 0`. -/
public theorem hasDerivAt_heatKernelApprox (hk : 1 ≤ k) (C : NormalFrameCover hdim o) {N : ℕ}
    (hN : 2 * k + 3 ≤ N) {t₀ : ℝ} (ht₀ : 0 < t₀) (x y : M)
    (v_y : TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 * k)]→L[ℝ] ℝ) :
    HasDerivAt (fun t ↦ heatKernelApprox C N t x y v_y)
      (-roughMidLaplacian hk o (fun z ↦ heatKernelApprox C N t₀ z y v_y) x) t₀ := by
  have hN0 : 2 * k ≤ N := by omega
  have hm2 : 2 + 4 ≤ 2 * (N - 2 * k) := by omega
  have hN4 : 4 ≤ 2 * (N - 2 * k) := by omega
  have hT : 0 < t₀ + 1 := by linarith
  have ht₀_Ioo : t₀ ∈ Set.Ioo (0 : ℝ) (t₀ + 1) := ⟨ht₀, by linarith⟩
  have hQ := isRegularKernelFamily_neumannKernel C hN0 hm2 hT
  have hPQ := isRegularKernelFamily_formKernelConv_parametrix C N hT hQ
  obtain ⟨dt_p, hdt_p, hpde_p⟩ := hasDerivAt_parametrix_add_roughMidLaplacian hk C N ht₀ x y v_y
  have hdt_c := hasDerivAt_formKernelConv_parametrix_add_roughMidLaplacian hk C
    (m := 2) le_rfl hN0 hN4 hT hQ ht₀_Ioo x y v_y
  have hsum := hdt_p.add hdt_c
  have hsm_p : IsSmoothForm 𝓘(ℝ, E) 2 (fun z ↦ parametrix C N t₀ z y v_y) :=
    (isSmoothForm_parametrix C N t₀ y v_y).of_le (by simp)
  have hsm_c : IsSmoothForm 𝓘(ℝ, E) 2
      (fun z ↦ formKernelConv (parametrix C N) (neumannKernel C N) t₀ z y v_y) := by
    exact_mod_cast hPQ.isSmoothForm_x C ⟨ht₀, by linarith⟩ y v_y
  have hlap_add : roughMidLaplacian hk o (fun z ↦ heatKernelApprox C N t₀ z y v_y) x =
      roughMidLaplacian hk o (fun z ↦ parametrix C N t₀ z y v_y) x +
        roughMidLaplacian hk o
          (fun z ↦ formKernelConv (parametrix C N) (neumannKernel C N) t₀ z y v_y) x := by
    have hfun : (fun z ↦ heatKernelApprox C N t₀ z y v_y) =
        (fun z ↦ parametrix C N t₀ z y v_y) +
        (fun z ↦ formKernelConv (parametrix C N) (neumannKernel C N) t₀ z y v_y) :=
      funext fun z ↦ by dsimp only [heatKernelApprox]; rw [Pi.add_apply, add_apply]
    rw [hfun, roughMidLaplacian_add hk o hsm_p hsm_c, Pi.add_apply]
  have hres := neumannKernel_add_formKernelConv C hN0 hm2 hT ⟨ht₀, by linarith⟩ x y
  have hres_v : neumannKernel C N t₀ x y v_y +
      formKernelConv (parametrixRemainder C N) (neumannKernel C N) t₀ x y v_y =
      -parametrixRemainder C N t₀ x y v_y := by
    have h1 := congr_arg (fun T : FormKernelFiber 𝓘(ℝ, E) (2 * k) x y ↦ T v_y) hres
    simpa [add_apply, neg_apply] using h1
  have hdt_eq : dt_p +
      (neumannKernel C N t₀ x y v_y +
        formKernelConv (parametrixRemainder C N) (neumannKernel C N) t₀ x y v_y -
        roughMidLaplacian hk o
          (fun z ↦ formKernelConv (parametrix C N) (neumannKernel C N) t₀ z y v_y) x) =
      -roughMidLaplacian hk o (fun z ↦ heatKernelApprox C N t₀ z y v_y) x := by
    have hdt_p_val : dt_p = parametrixRemainder C N t₀ x y v_y -
        roughMidLaplacian hk o (fun z ↦ parametrix C N t₀ z y v_y) x := eq_sub_of_add_eq hpde_p
    rw [hdt_p_val, hres_v, hlap_add]
    abel
  rw [← hdt_eq]
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    simp only [Pi.add_apply, heatKernelApprox, add_apply])

/-! ### 4. Continuity, integrability, and approximate identity for `heatOpApprox` -/

/-- For a `C^0` `2k`-form `α`, `y ↦ heatKernelApprox C N t x y (α y)` is continuous on `M`. -/
public theorem continuous_heatKernelApprox_apply (C : NormalFrameCover hdim o) {N : ℕ}
    (hN : 2 * k ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * k)) {t : ℝ} (ht : 0 < t)
    {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)} (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) (x : M) :
    Continuous (fun y ↦ heatKernelApprox C N t x y (α y)) := by
  obtain ⟨ix, hix⟩ := C.exists_mem_support x
  let Qx := C.patch ix
  have hx : x ∈ Qx.frameSet := Qx.baseSet_subset_frameSet (C.support_subset_baseSet ix hix)
  have hT : 0 < t + 1 := by linarith
  have hjoint := fun (Py : NormalFramePatch hdim o) ↦
    continuousOn_kernelInFrame_heatKernelApprox_joint C hN hN4 hT Qx Py
  rw [continuous_iff_continuousAt]
  intro y₀
  obtain ⟨iy, hiy⟩ := C.exists_mem_support y₀
  let Py := C.patch iy
  have hy₀ : y₀ ∈ Py.frameSet := Py.baseSet_subset_frameSet (C.support_subset_baseSet iy hiy)
  have hK_cont : ContinuousOn (fun y ↦ kernelInFrame Qx Py (heatKernelApprox C N t)
      (Qx.chartToV x) y) Py.frameSet := by
    have hcomp : ContinuousOn
        (fun y ↦ kernelInFrame Qx Py (heatKernelApprox C N t) (Qx.chartToV x)
          (Py.chartFromV (Py.chartToV y))) Py.frameSet := by
      refine (hjoint Py).comp
        (continuousOn_const.prodMk (continuousOn_const.prodMk Py.contMDiffOn_chartToV.continuousOn))
        ?_
      intro y hy
      exact ⟨⟨ht, by linarith⟩, Qx.chartToV_mem_frameCoord hx, Py.chartToV_mem_frameCoord hy⟩
    exact hcomp.congr fun y hy ↦ by dsimp only; rw [Py.chartFromV_chartToV hy]
  have hα_cont : ContinuousOn (formToExtFrame Py.frame (2 * k) α) Py.frameSet :=
    (PaperLib.contMDiffOn_formToExtFrame_of_normalFramePatch Py (by simp) hα).continuousOn
  have heval_cont : ContinuousAt
      (fun y ↦ kernelInFrame Qx Py (heatKernelApprox C N t) (Qx.chartToV x) y
        (formToExtFrame Py.frame (2 * k) α y)) y₀ :=
    (isBoundedBilinearMap_apply.continuous.comp_continuousOn (hK_cont.prodMk hα_cont)).continuousAt
      (Py.isOpen_frameSet.mem_nhds hy₀)
  let back := (extToForm (Qx.frameBasisAt hx) (2 * k)).toContinuousLinearMap
  refine (back.continuous.continuousAt.comp heval_cont).congr ?_
  filter_upwards [Py.isOpen_frameSet.mem_nhds hy₀] with y hy
  simp only [Function.comp_apply]
  rw [formToExtFrame_eq_formToExt Py.isLocalFrame Py.orthonormal (2 * k) α hy,
    frameOrthonormalBasis_eq_frameBasisAt Py hy]
  have h1 := formToExtFrame_kernel_apply_eq Qx Py (heatKernelApprox C N t)
    (Qx.chartToV_mem_frameCoord hx) hy (α y)
  rw [Qx.chartFromV_chartToV hx] at h1
  change back (kernelInFrame Qx Py (heatKernelApprox C N t) (Qx.chartToV x) y
    (formToExt (Py.frameBasisAt hy) (2 * k) (α y))) = heatKernelApprox C N t x y (α y)
  rw [← h1, formToExtFrame_eq_formToExt Qx.isLocalFrame Qx.orthonormal (2 * k) _ hx,
    frameOrthonormalBasis_eq_frameBasisAt Qx hx]
  exact extToForm_formToExt (Qx.frameBasisAt hx) (2 * k) _

/-- Integrability of `y ↦ heatKernelApprox C N t x y (α y)` for `C^0` `α`. -/
public theorem integrable_heatKernelApprox_apply (C : NormalFrameCover hdim o) {N : ℕ}
    (hN : 2 * k ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * k)) {t : ℝ} (ht : 0 < t)
    {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)} (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) (x : M) :
    Integrable (fun y ↦ heatKernelApprox C N t x y (α y)) (riemannianVolume 𝓘(ℝ, E) M) := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  exact (continuous_heatKernelApprox_apply C hN hN4 ht hα x).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Integrability of `y ↦ parametrix C N t x y (α y)` for `C^0` `α`. -/
private theorem integrable_parametrix_apply (C : NormalFrameCover hdim o) (N : ℕ)
    {t : ℝ} (ht : 0 < t) {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)} (hα : IsSmoothForm 𝓘(ℝ, E) 0 α)
    (x : M) :
    Integrable (fun y ↦ parametrix C N t x y (α y)) (riemannianVolume 𝓘(ℝ, E) M) := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  have hsum : (fun y ↦ parametrix C N t x y (α y)) =
      fun y ↦ ∑ i : Fin C.numPatches, parametrixTerm C i N t x y (α y) :=
    funext fun y ↦ by rw [parametrix_def, FunLike.coe_sum, Finset.sum_apply]
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (continuous_parametrixTerm_apply C i N ht x hα).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

public theorem heatOpApprox_add (C : NormalFrameCover hdim o) {N : ℕ}
    (hN : 2 * k ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * k)) {t : ℝ} (ht : 0 < t)
    {α β : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)}
    (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) (hβ : IsSmoothForm 𝓘(ℝ, E) 0 β) :
    heatOpApprox C N t (α + β) = heatOpApprox C N t α + heatOpApprox C N t β :=
  formKernelOp_add (heatKernelApprox C N t)
    (integrable_heatKernelApprox_apply C hN hN4 ht hα)
    (integrable_heatKernelApprox_apply C hN hN4 ht hβ)

public theorem heatOpApprox_sub (C : NormalFrameCover hdim o) {N : ℕ}
    (hN : 2 * k ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * k)) {t : ℝ} (ht : 0 < t)
    {α β : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)}
    (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) (hβ : IsSmoothForm 𝓘(ℝ, E) 0 β) :
    heatOpApprox C N t (α - β) = heatOpApprox C N t α - heatOpApprox C N t β :=
  formKernelOp_sub (heatKernelApprox C N t)
    (integrable_heatKernelApprox_apply C hN hN4 ht hα)
    (integrable_heatKernelApprox_apply C hN hN4 ht hβ)

/-- **Uniform approximate identity for `heatOpApprox C N`**:
for every `C^0` `2k`-form `α`, `heatOpApprox C N t α x → α x` uniformly in `x : M` in the
pointwise Riemannian norm `formNorm` as `t → 0⁺`. -/
public theorem exists_approx_id_heatOpApprox (C : NormalFrameCover hdim o) {N : ℕ}
    (hN : 2 * k ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * k))
    {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)} (hα : IsSmoothForm 𝓘(ℝ, E) 0 α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, ∀ x : M,
      formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (heatOpApprox C N t α x - α x) < ε :=
  exists_approx_id_formKernelOp_of_hsNorm_sub isFiniteMeasure_riemannianVolume hα
    (fun hε' ↦ exists_approx_id_parametrix C N hα hε')
    (fun ht x ↦ integrable_heatKernelApprox_apply C hN hN4 ht hα x)
    (fun ht x ↦ integrable_parametrix_apply C N ht hα x)
    one_pos (by decide : 1 ≤ 3)
    (exists_bound_hsNorm_heatKernelApprox_sub_parametrix C hN hN4 one_pos)
    hε

end HeatKernelDefs

/-! ### 5. Parametric differentiation of weighted `L¹` kernel integrals -/

section GeneralParametricKernel

/-- The `j`-th iterated Fréchet derivative of the zero function is zero. -/
private theorem norm_iteratedFDeriv_zero_fun {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (j : ℕ) (u : V) :
    ‖iteratedFDeriv ℝ j (fun _ : V ↦ (0 : W)) u‖ = 0 := by
  cases j with
  | zero => rw [norm_iteratedFDeriv_zero, norm_zero]
  | succ j' => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j')]

/-- `AEStronglyMeasurable` of `y ↦ K y (g y)` for a continuous-on-`S` operator-valued kernel `K`
and an `AEStronglyMeasurable` map `g` vanishing outside a measurable set `S`. -/
public theorem aestronglyMeasurable_kernelCLM_apply {M W : Type*}
    [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {S : Set M} (hS_meas : MeasurableSet S)
    {K : M → (W →L[ℝ] W)} (hK_cont : ContinuousOn K S)
    {g : M → W} (hg_meas : AEStronglyMeasurable g μ) (hg_supp : ∀ y : M, y ∉ S → g y = 0) :
    AEStronglyMeasurable (fun y ↦ K y (g y)) μ := by
  have hK_meas : AEStronglyMeasurable (S.indicator K) μ :=
    (aestronglyMeasurable_indicator_iff hS_meas).mpr (hK_cont.aestronglyMeasurable hS_meas)
  have hEq : (fun y ↦ K y (g y)) = fun y ↦ (S.indicator K y) (g y) := funext fun y ↦ by
    by_cases hy : y ∈ S
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy, hg_supp y hy]
  rw [hEq]
  exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hK_meas.prodMk hg_meas)

/-- Pointwise bound on `‖iteratedFDeriv ℝ j (fun u' ↦ K u' y (g y)) u‖` in terms of the kernel
derivative bound on `S` and `‖g y‖`. -/
public theorem norm_iteratedFDeriv_kernelCLM_apply_le {V W M : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set V} (hU : IsOpen U) {u : V} (hu : u ∈ U)
    {S : Set M} {m j : ℕ} (hj : j ≤ m)
    {K : V → M → (W →L[ℝ] W)}
    (hK_cd : ∀ y ∈ S, ContDiffOn ℝ (m : WithTop ℕ∞) (fun u' ↦ K u' y) U)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hK_bd : ∀ y ∈ S, ‖iteratedFDeriv ℝ j (fun u' ↦ K u' y) u‖ ≤ B)
    {g : M → W} (hg_supp : ∀ y : M, y ∉ S → g y = 0) (y : M) :
    ‖iteratedFDeriv ℝ j (fun u' ↦ K u' y (g y)) u‖ ≤ B * ‖g y‖ := by
  by_cases hy : y ∈ S
  · let ev := ContinuousLinearMap.apply ℝ W (g y)
    have hcd_at : ContDiffAt ℝ (j : WithTop ℕ∞) (fun u' ↦ K u' y) u :=
      ((hK_cd y hy).contDiffAt (hU.mem_nhds hu)).of_le (by exact_mod_cast hj)
    have hcomp := ev.iteratedFDeriv_comp_left (f := fun u' ↦ K u' y) hcd_at le_rfl
    change ‖iteratedFDeriv ℝ j (ev ∘ fun u' ↦ K u' y) u‖ ≤ _
    rw [hcomp]
    have hev_le : ‖ev‖ ≤ ‖g y‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun L ↦ ?_
      exact (ContinuousLinearMap.le_opNorm L (g y)).trans_eq (mul_comm _ _)
    calc ‖ev.compContinuousMultilinearMap _‖
        ≤ ‖ev‖ * ‖iteratedFDeriv ℝ j (fun u' ↦ K u' y) u‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ ‖g y‖ * B := mul_le_mul hev_le (hK_bd y hy) (norm_nonneg _) (norm_nonneg _)
      _ = B * ‖g y‖ := mul_comm _ _
  · have hzero : (fun u' ↦ K u' y (g y)) = fun _ ↦ 0 := funext fun u' ↦ by simp [hg_supp y hy]
    rw [hzero, norm_iteratedFDeriv_zero_fun]
    exact mul_nonneg hB_nn (norm_nonneg _)

/-- General `C^m` smoothness and exact `iteratedFDeriv` commutation for Bochner integrals
`u ↦ ∫ y, K u y (g y) ∂μ` against integrable maps `g : M → W` supported in `S`. -/
public theorem contDiffOn_integral_kernelCLM_apply {V W M : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}
    {U : Set V} (hU : IsOpen U) {S : Set M} (hS_meas : MeasurableSet S)
    {m : ℕ} {K : V → M → (W →L[ℝ] W)}
    (hK_cd : ∀ y ∈ S, ContDiffOn ℝ (m : WithTop ℕ∞) (fun u' ↦ K u' y) U)
    (hK_cont_y : ∀ u ∈ U, ContinuousOn (fun y ↦ K u y) S)
    (hK_loc_bd : ∀ u₀ ∈ U, ∃ r₀ > 0, Metric.closedBall u₀ r₀ ⊆ U ∧
      ∃ B : ℝ, 0 ≤ B ∧
        ∀ u ∈ Metric.closedBall u₀ r₀, ∀ y ∈ S, ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j (fun u' ↦ K u' y) u‖ ≤ B)
    {g : M → W} (hg_int : Integrable g μ) (hg_supp : ∀ y : M, y ∉ S → g y = 0) :
    ContDiffOn ℝ (m : WithTop ℕ∞) (fun u ↦ ∫ y, K u y (g y) ∂μ) U ∧
    ∀ u ∈ U, ∀ j ≤ m,
      iteratedFDeriv ℝ j (fun u' ↦ ∫ y, K u' y (g y) ∂μ) u =
      ∫ y, iteratedFDeriv ℝ j (fun u' ↦ K u' y (g y)) u ∂μ := by
  let F : V → M → W := fun u y ↦ K u y (g y)
  have hloc : ∀ u₀ ∈ U, ∃ r₀ > 0, Metric.closedBall u₀ r₀ ⊆ U ∧
      ContDiffOn ℝ (m : WithTop ℕ∞) (fun u ↦ ∫ y, F u y ∂μ) (Metric.ball u₀ r₀) ∧
      ∀ u ∈ Metric.ball u₀ r₀, ∀ j ≤ m,
        iteratedFDeriv ℝ j (fun u' ↦ ∫ y, F u' y ∂μ) u =
          ∫ y, iteratedFDeriv ℝ j (F · y) u ∂μ := fun u₀ hu₀ ↦ by
    obtain ⟨r₀, hr₀_pos, hcb_sub, B, hB_nn, hB⟩ := hK_loc_bd u₀ hu₀
    let B₀ := Metric.ball u₀ r₀
    have hB₀_open : IsOpen B₀ := Metric.isOpen_ball
    have hB₀_sub : B₀ ⊆ U := Metric.ball_subset_closedBall.trans hcb_sub
    have hF_diff : ∀ y : M, ContDiffOn ℝ (m : WithTop ℕ∞) (F · y) B₀ := fun y ↦ by
      by_cases hy : y ∈ S
      · exact (ContinuousLinearMap.apply ℝ W (g y)).contDiff.comp_contDiffOn
          ((hK_cd y hy).mono hB₀_sub)
      · have hzero : (fun u ↦ F u y) = fun _ ↦ 0 := funext fun u ↦ by simp [F, hg_supp y hy]
        rw [hzero]
        exact contDiffOn_const
    have hF_meas_j := aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable hB₀_open
      (fun u hu ↦ aestronglyMeasurable_kernelCLM_apply hS_meas (hK_cont_y u (hB₀_sub hu))
        hg_int.aestronglyMeasurable hg_supp)
      (ae_of_all _ hF_diff)
    have hbd : ∀ y : M, ∀ u ∈ B₀, ∀ i : ℕ, (i : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) →
        ‖iteratedFDeriv ℝ i (F · y) u‖ ≤ B * ‖g y‖ := fun y u hu i hi ↦ by
      have him : i ≤ m := by exact_mod_cast hi
      exact norm_iteratedFDeriv_kernelCLM_apply_le hU (hB₀_sub hu) him hK_cd hB_nn
        (fun z hz ↦ hB u (Metric.ball_subset_closedBall hu) z hz i him) hg_supp y
    have hres := contDiffOn_integral_and_iteratedFDeriv_eq (n := (m : ℕ∞)) hB₀_open
      (ae_of_all _ hF_diff)
      (fun u hu i hi ↦ hF_meas_j i (by exact_mod_cast hi) u hu)
      (ae_of_all _ hbd)
      (fun _ _ ↦ hg_int.norm.const_mul B)
    exact ⟨r₀, hr₀_pos, hcb_sub, hres.1, fun u hu j hj ↦ hres.2 u hu j (by exact_mod_cast hj)⟩
  refine ⟨?_, ?_⟩
  · intro u₀ hu₀
    obtain ⟨r₀, hr₀_pos, _, hcd, _⟩ := hloc u₀ hu₀
    exact (hcd.contDiffAt (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self hr₀_pos))).contDiffWithinAt
  · intro u₀ hu₀ j hj
    obtain ⟨r₀, hr₀_pos, _, _, heq⟩ := hloc u₀ hu₀
    exact heq u₀ (Metric.mem_ball_self hr₀_pos) j hj

/-- Integrability of `y ↦ iteratedFDeriv ℝ j (fun u' ↦ K u' y (g y)) u` for integrable `g`
vanishing outside `S`. -/
public theorem integrable_iteratedFDeriv_kernelCLM_apply {V W M : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}
    {U : Set V} (hU : IsOpen U) {u : V} (hu : u ∈ U)
    {S : Set M} (hS_meas : MeasurableSet S)
    {m j : ℕ} (hj : j ≤ m) {K : V → M → (W →L[ℝ] W)}
    (hK_cd : ∀ y ∈ S, ContDiffOn ℝ (m : WithTop ℕ∞) (fun u' ↦ K u' y) U)
    (hK_cont_y : ∀ u' ∈ U, ContinuousOn (fun y ↦ K u' y) S)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hK_bd : ∀ y ∈ S, ‖iteratedFDeriv ℝ j (fun u' ↦ K u' y) u‖ ≤ B)
    {g : M → W} (hg_int : Integrable g μ) (hg_supp : ∀ y : M, y ∉ S → g y = 0) :
    Integrable (fun y ↦ iteratedFDeriv ℝ j (fun u' ↦ K u' y (g y)) u) μ := by
  have hcd_all : ∀ y : M, ContDiffOn ℝ (m : WithTop ℕ∞) (fun u' ↦ K u' y (g y)) U := fun y ↦ by
    by_cases hy : y ∈ S
    · exact (ContinuousLinearMap.apply ℝ W (g y)).contDiff.comp_contDiffOn (hK_cd y hy)
    · have h0 : (fun u' ↦ K u' y (g y)) = fun _ ↦ 0 := funext fun _ ↦ by simp [hg_supp y hy]
      rw [h0]; exact contDiffOn_const
  have hmeas := aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable hU
    (fun u' hu' ↦ aestronglyMeasurable_kernelCLM_apply hS_meas (hK_cont_y u' hu')
      hg_int.aestronglyMeasurable hg_supp)
    (ae_of_all _ hcd_all) j hj u hu
  exact (hg_int.norm.const_mul B).mono' hmeas (ae_of_all _ fun y ↦
    norm_iteratedFDeriv_kernelCLM_apply_le hU hu hj hK_cd hB_nn hK_bd hg_supp y)

/-- Uniform `C^m` bound on `[t₁, t₂] × Kx` for weighted `L¹` operator-kernel integrals. -/
public theorem exists_bound_iteratedFDeriv_integral_kernelCLM_apply {V W M : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}
    {U : Set V} (hU : IsOpen U) {S : Set M} (hS_meas : MeasurableSet S)
    {m : ℕ} {t₁ t₂ : ℝ} {Kx : Set V} (hKx_sub : Kx ⊆ U)
    {K : ℝ → V → M → (W →L[ℝ] W)}
    (hK_cd : ∀ t ∈ Set.Icc t₁ t₂, ∀ y ∈ S, ContDiffOn ℝ (m : WithTop ℕ∞) (fun u' ↦ K t u' y) U)
    (hK_cont_y : ∀ t ∈ Set.Icc t₁ t₂, ∀ u ∈ U, ContinuousOn (fun y ↦ K t u y) S)
    (hK_loc_bd : ∀ t ∈ Set.Icc t₁ t₂, ∀ u₀ ∈ U, ∃ r₀ > 0, Metric.closedBall u₀ r₀ ⊆ U ∧
      ∃ B : ℝ, 0 ≤ B ∧
        ∀ u ∈ Metric.closedBall u₀ r₀, ∀ y ∈ S, ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j (fun u' ↦ K t u' y) u‖ ≤ B)
    (hK_unif_bd : ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Set.Icc t₁ t₂, ∀ u ∈ Kx, ∀ y ∈ S, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (fun u' ↦ K t u' y) u‖ ≤ B) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Set.Icc t₁ t₂, ∀ u ∈ Kx, ∀ j ≤ m,
        ∀ (g : M → W),
          Integrable g μ → (∀ y : M, y ∉ S → g y = 0) →
          ‖iteratedFDeriv ℝ j (fun u' ↦ ∫ y, K t u' y (g y) ∂μ) u‖ ≤ B * ∫ y, ‖g y‖ ∂μ := by
  obtain ⟨B, hB_nn, hB⟩ := hK_unif_bd
  refine ⟨B, hB_nn, fun t ht u hu j hj g hg_int hg_supp ↦ ?_⟩
  have hu_U : u ∈ U := hKx_sub hu
  have hcomm := (contDiffOn_integral_kernelCLM_apply hU hS_meas (hK_cd t ht) (hK_cont_y t ht)
    (hK_loc_bd t ht) hg_int hg_supp).2 u hu_U j hj
  rw [hcomm]
  have hint := integrable_iteratedFDeriv_kernelCLM_apply hU hu_U hS_meas hj (hK_cd t ht)
    (hK_cont_y t ht) hB_nn (fun z hz ↦ hB t ht u hu z hz j hj) hg_int hg_supp
  have hpt : ∀ y : M, ‖iteratedFDeriv ℝ j (fun u' ↦ K t u' y (g y)) u‖ ≤ B * ‖g y‖ :=
    fun y ↦ norm_iteratedFDeriv_kernelCLM_apply_le hU hu_U hj (hK_cd t ht) hB_nn
      (fun z hz ↦ hB t ht u hu z hz j hj) hg_supp y
  calc ‖∫ y, iteratedFDeriv ℝ j (fun u' ↦ K t u' y (g y)) u ∂μ‖
      ≤ ∫ y, ‖iteratedFDeriv ℝ j (fun u' ↦ K t u' y (g y)) u‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y, B * ‖g y‖ ∂μ := integral_mono hint.norm (hg_int.norm.const_mul B) hpt
    _ = B * ∫ y, ‖g y‖ ∂μ := integral_const_mul B _

end GeneralParametricKernel

section HeatKernelParametric

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

private theorem continuousOn_kernelInFrame_heatKernelApprox_y (C : NormalFrameCover hdim o)
    {N : ℕ} (hN : 2 * k ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * k))
    (Qx : NormalFramePatch hdim o) (r : Fin C.numPatches) {t : ℝ} (ht : 0 < t)
    {u : EuclideanSpace ℝ (Fin (4 * k))} (hu : u ∈ Qx.frameCoord) :
    ContinuousOn (fun y ↦ kernelInFrame Qx (C.patch r) (heatKernelApprox C N t) u y)
      (tsupport (C.pou r)) := by
  let Pr := C.patch r
  have hT : 0 < t + 1 := by linarith
  have hjoint := continuousOn_kernelInFrame_heatKernelApprox_joint C hN hN4 hT Qx Pr
  have hcomp : ContinuousOn
      (fun y ↦ kernelInFrame Qx Pr (heatKernelApprox C N t) u (Pr.chartFromV (Pr.chartToV y)))
      (tsupport (C.pou r)) := by
    refine hjoint.comp
      (continuousOn_const.prodMk (continuousOn_const.prodMk
        (Pr.contMDiffOn_chartToV.continuousOn.mono
          ((C.tsupport_subset_baseSet r).trans Pr.baseSet_subset_frameSet)))) ?_
    intro y hy
    exact ⟨⟨ht, by linarith⟩, hu, Pr.chartToV_mem_frameCoord
      (Pr.baseSet_subset_frameSet (C.tsupport_subset_baseSet r hy))⟩
  exact hcomp.congr fun y hy ↦ by
    dsimp only
    rw [Pr.chartFromV_chartToV (Pr.baseSet_subset_frameSet (C.tsupport_subset_baseSet r hy))]

/-- `AEStronglyMeasurable` of `y ↦ kernelInFrame Qx (C.patch r) (heatKernelApprox C N t) u y (g y)`
for any integrable `g` vanishing outside `tsupport (C.pou r)`. -/
public theorem aestronglyMeasurable_kernelInFrame_heatKernelApprox_apply
    (C : NormalFrameCover hdim o) {N : ℕ} (hN : 2 * k ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * k))
    (Qx : NormalFramePatch hdim o) (r : Fin C.numPatches) {t : ℝ} (ht : 0 < t)
    {u : EuclideanSpace ℝ (Fin (4 * k))} (hu : u ∈ Qx.frameCoord)
    {g : M → ExteriorSpace (4 * k)}
    (hg_meas : AEStronglyMeasurable g (riemannianVolume 𝓘(ℝ, E) M))
    (hg_supp : ∀ y : M, y ∉ tsupport (C.pou r) → g y = 0) :
    AEStronglyMeasurable
      (fun y ↦ kernelInFrame Qx (C.patch r) (heatKernelApprox C N t) u y (g y))
      (riemannianVolume 𝓘(ℝ, E) M) :=
  aestronglyMeasurable_kernelCLM_apply (_root_.isClosed_tsupport _).measurableSet
    (continuousOn_kernelInFrame_heatKernelApprox_y C hN hN4 Qx r ht hu) hg_meas hg_supp

/-- Pointwise bound on `‖iteratedFDeriv ℝ j (fun u' ↦ kernelInFrame ... u' y (g y)) u‖`. -/
public theorem norm_iteratedFDeriv_kernelInFrame_heatKernelApprox_apply_le
    (C : NormalFrameCover hdim o) {N m : ℕ} (hN : 2 * k ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * k))
    (Qx : NormalFramePatch hdim o) (r : Fin C.numPatches) {t : ℝ} (ht : 0 < t)
    {u : EuclideanSpace ℝ (Fin (4 * k))} (hu : u ∈ Qx.frameCoord)
    {j : ℕ} (hj : j ≤ m) {B : ℝ} (hB_nn : 0 ≤ B)
    (hK : ∀ y ∈ tsupport (C.pou r),
      ‖iteratedFDeriv ℝ j
        (fun u' ↦ kernelInFrame Qx (C.patch r) (heatKernelApprox C N t) u' y) u‖ ≤ B)
    {g : M → ExteriorSpace (4 * k)}
    (hg_supp : ∀ y : M, y ∉ tsupport (C.pou r) → g y = 0) (y : M) :
    ‖iteratedFDeriv ℝ j
      (fun u' ↦ kernelInFrame Qx (C.patch r) (heatKernelApprox C N t) u' y (g y)) u‖ ≤
      B * ‖g y‖ :=
  norm_iteratedFDeriv_kernelCLM_apply_le Qx.isOpen_frameCoord hu hj
    (fun _ hz ↦ contDiffOn_kernelInFrame_heatKernelApprox_x C hN hm ht Qx (C.patch r)
      ((C.patch r).baseSet_subset_frameSet (C.tsupport_subset_baseSet r hz)))
    hB_nn hK hg_supp y

/-- `C^m` smoothness and exact `iteratedFDeriv` commutation for
`u ↦ ∫ y, kernelInFrame Qx (C.patch r) (heatKernelApprox C N t) u y (g y) ∂dV` whenever
`g : M → ExteriorSpace (4 * k)` is integrable and vanishes outside `tsupport (C.pou r)`. -/
public theorem contDiffOn_integral_kernelInFrame_heatKernelApprox (C : NormalFrameCover hdim o)
    {N m : ℕ} (hN : 2 * k ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * k))
    (Qx : NormalFramePatch hdim o) (r : Fin C.numPatches)
    {t : ℝ} (ht : 0 < t)
    {g : M → ExteriorSpace (4 * k)}
    (hg_int : Integrable g (riemannianVolume 𝓘(ℝ, E) M))
    (hg_supp : ∀ y : M, y ∉ tsupport (C.pou r) → g y = 0) :
    ContDiffOn ℝ (m : WithTop ℕ∞)
      (fun u ↦ ∫ y, kernelInFrame Qx (C.patch r) (heatKernelApprox C N t) u y (g y)
        ∂riemannianVolume 𝓘(ℝ, E) M) Qx.frameCoord ∧
    ∀ u ∈ Qx.frameCoord, ∀ j ≤ m,
      iteratedFDeriv ℝ j
        (fun u' ↦ ∫ y, kernelInFrame Qx (C.patch r) (heatKernelApprox C N t) u' y (g y)
          ∂riemannianVolume 𝓘(ℝ, E) M) u =
      ∫ y, iteratedFDeriv ℝ j
        (fun u' ↦ kernelInFrame Qx (C.patch r) (heatKernelApprox C N t) u' y (g y)) u
        ∂riemannianVolume 𝓘(ℝ, E) M := by
  let Pr := C.patch r
  refine contDiffOn_integral_kernelCLM_apply Qx.isOpen_frameCoord
    (_root_.isClosed_tsupport _).measurableSet
    (fun _ hy ↦ contDiffOn_kernelInFrame_heatKernelApprox_x C hN hm ht Qx Pr
      (Pr.baseSet_subset_frameSet (C.tsupport_subset_baseSet r hy)))
    (fun u hu ↦ continuousOn_kernelInFrame_heatKernelApprox_y C hN (by omega) Qx r ht hu)
    (fun u₀ hu₀ ↦ ?_) hg_int hg_supp
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp Qx.isOpen_frameCoord u₀ hu₀
  have hcb_sub : Metric.closedBall u₀ (ρ / 2) ⊆ Qx.frameCoord :=
    (Metric.closedBall_subset_ball (by linarith)).trans hρ_sub
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_iteratedFDeriv_heatKernelApprox_on_Icc C hN hm
    ht le_rfl Qx Pr (isCompact_closedBall u₀ (ρ / 2)) hcb_sub
    (isCompact_tsupport_chartToV C r) (tsupport_chartToV_subset_frameCoord C r)
  refine ⟨ρ / 2, by positivity, hcb_sub, B, hB_nn, fun u hu z hz j hj ↦ ?_⟩
  have hz_fr : z ∈ Pr.frameSet := Pr.baseSet_subset_frameSet (C.tsupport_subset_baseSet r hz)
  have h1 := hB t ⟨le_rfl, le_rfl⟩ u hu (Pr.chartToV z) ⟨z, hz, rfl⟩ j hj
  rwa [Pr.chartFromV_chartToV hz_fr] at h1

/-- Integrability of `y ↦ iteratedFDeriv ℝ j (fun u' ↦ kernelInFrame ... u' y (g y)) u`. -/
public theorem integrable_iteratedFDeriv_kernelInFrame_heatKernelApprox_apply
    (C : NormalFrameCover hdim o) {N m : ℕ} (hN : 2 * k ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * k))
    (Qx : NormalFramePatch hdim o) (r : Fin C.numPatches) {t : ℝ} (ht : 0 < t)
    {u : EuclideanSpace ℝ (Fin (4 * k))} (hu : u ∈ Qx.frameCoord)
    {j : ℕ} (hj : j ≤ m)
    {g : M → ExteriorSpace (4 * k)}
    (hg_int : Integrable g (riemannianVolume 𝓘(ℝ, E) M))
    (hg_supp : ∀ y : M, y ∉ tsupport (C.pou r) → g y = 0) :
    Integrable
      (fun y ↦ iteratedFDeriv ℝ j
        (fun u' ↦ kernelInFrame Qx (C.patch r) (heatKernelApprox C N t) u' y (g y)) u)
      (riemannianVolume 𝓘(ℝ, E) M) := by
  let Pr := C.patch r
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_iteratedFDeriv_heatKernelApprox_on_Icc C hN hm ht le_rfl
    Qx Pr isCompact_singleton (Set.singleton_subset_iff.mpr hu)
    (isCompact_tsupport_chartToV C r) (tsupport_chartToV_subset_frameCoord C r)
  refine integrable_iteratedFDeriv_kernelCLM_apply Qx.isOpen_frameCoord hu
    (_root_.isClosed_tsupport _).measurableSet hj
    (fun _ hz ↦ contDiffOn_kernelInFrame_heatKernelApprox_x C hN hm ht Qx Pr
      (Pr.baseSet_subset_frameSet (C.tsupport_subset_baseSet r hz)))
    (fun u' hu' ↦ continuousOn_kernelInFrame_heatKernelApprox_y C hN (by omega) Qx r ht hu')
    hB_nn (fun z hz ↦ ?_) hg_int hg_supp
  have hz_fr : z ∈ Pr.frameSet := Pr.baseSet_subset_frameSet (C.tsupport_subset_baseSet r hz)
  have h1 := hB t ⟨le_rfl, le_rfl⟩ u rfl (Pr.chartToV z) ⟨z, hz, rfl⟩ j hj
  rwa [Pr.chartFromV_chartToV hz_fr] at h1

/-- Uniform `C^m` bound on `[t₁, t₂] × Kx` for weighted `L¹` kernel integrals. -/
public theorem exists_bound_iteratedFDeriv_integral_kernelInFrame_heatKernelApprox
    (C : NormalFrameCover hdim o) {N m : ℕ} (hN : 2 * k ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * k))
    (Qx : NormalFramePatch hdim o) (r : Fin C.numPatches)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂)
    {Kx : Set (EuclideanSpace ℝ (Fin (4 * k)))} (hKx : IsCompact Kx)
    (hKx_sub : Kx ⊆ Qx.frameCoord) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Set.Icc t₁ t₂, ∀ u ∈ Kx, ∀ j ≤ m,
        ∀ (g : M → ExteriorSpace (4 * k)),
          Integrable g (riemannianVolume 𝓘(ℝ, E) M) →
          (∀ y : M, y ∉ tsupport (C.pou r) → g y = 0) →
          ‖iteratedFDeriv ℝ j
            (fun u' ↦ ∫ y, kernelInFrame Qx (C.patch r) (heatKernelApprox C N t) u' y (g y)
              ∂riemannianVolume 𝓘(ℝ, E) M) u‖ ≤
            B * ∫ y, ‖g y‖ ∂riemannianVolume 𝓘(ℝ, E) M := by
  let Pr := C.patch r
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_iteratedFDeriv_heatKernelApprox_on_Icc C hN hm ht₁ ht₁₂
    Qx Pr hKx hKx_sub (isCompact_tsupport_chartToV C r) (tsupport_chartToV_subset_frameCoord C r)
  refine exists_bound_iteratedFDeriv_integral_kernelCLM_apply Qx.isOpen_frameCoord
    (_root_.isClosed_tsupport _).measurableSet hKx_sub
    (fun t ht _ hy ↦ contDiffOn_kernelInFrame_heatKernelApprox_x C hN hm (ht₁.trans_le ht.1)
      Qx Pr (Pr.baseSet_subset_frameSet (C.tsupport_subset_baseSet r hy)))
    (fun t ht u hu ↦ continuousOn_kernelInFrame_heatKernelApprox_y C hN (by omega) Qx r
      (ht₁.trans_le ht.1) hu)
    (fun t ht u₀ hu₀ ↦ ?_) ⟨B, hB_nn, fun t ht u hu z hz j hj ↦ ?_⟩
  · obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp Qx.isOpen_frameCoord u₀ hu₀
    have hcb_sub : Metric.closedBall u₀ (ρ / 2) ⊆ Qx.frameCoord :=
      (Metric.closedBall_subset_ball (by linarith)).trans hρ_sub
    have ht_pos : 0 < t := ht₁.trans_le ht.1
    obtain ⟨B₀, hB₀_nn, hB₀⟩ := exists_bound_iteratedFDeriv_heatKernelApprox_on_Icc C hN hm
      ht_pos le_rfl Qx Pr (isCompact_closedBall u₀ (ρ / 2)) hcb_sub
      (isCompact_tsupport_chartToV C r) (tsupport_chartToV_subset_frameCoord C r)
    refine ⟨ρ / 2, by positivity, hcb_sub, B₀, hB₀_nn, fun u hu z hz j hj ↦ ?_⟩
    have hz_fr : z ∈ Pr.frameSet := Pr.baseSet_subset_frameSet (C.tsupport_subset_baseSet r hz)
    have h1 := hB₀ t ⟨le_rfl, le_rfl⟩ u hu (Pr.chartToV z) ⟨z, hz, rfl⟩ j hj
    rwa [Pr.chartFromV_chartToV hz_fr] at h1
  · have hz_fr : z ∈ Pr.frameSet := Pr.baseSet_subset_frameSet (C.tsupport_subset_baseSet r hz)
    have h1 := hB t ht u hu (Pr.chartToV z) ⟨z, hz, rfl⟩ j hj
    rwa [Pr.chartFromV_chartToV hz_fr] at h1

end HeatKernelParametric

end PaperLib.Geometry.IndexTheory

end
