/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.HankelOperator
public import PaperLib.Analysis.Complex.HardySpace.HardyUnits
public import PaperLib.Analysis.Complex.HardySpace.RationalHankel

import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Dual Truncated Toeplitz Operators and Three-Way $L^2$ Decomposition

Develops the orthogonal complement $\mathcal{K}_\theta^\perp = (H^2)^\perp \oplus \theta H^2$ of
the model space $\mathcal{K}_\theta$ inside $L^2(\mathbb{T})$, the canonical three-way
orthogonal decomposition $L^2(\mathbb{T}) = (H^2)^\perp \oplus \mathcal{K}_\theta \oplus \theta
H^2$,
invertibility of dual Toeplitz operators $T_a^\perp$ for Hardy units $a \in \mathscr{G} H^\infty$,
and asymmetric dual truncated Toeplitz operators
$D_\varphi^{\gamma,\alpha} = P_{\mathcal{K}_\alpha^\perp} M_\varphi|_{\mathcal{K}_\gamma^\perp}$,
including their adjoint formula and the zero-symbol theorem $D_\varphi^{\gamma,\alpha} = 0 \iff
\varphi = 0$.
All results are proved under standard Lean axioms.

## Main declarations

- `HardySpace.modelSpacePerp`, `HardySpace.modelSpacePerp_def`,
  `HardySpace.mem_modelSpacePerp_iff_orthogonal`, `HardySpace.isClosed_modelSpacePerp`,
  `HardySpace.instCompleteSpaceModelSpacePerp`,
  `HardySpace.hardySubmodule_orthogonal_le_modelSpacePerp`: the orthogonal complement
  $\mathcal{K}_\theta^\perp$ as a closed Hilbert subspace of $L^2(\mathbb{T})$.
- `HardySpace.innerShiftSubmodule`, `HardySpace.innerShiftSubmodule_def`,
  `HardySpace.mem_innerShiftSubmodule_iff`, `HardySpace.innerShiftSubmodule_le_hardySubmodule`,
  `HardySpace.isClosed_innerShiftSubmodule`, `HardySpace.completeSpace_innerShiftSubmodule`,
  `HardySpace.isOrtho_hardySubmodule_orth_innerShiftSubmodule`,
  `HardySpace.isOrtho_modelSubmodule_innerShiftSubmodule`, `HardySpace.modelSpacePerp_eq_sup`,
  `HardySpace.mem_modelSpacePerp_iff`, `HardySpace.three_way_orthogonal_decomposition`:
  the shift submodule $\theta H^2$, the orthogonal splitting
  $\mathcal{K}_\theta^\perp = (H^2)^\perp \oplus \theta H^2$, and the three-way orthogonal
  decomposition of $L^2(\mathbb{T})$.
- `HardySpace.dualToeplitz_comp_of_mem_hardyMultiplierAlgebra`,
  `HardySpace.dualToeplitz_comp_of_star_mem_hardyMultiplierAlgebra`,
  `HardySpace.dualToeplitz_one`, `HardySpace.dualToeplitzEquiv`,
  `HardySpace.dualToeplitzEquiv_toContinuousLinearMap`,
  `HardySpace.dualToeplitzEquiv_symm_toContinuousLinearMap`: multiplicativity and invertibility of
  dual Toeplitz operators with Hardy-unit symbols.
- `HardySpace.dualTruncatedToeplitz`, `HardySpace.dualTruncatedToeplitz_def`,
  `HardySpace.dualTruncatedToeplitz_apply`, `HardySpace.coe_dualTruncatedToeplitz_apply`,
  `HardySpace.inner_dualTruncatedToeplitz_apply`, `HardySpace.norm_dualTruncatedToeplitz_le`,
  `HardySpace.adjoint_dualTruncatedToeplitz`, `HardySpace.dualTruncatedToeplitz_zero`,
  `HardySpace.dualTruncatedToeplitz_add`, `HardySpace.dualTruncatedToeplitz_sub`,
  `HardySpace.dualTruncatedToeplitz_smul`, `HardySpace.dualTruncatedToeplitz_const`,
  `HardySpace.dualTruncatedToeplitz_one`, `HardySpace.dualTruncatedToeplitz_eq_zero_iff`:
  asymmetric and symmetric dual truncated Toeplitz operators, algebraic and adjoint identities,
  and the zero-symbol characterization.
- `HardySpace.dualTruncatedToeplitz_fourierLp_one_ne_zero`,
  `HardySpace.modelSpacePerp_fourierLp_one_decomposition_witness`: concrete non-degenerate
  witnesses for the coordinate inner function $z$.

## References

- X. Ding and Y. Sang, *Dual truncated Toeplitz operators*, J. Math. Anal. Appl. 461 (2018),
  no. 1, 929--946.
- S. R. Garcia, J. Mashreghi, and W. T. Ross, *Introduction to Model Spaces and Their Operators*,
  Cambridge University Press (2016).
- D. Sarason, *Algebraic properties of truncated Toeplitz operators*, Oper. Matrices 1 (2007),
  no. 4, 491--526.

## Source notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule
open scoped ENNReal InnerProductSpace NNReal

namespace HardySpace

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

/-! ### Private Lp, Fourier, and inner-product helpers -/

private lemma smul_smul_lp (a b : LinfT) (f : L2T) : a • (b • f) = (a * b) • f := by
  rw [← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply,
    ← Lp.multiplicationOperator_apply, ← ContinuousLinearMap.comp_apply,
    Lp.multiplicationOperator_comp_multiplicationOperator]

private lemma one_smul_lp (f : L2T) : (1 : LinfT) • f = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (1 : LinfT) f,
    Lp.coeFn_one (E := ℂ) (μ := μT)] with t hmul h1
  rw [hmul, Pi.smul_apply', h1, Pi.one_apply, smul_eq_mul, one_mul]

private lemma inner_smul_lp_left (a : LinfT) (u v : L2T) :
    ⟪a • u, v⟫_ℂ = ⟪u, star a • v⟫_ℂ := by
  have h := ContinuousLinearMap.adjoint_inner_right (Lp.multiplicationOperator (E := ℂ) a) u v
  rw [Lp.adjoint_multiplicationOperator] at h
  simpa only [Lp.multiplicationOperator_apply] using h.symm

private lemma smul_mem_hardySubmodule {a : LinfT} (ha : a ∈ TauCeti.hardyMultiplierAlgebra)
    {f : L2T} (hf : f ∈ TauCeti.hardySubmodule) : a • f ∈ TauCeti.hardySubmodule := by
  rw [← Lp.multiplicationOperator_apply]
  exact (TauCeti.mapsTo_multiplicationOperator_hardySubmodule_iff a).mpr
    ((TauCeti.mem_hardyMultiplierAlgebra_iff a).mp ha) hf

private lemma star_smul_mem_hardySubmodule_orthogonal {a : LinfT}
    (ha : a ∈ TauCeti.hardyMultiplierAlgebra) {v : L2T} (hv : v ∈ TauCeti.hardySubmoduleᗮ) :
    star a • v ∈ TauCeti.hardySubmoduleᗮ := by
  rw [Submodule.mem_orthogonal]
  intro h hh
  rw [← inner_smul_lp_left a h v]
  exact (Submodule.mem_orthogonal _ _).mp hv (a • h) (smul_mem_hardySubmodule ha hh)

private lemma inner_mulOp_eq_of_isInner {θ : LinfT} (hθ : TauCeti.IsInnerMultiplier θ)
    (u v : L2T) : ⟪θ • u, θ • v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply]
  exact (LinearMap.norm_map_iff_inner_map_map (Lp.multiplicationOperator (E := ℂ) θ).toLinearMap).mp
    (Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one hθ.ae_norm_eq_one) u v

private lemma fourierLp_neg_mem_hardySubmodule_orthogonal (n : ℕ) (hn : 1 ≤ n) :
    fourierLp (T := 1) 2 (-(n : ℤ)) ∈ TauCeti.hardySubmoduleᗮ := by
  rw [TauCeti.mem_hardySubmodule_orthogonal_iff]
  intro k
  rw [TauCeti.fourierCoeff_fourierLp 2 (-(n : ℤ)) (k : ℤ), ite_eq_right (fun h ↦ by omega)]

private lemma fourierCoeff_smul_fourierLp_neg (φ : LinfT) (n : ℕ) (m : ℤ) :
    fourierCoeff (φ • fourierLp (T := 1) 2 (-(n : ℤ))) m =
      fourierCoeff (AddCircle.lpInftyToLpTwo φ) (m + (n : ℤ)) := by
  have heq : φ • fourierLp (T := 1) 2 (-(n : ℤ)) =
      fourierLp (T := 1) ∞ (-(n : ℤ)) • AddCircle.lpInftyToLpTwo φ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_lpSMul (r := 2) φ (fourierLp (T := 1) 2 (-(n : ℤ))),
      Lp.coeFn_lpSMul (r := 2) (fourierLp (T := 1) ∞ (-(n : ℤ))) (AddCircle.lpInftyToLpTwo φ),
      coeFn_fourierLp (T := 1) 2 (-(n : ℤ)),
      coeFn_fourierLp (T := 1) ∞ (-(n : ℤ)),
      AddCircle.coeFn_lpInftyToLpTwo φ] with t h1 h2 h3 h4 h5
    rw [h1, h2, Pi.smul_apply', Pi.smul_apply', h3, h4, h5, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [heq, TauCeti.fourierCoeff_fourierLp_smul, sub_neg_eq_add]

/-! ### Section 1: Model-space orthogonal complement and three-way $L^2$ decomposition -/

/-- The orthogonal complement `K_θᗮ` of the model space `HardySpace.modelSubmodule θ` inside
`L²(𝕋)`. -/
def modelSpacePerp (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    Submodule ℂ (Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :=
  (modelSubmodule θ)ᗮ

/-- Definitional formula for `HardySpace.modelSpacePerp`. -/
theorem modelSpacePerp_def (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    modelSpacePerp θ = (modelSubmodule θ)ᗮ := (rfl)

/-- Membership characterization for `HardySpace.modelSpacePerp`: `f ∈ K_θᗮ` iff `f` is orthogonal
to `modelSubmodule θ`. -/
@[simp] theorem mem_modelSpacePerp_iff_orthogonal
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    f ∈ modelSpacePerp θ ↔ ∀ g ∈ modelSubmodule θ, ⟪g, f⟫_ℂ = 0 :=
  Submodule.mem_orthogonal (modelSubmodule θ) f

/-- `HardySpace.modelSpacePerp θ` is a closed subspace of `L²(𝕋)`. -/
theorem isClosed_modelSpacePerp (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsClosed (modelSpacePerp θ : Set (Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) :=
  Submodule.isClosed_orthogonal (modelSubmodule θ)

/-- Every `HardySpace.modelSpacePerp θ` is a complete Hilbert subspace of `L²(𝕋)`. -/
instance instCompleteSpaceModelSpacePerp (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    CompleteSpace (modelSpacePerp θ) :=
  (isClosed_modelSpacePerp θ).completeSpace_coe

/-- Every vector in `(H²)ᗮ` belongs to `HardySpace.modelSpacePerp θ`. -/
theorem hardySubmodule_orthogonal_le_modelSpacePerp
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    TauCeti.hardySubmoduleᗮ ≤ modelSpacePerp θ :=
  Submodule.orthogonal_le (modelSubmodule_le_hardySubmodule θ)

/-- The shift-invariant subspace `θ • H²` inside `L²(𝕋)`. -/
def innerShiftSubmodule (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    Submodule ℂ (Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :=
  Submodule.map (Lp.multiplicationOperator (E := ℂ) θ).toLinearMap TauCeti.hardySubmodule

/-- Definitional formula for `HardySpace.innerShiftSubmodule`. -/
theorem innerShiftSubmodule_def (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    innerShiftSubmodule θ =
      Submodule.map (Lp.multiplicationOperator (E := ℂ) θ).toLinearMap TauCeti.hardySubmodule :=
  (rfl)

/-- Membership characterization for `HardySpace.innerShiftSubmodule`. -/
@[simp] theorem mem_innerShiftSubmodule_iff
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    f ∈ innerShiftSubmodule θ ↔ ∃ g ∈ TauCeti.hardySubmodule, θ • g = f := by
  rw [innerShiftSubmodule_def, Submodule.mem_map]
  simp only [ContinuousLinearMap.coe_coe, Lp.multiplicationOperator_apply]

/-- When `θ ∈ H∞(𝕋)`, the shift submodule `θ • H²` is contained in `TauCeti.hardySubmodule`. -/
theorem innerShiftSubmodule_le_hardySubmodule
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : θ ∈ TauCeti.hardyMultiplierAlgebra) :
    innerShiftSubmodule θ ≤ TauCeti.hardySubmodule := by
  rintro _ ⟨g, hg, rfl⟩
  rw [ContinuousLinearMap.coe_coe, Lp.multiplicationOperator_apply]
  exact smul_mem_hardySubmodule hθ hg

/-- For every inner multiplier `θ`, `HardySpace.innerShiftSubmodule θ` is a closed subspace of
`L²(𝕋)`. -/
theorem isClosed_innerShiftSubmodule
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ) :
    IsClosed (innerShiftSubmodule θ : Set (Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) := by
  have hiso : Isometry (fun g : TauCeti.HardySpace ↦ θ • (g : L2T)) := by
    refine isometry_iff_dist_eq.mpr fun g₁ g₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : θ • (g₁ : L2T) - θ • (g₂ : L2T) = θ • ((g₁ : L2T) - (g₂ : L2T)) := by
      rw [← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply,
        ← Lp.multiplicationOperator_apply, ← map_sub]
    rw [hsub, ← Lp.multiplicationOperator_apply,
      Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one hθ.ae_norm_eq_one]
    exact (Submodule.norm_coe (g₁ - g₂)).symm
  have hrange : Set.range (fun g : TauCeti.HardySpace ↦ θ • (g : L2T)) =
      (innerShiftSubmodule θ : Set L2T) := by
    ext y
    simp only [Set.mem_range, SetLike.mem_coe, mem_innerShiftSubmodule_iff]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨g.1, g.2, hg⟩, fun ⟨g, hg_mem, hg⟩ ↦ ⟨⟨g, hg_mem⟩, hg⟩⟩
  rw [← hrange]
  exact hiso.isUniformInducing.isComplete_range.isClosed

/-- For every inner multiplier `θ`, `HardySpace.innerShiftSubmodule θ` is a complete Hilbert
subspace of `L²(𝕋)`. -/
theorem completeSpace_innerShiftSubmodule
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ) :
    CompleteSpace (innerShiftSubmodule θ) :=
  (isClosed_innerShiftSubmodule hθ).completeSpace_coe

/-- For `θ ∈ H∞(𝕋)`, `(H²)ᗮ` and `θ • H²` are mutually orthogonal in `L²(𝕋)`. -/
theorem isOrtho_hardySubmodule_orth_innerShiftSubmodule
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : θ ∈ TauCeti.hardyMultiplierAlgebra) :
    TauCeti.hardySubmoduleᗮ ⟂ innerShiftSubmodule θ := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal TauCeti.hardySubmodule u).mp hu v
    (innerShiftSubmodule_le_hardySubmodule hθ hv))

/-- For every `θ ∈ L∞(𝕋)`, the model space `K_θ` and `θ • H²` are mutually orthogonal in
`L²(𝕋)`. -/
theorem isOrtho_modelSubmodule_innerShiftSubmodule
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    modelSubmodule θ ⟂ innerShiftSubmodule θ := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  obtain ⟨hu_H, hu_K⟩ := (mem_modelSubmodule_iff θ u).mp hu
  obtain ⟨g, hg_H, rfl⟩ := (mem_innerShiftSubmodule_iff θ v).mp hv
  have hinner : ⟪(⟨u, hu_H⟩ : TauCeti.HardySpace),
      TauCeti.toeplitz θ (⟨g, hg_H⟩ : TauCeti.HardySpace)⟫_ℂ = 0 := by
    rw [TauCeti.innerModelSpace_def, Submodule.mem_orthogonal] at hu_K
    exact inner_eq_zero_symm.mp (hu_K _ ⟨⟨g, hg_H⟩, rfl⟩)
  rwa [TauCeti.inner_toeplitz_apply] at hinner

/-- Orthogonal decomposition `K_θᗮ = (H²)ᗮ ⊔ θ • H²` for any inner multiplier `θ`. -/
theorem modelSpacePerp_eq_sup
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ) :
    modelSpacePerp θ = TauCeti.hardySubmoduleᗮ ⊔ innerShiftSubmodule θ := by
  refine le_antisymm ?_ (sup_le (hardySubmodule_orthogonal_le_modelSpacePerp θ) ?_)
  · intro f hf
    let fm : L2T := TauCeti.hardySubmoduleᗮ.starProjection f
    let fh : L2T := TauCeti.hardySubmodule.starProjection f
    have hsum : fm + fh = f := by
      rw [add_comm]
      exact TauCeti.hardySubmodule.starProjection_add_starProjection_orthogonal f
    have hfm_mem : fm ∈ TauCeti.hardySubmoduleᗮ := Submodule.starProjection_apply_mem _ f
    have hfh_mem : fh ∈ TauCeti.hardySubmodule := Submodule.starProjection_apply_mem _ f
    have hfh_perp : fh ∈ modelSpacePerp θ := by
      have hsub : fh = f - fm := eq_sub_of_add_eq' hsum
      rw [hsub]
      exact (modelSpacePerp θ).sub_mem hf (hardySubmodule_orthogonal_le_modelSpacePerp θ hfm_mem)
    let x : TauCeti.HardySpace := ⟨fh, hfh_mem⟩
    have hx_orth : x ∈ (TauCeti.innerModelSpace θ)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      have hy_mod : ((y : TauCeti.HardySpace) : L2T) ∈ modelSubmodule θ :=
        (mem_modelSubmodule_iff θ _).mpr ⟨y.property, hy⟩
      exact (mem_modelSpacePerp_iff_orthogonal θ fh).mp hfh_perp _ hy_mod
    have hx_range : x ∈ LinearMap.range (TauCeti.toeplitz θ).toLinearMap := by
      rw [TauCeti.innerModelSpace_def] at hx_orth
      have hclosed := TauCeti.isClosed_range_toeplitz_of_isInnerMultiplier hθ
      rwa [Submodule.orthogonal_orthogonal] at hx_orth
    obtain ⟨g, hg⟩ := hx_range
    have hfh_shift : fh ∈ innerShiftSubmodule θ := by
      refine (mem_innerShiftSubmodule_iff θ fh).mpr ⟨(g : L2T), g.property, ?_⟩
      have hcoe : (TauCeti.toeplitz θ g : L2T) = (x : L2T) :=
        congrArg (Subtype.val : TauCeti.HardySpace → L2T) hg
      rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.mem_hardyMultiplierAlgebra,
        Lp.multiplicationOperator_apply] at hcoe
      exact hcoe
    rw [← hsum]
    exact Submodule.add_mem_sup hfm_mem hfh_shift
  · intro v hv
    rw [mem_modelSpacePerp_iff_orthogonal]
    intro u hu
    exact (Submodule.isOrtho_iff_inner_eq.mp
      (isOrtho_modelSubmodule_innerShiftSubmodule θ)) u hu v hv

/-- Explicit vector-sum characterization of `HardySpace.modelSpacePerp θ` for inner `θ`:
`f ∈ K_θᗮ` iff `f = f_m + θ • f_p` with `f_m ∈ (H²)ᗮ` and `f_p ∈ H²`. -/
theorem mem_modelSpacePerp_iff
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    f ∈ modelSpacePerp θ ↔
      ∃ f_m ∈ TauCeti.hardySubmoduleᗮ, ∃ f_p ∈ TauCeti.hardySubmodule, f = f_m + θ • f_p := by
  rw [modelSpacePerp_eq_sup hθ, Submodule.mem_sup]
  constructor
  · rintro ⟨f_m, hf_m, w, hw, rfl⟩
    obtain ⟨f_p, hf_p, rfl⟩ := (mem_innerShiftSubmodule_iff θ w).mp hw
    exact ⟨f_m, hf_m, f_p, hf_p, rfl⟩
  · rintro ⟨f_m, hf_m, f_p, hf_p, rfl⟩
    exact ⟨f_m, hf_m, θ • f_p, (mem_innerShiftSubmodule_iff θ _).mpr ⟨f_p, hf_p, rfl⟩, rfl⟩

private lemma eq_zero_of_perp_three_way {θ : LinfT} (hθ : TauCeti.IsInnerMultiplier θ)
    {w : L2T} (hwK : w ∈ modelSpacePerp θ)
    (hwm : ∀ u ∈ TauCeti.hardySubmoduleᗮ, ⟪u, w⟫_ℂ = 0)
    (hws : ∀ u ∈ innerShiftSubmodule θ, ⟪u, w⟫_ℂ = 0) :
    w = 0 := by
  have hw_orth : ∀ u ∈ modelSpacePerp θ, ⟪u, w⟫_ℂ = 0 := by
    intro u hu
    rw [modelSpacePerp_eq_sup hθ, Submodule.mem_sup] at hu
    obtain ⟨um, hum, us, hus, rfl⟩ := hu
    rw [inner_add_left, hwm um hum, hws us hus, add_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (by simpa only [sub_zero] using hw_orth w hwK))

/-- **Three-way orthogonal decomposition** $L^2(\mathbb{T}) = (H^2)^\perp \oplus \mathcal{K}_\theta
\oplus \theta H^2$ for an inner multiplier $\theta$, together with the explicit formula
$P_{\theta H^2} f = \theta P_{H^2}(\overline{\theta} f)$. -/
theorem three_way_orthogonal_decomposition
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    have := completeSpace_innerShiftSubmodule hθ
    f = TauCeti.hardySubmoduleᗮ.starProjection f +
          (modelSubmodule θ).starProjection f +
          (innerShiftSubmodule θ).starProjection f ∧
      (innerShiftSubmodule θ).starProjection f =
        θ • TauCeti.hardySubmodule.starProjection (star θ • f) := by
  have := completeSpace_innerShiftSubmodule hθ
  let pm : L2T := TauCeti.hardySubmoduleᗮ.starProjection f
  let pk : L2T := (modelSubmodule θ).starProjection f
  let ps : L2T := (innerShiftSubmodule θ).starProjection f
  have hpm_mem : pm ∈ TauCeti.hardySubmoduleᗮ := Submodule.starProjection_apply_mem _ f
  have hpk_mem : pk ∈ modelSubmodule θ := Submodule.starProjection_apply_mem _ f
  have hps_mem : ps ∈ innerShiftSubmodule θ := Submodule.starProjection_apply_mem _ f
  let r : L2T := f - (pm + pk + ps)
  have hr_perp : r ∈ modelSpacePerp θ := by
    have hfk : f - pk ∈ modelSpacePerp θ := Submodule.sub_starProjection_mem_orthogonal f
    have hpm_perp : pm ∈ modelSpacePerp θ :=
      hardySubmodule_orthogonal_le_modelSpacePerp θ hpm_mem
    have hps_perp : ps ∈ modelSpacePerp θ := by
      rw [modelSpacePerp_eq_sup hθ]
      exact Submodule.mem_sup_right hps_mem
    have hdiff : r = (f - pk) - (pm + ps) := by dsimp [r]; abel
    rw [hdiff]
    exact (modelSpacePerp θ).sub_mem hfk ((modelSpacePerp θ).add_mem hpm_perp hps_perp)
  have horth_m : ∀ w ∈ TauCeti.hardySubmoduleᗮ, ⟪w, r⟫_ℂ = 0 := by
    intro w hw
    have hfm : f - pm ∈ (TauCeti.hardySubmoduleᗮ)ᗮ := Submodule.sub_starProjection_mem_orthogonal f
    have hks_H : pk + ps ∈ TauCeti.hardySubmodule :=
      TauCeti.hardySubmodule.add_mem (modelSubmodule_le_hardySubmodule θ hpk_mem)
        (innerShiftSubmodule_le_hardySubmodule hθ.mem_hardyMultiplierAlgebra hps_mem)
    have hdiff : r = (f - pm) - (pk + ps) := by dsimp [r]; abel
    rw [hdiff, inner_sub_right, (Submodule.mem_orthogonal _ _).mp hfm w hw,
      inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hw (pk + ps) hks_H), sub_zero]
  have horth_s : ∀ w ∈ innerShiftSubmodule θ, ⟪w, r⟫_ℂ = 0 := by
    intro w hw
    have hfs : f - ps ∈ (innerShiftSubmodule θ)ᗮ := Submodule.sub_starProjection_mem_orthogonal f
    have hwk : ⟪w, pk⟫_ℂ = 0 := inner_eq_zero_symm.mp
      ((Submodule.isOrtho_iff_inner_eq.mp (isOrtho_modelSubmodule_innerShiftSubmodule θ))
        pk hpk_mem w hw)
    have hwm : ⟪w, pm⟫_ℂ = 0 := inner_eq_zero_symm.mp
      ((Submodule.isOrtho_iff_inner_eq.mp
        (isOrtho_hardySubmodule_orth_innerShiftSubmodule hθ.mem_hardyMultiplierAlgebra))
        pm hpm_mem w hw)
    have hdiff : r = (f - ps) - pm - pk := by dsimp [r]; abel
    rw [hdiff, inner_sub_right, inner_sub_right,
      (Submodule.mem_orthogonal _ _).mp hfs w hw, hwm, hwk, sub_zero, sub_zero]
  have hsum_eq : f = pm + pk + ps :=
    sub_eq_zero.mp (eq_zero_of_perp_three_way hθ hr_perp horth_m horth_s)
  refine ⟨hsum_eq, ?_⟩
  let q : L2T := θ • TauCeti.hardySubmodule.starProjection (star θ • f)
  have hq_mem : q ∈ innerShiftSubmodule θ :=
    (mem_innerShiftSubmodule_iff θ q).mpr ⟨_, Submodule.starProjection_apply_mem _ _, rfl⟩
  have hfq_orth : f - q ∈ (innerShiftSubmodule θ)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    obtain ⟨h, hh_H, rfl⟩ := (mem_innerShiftSubmodule_iff θ v).mp hv
    have hf_eq : f = θ • (star θ • f) := by
      rw [smul_smul_lp, inner_mul_star_eq_one hθ, one_smul_lp]
    have hsub_eq : f - q =
        θ • (star θ • f - TauCeti.hardySubmodule.starProjection (star θ • f)) := by
      rw [← Lp.multiplicationOperator_apply θ, map_sub, Lp.multiplicationOperator_apply,
        Lp.multiplicationOperator_apply, ← hf_eq]
    rw [hsub_eq, inner_mulOp_eq_of_isInner hθ]
    exact (Submodule.mem_orthogonal _ _).mp
      (Submodule.sub_starProjection_mem_orthogonal (star θ • f)) h hh_H
  have hps_sub_q_orth : ps - q ∈ (innerShiftSubmodule θ)ᗮ := by
    have hd : ps - q = (f - q) - (f - ps) := by abel
    rw [hd]
    exact (innerShiftSubmodule θ)ᗮ.sub_mem hfq_orth (Submodule.sub_starProjection_mem_orthogonal f)
  have hps_sub_q_mem : ps - q ∈ innerShiftSubmodule θ :=
    (innerShiftSubmodule θ).sub_mem hps_mem hq_mem
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    ((Submodule.mem_orthogonal _ _).mp hps_sub_q_orth (ps - q) hps_sub_q_mem))

/-! ### Section 2: Invertibility of dual Toeplitz operators for $a \in \mathscr{G} H^\infty$ -/

/-- When `a ∈ H∞(𝕋)`, the dual Toeplitz operator is multiplicative:
`T_a^⊥ ∘ T_b^⊥ = T_{a b}^⊥` for every `b ∈ L∞(𝕋)`. -/
theorem dualToeplitz_comp_of_mem_hardyMultiplierAlgebra
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : a ∈ TauCeti.hardyMultiplierAlgebra) :
    CircleHardy.dualToeplitz a ∘L CircleHardy.dualToeplitz b =
      CircleHardy.dualToeplitz (a * b) := by
  ext f : 2
  rw [ContinuousLinearMap.comp_apply, CircleHardy.coe_dualToeplitz_apply,
    CircleHardy.coe_dualToeplitz_apply, CircleHardy.coe_dualToeplitz_apply]
  have hsplit := CircleHardy.coe_dualToeplitz_add_coe_dualHankel b f
  have hmul : a • (CircleHardy.dualToeplitz b f : L2T) +
      a • (CircleHardy.dualHankel b f : L2T) = (a * b) • (f : L2T) := by
    rw [← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply, ← map_add, hsplit,
      Lp.multiplicationOperator_apply, smul_smul_lp]
  have hkill : TauCeti.hardySubmoduleᗮ.starProjection
      (a • (CircleHardy.dualHankel b f : L2T)) = 0 := by
    change (TauCeti.hardySubmoduleᗮ.orthogonalProjectionOnto
      (a • (CircleHardy.dualHankel b f : L2T)) : L2T) = 0
    rw [Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
      (smul_mem_hardySubmodule ha (CircleHardy.dualHankel b f).property), Submodule.coe_zero]
  have hproj := congrArg TauCeti.hardySubmoduleᗮ.starProjection hmul
  rw [map_add, hkill, add_zero, CircleHardy.coe_dualToeplitz_apply] at hproj
  exact hproj

/-- When `star b ∈ H∞(𝕋)`, the dual Toeplitz operator is multiplicative:
`T_a^⊥ ∘ T_b^⊥ = T_{a b}^⊥` for every `a ∈ L∞(𝕋)`. -/
theorem dualToeplitz_comp_of_star_mem_hardyMultiplierAlgebra
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hb : star b ∈ TauCeti.hardyMultiplierAlgebra) :
    CircleHardy.dualToeplitz a ∘L CircleHardy.dualToeplitz b =
      CircleHardy.dualToeplitz (a * b) := by
  ext f : 2
  rw [ContinuousLinearMap.comp_apply, CircleHardy.coe_dualToeplitz_apply,
    CircleHardy.coe_dualToeplitz_apply, CircleHardy.coe_dualToeplitz_apply]
  have hb_orth : b • (f : L2T) ∈ TauCeti.hardySubmoduleᗮ := by
    have h := star_smul_mem_hardySubmodule_orthogonal hb f.property
    rwa [star_star] at h
  rw [Submodule.starProjection_eq_self_iff.mpr hb_orth, smul_smul_lp]

/-- The dual Toeplitz operator with symbol `1` is the identity on `(H²)ᗮ`. -/
@[simp] theorem dualToeplitz_one :
    CircleHardy.dualToeplitz (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) =
      ContinuousLinearMap.id ℂ ↥TauCeti.hardySubmoduleᗮ := by
  ext f : 2
  rw [CircleHardy.coe_dualToeplitz_apply, one_smul_lp, ContinuousLinearMap.id_apply,
    Submodule.starProjection_eq_self_iff.mpr f.property]

/-- For every Hardy unit `u ∈ G H∞(𝕋)`, `CircleHardy.dualToeplitz u` is a continuous linear
automorphism of `(H²)ᗮ` with inverse `CircleHardy.dualToeplitz u⁻¹`. -/
def dualToeplitzEquiv
    (u : (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))ˣ)
    (hu : IsHardyUnit (u : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    ↥TauCeti.hardySubmoduleᗮ ≃L[ℂ] ↥TauCeti.hardySubmoduleᗮ where
  toFun := CircleHardy.dualToeplitz (u : LinfT)
  invFun := CircleHardy.dualToeplitz ((u⁻¹ : LinfTˣ) : LinfT)
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv f := by
    have hcomp := dualToeplitz_comp_of_mem_hardyMultiplierAlgebra
      (b := (u : LinfT)) (hu.inv_mem_hardyMultiplierAlgebra u)
    have h1 := DFunLike.congr_fun hcomp f
    rw [ContinuousLinearMap.comp_apply, u.inv_mul, dualToeplitz_one,
      ContinuousLinearMap.id_apply] at h1
    exact h1
  right_inv f := by
    have hcomp := dualToeplitz_comp_of_mem_hardyMultiplierAlgebra
      (b := ((u⁻¹ : LinfTˣ) : LinfT)) hu.mem_hardyMultiplierAlgebra
    have h1 := DFunLike.congr_fun hcomp f
    rw [ContinuousLinearMap.comp_apply, u.mul_inv, dualToeplitz_one,
      ContinuousLinearMap.id_apply] at h1
    exact h1
  continuous_toFun := (CircleHardy.dualToeplitz (u : LinfT)).continuous
  continuous_invFun := (CircleHardy.dualToeplitz ((u⁻¹ : LinfTˣ) : LinfT)).continuous

/-- Underlying continuous linear map of `HardySpace.dualToeplitzEquiv`. -/
theorem dualToeplitzEquiv_toContinuousLinearMap
    (u : (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))ˣ)
    (hu : IsHardyUnit (u : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    (dualToeplitzEquiv u hu).toContinuousLinearMap =
      CircleHardy.dualToeplitz (u : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) := (rfl)

/-- Underlying continuous linear map of `(HardySpace.dualToeplitzEquiv u hu).symm`. -/
theorem dualToeplitzEquiv_symm_toContinuousLinearMap
    (u : (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))ˣ)
    (hu : IsHardyUnit (u : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    (dualToeplitzEquiv u hu).symm.toContinuousLinearMap =
      CircleHardy.dualToeplitz ((u⁻¹ : (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))ˣ) :
        Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) := (rfl)

/-! ### Section 3: Asymmetric and symmetric dual truncated Toeplitz operators -/

/-- The **asymmetric dual truncated Toeplitz operator**
$D_\varphi^{\gamma,\alpha} = P_{\mathcal{K}_\alpha^\perp} M_\varphi|_{\mathcal{K}_\gamma^\perp} :
\mathcal{K}_\gamma^\perp \to \mathcal{K}_\alpha^\perp$ for $\gamma, \alpha,
  \varphi \in L^\infty(\mathbb{T})$. -/
def dualTruncatedToeplitz (γ α φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    modelSpacePerp γ →L[ℂ] modelSpacePerp α :=
  (modelSpacePerp α).orthogonalProjectionOnto ∘L
    Lp.multiplicationOperator φ ∘L (modelSpacePerp γ).subtypeL

/-- Definitional formula for `HardySpace.dualTruncatedToeplitz`. -/
theorem dualTruncatedToeplitz_def (γ α φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    dualTruncatedToeplitz γ α φ =
      (modelSpacePerp α).orthogonalProjectionOnto ∘L
        Lp.multiplicationOperator φ ∘L (modelSpacePerp γ).subtypeL := (rfl)

/-- Pointwise evaluation of `HardySpace.dualTruncatedToeplitz`. -/
@[simp] theorem dualTruncatedToeplitz_apply
    (γ α φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (f : modelSpacePerp γ) :
    dualTruncatedToeplitz γ α φ f =
      (modelSpacePerp α).orthogonalProjectionOnto
        (φ • (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) := by
  rw [dualTruncatedToeplitz_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, Lp.multiplicationOperator_apply]

/-- The ambient `L²` value of `dualTruncatedToeplitz γ α φ f` is `starProjection` of `φ • f`
onto `modelSpacePerp α`. -/
theorem coe_dualTruncatedToeplitz_apply
    (γ α φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (f : modelSpacePerp γ) :
    (dualTruncatedToeplitz γ α φ f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      (modelSpacePerp α).starProjection
        (φ • (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) := by
  rw [dualTruncatedToeplitz_apply, Submodule.coe_orthogonalProjectionOnto_apply]

/-- Inner-product characterization of `HardySpace.dualTruncatedToeplitz`:
`⟪g, D_φ^{γ,α} f⟫ = ⟪g, φ • f⟫_{L²}`. -/
theorem inner_dualTruncatedToeplitz_apply
    (γ α φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (g : modelSpacePerp α) (f : modelSpacePerp γ) :
    ⟪g, dualTruncatedToeplitz γ α φ f⟫_ℂ =
      ⟪(g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
        φ • (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))⟫_ℂ := by
  rw [dualTruncatedToeplitz_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

/-- The operator norm of `HardySpace.dualTruncatedToeplitz γ α φ` is bounded above by `‖φ‖`. -/
theorem norm_dualTruncatedToeplitz_le
    (γ α φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ‖dualTruncatedToeplitz γ α φ‖ ≤ ‖φ‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ)
  intro f
  rw [dualTruncatedToeplitz_apply, ← Lp.multiplicationOperator_apply]
  exact ((modelSpacePerp α).norm_orthogonalProjectionOnto_apply_le _).trans
    (Lp.norm_multiplicationOperator_apply_le φ f.val)

/-- The Hilbert-space adjoint of `HardySpace.dualTruncatedToeplitz γ α φ` is
`HardySpace.dualTruncatedToeplitz α γ (star φ)`. -/
@[simp] theorem adjoint_dualTruncatedToeplitz
    (γ α φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ContinuousLinearMap.adjoint (dualTruncatedToeplitz γ α φ) =
      dualTruncatedToeplitz α γ (star φ) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  rw [← inner_conj_symm (dualTruncatedToeplitz α γ (star φ) f) g,
    inner_dualTruncatedToeplitz_apply, inner_conj_symm, inner_smul_lp_left, star_star,
    ← inner_dualTruncatedToeplitz_apply]

/-- Zero symbol yields the zero dual truncated Toeplitz operator. -/
@[simp] theorem dualTruncatedToeplitz_zero
    (γ α : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    dualTruncatedToeplitz γ α 0 = 0 := by
  ext f : 2
  rw [coe_dualTruncatedToeplitz_apply, ← Lp.multiplicationOperator_apply,
    Lp.multiplicationOperator_zero, zero_apply, map_zero, zero_apply, Submodule.coe_zero]

/-- Additivity of `HardySpace.dualTruncatedToeplitz` in the symbol. -/
@[simp] theorem dualTruncatedToeplitz_add
    (γ α φ ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    dualTruncatedToeplitz γ α (φ + ψ) =
      dualTruncatedToeplitz γ α φ + dualTruncatedToeplitz γ α ψ := by
  rw [dualTruncatedToeplitz_def, dualTruncatedToeplitz_def, dualTruncatedToeplitz_def,
    Lp.multiplicationOperator_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

/-- Scalar homogeneity of `HardySpace.dualTruncatedToeplitz` in the symbol. -/
@[simp] theorem dualTruncatedToeplitz_smul
    (γ α : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (c : ℂ)
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    dualTruncatedToeplitz γ α (c • φ) = c • dualTruncatedToeplitz γ α φ := by
  rw [dualTruncatedToeplitz_def, dualTruncatedToeplitz_def,
    Lp.multiplicationOperator_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]

/-- Subtractivity of `HardySpace.dualTruncatedToeplitz` in the symbol. -/
@[simp] theorem dualTruncatedToeplitz_sub
    (γ α φ ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    dualTruncatedToeplitz γ α (φ - ψ) =
      dualTruncatedToeplitz γ α φ - dualTruncatedToeplitz γ α ψ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ ψ, dualTruncatedToeplitz_add,
    dualTruncatedToeplitz_smul, neg_one_smul, ← sub_eq_add_neg]

/-- A constant symbol acts on `modelSpacePerp γ` by scalar multiplication. -/
@[simp] theorem dualTruncatedToeplitz_const
    (γ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (c : ℂ) :
    dualTruncatedToeplitz γ γ (Lp.const ∞ (AddCircle.haarAddCircle (T := 1)) c) =
      c • ContinuousLinearMap.id ℂ (modelSpacePerp γ) := by
  ext f : 2
  rw [coe_dualTruncatedToeplitz_apply, ← Lp.multiplicationOperator_apply,
    Lp.multiplicationOperator_const]
  simp [Submodule.starProjection_eq_self_iff.mpr ((modelSpacePerp γ).smul_mem c f.property)]

/-- The unit symbol `1` induces the identity operator on `modelSpacePerp γ`. -/
@[simp] theorem dualTruncatedToeplitz_one
    (γ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    dualTruncatedToeplitz γ γ (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) =
      ContinuousLinearMap.id ℂ (modelSpacePerp γ) := by
  ext f : 2
  rw [coe_dualTruncatedToeplitz_apply, one_smul_lp, ContinuousLinearMap.id_apply,
    Submodule.starProjection_eq_self_iff.mpr f.property]

/-- **Zero-symbol theorem**: for any symbols `γ, α ∈ L∞(𝕋)` (in particular, any inner
multipliers) and any `φ ∈ L∞(𝕋)`, `dualTruncatedToeplitz γ α φ = 0` if and only if `φ = 0`. -/
@[simp] theorem dualTruncatedToeplitz_eq_zero_iff
    (γ α φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    dualTruncatedToeplitz γ α φ = 0 ↔ φ = 0 := by
  constructor
  · intro h0
    have hcoeff : ∀ k : ℤ, fourierCoeff (AddCircle.lpInftyToLpTwo φ) k = 0 := by
      intro k
      let n : ℕ := max 1 (k.toNat + 1)
      have hn1 : 1 ≤ n := le_max_left 1 _
      have he_mem : fourierLp (T := 1) 2 (-(n : ℤ)) ∈ modelSpacePerp γ :=
        hardySubmodule_orthogonal_le_modelSpacePerp γ
          (fourierLp_neg_mem_hardySubmodule_orthogonal n hn1)
      have hproj := DFunLike.congr_fun h0 ⟨fourierLp (T := 1) 2 (-(n : ℤ)), he_mem⟩
      rw [dualTruncatedToeplitz_apply, zero_apply] at hproj
      have horth := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hproj
      rw [modelSpacePerp_def, Submodule.orthogonal_orthogonal] at horth
      have hhardy : φ • fourierLp (T := 1) 2 (-(n : ℤ)) ∈ TauCeti.hardySubmodule :=
        modelSubmodule_le_hardySubmodule α horth
      have hk_neg : k - (n : ℤ) < 0 := by
        have hle : k ≤ (k.toNat : ℤ) := Int.self_le_toNat k
        have hlt : k.toNat + 1 ≤ n := le_max_right 1 _
        omega
      have hfc := (TauCeti.mem_hardySubmodule_iff _).mp hhardy (k - (n : ℤ)) hk_neg
      rw [fourierCoeff_smul_fourierLp_neg, sub_add_cancel] at hfc
      exact hfc
    have hae : (AddCircle.lpInftyToLpTwo φ : UnitAddCircle → ℂ) =ᵐ[μT] 0 :=
      ((Lp.memLp (AddCircle.lpInftyToLpTwo φ)).integrable
        one_le_two).ae_eq_zero_of_forall_fourierCoeff_eq_zero hcoeff
    exact AddCircle.lpInftyToLpTwo_injective
      ((Lp.eq_zero_iff_ae_eq_zero.mpr hae).trans (map_zero AddCircle.lpInftyToLpTwo).symm)
  · rintro rfl
    exact dualTruncatedToeplitz_zero γ α

/-! ### Section 4: Concrete non-degenerate witnesses -/

/-- Non-degenerate witness: for the coordinate inner function `z = fourierLp ∞ 1`, the symmetric
dual truncated Toeplitz operator `D_z^z` is nonzero. -/
theorem dualTruncatedToeplitz_fourierLp_one_ne_zero :
    dualTruncatedToeplitz (fourierLp (T := 1) ∞ 1) (fourierLp (T := 1) ∞ 1)
      (fourierLp (T := 1) ∞ 1) ≠ 0 := by
  rw [ne_eq, dualTruncatedToeplitz_eq_zero_iff]
  intro h0
  have hae := TauCeti.ae_norm_fourierLp_eq_one (T := 1) ∞ 1
  rw [h0] at hae
  obtain ⟨t, ht⟩ := (hae.and (Lp.coeFn_zero ℂ ∞ μT)).exists
  rw [ht.2, Pi.zero_apply, norm_zero] at ht
  exact zero_ne_one ht.1

/-- Non-degenerate three-way decomposition witness for `z = fourierLp ∞ 1`:
for `f = e_{-1} + e_0 + e_1 ∈ L²(𝕋)`, the orthogonal projections onto `(H²)ᗮ`, `K_z`, and `z • H²`
are `e_{-1}`, `e_0`, and `e_1` respectively, and `f ∈ K_zᗮ` holds iff the `e_0` component
vanishes (`e_{-1} + e_1 ∈ K_zᗮ`). -/
theorem modelSpacePerp_fourierLp_one_decomposition_witness :
    let z : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := fourierLp (T := 1) ∞ 1
    let em : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) := fourierLp (T := 1) 2 (-1)
    let ek : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) := fourierLp (T := 1) 2 0
    let es : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) := fourierLp (T := 1) 2 1
    em ∈ TauCeti.hardySubmoduleᗮ ∧
      ek ∈ modelSubmodule z ∧
      es ∈ innerShiftSubmodule z ∧
      em + es ∈ modelSpacePerp z ∧
      ek ∉ modelSpacePerp z := by
  intro z em ek es
  have hz : TauCeti.IsInnerMultiplier z := by
    simpa [z] using TauCeti.isInnerMultiplier_fourierLp_natCast 1
  have hem : em ∈ TauCeti.hardySubmoduleᗮ :=
    fourierLp_neg_mem_hardySubmodule_orthogonal 1 le_rfl
  have hek : ek ∈ modelSubmodule z := by
    have h0 : (TauCeti.hardyBasis 0 : L2T) = ek := by
      rw [TauCeti.coe_hardyBasis 0, Nat.cast_zero, coe_fourierBasis]
    rw [← h0]
    refine (mem_modelSubmodule_iff z _).mpr ⟨(TauCeti.hardyBasis 0).property, ?_⟩
    rw [innerModelSpace_eq_ker_toeplitz_star hz, LinearMap.mem_ker]
    change TauCeti.toeplitz (star z) (TauCeti.hardyBasis 0) = 0
    rw [TauCeti.star_fourierLp, TauCeti.toeplitz_apply_eq_zero_iff,
      TauCeti.mem_hardySubmodule_orthogonal_iff]
    intro n
    rw [TauCeti.fourierCoeff_fourierLp_smul, sub_neg_eq_add, TauCeti.coe_hardyBasis 0,
      coe_fourierBasis, Nat.cast_zero, TauCeti.fourierCoeff_fourierLp 2 0 ((n : ℤ) + 1),
      ite_eq_right (fun h ↦ by omega)]
  have hes : es ∈ innerShiftSubmodule z := by
    refine (mem_innerShiftSubmodule_iff z es).mpr ⟨ek, modelSubmodule_le_hardySubmodule z hek, ?_⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_lpSMul (r := 2) z ek,
      coeFn_fourierLp (T := 1) ∞ 1,
      coeFn_fourierLp (T := 1) 2 0,
      coeFn_fourierLp (T := 1) 2 1] with t hsmul h1 h0 h1'
    rw [hsmul, Pi.smul_apply', h1, h0, h1', smul_eq_mul, fourier_zero, mul_one]
  refine ⟨hem, hek, hes, ?_, ?_⟩
  · rw [modelSpacePerp_eq_sup hz]
    exact Submodule.add_mem_sup hem hes
  · intro hperp
    have hinner := (mem_modelSpacePerp_iff_orthogonal z ek).mp hperp ek hek
    have hnorm : ⟪ek, ek⟫_ℂ = 1 := by
      have h0 : (TauCeti.hardyBasis 0 : L2T) = ek := by
        rw [TauCeti.coe_hardyBasis 0, Nat.cast_zero, coe_fourierBasis]
      rw [← h0, inner_self_eq_norm_sq_to_K, Submodule.norm_coe, TauCeti.hardyBasis.orthonormal.1 0]
      norm_num
    rw [hinner] at hnorm
    exact zero_ne_one hnorm

end HardySpace
