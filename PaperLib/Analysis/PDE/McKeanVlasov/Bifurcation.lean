module

public import PaperLib.Analysis.Bifurcation.CrandallRabinowitz
public import PaperLib.Analysis.PDE.McKeanVlasov.Basic
public import PaperLib.Analysis.PDE.McKeanVlasov.EvenSubspace
public import PaperLib.Analysis.PDE.McKeanVlasov.Frechet
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Crandall–Rabinowitz Simple-Eigenvalue Bifurcation for Periodic McKean–Vlasov

This module formulates the even-subspace nonlinear residual operator `mvEvenResidual` on
`ℝ × evenL2Submodule L`, computes the spectrum and Fredholm properties of its spatial Fréchet
derivative along the homogeneous equilibrium `L⁻¹`, verifies the Crandall–Rabinowitz simple
eigenvalue transversality condition at every simple negative cosine Fourier mode `k ≥ 1`, and
establishes existence, local exhaustiveness, strict positivity, unit mass, zero-mean fluctuations,
and classical `C^2` stationary PDE regularity of the bifurcating curve.

## Main declarations

* **Even-subspace residual and linearized eigenvalues**:
  `PaperLib.McKeanVlasov.mvEvenResidual`, `PaperLib.McKeanVlasov.mvEvenResidual_def`,
  `PaperLib.McKeanVlasov.contDiff_mvEvenResidual`, `PaperLib.McKeanVlasov.mvEvenResidual_zero`,
  `PaperLib.McKeanVlasov.mvLinEig`, `PaperLib.McKeanVlasov.mvLinEig_zero`,
  `PaperLib.McKeanVlasov.mvLinEig_succ`,
  `PaperLib.McKeanVlasov.spatialFDeriv_mvEvenResidual_zero`,
  `PaperLib.McKeanVlasov.spatialFDeriv_mvEvenResidual_basis`,
  `PaperLib.McKeanVlasov.inner_spatialFDeriv_mvEvenResidual_basis`.
* **Crandall–Rabinowitz bifurcation from a simple negative cosine mode**:
  `PaperLib.McKeanVlasov.isCrandallRabinowitzAt_mvEvenResidual`,
  `PaperLib.McKeanVlasov.exists_mv_crandallRabinowitz_branch`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory MeasureTheory.Measure Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace PaperLib.McKeanVlasov

private lemma periodicConv_ae_congr_b {L : ℝ} [Fact (0 < L)] {W₁ W₂ u₁ u₂ : AddCircle L → ℝ}
    (hW : W₁ =ᵐ[volume] W₂) (hu : u₁ =ᵐ[volume] u₂) (x : AddCircle L) :
    periodicConv L W₁ u₁ x = periodicConv L W₂ u₂ x := by
  rw [periodicConv_def, periodicConv_def]
  refine integral_congr_ae ?_
  have hW_sub : (fun y : AddCircle L ↦ W₁ (x - y)) =ᵐ[volume] fun y ↦ W₂ (x - y) :=
    (measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hW
  filter_upwards [hW_sub, hu] with y hyW hyu
  rw [hyW, hyu]

/-! ### 1. Even-Subspace Residual and Linearized Spectrum -/

section ResidualAndSpectrum

/-- Even-subspace residual operator
`mvEvenResidual L σ W (κ, v) = consistencyL2Map L σ W.1 (κ, L⁻¹ + v.1) - (L⁻¹ + v.1)`
on `ℝ × evenL2Submodule L`. -/
def mvEvenResidual (L σ : ℝ) [Fact (0 < L)] (W : evenL2Submodule L)
    (p : ℝ × evenL2Submodule L) : evenL2Submodule L :=
  evenProjCLM L
    (consistencyL2Map L σ W.1 (p.1, homogeneousL2 L + p.2.1) - (homogeneousL2 L + p.2.1))

/-- Definitional unfolding of `mvEvenResidual L σ W` into `L²(AddCircle L)`. -/
theorem mvEvenResidual_def (L σ : ℝ) [Fact (0 < L)] (W : evenL2Submodule L)
    (κ : ℝ) (v : evenL2Submodule L) :
    (mvEvenResidual L σ W (κ, v) : Lp ℝ 2 (volume : Measure (AddCircle L))) =
      consistencyL2Map L σ W.1 (κ, homogeneousL2 L + v.1) - (homogeneousL2 L + v.1) := by
  have hmem := (evenL2Submodule L).sub_mem
    (consistencyL2Map_mem_evenL2Submodule L σ κ W.2
      ((evenL2Submodule L).add_mem (homogeneousL2_mem_evenL2Submodule L) v.2))
    ((evenL2Submodule L).add_mem (homogeneousL2_mem_evenL2Submodule L) v.2)
  change (evenProjCLM L _ : Lp ℝ 2 (volume : Measure (AddCircle L))) = _
  rw [evenProjCLM_coe L hmem]

/-- Joint smoothness (`ContDiff ℝ ⊤`) of `mvEvenResidual L σ W`. -/
theorem contDiff_mvEvenResidual (L σ : ℝ) [Fact (0 < L)] (W : evenL2Submodule L) :
    ContDiff ℝ ⊤ (mvEvenResidual L σ W) := by
  have hstate : ContDiff ℝ ⊤ (fun p : ℝ × evenL2Submodule L ↦ homogeneousL2 L + p.2.1) :=
    contDiff_const.add ((evenL2Submodule L).subtypeL.contDiff.comp contDiff_snd)
  have hcons : ContDiff ℝ ⊤
      (fun p : ℝ × evenL2Submodule L ↦
        consistencyL2Map L σ W.1 (p.1, homogeneousL2 L + p.2.1)) :=
    (contDiff_consistencyL2Map L σ W.1).comp (contDiff_fst.prodMk hstate)
  exact (evenProjCLM L).contDiff.comp (hcons.sub hstate)

/-- The homogeneous branch `v = 0` solves `mvEvenResidual L σ W (κ, 0) = 0` for all `κ : ℝ`. -/
theorem mvEvenResidual_zero (L σ : ℝ) [Fact (0 < L)] (W : evenL2Submodule L) (κ : ℝ) :
    mvEvenResidual L σ W (κ, 0) = 0 := by
  refine Subtype.ext ?_
  rw [mvEvenResidual_def, ZeroMemClass.coe_zero, add_zero, consistencyL2Map_homogeneous, sub_self]

/-- Spatial Fréchet derivative of `mvEvenResidual L σ W` at `(κ, 0)`:
`D_v F(κ, 0) = κ • linearizedEvenCLM L σ W - id`. -/
theorem spatialFDeriv_mvEvenResidual_zero (L σ κ : ℝ) [Fact (0 < L)]
    (W : evenL2Submodule L) :
    spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ =
      κ • linearizedEvenCLM L σ W - ContinuousLinearMap.id ℝ (evenL2Submodule L) := by
  let ιE : evenL2Submodule L →L[ℝ] Lp ℝ 2 (volume : Measure (AddCircle L)) :=
    (evenL2Submodule L).subtypeL
  have hstate : HasFDerivAt (fun v : evenL2Submodule L ↦ homogeneousL2 L + v.1) ιE 0 := by
    have h1 := (hasFDerivAt_const (homogeneousL2 L) (0 : evenL2Submodule L)).add ιE.hasFDerivAt
    have hfn : (fun v : evenL2Submodule L ↦ homogeneousL2 L + v.1) =
        (fun _ : evenL2Submodule L ↦ homogeneousL2 L) + ιE := rfl
    rw [hfn]
    simpa only [zero_add] using h1
  have hcons : HasFDerivAt
      (fun v : evenL2Submodule L ↦ consistencyL2Map L σ W.1 (κ, homogeneousL2 L + v.1))
      ((consistencyFDerivCLM L σ κ W.1 (homogeneousL2 L)).comp ιE) 0 := by
    have h0 := hasFDerivAt_consistencyL2Map L σ κ W.1 (homogeneousL2 L)
    have hcomp := HasFDerivAt.comp (x := (0 : evenL2Submodule L))
      (f := fun v : evenL2Submodule L ↦ homogeneousL2 L + v.1)
      (g := fun u : Lp ℝ 2 (volume : Measure (AddCircle L)) ↦ consistencyL2Map L σ W.1 (κ, u))
      (by simpa only [ZeroMemClass.coe_zero, add_zero] using h0) hstate
    exact hcomp
  have hres : HasFDerivAt (fun v : evenL2Submodule L ↦ mvEvenResidual L σ W (κ, v))
      ((evenProjCLM L).comp
        ((consistencyFDerivCLM L σ κ W.1 (homogeneousL2 L)).comp ιE - ιE)) 0 :=
    (evenProjCLM L).hasFDerivAt.comp 0 (hcons.sub hstate)
  have hdiff : DifferentiableAt ℝ (mvEvenResidual L σ W) (κ, 0) :=
    (contDiff_mvEvenResidual L σ W).differentiable (by simp) (κ, 0)
  rw [← fderiv_timeSlice hdiff, hres.fderiv]
  refine ContinuousLinearMap.ext fun φ ↦ Subtype.ext ?_
  have hmem := (evenL2Submodule L).sub_mem
    ((evenL2Submodule L).smul_mem κ (linearizedEvenCLM L σ W φ).2) φ.2
  have hsub_eq : (consistencyFDerivCLM L σ κ W.1 (homogeneousL2 L)).comp ιE φ - ιE φ =
      κ • (linearizedEvenCLM L σ W φ).1 - φ.1 := by
    simp only [ContinuousLinearMap.comp_apply, ιE, Submodule.subtypeL_apply,
      consistencyFDerivCLM_homogeneous_even_eq]
  change ((evenProjCLM L
    ((consistencyFDerivCLM L σ κ W.1 (homogeneousL2 L)).comp ιE φ - ιE φ) :
      evenL2Submodule L) : Lp ℝ 2 (volume : Measure (AddCircle L))) =
    κ • (linearizedEvenCLM L σ W φ).1 - φ.1
  rw [hsub_eq, evenProjCLM_coe L hmem]

/-- Eigenvalue of `spatialFDeriv (mvEvenResidual L σ W) 0 κ` on `evenCosBasis L j`. -/
@[expose]
def mvLinEig (L σ κ : ℝ) [Fact (0 < L)] (W : evenL2Submodule L) : ℕ → ℝ
  | 0 => -1
  | j + 1 => -κ * cosFourierCoeff L (W.1 : AddCircle L → ℝ) (j + 1) / (σ * Real.sqrt (2 * L)) - 1

/-- Zero-mode eigenvalue `mvLinEig L σ κ W 0 = -1`. -/
@[simp]
theorem mvLinEig_zero (L σ κ : ℝ) [Fact (0 < L)] (W : evenL2Submodule L) :
    mvLinEig L σ κ W 0 = -1 := rfl

/-- Positive-mode eigenvalue `mvLinEig L σ κ W (j + 1)`. -/
@[simp]
theorem mvLinEig_succ (L σ κ : ℝ) [Fact (0 < L)] (W : evenL2Submodule L) (j : ℕ) :
    mvLinEig L σ κ W (j + 1) =
      -κ * cosFourierCoeff L (W.1 : AddCircle L → ℝ) (j + 1) / (σ * Real.sqrt (2 * L)) - 1 :=
  rfl

/-- Action of `spatialFDeriv (mvEvenResidual L σ W) 0 κ` on `evenCosBasis L j`. -/
theorem spatialFDeriv_mvEvenResidual_basis (L σ κ : ℝ) [Fact (0 < L)]
    (W : evenL2Submodule L) (j : ℕ) :
    spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ (evenCosBasis L j) =
      mvLinEig L σ κ W j • evenCosBasis L j := by
  rw [spatialFDeriv_mvEvenResidual_zero, _root_.sub_apply, smul_apply, ContinuousLinearMap.id_apply]
  cases j with
  | zero =>
    rw [linearizedEvenCLM_torusCosMode_zero, smul_zero, zero_sub, mvLinEig_zero, neg_one_smul]
  | succ m =>
    rw [linearizedEvenCLM_torusCosMode_succ, smul_smul, mvLinEig_succ, sub_smul, one_smul]
    congr 1
    ring_nf

/-- Inner product of `spatialFDeriv (mvEvenResidual L σ W) 0 κ φ` against `evenCosBasis L j`. -/
theorem inner_spatialFDeriv_mvEvenResidual_basis (L σ κ : ℝ) [Fact (0 < L)]
    (W : evenL2Submodule L) (φ : evenL2Submodule L) (j : ℕ) :
    ⟪spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ φ, evenCosBasis L j⟫_ℝ =
      mvLinEig L σ κ W j * ⟪φ, evenCosBasis L j⟫_ℝ := by
  have hsym_lin :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_linearizedEvenCLM L σ W)
  have hsym : (spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ :
      evenL2Submodule L →ₗ[ℝ] evenL2Submodule L).IsSymmetric := by
    intro x y
    change ⟪(spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ) x, y⟫_ℝ =
      ⟪x, (spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ) y⟫_ℝ
    rw [spatialFDeriv_mvEvenResidual_zero, _root_.sub_apply, _root_.sub_apply, smul_apply,
      smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial]
    have h1 : ⟪linearizedEvenCLM L σ W x, y⟫_ℝ = ⟪x, linearizedEvenCLM L σ W y⟫_ℝ := hsym_lin x y
    change κ * ⟪linearizedEvenCLM L σ W x, y⟫_ℝ - ⟪x, y⟫_ℝ =
      κ * ⟪x, linearizedEvenCLM L σ W y⟫_ℝ - ⟪x, y⟫_ℝ
    rw [h1]
  have h_eq : ⟪spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ φ, evenCosBasis L j⟫_ℝ =
      ⟪φ, spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ (evenCosBasis L j)⟫_ℝ :=
    hsym φ (evenCosBasis L j)
  rw [h_eq, spatialFDeriv_mvEvenResidual_basis, inner_smul_right]

end ResidualAndSpectrum

/-! ### 2. Crandall–Rabinowitz Simple-Eigenvalue Bifurcation -/

section CrandallRabinowitzBifurcation

private lemma mvLinEig_at_crit_eq_zero_iff (L σ : ℝ) [Fact (0 < L)] (hσ : 0 < σ)
    (W : evenL2Submodule L) {k : ℕ} (hk : 1 ≤ k)
    (hWk : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k < 0)
    (hsimple : ∀ j : ℕ, 1 ≤ j → j ≠ k →
      cosFourierCoeff L (W.1 : AddCircle L → ℝ) j ≠ cosFourierCoeff L (W.1 : AddCircle L → ℝ) k)
    (j : ℕ) :
    mvLinEig L σ (-σ * Real.sqrt (2 * L) / cosFourierCoeff L (W.1 : AddCircle L → ℝ) k) W j = 0 ↔
      j = k := by
  have hL : 0 < L := Fact.out
  have hsq_ne : Real.sqrt (2 * L) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hWk_ne : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k ≠ 0 := hWk.ne
  have hσ_ne : σ ≠ 0 := hσ.ne'
  cases j with
  | zero =>
    rw [mvLinEig_zero]
    constructor
    · intro h; norm_num at h
    · intro h; omega
  | succ m =>
    rw [mvLinEig_succ]
    have hmul :
        -(-σ * Real.sqrt (2 * L) / cosFourierCoeff L (W.1 : AddCircle L → ℝ) k) *
          cosFourierCoeff L (W.1 : AddCircle L → ℝ) (m + 1) / (σ * Real.sqrt (2 * L)) =
        cosFourierCoeff L (W.1 : AddCircle L → ℝ) (m + 1) /
          cosFourierCoeff L (W.1 : AddCircle L → ℝ) k := by
      field_simp
    rw [hmul, sub_eq_zero, div_eq_one_iff_eq hWk_ne]
    exact ⟨fun heq ↦ by_contra fun hne ↦ hsimple (m + 1) (Nat.succ_pos m) hne heq,
      by rintro rfl; rfl⟩

private lemma ker_spatialFDeriv_mvEvenResidual_eq (L σ : ℝ) [Fact (0 < L)] (hσ : 0 < σ)
    (W : evenL2Submodule L) {k : ℕ} (hk : 1 ≤ k)
    (hWk : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k < 0)
    (hsimple : ∀ j : ℕ, 1 ≤ j → j ≠ k →
      cosFourierCoeff L (W.1 : AddCircle L → ℝ) j ≠ cosFourierCoeff L (W.1 : AddCircle L → ℝ) k) :
    let κ₀ := -σ * Real.sqrt (2 * L) / cosFourierCoeff L (W.1 : AddCircle L → ℝ) k
    (spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ₀).ker =
      Submodule.span ℝ {evenCosBasis L k} := by
  intro κ₀
  ext φ
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hφ
    change spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ₀ φ = 0 at hφ
    have hcoeff : ∀ j : ℕ, j ≠ k → (evenCosBasis L).repr φ j = 0 := by
      intro j hjk
      have h0 : ⟪spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ₀ φ,
          evenCosBasis L j⟫_ℝ = 0 := by
        rw [hφ, inner_zero_left]
      rw [inner_spatialFDeriv_mvEvenResidual_basis] at h0
      have hμ_ne : mvLinEig L σ κ₀ W j ≠ 0 :=
        (mvLinEig_at_crit_eq_zero_iff L σ hσ W hk hWk hsimple j).not.mpr hjk
      rw [HilbertBasis.repr_apply_apply, real_inner_comm]
      exact (mul_eq_zero.mp h0).resolve_left hμ_ne
    have hsum := ((evenCosBasis L).hasSum_repr φ).tsum_eq
    rw [tsum_eq_single k (fun j hj ↦ by rw [hcoeff j hj, zero_smul])] at hsum
    exact ⟨(evenCosBasis L).repr φ k, hsum⟩
  · rintro ⟨c, rfl⟩
    change spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ₀ (c • evenCosBasis L k) = 0
    rw [map_smul, spatialFDeriv_mvEvenResidual_basis,
      (mvLinEig_at_crit_eq_zero_iff L σ hσ W hk hWk hsimple k).mpr rfl, zero_smul, smul_zero]

/-- Range of `spatialFDeriv (mvEvenResidual L σ W) 0 κ₀` at a simple negative cosine mode `k ≥ 1`
equals `(span {evenCosBasis L k})ᗮ`. -/
theorem range_spatialFDeriv_mvEvenResidual_eq (L σ : ℝ) [Fact (0 < L)] (hσ : 0 < σ)
    (W : evenL2Submodule L) {k : ℕ} (hk : 1 ≤ k)
    (hWk : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k < 0)
    (hsimple : ∀ j : ℕ, 1 ≤ j → j ≠ k →
      cosFourierCoeff L (W.1 : AddCircle L → ℝ) j ≠ cosFourierCoeff L (W.1 : AddCircle L → ℝ) k) :
    let κ₀ := -σ * Real.sqrt (2 * L) / cosFourierCoeff L (W.1 : AddCircle L → ℝ) k
    (spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ₀).range =
      (Submodule.span ℝ {evenCosBasis L k})ᗮ := by
  intro κ₀
  have hL : 0 < L := Fact.out
  ext ψ
  rw [LinearMap.mem_range, Submodule.mem_orthogonal_singleton_iff_inner_left]
  constructor
  · rintro ⟨φ, rfl⟩
    change ⟪spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ₀ φ, evenCosBasis L k⟫_ℝ = 0
    rw [inner_spatialFDeriv_mvEvenResidual_basis,
      (mvLinEig_at_crit_eq_zero_iff L σ hσ W hk hWk hsimple k).mpr rfl, zero_mul]
  · intro hψk
    let d : ℕ → ℝ := fun j ↦ if j = k then 0 else (mvLinEig L σ κ₀ W j)⁻¹
    have hμ_tendsto : Tendsto (mvLinEig L σ κ₀ W) atTop (𝓝 (-1 : ℝ)) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      have hrew : (fun j : ℕ ↦ mvLinEig L σ κ₀ W (j + 1)) =
          fun j : ℕ ↦ (-κ₀ / (σ * Real.sqrt (2 * L))) *
            cosFourierCoeff L (W.1 : AddCircle L → ℝ) (j + 1) - 1 := by
        ext j
        rw [mvLinEig_succ]
        ring
      rw [hrew]
      have hshift := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_cosFourierCoeff_zero W)
      simpa using (tendsto_const_nhds.mul hshift).sub tendsto_const_nhds
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hμ_tendsto (1 / 2) (by norm_num)
    let M : ℝ := max 2 (∑ i ∈ Finset.range N, |d i|)
    have hM0 : 0 ≤ M := le_trans (by norm_num) (le_max_left _ _)
    have hd_bdd : ∀ j : ℕ, |d j| ≤ M := fun j ↦ by
      by_cases hjN : j < N
      · exact (Finset.single_le_sum (fun i _ ↦ abs_nonneg (d i))
          (Finset.mem_range.mpr hjN)).trans (le_max_right _ _)
      · have hdist : |mvLinEig L σ κ₀ W j - (-1)| < 1 / 2 := by
          simpa [Real.dist_eq] using hN j (Nat.le_of_not_lt hjN)
        have habs_ge : 1 / 2 ≤ |mvLinEig L σ κ₀ W j| := by
          have h1 := abs_sub_abs_le_abs_sub (-1 : ℝ) (mvLinEig L σ κ₀ W j)
          rw [abs_neg, abs_one, abs_sub_comm] at h1
          linarith
        have hinv_le : |(mvLinEig L σ κ₀ W j)⁻¹| ≤ 2 := by
          rw [abs_inv]
          exact inv_le_of_inv_le₀ (by norm_num) (by simpa using habs_ge)
        have hdj_le : |d j| ≤ 2 := by
          dsimp only [d]
          split_ifs
          · simp
          · exact hinv_le
        exact hdj_le.trans (le_max_left _ _)
    let a : ℕ → ℝ := fun j ↦ (evenCosBasis L).repr ψ j
    have ha_summable : Summable (fun j : ℕ ↦ ‖a j‖ ^ 2) := by
      simpa [a, Real.norm_eq_abs] using
        (Subtype.property ((evenCosBasis L).repr ψ)).summable
          (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have hda_mem : Memℓp (fun j : ℕ ↦ d j * a j) 2 := by
      rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two]
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
        (ha_summable.mul_left (M ^ 2))
      rw [abs_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd_bdd j) 2) (sq_nonneg _)
    let φ : evenL2Submodule L := (evenCosBasis L).repr.symm ⟨fun j ↦ d j * a j, hda_mem⟩
    refine ⟨φ, (evenCosBasis L).repr.injective ?_⟩
    refine lp.ext (funext fun j ↦ ?_)
    rw [HilbertBasis.repr_apply_apply, real_inner_comm]
    change ⟪spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ₀ φ, evenCosBasis L j⟫_ℝ = _
    rw [inner_spatialFDeriv_mvEvenResidual_basis]
    have hφj : ⟪φ, evenCosBasis L j⟫_ℝ = d j * a j := by
      rw [real_inner_comm, ← HilbertBasis.repr_apply_apply]
      dsimp only [φ]
      rw [LinearIsometryEquiv.apply_symm_apply]
    rw [hφj]
    by_cases hjk : j = k
    · subst hjk
      have hak : a j = 0 := by
        dsimp only [a]
        rw [HilbertBasis.repr_apply_apply, real_inner_comm]
        exact hψk
      dsimp only [d]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), zero_mul, mul_zero]
      exact hak.symm
    · have hμ_ne : mvLinEig L σ κ₀ W j ≠ 0 :=
        (mvLinEig_at_crit_eq_zero_iff L σ hσ W hk hWk hsimple j).not.mpr hjk
      have hdj : d j = (mvLinEig L σ κ₀ W j)⁻¹ :=
        ite_eq_right_iff.mpr (fun h ↦ (hjk h).elim)
      rw [hdj, ← mul_assoc, mul_inv_cancel₀ hμ_ne, one_mul]

/-- Crandall–Rabinowitz simple-eigenvalue condition for `mvEvenResidual L σ W` at
`(κ_k^*, w_k)` whenever `k ≥ 1`, `cosFourierCoeff L W.1 k < 0`, and
`cosFourierCoeff L W.1 j ≠ cosFourierCoeff L W.1 k` for all `j ≥ 1`, `j ≠ k`. -/
theorem isCrandallRabinowitzAt_mvEvenResidual (L σ : ℝ) [Fact (0 < L)] (hσ : 0 < σ)
    (W : evenL2Submodule L) {k : ℕ} (hk : 1 ≤ k)
    (hWk : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k < 0)
    (hsimple : ∀ j : ℕ, 1 ≤ j → j ≠ k →
      cosFourierCoeff L (W.1 : AddCircle L → ℝ) j ≠ cosFourierCoeff L (W.1 : AddCircle L → ℝ) k) :
    Bifurcation.IsCrandallRabinowitzAt (mvEvenResidual L σ W)
      (-σ * Real.sqrt (2 * L) / cosFourierCoeff L (W.1 : AddCircle L → ℝ) k)
      ⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩ := by
  let κ₀ : ℝ := -σ * Real.sqrt (2 * L) / cosFourierCoeff L (W.1 : AddCircle L → ℝ) k
  let v₀ : evenL2Submodule L := ⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩
  have hv₀_eq : v₀ = evenCosBasis L k := Subtype.ext (evenCosBasis_apply L k).symm
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have h1 : ‖v₀‖ = 1 := norm_torusCosModeL2 L k
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hker : (spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ₀).ker = Submodule.span ℝ {v₀} := by
    rw [hv₀_eq]
    exact ker_spatialFDeriv_mvEvenResidual_eq L σ hσ W hk hWk hsimple
  have hrange : (spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ₀).range =
      (Submodule.span ℝ {v₀})ᗮ := by
    rw [hv₀_eq]
    exact range_spatialFDeriv_mvEvenResidual_eq L σ hσ W hk hWk hsimple
  have hclosed : IsClosed
      ((spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ₀).range : Set (evenL2Submodule L)) := by
    rw [hrange]
    exact Submodule.isClosed_orthogonal _
  have hrank : Module.rank ℝ
      (evenL2Submodule L ⧸ (spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ₀).range) = 1 := by
    let ℓ : evenL2Submodule L →ₗ[ℝ] ℝ := (innerSL ℝ v₀ : evenL2Submodule L →L[ℝ] ℝ)
    have hker_ℓ : LinearMap.ker ℓ =
        (spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ₀).range := by
      rw [hrange]
      ext ψ
      rw [LinearMap.mem_ker, Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
      rfl
    have hsurj : Function.Surjective ℓ := fun r ↦ ⟨r • v₀, by
      change ⟪v₀, r • v₀⟫_ℝ = r
      rw [inner_smul_right, real_inner_self_eq_norm_sq, show ‖v₀‖ = 1 from norm_torusCosModeL2 L k]
      ring⟩
    rw [← hker_ℓ]
    have hrank_R : Module.rank ℝ ℝ = 1 := by simp
    exact (LinearMap.quotKerEquivOfSurjective ℓ hsurj).rank_eq.trans hrank_R
  have htrans : (_root_.deriv (spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0) κ₀) v₀ ∉
      (spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 κ₀).range := by
    have hsp_fn : spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0 =
        fun κ : ℝ ↦ κ • linearizedEvenCLM L σ W - ContinuousLinearMap.id ℝ (evenL2Submodule L) :=
      funext fun κ ↦ spatialFDeriv_mvEvenResidual_zero L σ κ W
    have hd_sp : HasDerivAt (spatialFDeriv (𝕜 := ℝ) (mvEvenResidual L σ W) 0)
        (linearizedEvenCLM L σ W) κ₀ := by
      rw [hsp_fn]
      simpa using ((hasDerivAt_id κ₀).smul_const (linearizedEvenCLM L σ W)).sub_const
        (ContinuousLinearMap.id ℝ (evenL2Submodule L))
    rw [hd_sp.deriv, hrange, Submodule.mem_orthogonal_singleton_iff_inner_left]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.mpr hk
    have hv₀_succ : v₀ = evenCosBasis L (m + 1) := by rw [hv₀_eq, hm]
    change ¬⟪linearizedEvenCLM L σ W v₀, v₀⟫_ℝ = 0
    rw [hv₀_succ, linearizedEvenCLM_torusCosMode_succ, inner_smul_left, conj_trivial, ← hv₀_succ,
      real_inner_self_eq_norm_sq, show ‖v₀‖ = 1 from norm_torusCosModeL2 L k, one_pow, mul_one,
      ← hm]
    have hL : 0 < L := Fact.out
    exact div_ne_zero (neg_ne_zero.mpr hWk.ne)
      (mul_ne_zero hσ.ne' (Real.sqrt_pos.mpr (by positivity)).ne')
  exact ⟨(contDiff_mvEvenResidual L σ W).contDiffAt.of_le le_top,
    Eventually.of_forall (mvEvenResidual_zero L σ W), hv₀_ne, hker, hclosed, hrank, htrans⟩

/-- **Crandall–Rabinowitz Simple-Eigenvalue Bifurcation Theorem for McKean–Vlasov**:
from any simple negative cosine mode `k ≥ 1` (`cosFourierCoeff L W.1 k < 0` and
`cosFourierCoeff L W.1 j ≠ cosFourierCoeff L W.1 k` for all `j ≥ 1`, `j ≠ k`), a unique
smooth curve `(κ(s), u(s))` of nontrivial even fixed points of `consistencyL2Map L σ W.1`
bifurcates from `(κ_k^*, L⁻¹)` with continuous strictly positive unit-mass representatives,
zero-mean fluctuations `z(s)`, local exhaustiveness in `U`, and classical `C^2` stationary
McKean–Vlasov solutions whenever `W` has a `C^2` representative. -/
theorem exists_mv_crandallRabinowitz_branch (L σ : ℝ) [Fact (0 < L)] (hσ : 0 < σ)
    (W : evenL2Submodule L) {k : ℕ} (hk : 1 ≤ k)
    (hWk : cosFourierCoeff L (W.1 : AddCircle L → ℝ) k < 0)
    (hsimple : ∀ j : ℕ, 1 ≤ j → j ≠ k →
      cosFourierCoeff L (W.1 : AddCircle L → ℝ) j ≠ cosFourierCoeff L (W.1 : AddCircle L → ℝ) k) :
    let κ₀ := -σ * Real.sqrt (2 * L) / cosFourierCoeff L (W.1 : AddCircle L → ℝ) k
    let v₀ : evenL2Submodule L := ⟨torusCosModeL2 L k, torusCosModeL2_mem_evenL2Submodule L k⟩
    let Z_k : Submodule ℝ (evenL2Submodule L) := (Submodule.span ℝ {v₀})ᗮ
    ∃ ε > (0 : ℝ), ∃ U : Set (ℝ × evenL2Submodule L),
      IsOpen U ∧ (κ₀, (0 : evenL2Submodule L)) ∈ U ∧
      ∃ (κ : ℝ → ℝ) (z : ℝ → Z_k),
        κ 0 = κ₀ ∧ z 0 = 0 ∧
        ContDiffOn ℝ (⊤ : ℕ∞) κ (Ioo (-ε) ε) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) z (Ioo (-ε) ε) ∧
        let u : ℝ → Lp ℝ 2 (volume : Measure (AddCircle L)) :=
          fun s ↦ homogeneousL2 L + s • torusCosModeL2 L k +
            s • ((z s : evenL2Submodule L) : Lp ℝ 2 (volume : Measure (AddCircle L)))
        (∀ s ∈ Ioo (-ε) ε,
          (κ s, s • v₀ + s • (z s : evenL2Submodule L)) ∈ U ∧
          consistencyL2Map L σ W.1 (κ s, u s) = u s) ∧
        u 0 = homogeneousL2 L ∧
        HasDerivAt u (torusCosModeL2 L k) 0 ∧
        (∀ s ∈ Ioo (-ε) ε, s ≠ 0 → u s ≠ homogeneousL2 L) ∧
        (∀ s ∈ Ioo (-ε) ε,
          let u₀ := consistencyMap L σ (κ s) W.1 (u s)
          (u s : AddCircle L → ℝ) =ᵐ[volume] u₀ ∧
          Continuous u₀ ∧
          (∀ x : AddCircle L, 0 < u₀ x) ∧
          ∫ x : AddCircle L, u₀ x = 1) ∧
        (∀ s ∈ Ioo (-ε) ε,
          ∫ x : AddCircle L,
            (((z s : evenL2Submodule L) : Lp ℝ 2 (volume : Measure (AddCircle L))) :
              AddCircle L → ℝ) x = 0) ∧
        (∀ (κ' : ℝ) (u' : evenL2Submodule L),
          (κ', u' - ⟨homogeneousL2 L, homogeneousL2_mem_evenL2Submodule L⟩) ∈ U →
          consistencyL2Map L σ W.1 (κ', u'.1) = u'.1 →
          u'.1 = homogeneousL2 L ∨ ∃ s ∈ Ioo (-ε) ε, κ' = κ s ∧ u'.1 = u s) ∧
        (∀ {W₀ : AddCircle L → ℝ},
          (W.1 : AddCircle L → ℝ) =ᵐ[volume] W₀ →
          ContDiff ℝ 2 (torusLift L W₀) →
          ∀ s ∈ Ioo (-ε) ε,
            let u₀ := consistencyMap L σ (κ s) W.1 (u s)
            ContDiff ℝ 2 (torusLift L u₀) ∧ IsStationaryMcKeanVlasov L σ (κ s) W₀ u₀) := by
  intro κ₀ v₀ Z_k
  have hL : 0 < L := Fact.out
  have hZ_cl : IsClosed (Z_k : Set (evenL2Submodule L)) := Submodule.isClosed_orthogonal _
  have hspan_cs : CompleteSpace (Submodule.span ℝ {v₀}) :=
    (Submodule.span ℝ {v₀}).isClosed_of_finiteDimensional.completeSpace_coe
  have hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z_k :=
    (Submodule.span ℝ {v₀}).isCompl_orthogonal
  have hCR := isCrandallRabinowitzAt_mvEvenResidual L σ hσ W hk hWk hsimple
  have hF_c : ContDiffOn ℝ ((⊤ : ℕ∞) + 1 : ℕ∞) (mvEvenResidual L σ W) univ :=
    (contDiff_mvEvenResidual L σ W).contDiffOn.of_le le_top
  obtain ⟨ε, hε, U, hU, hmU, -, hκ_cd, hz_cd, -, -, hvd, -, hvne, hbr, hset⟩ :=
    Bifurcation.exists_crandallRabinowitz_open_nhds isOpen_univ (mem_univ (κ₀, 0))
      (le_top : (1 : ℕ∞) ≤ ⊤) hF_c hCR hZ_cl hZ_compl
  let κ := Bifurcation.crandallRabinowitzParam isOpen_univ (mem_univ (κ₀, 0))
    (le_top : (1 : ℕ∞) ≤ ⊤) hF_c hCR hZ_cl hZ_compl
  let z := Bifurcation.crandallRabinowitzCompl isOpen_univ (mem_univ (κ₀, 0))
    (le_top : (1 : ℕ∞) ≤ ⊤) hF_c hCR hZ_cl hZ_compl
  have hκ0 : κ 0 = κ₀ := Bifurcation.crandallRabinowitzParam_zero
    isOpen_univ (mem_univ (κ₀, 0)) (le_top : (1 : ℕ∞) ≤ ⊤) hF_c hCR hZ_cl hZ_compl
  have hz0 : z 0 = 0 := Bifurcation.crandallRabinowitzCompl_zero
    isOpen_univ (mem_univ (κ₀, 0)) (le_top : (1 : ℕ∞) ≤ ⊤) hF_c hCR hZ_cl hZ_compl
  have hx_eq : Bifurcation.crandallRabinowitzState isOpen_univ (mem_univ (κ₀, 0))
      (le_top : (1 : ℕ∞) ≤ ⊤) hF_c hCR hZ_cl hZ_compl =
      fun s : ℝ ↦ s • v₀ + s • (z s : evenL2Submodule L) :=
    funext (Bifurcation.crandallRabinowitzState_def isOpen_univ (mem_univ (κ₀, 0))
      (le_top : (1 : ℕ∞) ≤ ⊤) hF_c hCR hZ_cl hZ_compl)
  rw [hx_eq] at hvd hvne hbr hset
  refine ⟨ε, hε, U, hU, hmU, κ, z, hκ0, hz0, hκ_cd, hz_cd, ?_⟩
  intro u
  have hu_eq_v : ∀ s : ℝ, u s = homogeneousL2 L + (s • v₀ + s • (z s : evenL2Submodule L)).1 :=
    fun s ↦ by
      dsimp only [u, v₀]
      simp only [Submodule.coe_add, SetLike.val_smul]
      abel
  have hfix : ∀ s ∈ Ioo (-ε) ε,
      (κ s, s • v₀ + s • (z s : evenL2Submodule L)) ∈ U ∧
      consistencyL2Map L σ W.1 (κ s, u s) = u s := by
    intro s hs
    obtain ⟨hmem_U, hres0⟩ := hbr s hs
    refine ⟨hmem_U, ?_⟩
    rw [hu_eq_v s, ← sub_eq_zero, ← mvEvenResidual_def, hres0, ZeroMemClass.coe_zero]
  have hu0 : u 0 = homogeneousL2 L := by simp [u]
  have hud : HasDerivAt u (torusCosModeL2 L k) 0 := by
    have h1 := ((evenL2Submodule L).subtypeL.hasFDerivAt.comp_hasDerivAt 0 hvd).const_add
      (homogeneousL2 L)
    have h2 : HasDerivAt
        (fun s : ℝ ↦ homogeneousL2 L + (s • v₀ + s • (z s : evenL2Submodule L)).1)
        (torusCosModeL2 L k) 0 :=
      (h1.congr_deriv rfl).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ rfl)
    exact h2.congr_of_eventuallyEq (Eventually.of_forall hu_eq_v)
  have hune : ∀ s ∈ Ioo (-ε) ε, s ≠ 0 → u s ≠ homogeneousL2 L := by
    intro s hs hs0 heq
    apply hvne s hs hs0
    refine Subtype.ext ?_
    have hsub : ((s • v₀ + s • (z s : evenL2Submodule L) : evenL2Submodule L) :
        Lp ℝ 2 (volume : Measure (AddCircle L))) = u s - homogeneousL2 L := by
      rw [hu_eq_v s]
      abel
    have hzero : ((s • v₀ + s • (z s : evenL2Submodule L) : evenL2Submodule L) :
        Lp ℝ 2 (volume : Measure (AddCircle L))) = 0 := by
      rw [hsub, heq, sub_self]
    exact hzero.trans (ZeroMemClass.coe_zero _).symm
  have hrep : ∀ s ∈ Ioo (-ε) ε,
      let u₀ := consistencyMap L σ (κ s) W.1 (u s)
      (u s : AddCircle L → ℝ) =ᵐ[volume] u₀ ∧
      Continuous u₀ ∧
      (∀ x : AddCircle L, 0 < u₀ x) ∧
      ∫ x : AddCircle L, u₀ x = 1 := by
    intro s hs u₀
    have hu_ae : (u s : AddCircle L → ℝ) =ᵐ[volume] u₀ := by
      have h1 : (u s : AddCircle L → ℝ) =
          (consistencyL2Map L σ W.1 (κ s, u s) : AddCircle L → ℝ) := by
        rw [(hfix s hs).2]
      rw [h1]
      exact consistencyL2Map_ae_eq L σ W.1 (κ s) (u s)
    have hW_int : Integrable (W.1 : AddCircle L → ℝ) := (Lp.memLp W.1).integrable one_le_two
    have hconv_cont : Continuous (periodicConv L W.1 (u s)) :=
      continuous_periodicConv_lp W.1 (u s)
    have hu₀_cont : Continuous u₀ := by
      have heq : u₀ = fun x : AddCircle L ↦
          Real.exp (-σ⁻¹ * κ s * periodicConv L W.1 (u s) x) /
            partitionFun L σ (κ s) W.1 (u s) := by
        ext x
        exact consistencyMap_def L σ (κ s) W.1 (u s) x
      rw [heq]
      exact (Real.continuous_exp.comp (continuous_const.mul hconv_cont)).div_const _
    have hconv_eq : periodicConv L W.1 (u s) = periodicConv L W.1 u₀ :=
      funext fun x ↦ periodicConv_ae_congr_b EventuallyEq.rfl hu_ae x
    have hZ_eq : partitionFun L σ (κ s) W.1 (u s) = partitionFun L σ (κ s) W.1 u₀ := by
      rw [partitionFun_def, partitionFun_def, hconv_eq]
    have hu₀_fix : u₀ = consistencyMap L σ (κ s) W.1 u₀ := by
      ext x
      dsimp only [u₀]
      rw [consistencyMap_def, consistencyMap_def, hconv_eq, hZ_eq]
    have hu₀_pos : ∀ x : AddCircle L, 0 < u₀ x := fun x ↦ by
      rw [hu₀_fix]
      exact consistencyMap_pos σ (κ s) hW_int hu₀_cont x
    have hu₀_mass : ∫ x : AddCircle L, u₀ x = 1 := by
      rw [hu₀_fix]
      exact integral_consistencyMap_eq_one σ (κ s) hW_int hu₀_cont
    exact ⟨hu_ae, hu₀_cont, hu₀_pos, hu₀_mass⟩
  have hz_mean : ∀ s ∈ Ioo (-ε) ε,
      ∫ x : AddCircle L,
        (((z s : evenL2Submodule L) : Lp ℝ 2 (volume : Measure (AddCircle L))) :
          AddCircle L → ℝ) x = 0 := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0
      have hz0' : ((z 0 : evenL2Submodule L) : Lp ℝ 2 (volume : Measure (AddCircle L))) = 0 := by
        rw [hz0]
        rfl
      rw [hz0']
      rw [integral_congr_ae (Lp.coeFn_zero ℝ 2 (volume : Measure (AddCircle L)))]
      simp
    · obtain ⟨hu_ae, -, -, hu₀_mass⟩ := hrep s hs
      have hint_u : ∫ x : AddCircle L, (u s : AddCircle L → ℝ) x = 1 := by
        rw [integral_congr_ae hu_ae, hu₀_mass]
      have hint_hom : ∫ x : AddCircle L, (homogeneousL2 L : AddCircle L → ℝ) x = 1 := by
        rw [integral_congr_ae (homogeneousL2_ae_eq L), integral_const, smul_eq_mul,
          Measure.real_def, AddCircle.measure_univ, ENNReal.toReal_ofReal hL.le]
        exact mul_inv_cancel₀ hL.ne'
      have hint_wk : ∫ x : AddCircle L, (torusCosModeL2 L k : AddCircle L → ℝ) x = 0 := by
        rw [integral_congr_ae (torusCosModeL2_ae_eq L k), integral_torusCosMode_eq_zero hk]
      have hadd1 := Lp.coeFn_add (homogeneousL2 L + s • torusCosModeL2 L k)
        (s • ((z s : evenL2Submodule L) : Lp ℝ 2 (volume : Measure (AddCircle L))))
      have hadd2 := Lp.coeFn_add (homogeneousL2 L) (s • torusCosModeL2 L k)
      have hsm1 := Lp.coeFn_smul s (torusCosModeL2 L k)
      have hsm2 := Lp.coeFn_smul s
        ((z s : evenL2Submodule L) : Lp ℝ 2 (volume : Measure (AddCircle L)))
      have hdecomp : ∫ x : AddCircle L, (u s : AddCircle L → ℝ) x =
          (∫ x : AddCircle L, (homogeneousL2 L : AddCircle L → ℝ) x) +
            s * (∫ x : AddCircle L, (torusCosModeL2 L k : AddCircle L → ℝ) x) +
            s * ∫ x : AddCircle L, (((z s : evenL2Submodule L) :
              Lp ℝ 2 (volume : Measure (AddCircle L))) : AddCircle L → ℝ) x := by
        dsimp only [u]
        rw [integral_congr_ae hadd1]
        simp only [Pi.add_apply]
        rw [integral_add ((Lp.memLp _).integrable one_le_two) ((Lp.memLp _).integrable one_le_two),
          integral_congr_ae hadd2]
        simp only [Pi.add_apply]
        rw [integral_add ((Lp.memLp _).integrable one_le_two) ((Lp.memLp _).integrable one_le_two),
          integral_congr_ae hsm1, integral_congr_ae hsm2]
        simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
      rw [hint_u, hint_hom, hint_wk, mul_zero, add_zero] at hdecomp
      exact (mul_eq_zero.mp (by linarith : s * _ = 0)).resolve_left hs0
  have hexh : ∀ (κ' : ℝ) (u' : evenL2Submodule L),
      (κ', u' - ⟨homogeneousL2 L, homogeneousL2_mem_evenL2Submodule L⟩) ∈ U →
      consistencyL2Map L σ W.1 (κ', u'.1) = u'.1 →
      u'.1 = homogeneousL2 L ∨ ∃ s ∈ Ioo (-ε) ε, κ' = κ s ∧ u'.1 = u s := by
    intro κ' u' hmem' hfix'
    let v' : evenL2Submodule L := u' - ⟨homogeneousL2 L, homogeneousL2_mem_evenL2Submodule L⟩
    have hu'_eq : u'.1 = homogeneousL2 L + v'.1 := by
      change u'.1 = homogeneousL2 L + (u'.1 - homogeneousL2 L)
      abel
    have hres0 : mvEvenResidual L σ W (κ', v') = 0 := by
      refine Subtype.ext ?_
      rw [mvEvenResidual_def, ZeroMemClass.coe_zero, ← hu'_eq, hfix', sub_self]
    have hq_in : (κ', v') ∈ {q ∈ U | mvEvenResidual L σ W q = 0} := ⟨hmem', hres0⟩
    rw [hset] at hq_in
    rcases hq_in with ⟨-, hv0⟩ | ⟨s, hs, hseq⟩
    · left
      have hv0' : v'.1 = 0 := congrArg Subtype.val hv0
      rw [hu'_eq, hv0', add_zero]
    · right
      refine ⟨s, hs, (congrArg Prod.fst hseq).symm, ?_⟩
      have hvs : s • v₀ + s • (z s : evenL2Submodule L) = v' := congrArg Prod.snd hseq
      rw [hu_eq_v s, hvs, hu'_eq]
  have hpde : ∀ {W₀ : AddCircle L → ℝ},
      (W.1 : AddCircle L → ℝ) =ᵐ[volume] W₀ →
      ContDiff ℝ 2 (torusLift L W₀) →
      ∀ s ∈ Ioo (-ε) ε,
        let u₀ := consistencyMap L σ (κ s) W.1 (u s)
        ContDiff ℝ 2 (torusLift L u₀) ∧ IsStationaryMcKeanVlasov L σ (κ s) W₀ u₀ := by
    intro W₀ hW₀_ae hW₀_cd s hs u₀
    obtain ⟨-, hu₀_cd, -, -, hpde_s⟩ :=
      consistencyMap_eq_contDiff L σ (κ s) hσ W.1 (u s) hW₀_ae le_rfl hW₀_cd (hfix s hs).2
    exact ⟨hu₀_cd, hpde_s⟩
  exact ⟨hfix, hu0, hud, hune, hrep, hz_mean, hexh, hpde⟩

end CrandallRabinowitzBifurcation

end PaperLib.McKeanVlasov

end
