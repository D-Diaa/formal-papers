/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinHeatPDE
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Laplacian

/-!
# Spin Dirac `C¹` Symmetry, `C²` Laplacian Nonnegativity, and Energy Uniqueness

Using `SpinHeatPDE.lean` and the divergence theorem, this module establishes:

1. **`C¹` Dirac symmetry & `C²` Laplacian nonnegativity**:
   `integral_spinInner_spinDiracFun_comm_one` and
   `integral_spinInner_spinLaplacianFun_self_nonneg_two`.
2. **Energy decay uniqueness (`eq_zero_of_spinHeat_solution`)**: any `C²` solution `u(t)` to
   `(∂_t + D²) u = 0` on `(0, ∞)` with uniform compact-interval `spinNorm` bounds on `u` and
   `D² u` and `spinNorm P x (u t x) → 0` uniformly as `t → 0⁺` vanishes identically.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative FiberBundle MeasureTheory Set Filter Topology Module
open TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators

open TauCeti

namespace IndexTheory

open PaperLib.Geometry.IndexTheory (spinToFrame_eq_toLp SpinSpace spinSpaceMetric spinClifford
  spinClifford_skew contMDiffAt_spinClifford_apply spinCov isMetricCompatible_spinCov
  spinCov_leibniz_spinClifford spinDiracFun spinDiracFun_eq_sum spinLaplacianFun)

section SpinHeatProperties

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, E) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ}
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos 𝓘(ℝ, E)]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg 𝓘(ℝ, E)]
  {Dpos : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ 1}
  {Dneg : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ 1}

/-! ### 1. `C^1` Dirac symmetry, `C^2` Laplacian nonnegativity, and energy uniqueness -/

theorem isSmoothSpinor_sub {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1)))}
    {hD : IsChiralSpinDiracPair o Dpos Dneg} {P : SpinHermitianPair hD} {n : WithTop ℕ∞}
    {σ₁ σ₂ : Π x : M, SpinSpace P x}
    (h₁ : IsSmoothSpinor P n σ₁) (h₂ : IsSmoothSpinor P n σ₂) :
    IsSmoothSpinor P n (σ₁ - σ₂) := fun x ↦ by
  have heq : (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y ((σ₁ - σ₂) y)) =
      fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y (σ₁ y - σ₂ y) := rfl
  rw [heq]
  exact (h₁ x).sub_section (h₂ x)

theorem isSmoothSpinor_smul {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1)))}
    {hD : IsChiralSpinDiracPair o Dpos Dneg} {P : SpinHermitianPair hD} {n : WithTop ℕ∞}
    (c : ℝ) {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P n σ) :
    IsSmoothSpinor P n (c • σ) := fun x ↦
  (contMDiffAt_const (c := c)).smul_section (hσ x)

private theorem spinor_eventuallyEq_coord {hdim : Module.finrank ℝ E = 4 * (k + 1)}
    {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1)))}
    {hD : IsChiralSpinDiracPair o Dpos Dneg} {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Q : SpinFramePatch hdim o P S)
    {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hu : u ∈ Q.norm.frameCoord)
    (σ : Π z : M, SpinSpace P z) :
    let g : EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinCoordSpace Fpos Fneg :=
      fun w ↦ WithLp.toLp 2 (fun b ↦ ⟪Q.spinFrame b (Q.norm.chartFromV w),
        σ (Q.norm.chartFromV w)⟫_ℝ)
    ∀ᶠ z in 𝓝 (Q.norm.chartFromV u),
      σ z = ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
        (g (Q.norm.chartToV z) a) • Q.spinFrame a z := by
  intro g
  have hx := Q.norm.chartFromV_mem_frameSet hu
  filter_upwards [Q.norm.isOpen_frameSet.mem_nhds hx] with z hz
  have hsum := ((Q.spinBasisAt hz).sum_repr' (σ z)).symm
  conv_lhs => rw [hsum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Q.spinBasisAt_apply hz a]
  congr 1
  dsimp only [g]
  rw [Q.norm.chartFromV_chartToV hz]

private theorem isSmoothSpinor_spinDiracFun_nat
    (hdim : Module.finrank ℝ E = 4 * (k + 1))
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1))))
    {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    (n : ℕ) {σ : Π x : M, SpinSpace P x}
    (hσ : IsSmoothSpinor P ((n + 1 : ℕ) : WithTop ℕ∞) σ) :
    IsSmoothSpinor P (n : WithTop ℕ∞) (spinDiracFun P S σ) := by
  refine isSmoothSpinor_of_forall_frame (hdim := hdim) (o := o) (P := P) (S := S)
    (n := n) (by simp) fun x₀ ↦ ?_
  obtain ⟨Q, hQ_center⟩ := exists_spinFramePatch hdim o P S x₀
  have hx₀ : x₀ ∈ Q.norm.frameSet :=
    hQ_center ▸ Q.norm.baseSet_subset_frameSet Q.norm.center_mem_baseSet
  refine ⟨Q, hx₀, ?_⟩
  let g : EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinCoordSpace Fpos Fneg :=
    fun w ↦ WithLp.toLp 2 (fun b ↦ ⟪Q.spinFrame b (Q.norm.chartFromV w),
      σ (Q.norm.chartFromV w)⟫_ℝ)
  have hg_cd : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) g Q.norm.frameCoord :=
    contDiffOn_spinToFrame_of_isSmoothSpinor Q hσ
  have hfd_cd : ContDiffOn ℝ (n : WithTop ℕ∞) (fderiv ℝ g) Q.norm.frameCoord := fun u hu ↦
    ((hg_cd.contDiffAt (Q.norm.isOpen_frameCoord.mem_nhds hu)).fderiv_right (m := n)
      (by norm_cast)).contDiffWithinAt
  let rhs : EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinCoordSpace Fpos Fneg :=
    fun u ↦ spinDiracJet0 Q u (g u) + spinDiracJet1 Q u (fderiv ℝ g u)
  have hrhs_cd : ContDiffOn ℝ (n : WithTop ℕ∞) rhs Q.norm.frameCoord :=
    (((contDiffOn_spinDiracJet0 Q).of_le (by simp)).clm_apply
      (hg_cd.of_le (by norm_cast; omega))).add
      (((contDiffOn_spinDiracJet1 Q).of_le (by simp)).clm_apply hfd_cd)
  have hmd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, SpinCoordSpace Fpos Fneg) (n : WithTop ℕ∞)
      (fun x ↦ rhs (Q.norm.chartToV x)) Q.norm.frameSet :=
    hrhs_cd.contMDiffOn.comp (Q.norm.contMDiffOn_chartToV.of_le (by simp))
      fun _ hx ↦ Q.norm.chartToV_mem_frameCoord hx
  refine (hmd.contMDiffAt (Q.norm.isOpen_frameSet.mem_nhds hx₀)).congr_of_eventuallyEq ?_
  filter_upwards [Q.norm.isOpen_frameSet.mem_nhds hx₀] with x hx
  have hu := Q.norm.chartToV_mem_frameCoord hx
  have hσ_ev := spinor_eventuallyEq_coord Q hu σ
  rw [Q.norm.chartFromV_chartToV hx] at hσ_ev
  have hg_at : ContDiffAt ℝ 1 g (Q.norm.chartToV x) :=
    ((hg_cd.contDiffAt (Q.norm.isOpen_frameCoord.mem_nhds hu)).of_le (by norm_cast; omega))
  have hdir := spinToFrame_spinDiracFun_eq Q hu (σ := σ) hg_at
  have hcongr : ∀ {z : M} (hz : z ∈ Q.norm.frameSet), z = x →
      spinToFrame Q hz (spinDiracFun P S σ z) =
        spinToFrame Q hx (spinDiracFun P S σ x) := by
    rintro _ _ rfl; rfl
  have h1 := hdir (by rwa [Q.norm.chartFromV_chartToV hx])
  rw [hcongr _ (Q.norm.chartFromV_chartToV hx), spinToFrame_eq_toLp Q hx] at h1
  dsimp only [rhs]
  exact h1

theorem isSmoothSpinor_spinDiracFun_zero
    (hdim : Module.finrank ℝ E = 4 * (k + 1))
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1))))
    {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 1 σ) :
    IsSmoothSpinor P 0 (spinDiracFun P S σ) :=
  isSmoothSpinor_spinDiracFun_nat hdim o P S 0 hσ

theorem isSmoothSpinor_spinDiracFun_one
    (hdim : Module.finrank ℝ E = 4 * (k + 1))
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1))))
    {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 2 σ) :
    IsSmoothSpinor P 1 (spinDiracFun P S σ) :=
  isSmoothSpinor_spinDiracFun_nat hdim o P S 1 hσ

theorem spinLaplacianFun_sub (hdim : Module.finrank ℝ E = 4 * (k + 1))
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1))))
    {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {σ₁ σ₂ : Π x : M, SpinSpace P x}
    (h₁ : IsSmoothSpinor P 2 σ₁) (h₂ : IsSmoothSpinor P 2 σ₂) (x : M) :
    spinLaplacianFun P S (σ₁ - σ₂) x =
      spinLaplacianFun P S σ₁ x - spinLaplacianFun P S σ₂ x := by
  obtain ⟨Q, hQ_center⟩ := exists_spinFramePatch hdim o P S x
  have hx : x ∈ Q.norm.frameSet :=
    hQ_center ▸ Q.norm.baseSet_subset_frameSet Q.norm.center_mem_baseSet
  let u := Q.norm.chartToV x
  have hu : u ∈ Q.norm.frameCoord := Q.norm.chartToV_mem_frameCoord hx
  let g1 : EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinCoordSpace Fpos Fneg :=
    fun w ↦ WithLp.toLp 2 (fun b ↦ ⟪Q.spinFrame b (Q.norm.chartFromV w),
      σ₁ (Q.norm.chartFromV w)⟫_ℝ)
  let g2 : EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinCoordSpace Fpos Fneg :=
    fun w ↦ WithLp.toLp 2 (fun b ↦ ⟪Q.spinFrame b (Q.norm.chartFromV w),
      σ₂ (Q.norm.chartFromV w)⟫_ℝ)
  let g : EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinCoordSpace Fpos Fneg :=
    fun w ↦ WithLp.toLp 2 (fun b ↦ ⟪Q.spinFrame b (Q.norm.chartFromV w),
      (σ₁ - σ₂) (Q.norm.chartFromV w)⟫_ℝ)
  have hg_eq : g = g1 - g2 := funext fun w ↦ by
    ext b; change ⟪Q.spinFrame b _, σ₁ _ - σ₂ _⟫_ℝ = ⟪_, σ₁ _⟫_ℝ - ⟪_, σ₂ _⟫_ℝ
    exact inner_sub_right _ _ _
  have hg1_cd : ContDiffAt ℝ 2 g1 u :=
    (contDiffOn_spinToFrame_of_isSmoothSpinor Q h₁).contDiffAt
      (Q.norm.isOpen_frameCoord.mem_nhds hu)
  have hg2_cd : ContDiffAt ℝ 2 g2 u :=
    (contDiffOn_spinToFrame_of_isSmoothSpinor Q h₂).contDiffAt
      (Q.norm.isOpen_frameCoord.mem_nhds hu)
  have hg_cd : ContDiffAt ℝ 2 g u := by
    rw [hg_eq]; exact hg1_cd.sub hg2_cd
  have h1 := spinLaplacianFun_eq_clm_jet Q hu hg1_cd (spinor_eventuallyEq_coord Q hu σ₁)
  have h2 := spinLaplacianFun_eq_clm_jet Q hu hg2_cd (spinor_eventuallyEq_coord Q hu σ₂)
  have h12 := spinLaplacianFun_eq_clm_jet Q hu hg_cd (spinor_eventuallyEq_coord Q hu (σ₁ - σ₂))
  have hdf1 : DifferentiableAt ℝ g1 u := hg1_cd.differentiableAt (by norm_num)
  have hdf2 : DifferentiableAt ℝ g2 u := hg2_cd.differentiableAt (by norm_num)
  have hfd1 : DifferentiableAt ℝ (fderiv ℝ g1) u :=
    (hg1_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfd2 : DifferentiableAt ℝ (fderiv ℝ g2) u :=
    (hg2_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfd_sub : fderiv ℝ g u = fderiv ℝ g1 u - fderiv ℝ g2 u := by
    rw [hg_eq]; exact fderiv_sub hdf1 hdf2
  have hfd2_sub : fderiv ℝ (fderiv ℝ g) u =
      fderiv ℝ (fderiv ℝ g1) u - fderiv ℝ (fderiv ℝ g2) u := by
    have hfn : fderiv ℝ g =ᶠ[𝓝 u] fderiv ℝ g1 - fderiv ℝ g2 := by
      have h1on : ContDiffOn ℝ 2 g1 Q.norm.frameCoord :=
        contDiffOn_spinToFrame_of_isSmoothSpinor Q h₁
      have h2on : ContDiffOn ℝ 2 g2 Q.norm.frameCoord :=
        contDiffOn_spinToFrame_of_isSmoothSpinor Q h₂
      filter_upwards [Q.norm.isOpen_frameCoord.mem_nhds hu] with w hw
      rw [hg_eq]
      exact fderiv_sub
        ((h1on.contDiffAt (Q.norm.isOpen_frameCoord.mem_nhds hw)).differentiableAt (by norm_num))
        ((h2on.contDiffAt (Q.norm.isOpen_frameCoord.mem_nhds hw)).differentiableAt (by norm_num))
    rw [Filter.EventuallyEq.fderiv_eq hfn, fderiv_sub hfd1 hfd2]
  have hcongr : ∀ (τ : Π z : M, SpinSpace P z) {z : M} (hz : z ∈ Q.norm.frameSet), z = x →
      spinToFrame Q hz (spinLaplacianFun P S τ z) =
        spinToFrame Q hx (spinLaplacianFun P S τ x) := by
    rintro τ _ _ rfl; rfl
  rw [hcongr _ (Q.norm.chartFromV_mem_frameSet hu) (Q.norm.chartFromV_chartToV hx)] at h1 h2 h12
  rw [hfd_sub, hfd2_sub, hg_eq, Pi.sub_apply] at h12
  have hlin : spinToFrame Q hx (spinLaplacianFun P S (σ₁ - σ₂) x) =
      spinToFrame Q hx (spinLaplacianFun P S σ₁ x - spinLaplacianFun P S σ₂ x) := by
    rw [map_sub, h12, h1, h2]
    simp only [map_sub]
    abel
  exact (Q.spinBasisAt hx).repr.injective hlin

private def spinFluxField {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1)))}
    {hD : IsChiralSpinDiracPair o Dpos Dneg} (P : SpinHermitianPair hD)
    (σ₁ σ₂ : Π x : M, SpinSpace P x) (x : M) : TangentSpace 𝓘(ℝ, E) x :=
  let L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] SpinSpace P x :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ spinClifford P x v (σ₂ x)
        map_add' := fun u v ↦ by simp [map_add]
        map_smul' := fun r v ↦ by simp [map_smul] }
  let ξ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ := ((spinSpaceMetric P).inner x (σ₁ x)).comp L
  (InnerProductSpace.toDual ℝ (TangentSpace 𝓘(ℝ, E) x)).symm ξ

private theorem inner_spinFluxField {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1)))}
    {hD : IsChiralSpinDiracPair o Dpos Dneg} (P : SpinHermitianPair hD)
    (σ₁ σ₂ : Π x : M, SpinSpace P x) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    ⟪spinFluxField P σ₁ σ₂ x, v⟫_ℝ = ⟪σ₁ x, spinClifford P x v (σ₂ x)⟫_ℝ := by
  change (InnerProductSpace.toDual ℝ (TangentSpace 𝓘(ℝ, E) x)
    (spinFluxField P σ₁ σ₂ x)) v = _
  simp [spinFluxField]; rfl

private theorem contMDiff_spinFluxField
    (hdim : Module.finrank ℝ E = 4 * (k + 1))
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1))))
    {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {σ₁ σ₂ : Π x : M, SpinSpace P x}
    (h₁ : IsSmoothSpinor P 1 σ₁) (h₂ : IsSmoothSpinor P 1 σ₂) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% (spinFluxField P σ₁ σ₂)) := by
  intro x₀
  obtain ⟨U, hU_open, hx₀U, u, hu_frame, hu_orth⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := 𝓘(ℝ, E)) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) x₀
  obtain ⟨Q, hQ_center⟩ := exists_spinFramePatch hdim o P S x₀
  have hx₀Q : x₀ ∈ Q.norm.frameSet :=
    hQ_center ▸ Q.norm.baseSet_subset_frameSet Q.norm.center_mem_baseSet
  let V := U ∩ Q.norm.frameSet
  have hV_open : IsOpen V := hU_open.inter Q.norm.isOpen_frameSet
  have hx₀V : x₀ ∈ V := ⟨hx₀U, hx₀Q⟩
  have hsum_cd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun y ↦ TotalSpace.mk' E (E := fun z ↦ TangentSpace 𝓘(ℝ, E) z) y
        (∑ a : Fin (Module.finrank ℝ E),
          ⟪σ₁ y, spinClifford P y (u a y) (σ₂ y)⟫_ℝ • u a y)) V := by
    refine ContMDiffOn.sum_section fun a _ y hy ↦ ?_
    have hu_at : CMDiffAt ∞ (T% (u a)) y := hu_frame.contMDiffAt hU_open hy.1 a
    have hcl_at : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg)) 1
        (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z
          (spinClifford P z (u a z) (σ₂ z))) y := by
      have hterm_cd : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg)) 1
          (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z
            (∑ b : Fin (Module.finrank ℝ (Fpos × Fneg)),
              ⟪Q.spinFrame b z, σ₂ z⟫_ℝ • spinClifford P z (u a z) (Q.spinFrame b z))) y := by
        refine ContMDiffAt.sum_section fun b _ ↦ ?_
        have hqb := ((Q.isLocalFrame_spin.contMDiffOn b).contMDiffAt
          (Q.norm.isOpen_frameSet.mem_nhds hy.2)).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
        have hmet : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1
            (fun z ↦ ⟪Q.spinFrame b z, σ₂ z⟫_ℝ) y := by
          have hc := ((((spinSpaceMetric P).contMDiff y).of_le
            (by simp : (1 : WithTop ℕ∞) ≤ ∞)).clm_bundle_apply hqb).clm_bundle_apply (h₂ y)
          have hc' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1
              (fun m ↦ (((spinSpaceMetric P).inner m) (Q.spinFrame b m)) (σ₂ m)) y := by
            simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
              Bundle.Trivial.trivialization_apply] using hc
          exact hc'
        have hbasis := (contMDiffAt_spinClifford_apply P hu_at
          ((Q.isLocalFrame_spin.contMDiffOn b).contMDiffAt
            (Q.norm.isOpen_frameSet.mem_nhds hy.2))).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
        exact hmet.smul_section hbasis
      refine hterm_cd.congr_of_eventuallyEq ?_
      filter_upwards [Q.norm.isOpen_frameSet.mem_nhds hy.2] with z hz
      congr 1
      have hrep := ((Q.spinBasisAt hz).sum_repr' (σ₂ z)).symm
      calc spinClifford P z (u a z) (σ₂ z)
          = spinClifford P z (u a z) (∑ b, ⟪Q.spinBasisAt hz b, σ₂ z⟫_ℝ •
              (Q.spinBasisAt hz b)) := by conv_lhs => rw [hrep]
        _ = ∑ b, ⟪Q.spinFrame b z, σ₂ z⟫_ℝ • spinClifford P z (u a z) (Q.spinFrame b z) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [ContinuousLinearMap.map_smul_of_tower, Q.spinBasisAt_apply hz b]
    have hcoeff : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1
        (fun z ↦ ⟪σ₁ z, spinClifford P z (u a z) (σ₂ z)⟫_ℝ) y := by
      have hc := ((((spinSpaceMetric P).contMDiff y).of_le
        (by simp : (1 : WithTop ℕ∞) ≤ ∞)).clm_bundle_apply (h₁ y)).clm_bundle_apply hcl_at
      have hc' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1
          (fun m ↦ (((spinSpaceMetric P).inner m) (σ₁ m))
            (spinClifford P m (u a m) (σ₂ m))) y := by
        simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
          Bundle.Trivial.trivialization_apply] using hc
      exact hc'
    exact (hcoeff.smul_section (hu_at.of_le (by simp))).contMDiffWithinAt
  have heq : ∀ y ∈ V,
      TotalSpace.mk' E (E := fun z ↦ TangentSpace 𝓘(ℝ, E) z) y (spinFluxField P σ₁ σ₂ y) =
        TotalSpace.mk' E (E := fun z ↦ TangentSpace 𝓘(ℝ, E) z) y
          (∑ a : Fin (Module.finrank ℝ E),
            ⟪σ₁ y, spinClifford P y (u a y) (σ₂ y)⟫_ℝ • u a y) := fun y hy ↦ by
    congr 1
    let b := OrthonormalBasis.mk (hu_orth y hy.1) (hu_frame.generating hy.1)
    conv_lhs => rw [← b.sum_repr (spinFluxField P σ₁ σ₂ y)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hb : b a = u a y := by
      simpa only [b] using congrFun (OrthonormalBasis.coe_mk (hu_orth y hy.1)
        (hu_frame.generating hy.1)) a
    rw [OrthonormalBasis.repr_apply_apply, real_inner_comm, hb, inner_spinFluxField]
  exact (hsum_cd.congr heq).contMDiffAt (hV_open.mem_nhds hx₀V)

private theorem divergence_spinFluxField_smooth
    (hdim : Module.finrank ℝ E = 4 * (k + 1))
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1))))
    {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {τ₁ τ₂ : Π x : M, SpinSpace P x}
    (h₁ : IsSmoothSpinor P ∞ τ₁) (h₂ : IsSmoothSpinor P ∞ τ₂) (x : M) :
    divergence 𝓘(ℝ, E) (spinFluxField P τ₁ τ₂) x =
      ⟪τ₁ x, spinDiracFun P S τ₂ x⟫_ℝ - ⟪spinDiracFun P S τ₁ x, τ₂ x⟫_ℝ := by
  obtain ⟨U, hU_open, hxU, u, hu_frame, hu_orth⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := 𝓘(ℝ, E)) (n := ∞) (F := E)
      (V := fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) x
  obtain ⟨ρ, -, hρ_supp⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) x).mem_iff.mp (hU_open.mem_nhds hxU)
  let ug : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace 𝓘(ℝ, E) y := fun a y ↦ ρ y • u a y
  have hug_cd : ∀ a, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (ug a)) := fun a y ↦ by
    by_cases hy : y ∈ U
    · exact (ρ.contMDiff.contMDiffAt.smul_section (hu_frame.contMDiffAt hU_open hy a))
    · have hzero :
          ∀ᶠ z in 𝓝 y, TotalSpace.mk' E (E := fun w ↦ TangentSpace 𝓘(ℝ, E) w) z (ug a z) =
            TotalSpace.mk' E (E := fun w ↦ TangentSpace 𝓘(ℝ, E) w) z 0 := by
        have hnot : y ∉ tsupport (ρ : M → ℝ) := fun h ↦ hy (hρ_supp h)
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with z hz
        simp [ug, image_eq_zero_of_notMem_tsupport hz]
      exact (contMDiffAt_zeroSection _ _).congr_of_eventuallyEq hzero
  have hug_x : ∀ a, ug a x = u a x := fun a ↦ by
    have h1 := ρ.eventuallyEq_one.self_of_nhds
    dsimp only [ug]
    rw [h1, Pi.one_apply, one_smul]
  let b := OrthonormalBasis.mk (hu_orth x hxU) (hu_frame.generating hxU)
  rw [divergence_eq_sum_inner 𝓘(ℝ, E) (spinFluxField P τ₁ τ₂) x b]
  have hmcLC := isMetricCompatible_leviCivitaConnection (I := 𝓘(ℝ, E)) (M := M)
  have hX_md : MDiffAt (T% (spinFluxField P τ₁ τ₂)) x :=
    ((contMDiff_spinFluxField hdim o P S (h₁.of_le (by simp))
      (h₂.of_le (by simp))) x).mdifferentiableAt (by simp)
  have hterm : ∀ a : Fin (Module.finrank ℝ E),
      ⟪(leviCivitaConnection 𝓘(ℝ, E) M) (spinFluxField P τ₁ τ₂) x (b a), b a⟫_ℝ =
        ⟪τ₁ x, spinClifford P x (b a) (spinCov P S τ₂ x (b a))⟫_ℝ -
          ⟪spinClifford P x (b a) (spinCov P S τ₁ x (b a)), τ₂ x⟫_ℝ := by
    intro a
    have hub_eq : b a = ug a x := by
      have hb : b a = u a x := by
        simpa only [b] using congrFun (OrthonormalBasis.coe_mk (hu_orth x hxU)
          (hu_frame.generating hxU)) a
      rw [hb, hug_x a]
    have hga_md : MDiffAt (T% (ug a)) x := (hug_cd a x).mdifferentiableAt (by simp)
    have hm1 := hmcLC.mvfderiv_inner_eq (ug a) hX_md hga_md
    have hcoeff_eq : (fun y ↦ ⟪spinFluxField P τ₁ τ₂ y, ug a y⟫_ℝ) =
        fun y ↦ ⟪τ₁ y, spinClifford P y (ug a y) (τ₂ y)⟫_ℝ := funext fun y ↦
      inner_spinFluxField P τ₁ τ₂ y (ug a y)
    rw [hcoeff_eq] at hm1
    have hsig_cd : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg)) ∞
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y
          (spinClifford P y (ug a y) (τ₂ y))) := fun y ↦
      contMDiffAt_spinClifford_apply P (hug_cd a y) (h₂ y)
    have hsig_md : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg))
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y
          (spinClifford P y (ug a y) (τ₂ y))) x :=
      (hsig_cd x).mdifferentiableAt (by simp)
    have hτ₁_md : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg))
        (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y (τ₁ y)) x :=
      (h₁ x).mdifferentiableAt (by simp)
    have hmcS := isMetricCompatible_spinCov P S
    have hm2 := hmcS.mvfderiv_inner_eq (ug a) hτ₁_md hsig_md
    have hleib := spinCov_leibniz_spinClifford P S (hug_cd a) h₂ x (ug a x)
    have hcancel :
        ⟪τ₁ x, spinClifford P x ((leviCivitaConnection 𝓘(ℝ, E) M) (ug a) x (ug a x)) (τ₂ x)⟫_ℝ =
          ⟪spinFluxField P τ₁ τ₂ x, (leviCivitaConnection 𝓘(ℝ, E) M) (ug a) x (ug a x)⟫_ℝ :=
      (inner_spinFluxField P τ₁ τ₂ x _).symm
    have hskew :
        ⟪spinCov P S τ₁ x (ug a x), spinClifford P x (ug a x) (τ₂ x)⟫_ℝ =
          -⟪spinClifford P x (ug a x) (spinCov P S τ₁ x (ug a x)), τ₂ x⟫_ℝ := by
      have h := spinClifford_skew P x (ug a x) (spinCov P S τ₁ x (ug a x)) (τ₂ x)
      linarith
    dsimp only at hm1 hm2
    rw [hleib, inner_add_right, hcancel, hskew] at hm2
    have h12 := hm1.symm.trans hm2
    rw [hub_eq]
    linarith [h12]
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [← inner_sum, ← spinDiracFun_eq_sum P S τ₂ b, ← sum_inner,
    ← spinDiracFun_eq_sum P S τ₁ b]

private theorem exists_isSmoothSpinor_localAffineJet
    {hdim : Module.finrank ℝ E = 4 * (k + 1)}
    {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1)))}
    {hD : IsChiralSpinDiracPair o Dpos Dneg}
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) {x₀ : M} (hx₀ : x₀ ∈ Q.norm.frameSet)
    {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 1 σ) :
    ∃ τ : Π x : M, SpinSpace P x,
      IsSmoothSpinor P ∞ τ ∧ τ x₀ = σ x₀ ∧
      spinDiracFun P S τ x₀ = spinDiracFun P S σ x₀ ∧
      let g : EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinCoordSpace Fpos Fneg :=
        fun u ↦ WithLp.toLp 2 (fun b ↦ ⟪Q.spinFrame b (Q.norm.chartFromV u),
          σ (Q.norm.chartFromV u)⟫_ℝ)
      let gτ : EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinCoordSpace Fpos Fneg :=
        fun u ↦ WithLp.toLp 2 (fun b ↦ ⟪Q.spinFrame b (Q.norm.chartFromV u),
          τ (Q.norm.chartFromV u)⟫_ℝ)
      ∀ᶠ u in 𝓝 (Q.norm.chartToV x₀),
        gτ u = g (Q.norm.chartToV x₀) +
          fderiv ℝ g (Q.norm.chartToV x₀) (u - Q.norm.chartToV x₀) := by
  classical
  let V := EuclideanSpace ℝ (Fin (4 * (k + 1)))
  let W := SpinCoordSpace Fpos Fneg
  let u₀ : V := Q.norm.chartToV x₀
  have hu₀ : u₀ ∈ Q.norm.frameCoord := Q.norm.chartToV_mem_frameCoord hx₀
  let g : V → W := fun u ↦ WithLp.toLp 2 (fun b ↦
    ⟪Q.spinFrame b (Q.norm.chartFromV u), σ (Q.norm.chartFromV u)⟫_ℝ)
  have hg_cd : ContDiffAt ℝ 1 g u₀ :=
    (contDiffOn_spinToFrame_of_isSmoothSpinor Q hσ).contDiffAt
      (Q.norm.isOpen_frameCoord.mem_nhds hu₀)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp Q.norm.isOpen_frameCoord u₀ hu₀
  let bump : ContDiffBump u₀ :=
    { rIn := r / 4, rOut := r / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  have hcb_sub : Metric.closedBall u₀ (r / 2) ⊆ Q.norm.frameCoord :=
    (Metric.closedBall_subset_ball (by linarith)).trans hr_sub
  let K₀ : Set M := Q.norm.chartFromV '' Metric.closedBall u₀ (r / 2)
  have hK₀_cl : IsClosed K₀ :=
    ((isCompact_closedBall u₀ (r / 2)).image_of_continuousOn
      (Q.norm.contMDiffOn_chartFromV_frameCoord.continuousOn.mono hcb_sub)).isClosed
  let p : V → W := fun u ↦ g u₀ + fderiv ℝ g u₀ (u - u₀)
  have hp_cd : ContDiff ℝ ∞ p :=
    contDiff_const.add ((fderiv ℝ g u₀).contDiff.comp (contDiff_id.sub contDiff_const))
  let τ : Π y : M, SpinSpace P y := fun y ↦
    if hy : y ∈ Q.norm.frameSet then
      bump (Q.norm.chartToV y) •
        ∑ b : Fin (Module.finrank ℝ (Fpos × Fneg)), (p (Q.norm.chartToV y) b) • Q.spinFrame b y
    else 0
  have hτ_zero : ∀ y ∉ K₀, τ y = 0 := fun y hy ↦ by
    dsimp only [τ]; split_ifs with hyQ
    · have hnot : Q.norm.chartToV y ∉ Metric.closedBall u₀ (r / 2) := fun hmem ↦
        hy ⟨Q.norm.chartToV y, hmem, Q.norm.chartFromV_chartToV hyQ⟩
      have hb0 : bump (Q.norm.chartToV y) = 0 :=
        bump.zero_of_le_dist (not_le.mp (show ¬ dist (Q.norm.chartToV y) u₀ ≤ r / 2 from hnot)).le
      rw [hb0, zero_smul]
    · rfl
  have hτ_sm : IsSmoothSpinor P ∞ τ := by
    intro y₀
    by_cases hy₀ : y₀ ∈ Q.norm.frameSet
    · have hmd_p : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, W) ∞
          (fun y ↦ bump (Q.norm.chartToV y) • p (Q.norm.chartToV y)) Q.norm.frameSet :=
        (bump.contDiff.smul hp_cd).contMDiff.comp_contMDiffOn Q.norm.contMDiffOn_chartToV
      have hterm : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg)) ∞
          (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y
            (bump (Q.norm.chartToV y) •
              ∑ b, (p (Q.norm.chartToV y) b) • Q.spinFrame b y)) Q.norm.frameSet := by
        refine (bump.contDiff.contMDiff.comp_contMDiffOn Q.norm.contMDiffOn_chartToV).smul_section
          (ContMDiffOn.sum_section fun b _ y hy ↦ ?_)
        let p_b := (EuclideanSpace.proj (𝕜 := ℝ)
          (ι := Fin (Module.finrank ℝ (Fpos × Fneg))) b).toContinuousLinearMap
        have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
            (fun z ↦ p (Q.norm.chartToV z) b) y :=
          (p_b.contDiff.contMDiff.comp hp_cd.contMDiff).contMDiffAt.comp y
            (Q.norm.contMDiffOn_chartToV.contMDiffAt (Q.norm.isOpen_frameSet.mem_nhds hy))
        exact (hc.smul_section ((Q.isLocalFrame_spin.contMDiffOn b).contMDiffAt
          (Q.norm.isOpen_frameSet.mem_nhds hy))).contMDiffWithinAt
      refine (hterm.contMDiffAt (Q.norm.isOpen_frameSet.mem_nhds hy₀)).congr_of_eventuallyEq ?_
      filter_upwards [Q.norm.isOpen_frameSet.mem_nhds hy₀] with y hy
      dsimp only [τ]; simp [hy]
    · have hy₀_not : y₀ ∉ K₀ := fun ⟨u, hu, huy⟩ ↦
        hy₀ (huy ▸ Q.norm.chartFromV_mem_frameSet (hcb_sub hu))
      refine (contMDiffAt_zeroSection _ _).congr_of_eventuallyEq ?_
      filter_upwards [hK₀_cl.isOpen_compl.mem_nhds hy₀_not] with y hy
      rw [hτ_zero y hy]
      rfl
  have hτ_ball : ∀ u ∈ Metric.ball u₀ (r / 4),
      τ (Q.norm.chartFromV u) =
        ∑ b : Fin (Module.finrank ℝ (Fpos × Fneg)), (p u b) •
          Q.spinFrame b (Q.norm.chartFromV u) := fun u hu ↦ by
    have hu_fc : u ∈ Q.norm.frameCoord := hr_sub (Metric.ball_subset_ball (by linarith) hu)
    have hmem : Q.norm.chartFromV u ∈ Q.norm.frameSet := Q.norm.chartFromV_mem_frameSet hu_fc
    have hb1 : bump u = 1 :=
      bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hu)
    dsimp only [τ]
    simp only [hmem, ↓reduceDIte,
      Q.norm.chartToV_chartFromV_of_frameCoord hu_fc, hb1, one_smul]
  let gτ : V → W := fun u ↦ WithLp.toLp 2 (fun b ↦
    ⟪Q.spinFrame b (Q.norm.chartFromV u), τ (Q.norm.chartFromV u)⟫_ℝ)
  have hgτ_ev : ∀ᶠ u in 𝓝 u₀, gτ u = p u := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity : 0 < r / 4))]
      with u hu
    have hu_fc : u ∈ Q.norm.frameCoord := hr_sub (Metric.ball_subset_ball (by linarith) hu)
    have hmem : Q.norm.chartFromV u ∈ Q.norm.frameSet := Q.norm.chartFromV_mem_frameSet hu_fc
    ext b
    change ⟪Q.spinFrame b (Q.norm.chartFromV u), τ (Q.norm.chartFromV u)⟫_ℝ = p u b
    rw [hτ_ball u hu, inner_sum]
    calc ∑ c, ⟪Q.spinFrame b (Q.norm.chartFromV u), p u c • Q.spinFrame c (Q.norm.chartFromV u)⟫_ℝ
        = ∑ c, p u c * ⟪Q.spinFrame b (Q.norm.chartFromV u),
            Q.spinFrame c (Q.norm.chartFromV u)⟫_ℝ := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [real_inner_smul_right]
      _ = ∑ c, (if c = b then p u c else 0) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [← Q.spinBasisAt_apply hmem b, ← Q.spinBasisAt_apply hmem c,
            orthonormal_iff_ite.mp (Q.spinBasisAt hmem).orthonormal b c]
          simp [eq_comm]
      _ = p u b := by simp
  have hτ_x₀ : τ x₀ = σ x₀ := by
    have h1 := hτ_ball u₀ (Metric.mem_ball_self (by positivity))
    rw [Q.norm.chartFromV_chartToV hx₀] at h1
    rw [h1]
    have hp0 : p u₀ = g u₀ := by simp [p]
    rw [hp0]
    have hsum := ((Q.spinBasisAt hx₀).sum_repr' (σ x₀)).symm
    conv_rhs => rw [hsum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Q.spinBasisAt_apply hx₀ b]
    dsimp only [g]
    change (⟪Q.spinFrame b (Q.norm.chartFromV (Q.norm.chartToV x₀)),
      σ (Q.norm.chartFromV (Q.norm.chartToV x₀))⟫_ℝ) • _ = _
    rw [Q.norm.chartFromV_chartToV hx₀]
  have hdir_eq : spinDiracFun P S τ x₀ = spinDiracFun P S σ x₀ := by
    have hgτ_cd : ContDiffAt ℝ 1 gτ u₀ :=
      (hp_cd.contDiffAt.of_le (by simp)).congr_of_eventuallyEq hgτ_ev
    have hp_fd : fderiv ℝ p u₀ = fderiv ℝ g u₀ := by
      have hd : HasFDerivAt p (fderiv ℝ g u₀) u₀ := by
        have h1 := (hasFDerivAt_const (g u₀) u₀).add
          ((fderiv ℝ g u₀).hasFDerivAt.comp u₀ ((hasFDerivAt_id u₀).sub (hasFDerivAt_const u₀ u₀)))
        exact h1.congr_fderiv (by simp)
      exact hd.fderiv
    have hfd_eq : fderiv ℝ gτ u₀ = fderiv ℝ g u₀ := by
      rw [Filter.EventuallyEq.fderiv_eq hgτ_ev, hp_fd]
    have hgτ0 : gτ u₀ = g u₀ := by
      rw [hgτ_ev.self_of_nhds]; simp [p]
    have h1 := spinToFrame_spinDiracFun_eq Q hu₀ hg_cd (spinor_eventuallyEq_coord Q hu₀ σ)
    have h2 := spinToFrame_spinDiracFun_eq Q hu₀ hgτ_cd (spinor_eventuallyEq_coord Q hu₀ τ)
    have hcongr : ∀ (η : Π z : M, SpinSpace P z) {z : M} (hz : z ∈ Q.norm.frameSet), z = x₀ →
        spinToFrame Q hz (spinDiracFun P S η z) =
          spinToFrame Q hx₀ (spinDiracFun P S η x₀) := by
      rintro η _ _ rfl; rfl
    rw [hcongr _ (Q.norm.chartFromV_mem_frameSet hu₀) (Q.norm.chartFromV_chartToV hx₀)] at h1 h2
    rw [hgτ0, hfd_eq, ← h1] at h2
    exact (Q.spinBasisAt hx₀).repr.injective h2
  exact ⟨τ, hτ_sm, hτ_x₀, hdir_eq, hgτ_ev⟩

private theorem divergence_spinFluxField_one
    (hdim : Module.finrank ℝ E = 4 * (k + 1))
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1))))
    {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {σ₁ σ₂ : Π x : M, SpinSpace P x}
    (h₁ : IsSmoothSpinor P 1 σ₁) (h₂ : IsSmoothSpinor P 1 σ₂) (x₀ : M) :
    divergence 𝓘(ℝ, E) (spinFluxField P σ₁ σ₂) x₀ =
      ⟪σ₁ x₀, spinDiracFun P S σ₂ x₀⟫_ℝ - ⟪spinDiracFun P S σ₁ x₀, σ₂ x₀⟫_ℝ := by
  obtain ⟨Q, hQ_center⟩ := exists_spinFramePatch hdim o P S x₀
  have hx₀ : x₀ ∈ Q.norm.frameSet :=
    hQ_center ▸ Q.norm.baseSet_subset_frameSet Q.norm.center_mem_baseSet
  obtain ⟨τ₁, hτ₁_sm, hτ₁_x₀, hτ₁_dir, hτ₁_ev⟩ :=
    exists_isSmoothSpinor_localAffineJet Q hx₀ h₁
  obtain ⟨τ₂, hτ₂_sm, hτ₂_x₀, hτ₂_dir, hτ₂_ev⟩ :=
    exists_isSmoothSpinor_localAffineJet Q hx₀ h₂
  let X := spinFluxField P σ₁ σ₂
  let Y := spinFluxField P τ₁ τ₂
  have hXY_x₀ : X x₀ = Y x₀ := by
    apply ext_inner_right ℝ; intro v
    rw [inner_spinFluxField, inner_spinFluxField, hτ₁_x₀, hτ₂_x₀]
  obtain ⟨ρ, -, hρ_supp⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) x₀).mem_iff.mp
      (Q.norm.isOpen_frameSet.mem_nhds hx₀)
  let ug : Fin (4 * (k + 1)) → Π y : M, TangentSpace 𝓘(ℝ, E) y :=
    fun a y ↦ ρ y • Q.norm.frame a y
  have hug_cd : ∀ a, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (ug a)) := fun a y ↦ by
    by_cases hy : y ∈ Q.norm.frameSet
    · exact (ρ.contMDiff.contMDiffAt.smul_section
        ((Q.norm.isLocalFrame.contMDiffOn a).contMDiffAt (Q.norm.isOpen_frameSet.mem_nhds hy)))
    · have hzero :
          ∀ᶠ z in 𝓝 y, TotalSpace.mk' E (E := fun w ↦ TangentSpace 𝓘(ℝ, E) w) z (ug a z) =
            TotalSpace.mk' E (E := fun w ↦ TangentSpace 𝓘(ℝ, E) w) z 0 := by
        have hnot : y ∉ tsupport (ρ : M → ℝ) := fun h ↦ hy (hρ_supp h)
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with z hz
        simp [ug, image_eq_zero_of_notMem_tsupport hz]
      exact (contMDiffAt_zeroSection _ _).congr_of_eventuallyEq hzero
  let bx := Q.norm.frameBasisAt hx₀
  have hbx_eq : ∀ i, bx i = ug i x₀ := fun i ↦ by
    rw [Q.norm.frameBasisAt_apply hx₀ i]
    have h1 := ρ.eventuallyEq_one.self_of_nhds
    dsimp only [ug]
    rw [h1, Pi.one_apply, one_smul]
  have hmcLC := isMetricCompatible_leviCivitaConnection (I := 𝓘(ℝ, E)) (M := M)
  have hX_md : MDiffAt (T% X) x₀ :=
    ((contMDiff_spinFluxField hdim o P S h₁ h₂) x₀).mdifferentiableAt (by simp)
  have hY_md : MDiffAt (T% Y) x₀ :=
    ((contMDiff_spinFluxField hdim o P S (hτ₁_sm.of_le (by simp))
      (hτ₂_sm.of_le (by simp))) x₀).mdifferentiableAt (by simp)
  let V := EuclideanSpace ℝ (Fin (4 * (k + 1)))
  let W := SpinCoordSpace Fpos Fneg
  let u₀ : V := Q.norm.chartToV x₀
  have hu₀ : u₀ ∈ Q.norm.frameCoord := Q.norm.chartToV_mem_frameCoord hx₀
  let g1 : V → W := fun u ↦ WithLp.toLp 2 (fun b ↦
    ⟪Q.spinFrame b (Q.norm.chartFromV u), σ₁ (Q.norm.chartFromV u)⟫_ℝ)
  let g2 : V → W := fun u ↦ WithLp.toLp 2 (fun b ↦
    ⟪Q.spinFrame b (Q.norm.chartFromV u), σ₂ (Q.norm.chartFromV u)⟫_ℝ)
  let gτ1 : V → W := fun u ↦ WithLp.toLp 2 (fun b ↦
    ⟪Q.spinFrame b (Q.norm.chartFromV u), τ₁ (Q.norm.chartFromV u)⟫_ℝ)
  let gτ2 : V → W := fun u ↦ WithLp.toLp 2 (fun b ↦
    ⟪Q.spinFrame b (Q.norm.chartFromV u), τ₂ (Q.norm.chartFromV u)⟫_ℝ)
  have hg1_cd : ContDiffAt ℝ 1 g1 u₀ :=
    (contDiffOn_spinToFrame_of_isSmoothSpinor Q h₁).contDiffAt
      (Q.norm.isOpen_frameCoord.mem_nhds hu₀)
  have hg2_cd : ContDiffAt ℝ 1 g2 u₀ :=
    (contDiffOn_spinToFrame_of_isSmoothSpinor Q h₂).contDiffAt
      (Q.norm.isOpen_frameCoord.mem_nhds hu₀)
  have hdiv_eq : divergence 𝓘(ℝ, E) X x₀ = divergence 𝓘(ℝ, E) Y x₀ := by
    rw [divergence_eq_sum_inner 𝓘(ℝ, E) X x₀ bx, divergence_eq_sum_inner 𝓘(ℝ, E) Y x₀ bx]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hga_md : MDiffAt (T% (ug i)) x₀ := (hug_cd i x₀).mdifferentiableAt (by simp)
    have hmX := hmcLC.mvfderiv_inner_eq (ug i) hX_md hga_md
    have hmY := hmcLC.mvfderiv_inner_eq (ug i) hY_md hga_md
    let φ : V → ℝ := fun u ↦
      ⟪X (Q.norm.chartFromV u), ug i (Q.norm.chartFromV u)⟫_ℝ -
        ⟪Y (Q.norm.chartFromV u), ug i (Q.norm.chartFromV u)⟫_ℝ
    let c : Fin (Module.finrank ℝ (Fpos × Fneg)) →
        Fin (Module.finrank ℝ (Fpos × Fneg)) → V → ℝ := fun a b u ↦
      ⟪Q.spinFrame a (Q.norm.chartFromV u),
        spinClifford P (Q.norm.chartFromV u) (Q.norm.frame i (Q.norm.chartFromV u))
          (Q.spinFrame b (Q.norm.chartFromV u))⟫_ℝ
    have hc_cd : ∀ a b, ContDiffAt ℝ ∞ (c a b) u₀ := fun a b ↦ by
      have hmet_M : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
          (fun z ↦ ⟪Q.spinFrame a z,
            spinClifford P z (Q.norm.frame i z) (Q.spinFrame b z)⟫_ℝ) Q.norm.frameSet :=
        fun z hz ↦ by
          have hcl := contMDiffAt_spinClifford_apply P
            ((Q.norm.isLocalFrame.contMDiffOn i).contMDiffAt (Q.norm.isOpen_frameSet.mem_nhds hz))
            ((Q.isLocalFrame_spin.contMDiffOn b).contMDiffAt (Q.norm.isOpen_frameSet.mem_nhds hz))
          have hc := (((spinSpaceMetric P).contMDiff z).clm_bundle_apply
            ((Q.isLocalFrame_spin.contMDiffOn a).contMDiffAt
              (Q.norm.isOpen_frameSet.mem_nhds hz))).clm_bundle_apply hcl
          have hc2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
              (fun m ↦ (((spinSpaceMetric P).inner m) (Q.spinFrame a m))
                (spinClifford P m (Q.norm.frame i m) (Q.spinFrame b m))) z := by
            simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
              Bundle.Trivial.trivialization_apply] using hc
          exact hc2.contMDiffWithinAt
      have hcd_on : ContDiffOn ℝ ∞ (c a b) Q.norm.frameCoord := contMDiffOn_iff_contDiffOn.mp
        (hmet_M.comp Q.norm.contMDiffOn_chartFromV_frameCoord
          fun _ hu ↦ Q.norm.chartFromV_mem_frameSet hu)
      exact hcd_on.contDiffAt (Q.norm.isOpen_frameCoord.mem_nhds hu₀)
    have hρ_chart : ∀ᶠ u in 𝓝 u₀, ρ (Q.norm.chartFromV u) = 1 := by
      have hct : ContinuousAt Q.norm.chartFromV u₀ :=
        (Q.norm.contMDiffOn_chartFromV_frameCoord.continuousOn.continuousAt
          (Q.norm.isOpen_frameCoord.mem_nhds hu₀))
      have hnb : {y : M | ρ y = 1} ∈ 𝓝 (Q.norm.chartFromV u₀) := by
        rw [Q.norm.chartFromV_chartToV hx₀]
        exact ρ.eventuallyEq_one
      exact hct.preimage_mem_nhds hnb
    have hφ_ev : ∀ᶠ u in 𝓝 u₀, φ u =
        ∑ a, ∑ b, (g1 u a * g2 u b - gτ1 u a * gτ2 u b) * c a b u := by
      filter_upwards [Q.norm.isOpen_frameCoord.mem_nhds hu₀, hρ_chart] with u hu hρu
      have hx := Q.norm.chartFromV_mem_frameSet hu
      let z := Q.norm.chartFromV u
      have huz : ug i z = Q.norm.frame i z := by
        dsimp only [ug, z]
        rw [show ρ (Q.norm.chartFromV u) = 1 from hρu, one_smul]
      dsimp only [φ]
      rw [huz, inner_spinFluxField, inner_spinFluxField]
      have hexp : ∀ (η₁ η₂ : Π m : M, SpinSpace P m)
          (hη₁ : V → W) (hη₂ : V → W),
          (∀ a, hη₁ u a = ⟪Q.spinFrame a z, η₁ z⟫_ℝ) →
          (∀ b, hη₂ u b = ⟪Q.spinFrame b z, η₂ z⟫_ℝ) →
          ⟪η₁ z, spinClifford P z (Q.norm.frame i z) (η₂ z)⟫_ℝ =
            ∑ a, ∑ b, (hη₁ u a * hη₂ u b) * c a b u := fun η₁ η₂ hη₁ hη₂ ha hb ↦ by
        have r1 := ((Q.spinBasisAt hx).sum_repr' (η₁ z)).symm
        have r2 := ((Q.spinBasisAt hx).sum_repr' (η₂ z)).symm
        conv_lhs => rw [r1, r2]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_sum, inner_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [ContinuousLinearMap.map_smul_of_tower, real_inner_smul_left,
          real_inner_smul_right, Q.spinBasisAt_apply hx a,
          Q.spinBasisAt_apply hx b, ← ha a, ← hb b]
        dsimp only [c]
        ring
      rw [hexp σ₁ σ₂ g1 g2 (fun _ ↦ rfl) (fun _ ↦ rfl),
        hexp τ₁ τ₂ gτ1 gτ2 (fun _ ↦ rfl) (fun _ ↦ rfl), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    have hφ_fd : HasFDerivAt φ (0 : V →L[ℝ] ℝ) u₀ := by
      have h_term (a b : Fin (Module.finrank ℝ (Fpos × Fneg))) :
          HasFDerivAt (fun u ↦ (g1 u a * g2 u b - gτ1 u a * gτ2 u b) * c a b u)
            (0 : V →L[ℝ] ℝ) u₀ := by
        let pa := (EuclideanSpace.proj (𝕜 := ℝ)
          (ι := Fin (Module.finrank ℝ (Fpos × Fneg))) a).toContinuousLinearMap
        let pb := (EuclideanSpace.proj (𝕜 := ℝ)
          (ι := Fin (Module.finrank ℝ (Fpos × Fneg))) b).toContinuousLinearMap
        have hd1 : DifferentiableAt ℝ (fun u ↦ g1 u a) u₀ :=
          (pa.differentiableAt.comp u₀ (hg1_cd.differentiableAt (by norm_num)))
        have hd2 : DifferentiableAt ℝ (fun u ↦ g2 u b) u₀ :=
          (pb.differentiableAt.comp u₀ (hg2_cd.differentiableAt (by norm_num)))
        have hτ1_fd : HasFDerivAt (fun u ↦ gτ1 u a) (fderiv ℝ (fun u ↦ g1 u a) u₀) u₀ := by
          have hcomp := (pa.hasFDerivAt.comp u₀
            ((hasFDerivAt_const (g1 u₀) u₀).add
              ((fderiv ℝ g1 u₀).hasFDerivAt.comp u₀
                ((hasFDerivAt_id u₀).sub (hasFDerivAt_const u₀ u₀)))))
          have heq_p : (fun u ↦ g1 u a) = pa ∘ g1 := rfl
          have hfd_pa : fderiv ℝ (fun u ↦ g1 u a) u₀ =
              pa.comp (fderiv ℝ g1 u₀) := by
            rw [heq_p, fderiv_comp u₀ pa.differentiableAt (hg1_cd.differentiableAt (by norm_num)),
              pa.fderiv]
          rw [hfd_pa]
          refine (hcomp.congr_fderiv (by
            simp [ContinuousLinearMap.comp_id])).congr_of_eventuallyEq ?_
          filter_upwards [hτ₁_ev] with u hu
          exact congrArg pa hu
        have hτ2_fd : HasFDerivAt (fun u ↦ gτ2 u b) (fderiv ℝ (fun u ↦ g2 u b) u₀) u₀ := by
          have hcomp := (pb.hasFDerivAt.comp u₀
            ((hasFDerivAt_const (g2 u₀) u₀).add
              ((fderiv ℝ g2 u₀).hasFDerivAt.comp u₀
                ((hasFDerivAt_id u₀).sub (hasFDerivAt_const u₀ u₀)))))
          have heq_p : (fun u ↦ g2 u b) = pb ∘ g2 := rfl
          have hfd_pb : fderiv ℝ (fun u ↦ g2 u b) u₀ =
              pb.comp (fderiv ℝ g2 u₀) := by
            rw [heq_p, fderiv_comp u₀ pb.differentiableAt (hg2_cd.differentiableAt (by norm_num)),
              pb.fderiv]
          rw [hfd_pb]
          refine (hcomp.congr_fderiv (by
            simp [ContinuousLinearMap.comp_id])).congr_of_eventuallyEq ?_
          filter_upwards [hτ₂_ev] with u hu
          exact congrArg pb hu
        have h10 : gτ1 u₀ a = g1 u₀ a := by
          dsimp only [gτ1, g1, u₀]; rw [Q.norm.chartFromV_chartToV hx₀, hτ₁_x₀]
        have h20 : gτ2 u₀ b = g2 u₀ b := by
          dsimp only [gτ2, g2, u₀]; rw [Q.norm.chartFromV_chartToV hx₀, hτ₂_x₀]
        have hm1 := hd1.hasFDerivAt.mul hd2.hasFDerivAt
        have hm2 := hτ1_fd.mul hτ2_fd
        have hm_sub : HasFDerivAt (fun u ↦ g1 u a * g2 u b - gτ1 u a * gτ2 u b)
            (0 : V →L[ℝ] ℝ) u₀ := by
          have hs := hm1.sub hm2
          rw [h10, h20, sub_self] at hs
          exact hs
        have hder0 : (g1 u₀ a * g2 u₀ b - gτ1 u₀ a * gτ2 u₀ b) •
            fderiv ℝ (c a b) u₀ + c a b u₀ • (0 : V →L[ℝ] ℝ) = 0 := by
          rw [h10, h20, sub_self, zero_smul, smul_zero, add_zero]
        rw [← hder0]
        exact hm_sub.mul ((hc_cd a b).differentiableAt (by simp)).hasFDerivAt
      have hsum_fd : HasFDerivAt
          (fun u ↦ ∑ a, ∑ b, (g1 u a * g2 u b - gτ1 u a * gτ2 u b) * c a b u)
          (0 : V →L[ℝ] ℝ) u₀ := by
        simpa only [Finset.sum_const_zero] using
          HasFDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) ↦
            HasFDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) ↦ h_term a b
      exact hsum_fd.congr_of_eventuallyEq hφ_ev
    have hF_mv : mvfderiv 𝓘(ℝ, E)
        (fun y ↦ ⟪X y, ug i y⟫_ℝ - ⟪Y y, ug i y⟫_ℝ) x₀ = 0 := by
      have hct_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) Q.norm.chartToV x₀ :=
        (Q.norm.contMDiffOn_chartToV.contMDiffAt
          (Q.norm.isOpen_frameSet.mem_nhds hx₀)).mdifferentiableAt (by simp)
      have hcomp := mvfderiv_comp_apply_of_differentiableAt (x := x₀)
        (show DifferentiableAt ℝ φ (Q.norm.chartToV x₀) from hφ_fd.differentiableAt) hct_md
      ext v
      have hcongr : (fun y ↦ ⟪X y, ug i y⟫_ℝ - ⟪Y y, ug i y⟫_ℝ) =ᶠ[𝓝 x₀]
          φ ∘ Q.norm.chartToV := by
        filter_upwards [Q.norm.isOpen_frameSet.mem_nhds hx₀] with y hy
        dsimp only [Function.comp_apply, φ]
        rw [Q.norm.chartFromV_chartToV hy]
      rw [hcongr.mvfderiv_eq, hcomp v, hφ_fd.fderiv]
      simp only [zero_apply]
    have hmX_d : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun y ↦ ⟪X y, ug i y⟫_ℝ) x₀ :=
      MDifferentiableAt.inner_bundle (IB := 𝓘(ℝ, E)) (F := E)
        (E := fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) hX_md hga_md
    have hmY_d : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun y ↦ ⟪Y y, ug i y⟫_ℝ) x₀ :=
      MDifferentiableAt.inner_bundle (IB := 𝓘(ℝ, E)) (F := E)
        (E := fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) hY_md hga_md
    have hmv_eq : mvfderiv 𝓘(ℝ, E) (fun y ↦ ⟪X y, ug i y⟫_ℝ) x₀ (ug i x₀) =
        mvfderiv 𝓘(ℝ, E) (fun y ↦ ⟪Y y, ug i y⟫_ℝ) x₀ (ug i x₀) := by
      have hs := congrArg (fun L : TangentSpace 𝓘(ℝ, E) x₀ →L[ℝ] ℝ ↦ L (ug i x₀))
        ((mvfderiv_fun_sub hmX_d hmY_d).symm.trans hF_mv)
      exact sub_eq_zero.mp hs
    rw [hbx_eq i]
    have hfin := hmv_eq.symm.trans hmX |>.symm.trans hmY
    linarith [hfin, congrArg (fun v ↦ ⟪v, (leviCivitaConnection 𝓘(ℝ, E) M) (ug i) x₀ (ug i x₀)⟫_ℝ)
      hXY_x₀]
  rw [hdiv_eq, divergence_spinFluxField_smooth hdim o P S hτ₁_sm hτ₂_sm x₀,
    hτ₁_x₀, hτ₂_x₀, hτ₁_dir, hτ₂_dir]

/-- `L²` self-adjointness of `spinDiracFun P S` on `C¹` spinor sections. -/
theorem integral_spinInner_spinDiracFun_comm_one
    (hdim : Module.finrank ℝ E = 4 * (k + 1))
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1))))
    {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {σ₁ σ₂ : Π x : M, SpinSpace P x}
    (h₁ : IsSmoothSpinor P 1 σ₁) (h₂ : IsSmoothSpinor P 1 σ₂) :
    ∫ x, ⟪spinDiracFun P S σ₁ x, σ₂ x⟫_ℝ ∂riemannianVolume 𝓘(ℝ, E) M =
      ∫ x, ⟪σ₁ x, spinDiracFun P S σ₂ x⟫_ℝ ∂riemannianVolume 𝓘(ℝ, E) M := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  have hdiv0 : ∫ x, divergence 𝓘(ℝ, E) (spinFluxField P σ₁ σ₂) x ∂riemannianVolume 𝓘(ℝ, E) M =
      0 :=
    integral_divergence_eq_zero (contMDiff_spinFluxField hdim o P S h₁ h₂)
      (HasCompactSupport.of_compactSpace _)
  have hdiv_eq : (fun x ↦ divergence 𝓘(ℝ, E) (spinFluxField P σ₁ σ₂) x) =
      fun x ↦ ⟪σ₁ x, spinDiracFun P S σ₂ x⟫_ℝ - ⟪spinDiracFun P S σ₁ x, σ₂ x⟫_ℝ :=
    funext fun x ↦ divergence_spinFluxField_one hdim o P S h₁ h₂ x
  have hD1 : IsSmoothSpinor P 0 (spinDiracFun P S σ₁) :=
    isSmoothSpinor_spinDiracFun_zero hdim o P S h₁
  have hD2 : IsSmoothSpinor P 0 (spinDiracFun P S σ₂) :=
    isSmoothSpinor_spinDiracFun_zero hdim o P S h₂
  have hc1 : Continuous (fun x ↦ ⟪σ₁ x, spinDiracFun P S σ₂ x⟫_ℝ) :=
    continuous_spinInner P (h₁.of_le (by simp)) hD2
  have hc2 : Continuous (fun x ↦ ⟪spinDiracFun P S σ₁ x, σ₂ x⟫_ℝ) :=
    continuous_spinInner P hD1 (h₂.of_le (by simp))
  have hint1 : Integrable (fun x ↦ ⟪σ₁ x, spinDiracFun P S σ₂ x⟫_ℝ)
      (riemannianVolume 𝓘(ℝ, E) M) :=
    hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun x ↦ ⟪spinDiracFun P S σ₁ x, σ₂ x⟫_ℝ)
      (riemannianVolume 𝓘(ℝ, E) M) :=
    hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hdiv_eq, integral_sub hint1 hint2] at hdiv0
  exact (sub_eq_zero.mp hdiv0).symm

/-- `L²` nonnegativity of `spinLaplacianFun P S` on `C²` spinor sections. -/
theorem integral_spinInner_spinLaplacianFun_self_nonneg_two
    (hdim : Module.finrank ℝ E = 4 * (k + 1))
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1))))
    {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 2 σ) :
    0 ≤ ∫ x, ⟪spinLaplacianFun P S σ x, σ x⟫_ℝ ∂riemannianVolume 𝓘(ℝ, E) M := by
  have hDσ : IsSmoothSpinor P 1 (spinDiracFun P S σ) :=
    isSmoothSpinor_spinDiracFun_one hdim o P S hσ
  have hcomm := integral_spinInner_spinDiracFun_comm_one hdim o P S hDσ (hσ.of_le (by simp))
  have heq : spinLaplacianFun P S σ = spinDiracFun P S (spinDiracFun P S σ) := rfl
  rw [heq, hcomm]
  exact integral_nonneg fun _ ↦ real_inner_self_nonneg

/-- Product rule for the fiberwise real inner product along differentiable paths in
`SpinSpace P x`. -/
theorem hasDerivAt_spinInner {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1)))}
    {hD : IsChiralSpinDiracPair o Dpos Dneg} (P : SpinHermitianPair hD) (x : M)
    {u v : ℝ → SpinSpace P x} {u' v' : SpinSpace P x} {t₀ : ℝ}
    (hu : HasDerivAt u u' t₀) (hv : HasDerivAt v v' t₀) :
    HasDerivAt (fun t ↦ ⟪u t, v t⟫_ℝ) (⟪u', v t₀⟫_ℝ + ⟪u t₀, v'⟫_ℝ) t₀ := by
  have hd := hu.inner ℝ hv
  rw [add_comm] at hd
  exact hd

/-- Auxiliary real-valued MVT: `spinNorm` difference bounded by supremum of `spinNorm (u' s)`. -/
theorem spinNorm_sub_le_of_hasDerivAt
    {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1)))}
    {hD : IsChiralSpinDiracPair o Dpos Dneg} (P : SpinHermitianPair hD) (x : M)
    {u u' : ℝ → SpinSpace P x} {a b B : ℝ} (_hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt u (u' t) t)
    (hbound : ∀ t ∈ Set.Icc a b, spinNorm P x (u' t) ≤ B)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    spinNorm P x (u t - u s) ≤ B * |t - s| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun τ hτ ↦ (hderiv τ hτ).hasDerivWithinAt)
    (fun τ hτ ↦ by rw [← spinNorm_eq_norm P x]; exact hbound τ hτ)
    (convex_Icc a b) hs ht
  simpa only [spinNorm_eq_norm P x, Real.norm_eq_abs] using hmvt

/-- **Energy decay uniqueness**: any `C²` solution `u` to `(∂_t + D_x²) u = 0` on `(0, ∞)` with
uniform compact-interval `spinNorm` bounds on `u` and `D² u` and uniform initial limit
`spinNorm P x (u t x) → 0` as `t → 0⁺` vanishes identically. -/
theorem eq_zero_of_spinHeat_solution
    (hdim : Module.finrank ℝ E = 4 * (k + 1))
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1))))
    {hD : IsChiralSpinDiracPair o Dpos Dneg}
    (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P)
    {u : ℝ → Π x : M, SpinSpace P x}
    (hsm : ∀ {t : ℝ}, 0 < t → IsSmoothSpinor P 2 (u t))
    (hpde : ∀ {t : ℝ}, 0 < t → ∀ x : M,
      HasDerivAt (fun s ↦ u s x) (-spinLaplacianFun P S (u t) x) t)
    (hbd : ∀ {t₁ t₂ : ℝ}, 0 < t₁ → t₁ ≤ t₂ →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc t₁ t₂, ∀ x : M,
        spinNorm P x (u t x) ≤ B ∧
        spinNorm P x (spinLaplacianFun P S (u t) x) ≤ B)
    (hinit : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, ∀ x : M,
      spinNorm P x (u t x) < ε)
    {t : ℝ} (ht : 0 < t) : u t = 0 := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  let μ := riemannianVolume 𝓘(ℝ, E) M
  let Efun : ℝ → ℝ := fun s ↦ ∫ x, ⟪u s x, u s x⟫_ℝ ∂μ
  have hderiv : ∀ s₀ > (0 : ℝ),
      HasDerivAt Efun
        (-2 * ∫ x, ⟪spinLaplacianFun P S (u s₀) x, u s₀ x⟫_ℝ ∂μ) s₀ := fun s₀ hs₀ ↦ by
    obtain ⟨B, hB_nn, hB⟩ := hbd (t₁ := s₀ / 2) (t₂ := 3 * s₀ / 2) (by linarith) (by linarith)
    let F : ℝ → M → ℝ := fun s x ↦ ⟪u s x, u s x⟫_ℝ
    let F' : ℝ → M → ℝ := fun s x ↦ -2 * ⟪spinLaplacianFun P S (u s) x, u s x⟫_ℝ
    have hball_sub : Metric.ball s₀ (s₀ / 2) ⊆ Set.Icc (s₀ / 2) (3 * s₀ / 2) := fun s hs ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      exact ⟨by linarith, by linarith⟩
    have hball_pos : ∀ s ∈ Metric.ball s₀ (s₀ / 2), 0 < s := fun s hs ↦ by
      have h1 := (hball_sub hs).1; linarith
    have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) μ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hs₀))] with s hs
      have h0 : IsSmoothSpinor P 0 (u s) := (hsm (hball_pos s hs)).of_le (by simp)
      exact (continuous_spinInner P h0 h0).aestronglyMeasurable
    have hF_int : Integrable (F s₀) μ := by
      have h0 : IsSmoothSpinor P 0 (u s₀) := (hsm hs₀).of_le (by simp)
      exact (continuous_spinInner P h0 h0).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hF'_meas : AEStronglyMeasurable (F' s₀) μ := by
      have h0 : IsSmoothSpinor P 0 (u s₀) := (hsm hs₀).of_le (by simp)
      have hlap0 : IsSmoothSpinor P 0 (spinLaplacianFun P S (u s₀)) :=
        isSmoothSpinor_spinDiracFun_zero hdim o P S
          (isSmoothSpinor_spinDiracFun_one hdim o P S (hsm hs₀))
      exact (continuous_const.mul (continuous_spinInner P hlap0 h0)).aestronglyMeasurable
    have hbound : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball s₀ (s₀ / 2), ‖F' s x‖ ≤ 2 * B ^ 2 :=
      ae_of_all _ fun x s hs ↦ by
        have hIcc := hball_sub hs
        obtain ⟨hu_bd, hlap_bd⟩ := hB s hIcc x
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hin : |⟪spinLaplacianFun P S (u s) x, u s x⟫_ℝ| ≤
            spinNorm P x (spinLaplacianFun P S (u s) x) * spinNorm P x (u s x) := by
          rw [spinNorm_eq_norm P x, spinNorm_eq_norm P x]
          exact abs_real_inner_le_norm _ _
        calc 2 * |⟪spinLaplacianFun P S (u s) x, u s x⟫_ℝ|
            ≤ 2 * (spinNorm P x (spinLaplacianFun P S (u s) x) * spinNorm P x (u s x)) :=
              mul_le_mul_of_nonneg_left hin (by norm_num)
          _ ≤ 2 * (B * B) := mul_le_mul_of_nonneg_left
              (mul_le_mul hlap_bd hu_bd (spinNorm_nonneg P x _) hB_nn) (by norm_num)
          _ = 2 * B ^ 2 := by ring
    have hpt : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball s₀ (s₀ / 2), HasDerivAt (F · x) (F' s x) s :=
      ae_of_all _ fun x s hs ↦ by
        have hd := hasDerivAt_spinInner P x (hpde (hball_pos s hs) x)
          (hpde (hball_pos s hs) x)
        have heq : ⟪-spinLaplacianFun P S (u s) x, u s x⟫_ℝ +
            ⟪u s x, -spinLaplacianFun P S (u s) x⟫_ℝ = F' s x := by
          dsimp only [F']
          rw [inner_neg_left, inner_neg_right,
            real_inner_comm (u s x) (spinLaplacianFun P S (u s) x)]
          ring
        simpa only [heq] using hd
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hs₀)))
      hF_meas hF_int hF'_meas hbound (integrable_const _) hpt).2
    have hrhs : ∫ x, F' s₀ x ∂μ =
        -2 * ∫ x, ⟪spinLaplacianFun P S (u s₀) x, u s₀ x⟫_ℝ ∂μ :=
      integral_const_mul (-2) _
    simpa only [hrhs] using hmain
  have hanti : AntitoneOn Efun (Set.Ioi (0 : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi (0 : ℝ))
      (f' := fun s₀ ↦ -2 * ∫ x, ⟪spinLaplacianFun P S (u s₀) x, u s₀ x⟫_ℝ ∂μ) ?_ ?_ ?_
    · intro s hs
      exact (hderiv s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ioi] at hs
      exact (hderiv s hs).hasDerivWithinAt
    · intro s hs
      rw [interior_Ioi] at hs
      have hnn := integral_spinInner_spinLaplacianFun_self_nonneg_two hdim o P S (hsm hs)
      linarith
  have hE_nonneg : 0 ≤ Efun t := integral_nonneg fun x ↦ real_inner_self_nonneg
  have hE_zero : Efun t = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) hE_nonneg
    rw [zero_add]
    let vol : ℝ := μ.real Set.univ
    have hvol_nn : 0 ≤ vol := ENNReal.toReal_nonneg
    let η : ℝ := Real.sqrt (ε / (vol + 1))
    have hη_pos : 0 < η := Real.sqrt_pos.mpr (div_pos hε (by linarith))
    obtain ⟨δ, hδ_pos, hδ⟩ := hinit η hη_pos
    let s : ℝ := min (t / 2) (δ / 2)
    have hs_pos : 0 < s := lt_min (half_pos ht) (half_pos hδ_pos)
    have hs_lt_δ : s < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    have hs_le_t : s ≤ t := (min_le_left _ _).trans (by linarith)
    have hE_le : Efun t ≤ Efun s := hanti hs_pos ht hs_le_t
    have hsm_s : IsSmoothSpinor P 0 (u s) := (hsm hs_pos).of_le (by simp)
    have hint_s : Integrable (fun x ↦ ⟪u s x, u s x⟫_ℝ) μ :=
      (continuous_spinInner P hsm_s hsm_s).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpt_le : ∀ x : M, ⟪u s x, u s x⟫_ℝ ≤ η ^ 2 := fun x ↦ by
      rw [← spinNorm_sq P x (u s x)]
      exact pow_le_pow_left₀ (spinNorm_nonneg P x _) (hδ s ⟨hs_pos, hs_lt_δ⟩ x).le 2
    have hEs_le : Efun s ≤ vol * η ^ 2 := by
      calc Efun s ≤ ∫ _, η ^ 2 ∂μ := integral_mono hint_s (integrable_const _) hpt_le
        _ = vol * η ^ 2 := by rw [integral_const, smul_eq_mul]
    have hη_sq : η ^ 2 = ε / (vol + 1) := Real.sq_sqrt (div_nonneg hε.le (by linarith))
    calc Efun t ≤ Efun s := hE_le
      _ ≤ vol * η ^ 2 := hEs_le
      _ = vol * (ε / (vol + 1)) := by rw [hη_sq]
      _ ≤ (vol + 1) * (ε / (vol + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hε.le (by linarith))
      _ = ε := mul_div_cancel₀ _ (by linarith)
  exact eq_zero_of_integral_spinInner_self_eq_zero P ((hsm ht).of_le (by simp)) hE_zero

end SpinHeatProperties

end IndexTheory

end
