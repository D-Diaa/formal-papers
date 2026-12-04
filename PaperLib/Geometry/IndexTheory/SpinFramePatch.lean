/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.FormParametrix
public import PaperLib.Geometry.IndexTheory.SpinKernelOps
public import PaperLib.Geometry.IndexTheory.NormalSynchronousGauge.BundleSmoothness

/-!
# Spin Frame Patches, Finite Covers, and Smoothness Criteria

Builds `SpinFramePatch` and `SpinFrameCover` on closed oriented smooth Riemannian
`4(k + 1)`-manifolds modelled on `𝓘(ℝ, E)` by combining `NormalFramePatch` with a local smooth
orthonormal spinor frame and its jointly `C^∞` radial parallel-transport matrix from
`exists_local_bundleFrame_radialParallel_contDiffOn`.

Also provides `spinFrameKernelCoord`, `spinKernelInFrame`, norm comparisons against
`spinKernelHSNorm`, and the local frame smoothness criterion `isSmoothSpinor_of_forall_frame`.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative Filter Finset MeasureTheory Module Set Topology TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix BigOperators

open TauCeti
open PaperLib (NormalFramePatch exists_normalFramePatch)

namespace IndexTheory

open PaperLib.Geometry.IndexTheory (SpinSpace spinCov isMetricCompatible_spinCov)

/-! ### 1. Shrinking a `NormalFramePatch` -/

section NormalPatchShrink

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

private lemma radialParallelFrame_ball_eq {n : ℕ} {y : M} {r₁ r₀ : ℝ}
    (hr₁ : 0 < r₁) (hle : r₁ ≤ r₀)
    (h₀ : IsNormalDomain 𝓘(ℝ, E) M y (Metric.ball 0 r₀))
    (e_y : OrthonormalBasis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) y))
    {v : TangentSpace 𝓘(ℝ, E) y} (hv₁ : v ∈ Metric.ball 0 r₁) (a : Fin n) :
    let h₁ := h₀.ball (Metric.ball_subset_ball hle) hr₁
    radialParallelFrame h₁ e_y a (riemannianExp 𝓘(ℝ, E) M y v) =
      radialParallelFrame h₀ e_y a (riemannianExp 𝓘(ℝ, E) M y v) := by
  intro h₁
  have hv₀ : v ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) r₀ :=
    Metric.ball_subset_ball hle hv₁
  have hs1 := radialParallelFrame_riemannianExp_smul h₁ e_y hv₁ ⟨zero_le_one, le_rfl⟩ a
  have hs0 := radialParallelFrame_riemannianExp_smul h₀ e_y hv₀ ⟨zero_le_one, le_rfl⟩ a
  rw [IsNormalDomain.radialParallelLinearMap_apply] at hs1 hs0
  let γv : ℝ → M := fun s ↦ riemannianExp 𝓘(ℝ, E) M y (s • v)
  have hγv_md : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γv s :=
    fun s hs ↦ ((contMDiffAt_riemannianExp
      (h₁.subset_expDomain (h₁.smul_mem hv₁ hs.1 hs.2))).comp s
        ((contDiff_id.smul contDiff_const).contMDiff.contMDiffAt)).mdifferentiableAt (by simp)
  let seg₁ : ∀ s ∈ Set.Icc (0 : ℝ) 1, s • v ∈ Metric.ball 0 r₁ :=
    fun s ht ↦ h₁.smul_mem hv₁ ht.1 ht.2
  let seg₀ : ∀ s ∈ Set.Icc (0 : ℝ) 1, s • v ∈ Metric.ball 0 r₀ :=
    fun s ht ↦ h₀.smul_mem hv₀ ht.1 ht.2
  have heq_γ1 :=
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection
      𝓘(ℝ, E)).eq_of_alongCurve_eq_zero
      (s := Set.Icc (0 : ℝ) 1) isPreconnected_Icc hγv_md
      (V := fun s ↦ e_y.normalFrameExpansion (U := Metric.ball 0 r₁) (γv s)
        (h₁.radialParallelCoefficients e_y v zero_le_one seg₁ s (e_y a)))
      (W := fun s ↦ e_y.normalFrameExpansion (U := Metric.ball 0 r₀) (γv s)
        (h₀.radialParallelCoefficients e_y v zero_le_one seg₀ s (e_y a)))
      (fun s hs ↦ h₁.differentiableAt_sectionCoord_normalFrameExpansion e_y v
        (h₁.hasDerivAt_radialParallelCoefficients_apply e_y v zero_le_one seg₁ (e_y a)
          hs).differentiableAt (seg₁ s hs))
      (fun s hs ↦ h₀.differentiableAt_sectionCoord_normalFrameExpansion e_y v
        (h₀.hasDerivAt_radialParallelCoefficients_apply e_y v zero_le_one seg₀ (e_y a)
          hs).differentiableAt (seg₀ s hs))
      (fun s hs ↦ h₁.alongCurve_radialParallel_eq_zero e_y v zero_le_one seg₁ (e_y a) hs)
      (fun s hs ↦ h₀.alongCurve_radialParallel_eq_zero e_y v zero_le_one seg₀ (e_y a) hs)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (by
        rw [← IsNormalDomain.radialParallelLinearMap_apply,
          ← IsNormalDomain.radialParallelLinearMap_apply,
          IsNormalDomain.radialParallelLinearMap_apply_zero,
          IsNormalDomain.radialParallelLinearMap_apply_zero])
  have hpar_eq : ∀ q : M, q = γv 1 →
      radialParallelFrame h₁ e_y a q = radialParallelFrame h₀ e_y a q := by
    rintro _ rfl; exact hs1.trans (heq_γ1.trans hs0.symm)
  exact hpar_eq _ (by simp [γv])

/-- Restrict a `NormalFramePatch` to smaller open neighborhoods `W_f`, `W_b` and smaller uniform
normal radius `r`. -/
def NormalFramePatch.shrink (P : NormalFramePatch hdim o)
    {W_f W_b : Set M} {r : ℝ}
    (hWf_open : IsOpen W_f) (hWf_sub : W_f ⊆ P.frameSet)
    (hWb_open : IsOpen W_b) (hcenter : P.center ∈ W_b)
    (hWb_sub_base : W_b ⊆ P.baseSet) (hWb_sub_Wf : W_b ⊆ W_f)
    (hr_pos : 0 < r) (hr_le : r ≤ P.radius)
    (hexp : ∀ y ∈ W_b, ∀ v ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) r,
      riemannianExp 𝓘(ℝ, E) M y v ∈ W_f) :
    NormalFramePatch hdim o where
  center := P.center
  toV := P.toV
  frameSet := W_f
  isOpen_frameSet := hWf_open
  frameSet_subset_chart := hWf_sub.trans P.frameSet_subset_chart
  frame := P.frame
  isLocalFrame := P.isLocalFrame.mono hWf_sub
  orthonormal := fun x hx ↦ P.orthonormal x (hWf_sub hx)
  posOriented := fun x hx ↦ P.posOriented x (hWf_sub hx)
  baseSet := W_b
  isOpen_baseSet := hWb_open
  center_mem_baseSet := hcenter
  baseSet_subset_frameSet := hWb_sub_Wf
  radius := r
  radius_pos := hr_pos
  normalDomain := fun y hy ↦
    (P.normalDomain y (hWb_sub_base hy)).ball (Metric.ball_subset_ball hr_le) hr_pos
  exp_mapsTo := hexp
  dom := {p : M × M | p.1 ∈ W_b ∧ p.2 ∈ riemannianExp 𝓘(ℝ, E) M p.1 '' Metric.ball 0 r}
  isOpen_dom := by
    have hEq :
        {p : M × M | p.1 ∈ W_b ∧ p.2 ∈ riemannianExp 𝓘(ℝ, E) M p.1 '' Metric.ball 0 r} =
        (P.dom ∩ {p : M × M | ‖P.logMap p‖ < r}) ∩ Prod.fst ⁻¹' W_b := by
      ext ⟨y, x⟩
      constructor
      · rintro ⟨hy, v, hv, hxv⟩
        dsimp only at hy hv hxv
        have hvr : v ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) P.radius :=
          Metric.ball_subset_ball hr_le hv
        refine
          ⟨⟨(P.mem_dom_iff (y, x)).mpr ⟨hWb_sub_base hy, ⟨v, hvr, hxv⟩⟩, ?_⟩, hy⟩
        have hp_eq : (y, riemannianExp 𝓘(ℝ, E) M y v) = (y, x) := Prod.ext rfl hxv
        change ‖P.logMap (y, x)‖ < r
        rw [← hp_eq, P.logMap_eq y (hWb_sub_base hy) v hvr, LinearIsometryEquiv.norm_map]
        simpa [Metric.mem_ball, dist_zero_right] using hv
      · rintro ⟨⟨hp, hnorm⟩, hy⟩
        rcases ((P.mem_dom_iff (y, x)).mp hp).2 with ⟨v, hv, hxv⟩
        refine ⟨hy, v, ?_, hxv⟩
        rw [Metric.mem_ball, dist_zero_right]
        have hp_eq : (y, riemannianExp 𝓘(ℝ, E) M y v) = (y, x) := Prod.ext rfl hxv
        change ‖P.logMap (y, x)‖ < r at hnorm
        rw [← hp_eq, P.logMap_eq y (hWb_sub_base hy) v hv, LinearIsometryEquiv.norm_map] at hnorm
        exact hnorm
    rw [hEq]
    have hlog_cont : ContinuousOn P.logMap P.dom := P.contMDiffOn_logMap.continuousOn
    have hnorm_open : IsOpen (P.dom ∩ {p : M × M | ‖P.logMap p‖ < r}) :=
      hlog_cont.norm.isOpen_inter_preimage P.isOpen_dom isOpen_Iio
    exact hnorm_open.inter (hWb_open.preimage continuous_fst)
  mem_dom_iff := fun _ ↦ Iff.rfl
  logMap := P.logMap
  contMDiffOn_logMap := P.contMDiffOn_logMap.mono fun ⟨y, x⟩ ⟨hy, v, hv, hxv⟩ ↦
    (P.mem_dom_iff (y, x)).mpr ⟨hWb_sub_base hy, v, Metric.ball_subset_ball hr_le hv, hxv⟩
  logMap_eq := fun y hy v hv ↦ by
    have he_eq :
        frameOrthonormalBasis (P.isLocalFrame.mono hWf_sub)
          (fun x hx ↦ P.orthonormal x (hWf_sub hx)) (hWb_sub_Wf hy) =
        frameOrthonormalBasis P.isLocalFrame P.orthonormal
          (P.baseSet_subset_frameSet (hWb_sub_base hy)) :=
      DFunLike.ext _ _ fun a ↦ by simp [frameOrthonormalBasis_apply]
    rw [he_eq]
    exact P.logMap_eq y (hWb_sub_base hy) v (Metric.ball_subset_ball hr_le hv)
  radialMat := P.radialMat
  contDiffOn_radialMat := P.contDiffOn_radialMat.mono <|
    Set.prod_mono
      (Set.image_mono (Set.image_mono hWb_sub_base))
      (Metric.ball_subset_ball hr_le)
  radialMat_eq := fun y hy ξ hξ b a ↦ by
    have he_eq :
        frameOrthonormalBasis (P.isLocalFrame.mono hWf_sub)
          (fun x hx ↦ P.orthonormal x (hWf_sub hx)) (hWb_sub_Wf hy) =
        frameOrthonormalBasis P.isLocalFrame P.orthonormal
          (P.baseSet_subset_frameSet (hWb_sub_base hy)) :=
      DFunLike.ext _ _ fun i ↦ by simp [frameOrthonormalBasis_apply]
    have hξr : ξ ∈ Metric.ball 0 P.radius := Metric.ball_subset_ball hr_le hξ
    have h0 := P.radialMat_eq y (hWb_sub_base hy) ξ hξr b a
    dsimp only at h0 ⊢
    rw [he_eq]
    have hv₁ : (frameOrthonormalBasis P.isLocalFrame P.orthonormal
        (P.baseSet_subset_frameSet (hWb_sub_base hy))).repr.symm ξ ∈ Metric.ball 0 r := by
      rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
      simpa [Metric.mem_ball, dist_zero_right] using hξ
    rw [radialParallelFrame_ball_eq hr_pos hr_le (P.normalDomain y (hWb_sub_base hy)) _ hv₁ a]
    exact h0

end NormalPatchShrink

/-- Model Euclidean space for real spinor coordinates. -/
abbrev SpinCoordSpace (Fpos Fneg : Type*)
    [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos]
    [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] : Type _ :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ (Fpos × Fneg)))

/-! ### 2. `SpinFramePatch`, local frame coordinates, and smoothness criterion -/

section SpinPatchDef

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, E) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * (k + 1)}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1)))}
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
  {hD : IsChiralSpinDiracPair o Dpos Dneg}

/-- A normal coordinate patch equipped with a smooth `ℝ`-orthonormal spinor frame and a jointly
`C^∞` radial parallel-transport matrix on `norm.paramDom`. -/
structure SpinFramePatch (hdim : Module.finrank ℝ E = 4 * (k + 1))
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1))))
    (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P) where
  /-- Underlying Riemannian normal coordinate patch. -/
  norm : NormalFramePatch hdim o
  /-- Smooth local `ℝ`-orthonormal spinor frame on `norm.frameSet`. -/
  spinFrame : Fin (Module.finrank ℝ (Fpos × Fneg)) → (x : M) → SpinSpace P x
  isLocalFrame_spin : IsLocalFrameOn 𝓘(ℝ, E) (Fpos × Fneg) ∞ spinFrame norm.frameSet
  orthonormal_spin : ∀ x ∈ norm.frameSet, Orthonormal ℝ (fun a ↦ spinFrame a x)
  /-- Jointly `C^∞` matrix of `spinParallel P S` in `spinFrame` over `norm.paramDom`. -/
  spinRadialMat :
    EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1))) →
      Matrix (Fin (Module.finrank ℝ (Fpos × Fneg)))
        (Fin (Module.finrank ℝ (Fpos × Fneg))) ℝ
  contDiffOn_spinRadialMat : ∀ b a,
    ContDiffOn ℝ ∞ (fun p ↦ spinRadialMat p b a) norm.paramDom
  spinRadialMat_eq : ∀ y (hy : y ∈ norm.baseSet)
    (ξ : EuclideanSpace ℝ (Fin (4 * (k + 1)))), ξ ∈ Metric.ball 0 norm.radius →
    ∀ b a,
    let v := (norm.frameBasisAt (norm.baseSet_subset_frameSet hy)).repr.symm ξ
    let x := riemannianExp 𝓘(ℝ, E) M y v
    spinRadialMat (norm.chartToV y, ξ) b a =
      ⟪spinFrame b x, spinParallel P S y v (spinFrame a y)⟫_ℝ

namespace SpinFramePatch

variable {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
  (Q : SpinFramePatch hdim o P S)

/-- Pointwise `ℝ`-orthonormal basis of `SpinSpace P x` on `Q.norm.frameSet`. -/
def spinBasisAt {x : M} (hx : x ∈ Q.norm.frameSet) :
    OrthonormalBasis (Fin (Module.finrank ℝ (Fpos × Fneg))) ℝ (SpinSpace P x) :=
  (Q.isLocalFrame_spin.toBasisAt hx).toOrthonormalBasis (by
    have hcoe : (⇑(Q.isLocalFrame_spin.toBasisAt hx) :
        Fin (Module.finrank ℝ (Fpos × Fneg)) → SpinSpace P x) =
        fun a ↦ Q.spinFrame a x :=
      funext (Q.isLocalFrame_spin.toBasisAt_coe hx)
    rw [hcoe]
    exact Q.orthonormal_spin x hx)

theorem spinBasisAt_apply {x : M} (hx : x ∈ Q.norm.frameSet)
    (a : Fin (Module.finrank ℝ (Fpos × Fneg))) :
    Q.spinBasisAt hx a = Q.spinFrame a x := by
  simp [spinBasisAt, Module.Basis.coe_toOrthonormalBasis, IsLocalFrameOn.toBasisAt_coe]

/-- Radial frame cover property on every basepoint and normal ball of `Q`. -/
theorem hasRadialFrameCover {y : M} (hy : y ∈ Q.norm.baseSet)
    {v : TangentSpace 𝓘(ℝ, E) y}
    (hv : v ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) Q.norm.radius) :
    HasRadialFrameCover 𝓘(ℝ, E) (Fpos × Fneg) (SpinSpace P) y v :=
  hasRadialFrameCover_of_subset Q.norm.isOpen_frameSet Q.isLocalFrame_spin Q.orthonormal_spin
    (Q.norm.normalDomain y hy).subset_expDomain
    (fun _ ⟨w, hw, hxw⟩ ↦ hxw ▸ Q.norm.exp_mapsTo y hy w hw) hv

theorem spinParallel_eq_sum {y : M} (hy : y ∈ Q.norm.baseSet)
    {ξ : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hξ : ξ ∈ Metric.ball 0 Q.norm.radius)
    (a : Fin (Module.finrank ℝ (Fpos × Fneg))) :
    let v := (Q.norm.frameBasisAt (Q.norm.baseSet_subset_frameSet hy)).repr.symm ξ
    let x := riemannianExp 𝓘(ℝ, E) M y v
    spinParallel P S y v (Q.spinFrame a y) =
      ∑ b, Q.spinRadialMat (Q.norm.chartToV y, ξ) b a • Q.spinFrame b x := by
  intro v x
  have hx : x ∈ Q.norm.frameSet := by
    rw [show x = Q.norm.expMap (Q.norm.chartToV y, ξ) from
      (Q.norm.expMap_eq_riemannianExp hy ξ).symm]
    exact Q.norm.expMap_mem_frameSet ⟨Q.norm.chartToV_mem_baseCoord hy, hξ⟩
  have hsum := (Q.spinBasisAt hx).sum_repr' (spinParallel P S y v (Q.spinFrame a y))
  rw [← hsum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Q.spinBasisAt_apply hx b]
  exact congrArg (· • Q.spinFrame b x) (Q.spinRadialMat_eq y hy ξ hξ b a).symm

end SpinFramePatch

/-- Linear isometry identifying `SpinSpace P x` with `SpinCoordSpace Fpos Fneg`. -/
def spinToFrame {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) {x : M} (hx : x ∈ Q.norm.frameSet) :
    SpinSpace P x →L[ℝ] SpinCoordSpace Fpos Fneg :=
  (Q.spinBasisAt hx).repr.toContinuousLinearEquiv.toContinuousLinearMap

theorem spinToFrame_def {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) {x : M} (hx : x ∈ Q.norm.frameSet) :
    spinToFrame Q hx =
      (Q.spinBasisAt hx).repr.toContinuousLinearEquiv.toContinuousLinearMap :=
  rfl

@[simp]
theorem spinToFrame_zero {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) {x : M} (hx : x ∈ Q.norm.frameSet) :
    spinToFrame Q hx 0 = 0 :=
  map_zero _

/-- Inverse isometry identifying `SpinCoordSpace Fpos Fneg` with `SpinSpace P x`. -/
def frameToSpin {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) {x : M} (hx : x ∈ Q.norm.frameSet) :
    SpinCoordSpace Fpos Fneg →L[ℝ] SpinSpace P x :=
  (Q.spinBasisAt hx).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem frameToSpin_def {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) {x : M} (hx : x ∈ Q.norm.frameSet) :
    frameToSpin Q hx =
      (Q.spinBasisAt hx).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap :=
  rfl

@[simp]
theorem frameToSpin_zero {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) {x : M} (hx : x ∈ Q.norm.frameSet) :
    frameToSpin Q hx 0 = 0 :=
  map_zero _

/-- Express a fiberwise spin kernel `A : SpinSpace P y →L[ℂ] SpinSpace P x` in the local
orthonormal spinor frames of `Qx` (at `x`) and `Py` (at `y`). -/
def spinFrameKernelCoord {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Qx Py : SpinFramePatch hdim o P S) {x y : M}
    (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet)
    (A : SpinKernelFiber P x y) :
    SpinCoordSpace Fpos Fneg →L[ℝ] SpinCoordSpace Fpos Fneg :=
  (spinToFrame Qx hx).comp ((A.restrictScalars ℝ).comp (frameToSpin Py hy))

theorem spinFrameKernelCoord_def {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Qx Py : SpinFramePatch hdim o P S) {x y : M}
    (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet)
    (A : SpinKernelFiber P x y) :
    spinFrameKernelCoord Qx Py hx hy A =
      (spinToFrame Qx hx).comp ((A.restrictScalars ℝ).comp (frameToSpin Py hy)) :=
  rfl

theorem norm_spinFrameKernelCoord_le_spinKernelHSNorm
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Qx Py : SpinFramePatch hdim o P S) {x y : M}
    (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet)
    (A : SpinKernelFiber P x y) :
    ‖spinFrameKernelCoord Qx Py hx hy A‖ ≤ spinKernelHSNorm P A := by
  refine ContinuousLinearMap.opNorm_le_bound _ (spinKernelHSNorm_nonneg P A) fun v ↦ ?_
  change ‖(Qx.spinBasisAt hx).repr (A ((Py.spinBasisAt hy).repr.symm v))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map, ← spinNorm_eq_norm P x]
  calc spinNorm P x (A ((Py.spinBasisAt hy).repr.symm v))
      ≤ spinKernelHSNorm P A * spinNorm P y ((Py.spinBasisAt hy).repr.symm v) :=
        spinNorm_apply_le P A _
    _ = spinKernelHSNorm P A * ‖v‖ := by
        rw [spinNorm_eq_norm P y, LinearIsometryEquiv.norm_map]

theorem spinKernelHSNorm_le_of_spinFrameKernelCoord
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Qx Py : SpinFramePatch hdim o P S) {x y : M}
    (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet)
    (A : SpinKernelFiber P x y) :
    spinKernelHSNorm P A ≤
      Real.sqrt (Module.finrank ℝ (Fpos × Fneg)) *
        ‖spinFrameKernelCoord Qx Py hx hy A‖ := by
  let d := Module.finrank ℝ (Fpos × Fneg)
  let eY := Py.spinBasisAt hy
  let T := spinFrameKernelCoord Qx Py hx hy A
  have hsq : spinKernelHSNorm P A ^ 2 ≤ (Real.sqrt d * ‖T‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), spinKernelHSNorm_sq,
      spinKernelHSInner_eq_sum P eY]
    calc ∑ a : Fin d, ⟪A (eY a), A (eY a)⟫_ℝ
        = ∑ a : Fin d, ‖T (EuclideanSpace.single a 1)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [real_inner_self_eq_norm_sq]
          change _ = ‖(Qx.spinBasisAt hx).repr
              (A (eY.repr.symm (EuclideanSpace.single a (1 : ℝ))))‖ ^ 2
          rw [LinearIsometryEquiv.norm_map]
          have hrep : eY.repr.symm (EuclideanSpace.single a (1 : ℝ)) = eY a := by
            apply eY.repr.injective
            rw [LinearIsometryEquiv.apply_symm_apply]
            ext b
            rw [eY.repr_apply_apply, orthonormal_iff_ite.mp eY.orthonormal b a]
            simp [EuclideanSpace.single, eq_comm]
          rw [hrep]
      _ ≤ ∑ _a : Fin d, ‖T‖ ^ 2 := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have hle := T.le_opNorm (EuclideanSpace.single a (1 : ℝ))
          have h1 : ‖EuclideanSpace.single a (1 : ℝ)‖ ≤ 1 := by
            have hrep' : eY.repr (eY a) = EuclideanSpace.single a (1 : ℝ) := by
              ext b
              rw [eY.repr_apply_apply, orthonormal_iff_ite.mp eY.orthonormal b a]
              simp [EuclideanSpace.single]
            rw [← hrep', LinearIsometryEquiv.norm_map]
            exact (eY.orthonormal.1 a).le
          have h2 : ‖T (EuclideanSpace.single a (1 : ℝ))‖ ≤ ‖T‖ :=
            hle.trans (mul_le_of_le_one_right (norm_nonneg T) h1)
          have hnn := norm_nonneg (T (EuclideanSpace.single a (1 : ℝ)))
          have hnt := norm_nonneg T
          exact sq_le_sq' (by linarith) h2
      _ = (d : ℝ) * ‖T‖ ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Express a spinor kernel `A` in chart coordinates `u ∈ Qx.norm.frameCoord` and
`y ∈ Py.norm.frameSet`. -/
def spinKernelInFrame {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Qx Py : SpinFramePatch hdim o P S)
    (A : (x y : M) → SpinKernelFiber P x y)
    (u : EuclideanSpace ℝ (Fin (4 * (k + 1)))) (y : M) :
    SpinCoordSpace Fpos Fneg →L[ℝ] SpinCoordSpace Fpos Fneg :=
  @dite _ (u ∈ Qx.norm.frameCoord ∧ y ∈ Py.norm.frameSet) (Classical.propDecidable _)
    (fun h ↦ spinFrameKernelCoord Qx Py (Qx.norm.chartFromV_mem_frameSet h.1) h.2
      (A (Qx.norm.chartFromV u) y))
    (fun _ ↦ 0)

theorem spinKernelInFrame_of_mem {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Qx Py : SpinFramePatch hdim o P S)
    (A : (x y : M) → SpinKernelFiber P x y)
    {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))} {y : M}
    (hu : u ∈ Qx.norm.frameCoord) (hy : y ∈ Py.norm.frameSet) :
    spinKernelInFrame Qx Py A u y =
      spinFrameKernelCoord Qx Py (Qx.norm.chartFromV_mem_frameSet hu) hy
        (A (Qx.norm.chartFromV u) y) := by
  classical
  unfold spinKernelInFrame
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hu, hy⟩)

theorem spinKernelInFrame_of_not_mem {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P}
    (Qx Py : SpinFramePatch hdim o P S)
    (A : (x y : M) → SpinKernelFiber P x y)
    {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))} {y : M}
    (h : ¬ (u ∈ Qx.norm.frameCoord ∧ y ∈ Py.norm.frameSet)) :
    spinKernelInFrame Qx Py A u y = 0 := by
  simp [spinKernelInFrame, h]

/-- Local frame smoothness criterion for sections of `SpinSpace P`: if around every `x₀ : M`
there exists a `SpinFramePatch` `Q` with `x₀ ∈ Q.norm.frameSet` on which all frame coordinates
`x ↦ ⟪Q.spinFrame a x, σ x⟫_ℝ` are `C^n` at `x₀`, then `IsSmoothSpinor P n σ`. -/
theorem isSmoothSpinor_of_forall_frame {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} {n : WithTop ℕ∞} (hn : n ≤ ∞)
    {σ : Π x : M, SpinSpace P x}
    (hloc : ∀ x₀ : M, ∃ Q : SpinFramePatch hdim o P S, x₀ ∈ Q.norm.frameSet ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, SpinCoordSpace Fpos Fneg) n
        (fun x ↦ WithLp.toLp 2 (fun a ↦ ⟪Q.spinFrame a x, σ x⟫_ℝ)) x₀) :
    IsSmoothSpinor P n σ := by
  intro x₀
  obtain ⟨Q, hx₀, hcoord⟩ := hloc x₀
  have hfr : Q.norm.frameSet ∈ 𝓝 x₀ := Q.norm.isOpen_frameSet.mem_nhds hx₀
  have hcoord_a : ∀ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) n (fun x ↦ ⟪Q.spinFrame a x, σ x⟫_ℝ) x₀ :=
    fun a ↦
      ((EuclideanSpace.proj (𝕜 := ℝ)
        (ι := Fin (Module.finrank ℝ (Fpos × Fneg))) a).contDiff.contMDiff.contMDiffAt).comp
        x₀ hcoord
  have hsum : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg)) n
      (fun x ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) x
        (∑ a, ⟪Q.spinFrame a x, σ x⟫_ℝ • Q.spinFrame a x)) x₀ := by
    refine ContMDiffAt.sum_section fun a _ ↦ ?_
    have hfr_a : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg)) n
        (fun x ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) x (Q.spinFrame a x)) x₀ :=
      ((Q.isLocalFrame_spin.contMDiffOn a).contMDiffAt hfr).of_le hn
    exact (hcoord_a a).smul_section hfr_a
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hfr] with x hx
  congr 1
  simpa only [SpinFramePatch.spinBasisAt_apply] using
    ((Q.spinBasisAt hx).sum_repr' (σ x)).symm

end SpinPatchDef

/-! ### 3. Existence of `SpinFramePatch` and `SpinFrameCover` -/

section Existence

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, E) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * (k + 1)}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1)))}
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
  {hD : IsChiralSpinDiracPair o Dpos Dneg}

/-- Every point `y₀ : M` has a `SpinFramePatch` centered at `y₀`. -/
theorem exists_spinFramePatch (hdim : Module.finrank ℝ E = 4 * (k + 1))
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1))))
    (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P) (y₀ : M) :
    ∃ Q : SpinFramePatch hdim o P S, Q.norm.center = y₀ := by
  let _ : S.covPos.ContMDiffCovariantDerivative ∞ := S.contMDiffPos
  let _ : S.covNeg.ContMDiffCovariantDerivative ∞ := S.contMDiffNeg
  obtain ⟨P₀, hP₀_center⟩ := exists_normalFramePatch (by omega) hdim o y₀
  obtain ⟨toV_U, W_M, W_V, W₀, e_fr, u_fr, r₀, U_mat,
    hW_M_open, hW_V_open, hW₀_open, hy₀_W₀, hW₀_M, hW₀_V, hW₀_src,
    he_frame, he_orth, hu_frame, hu_orth, hr₀_pos, hW₀_norm, hU_open,
    hU_mat_cd, hU_eq⟩ :=
    exists_local_bundleFrame_radialParallel_contDiffOn
      (I := 𝓘(ℝ, E)) (M := M) (F := Fpos × Fneg) (V := SpinSpace P)
      (spinCov P S) (isMetricCompatible_spinCov P S) y₀
  let W_f : Set M := P₀.frameSet ∩ (W_M ∩ W_V)
  have hWf_open : IsOpen W_f := P₀.isOpen_frameSet.inter (hW_M_open.inter hW_V_open)
  have hWf_sub : W_f ⊆ P₀.frameSet := inter_subset_left
  have hy₀_Wf : y₀ ∈ W_f := by
    refine ⟨?_, hW₀_M hy₀_W₀, hW₀_V hy₀_W₀⟩
    rw [← hP₀_center]
    exact P₀.baseSet_subset_frameSet P₀.center_mem_baseSet
  have hcent_baseCoord : P₀.chartToV y₀ ∈ P₀.baseCoord := by
    rw [← hP₀_center]
    exact P₀.chartToV_mem_baseCoord P₀.center_mem_baseSet
  have hcent_param :
      (P₀.chartToV y₀, (0 : EuclideanSpace ℝ (Fin (4 * (k + 1))))) ∈ P₀.paramDom :=
    ⟨hcent_baseCoord, Metric.mem_ball_self P₀.radius_pos⟩
  have hexp_cont : ContinuousAt P₀.expMap (P₀.chartToV y₀, 0) :=
    P₀.contMDiffOn_expMap.continuousOn.continuousAt (P₀.isOpen_paramDom.mem_nhds hcent_param)
  have hexp_at0 : P₀.expMap (P₀.chartToV y₀, 0) = y₀ := by
    have hy₀_base : y₀ ∈ P₀.baseSet := hP₀_center ▸ P₀.center_mem_baseSet
    rw [P₀.expMap_eq_riemannianExp hy₀_base 0, map_zero, riemannianExp_zero]
  have hnhds :
      P₀.expMap ⁻¹' W_f ∈
        𝓝 (P₀.chartToV y₀, (0 : EuclideanSpace ℝ (Fin (4 * (k + 1))))) :=
    hexp_cont.preimage_mem_nhds (hWf_open.mem_nhds (hexp_at0.symm ▸ hy₀_Wf))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  obtain ⟨U₁, hU₁, U₂, hU₂, hU_prod⟩ := hnhds
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hU₁
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hU₂
  let r := min (min P₀.radius r₀) r₂
  have hr_pos : 0 < r := lt_min (lt_min P₀.radius_pos hr₀_pos) hr₂_pos
  have hr_le_P₀ : r ≤ P₀.radius := (min_le_left _ _).trans (min_le_left _ _)
  have hr_le_r₀ : r ≤ r₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hr_le_r₂ : r ≤ r₂ := min_le_right _ _
  let W_pre : Set M := P₀.baseSet ∩ W₀ ∩ W_f
  have hWpre_open : IsOpen W_pre :=
    (P₀.isOpen_baseSet.inter hW₀_open).inter hWf_open
  have hchart_cont : ContinuousOn P₀.chartToV W_pre :=
    P₀.contMDiffOn_chartToV.continuousOn.mono
      (inter_subset_left.trans (inter_subset_left.trans P₀.baseSet_subset_frameSet))
  let W_b : Set M := W_pre ∩ P₀.chartToV ⁻¹' Metric.ball (P₀.chartToV y₀) δ
  have hWb_open : IsOpen W_b := hchart_cont.isOpen_inter_preimage hWpre_open Metric.isOpen_ball
  have hy₀_Wb : y₀ ∈ W_b := by
    refine ⟨⟨⟨?_, hy₀_W₀⟩, hy₀_Wf⟩, Metric.mem_ball_self hδ_pos⟩
    rw [← hP₀_center]; exact P₀.center_mem_baseSet
  have hWb_sub_base : W_b ⊆ P₀.baseSet :=
    inter_subset_left.trans (inter_subset_left.trans inter_subset_left)
  have hWb_sub_W₀ : W_b ⊆ W₀ :=
    inter_subset_left.trans (inter_subset_left.trans inter_subset_right)
  have hWb_sub_Wf : W_b ⊆ W_f :=
    inter_subset_left.trans inter_subset_right
  have hexp_Wf : ∀ y ∈ W_b, ∀ v ∈ Metric.ball (0 : TangentSpace 𝓘(ℝ, E) y) r,
      riemannianExp 𝓘(ℝ, E) M y v ∈ W_f := by
    intro y hy v hv
    let ξ := (P₀.frameBasisAt (P₀.baseSet_subset_frameSet (hWb_sub_base hy))).repr v
    have hξ₂ : ξ ∈ Metric.ball 0 r₂ := by
      rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
      rw [Metric.mem_ball, dist_zero_right] at hv
      exact hv.trans_le hr_le_r₂
    have hexp_eq : riemannianExp 𝓘(ℝ, E) M y v = P₀.expMap (P₀.chartToV y, ξ) := by
      rw [P₀.expMap_eq_riemannianExp (hWb_sub_base hy), LinearIsometryEquiv.symm_apply_apply]
    rw [hexp_eq]
    exact hU_prod ⟨hδ_sub hy.2, hr₂_sub hξ₂⟩
  let normP := NormalFramePatch.shrink P₀ hWf_open hWf_sub hWb_open (hP₀_center.symm ▸ hy₀_Wb)
    hWb_sub_base hWb_sub_Wf hr_pos hr_le_P₀ hexp_Wf
  have hnormP_center : normP.center = y₀ := hP₀_center
  let n := Module.finrank ℝ E
  let d := Module.finrank ℝ (Fpos × Fneg)
  let eqvE : Fin n ≃ Fin (4 * (k + 1)) := finCongr hdim
  let Vn := EuclideanSpace ℝ (Fin n)
  let V4 := EuclideanSpace ℝ (Fin (4 * (k + 1)))
  let uToU : V4 → Vn := fun u ↦ toV_U (extChartAt 𝓘(ℝ, E) y₀ (normP.chartFromV u))
  let tangMat : V4 → Fin n → Fin (4 * (k + 1)) → ℝ := fun u j i ↦
    ⟪e_fr j (normP.chartFromV u), normP.frame i (normP.chartFromV u)⟫_ℝ
  let xiToU : V4 × V4 → Vn := fun p ↦
    WithLp.toLp 2 (fun j ↦ ∑ i : Fin (4 * (k + 1)), tangMat p.1 j i * p.2 i)
  let spinRadialMat : V4 × V4 → Matrix (Fin d) (Fin d) ℝ :=
    fun p ↦ U_mat (uToU p.1, xiToU p)
  have huToU_cd : ContDiffOn ℝ ∞ uToU normP.baseCoord := by
    have hmap : normP.baseCoord ⊆ normP.chartFromV ⁻¹' (chartAt E y₀).source := by
      intro u hu
      exact (extChartAt_source (I := 𝓘(ℝ, E)) y₀) ▸
        hW₀_src (hWb_sub_W₀ (normP.chartFromV_mem_baseSet hu))
    have hext : ContMDiffOn 𝓘(ℝ, V4) 𝓘(ℝ, E) ∞
        (fun u ↦ extChartAt 𝓘(ℝ, E) y₀ (normP.chartFromV u)) normP.baseCoord :=
      (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := y₀)).comp
        normP.contMDiffOn_chartFromV hmap
    exact (contMDiffOn_iff_contDiffOn.mp
      (toV_U.contDiff.contMDiff.comp_contMDiffOn hext))
  have htangMat_cd : ∀ j i, ContDiffOn ℝ ∞ (fun u ↦ tangMat u j i) normP.baseCoord :=
    fun j i ↦ by
    have he_cd : ContMDiffOn 𝓘(ℝ, V4) 𝓘(ℝ, E).tangent ∞
        (fun u ↦ TotalSpace.mk' E (normP.chartFromV u) (e_fr j (normP.chartFromV u)))
        normP.baseCoord :=
      (he_frame.contMDiffOn j).comp normP.contMDiffOn_chartFromV
        (fun u hu ↦ hW₀_M (hWb_sub_W₀ (normP.chartFromV_mem_baseSet hu)))
    have hf_cd : ContMDiffOn 𝓘(ℝ, V4) 𝓘(ℝ, E).tangent ∞
        (fun u ↦ TotalSpace.mk' E (normP.chartFromV u) (normP.frame i (normP.chartFromV u)))
        normP.baseCoord :=
      (normP.isLocalFrame.contMDiffOn i).comp normP.contMDiffOn_chartFromV
        (fun u hu ↦ normP.baseSet_subset_frameSet (normP.chartFromV_mem_baseSet hu))
    exact contMDiffOn_iff_contDiffOn.mp (ContMDiffOn.inner_bundle he_cd hf_cd)
  have hxiToU_cd : ContDiffOn ℝ ∞ xiToU normP.paramDom := by
    have hcoord : ContDiffOn ℝ ∞
        (fun p : V4 × V4 ↦ fun j : Fin n ↦ ∑ i : Fin (4 * (k + 1)), tangMat p.1 j i * p.2 i)
        normP.paramDom := by
      refine contDiffOn_pi.mpr fun j ↦ ContDiffOn.sum fun i _ ↦ ?_
      exact ((htangMat_cd j i).comp contDiffOn_fst fun _ (hp : _ ∈ normP.paramDom) ↦ hp.1).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (4 * (k + 1))) i).contDiff.comp
          contDiff_snd).contDiffOn)
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp_contDiffOn hcoord
  have hmaps_U : MapsTo (fun p : V4 × V4 ↦ (uToU p.1, xiToU p)) normP.paramDom
      ((toV_U '' (extChartAt 𝓘(ℝ, E) y₀ '' W₀)) ×ˢ Metric.ball 0 r₀) := by
    rintro ⟨u, ξ⟩ hmem
    obtain ⟨hu, hξ⟩ := hmem
    have hy : normP.chartFromV u ∈ W_b := normP.chartFromV_mem_baseSet hu
    have hyW₀ : normP.chartFromV u ∈ W₀ := hWb_sub_W₀ hy
    have hyW_M : normP.chartFromV u ∈ W_M := hW₀_M hyW₀
    refine ⟨⟨_, ⟨_, hyW₀, rfl⟩, rfl⟩, ?_⟩
    let y := normP.chartFromV u
    let b_e := localFrameBasis he_frame he_orth hyW_M
    let b_P := normP.frameBasisAt (normP.baseSet_subset_frameSet hy)
    let v : TangentSpace 𝓘(ℝ, E) y := b_P.repr.symm ξ
    have hv_eq : b_e.repr v = xiToU (u, ξ) := by
      ext j
      rw [b_e.repr_apply_apply, localFrameBasis_apply]
      dsimp only [v]
      rw [normP.repr_symm_eq_sum (normP.baseSet_subset_frameSet hy) ξ, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right, mul_comm]
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only
    rw [← hv_eq, LinearIsometryEquiv.norm_map]
    dsimp only [v]
    rw [LinearIsometryEquiv.norm_map]
    rw [Metric.mem_ball, dist_zero_right] at hξ
    exact hξ.trans_le hr_le_r₀
  have hspinRadialMat_cd : ∀ b a,
      ContDiffOn ℝ ∞ (fun p ↦ spinRadialMat p b a) normP.paramDom := fun b a ↦
    (hU_mat_cd b a).comp
      (huToU_cd.comp contDiffOn_fst (fun _ (hp : _ ∈ normP.paramDom) ↦ hp.1) |>.prodMk
        hxiToU_cd)
      hmaps_U
  have hspinRadialMat_eq : ∀ y (hy : y ∈ normP.baseSet) (ξ : V4),
      ξ ∈ Metric.ball 0 normP.radius → ∀ b a,
      let v := (normP.frameBasisAt (normP.baseSet_subset_frameSet hy)).repr.symm ξ
      let x := riemannianExp 𝓘(ℝ, E) M y v
      spinRadialMat (normP.chartToV y, ξ) b a =
        ⟪u_fr b x, spinParallel P S y v (u_fr a y)⟫_ℝ := by
    intro y hy ξ hξ b a
    have hyW₀ : y ∈ W₀ := hWb_sub_W₀ hy
    have hyW_M : y ∈ W_M := hW₀_M hyW₀
    let e_q := localFrameBasis he_frame he_orth hyW_M
    have he_q : ∀ j : Fin n, e_q j = e_fr j y := fun j ↦ localFrameBasis_apply _ _ _ j
    have hy_chart : normP.chartFromV (normP.chartToV y) = y :=
      normP.chartFromV_chartToV (normP.baseSet_subset_frameSet hy)
    let v := (normP.frameBasisAt (normP.baseSet_subset_frameSet hy)).repr.symm ξ
    have hv_repr : e_q.repr v = xiToU (normP.chartToV y, ξ) := by
      ext j
      rw [e_q.repr_apply_apply, he_q j]
      dsimp only [v]
      rw [normP.repr_symm_eq_sum (normP.baseSet_subset_frameSet hy) ξ, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right, mul_comm]
      dsimp only [tangMat]
      rw [hy_chart]
    have hξU_mem : xiToU (normP.chartToV y, ξ) ∈ Metric.ball (0 : Vn) r₀ := by
      rw [Metric.mem_ball, dist_zero_right, ← hv_repr, LinearIsometryEquiv.norm_map]
      dsimp only [v]
      rw [LinearIsometryEquiv.norm_map]
      rw [Metric.mem_ball, dist_zero_right] at hξ
      exact hξ.trans_le hr_le_r₀
    have hv_sum :
        ∑ j : Fin n, (xiToU (normP.chartToV y, ξ)) j • e_q j = v := by
      rw [← hv_repr]
      simpa only [e_q.repr_apply_apply] using e_q.sum_repr' v
    have hu_eq_uToU : toV_U (extChartAt 𝓘(ℝ, E) y₀ y) = uToU (normP.chartToV y) := by
      dsimp only [uToU]; rw [hy_chart]
    have hU := hU_eq y hyW₀ e_q he_q (xiToU (normP.chartToV y, ξ)) hξU_mem b a
    rw [hu_eq_uToU] at hU
    change spinRadialMat (normP.chartToV y, ξ) b a = _
    dsimp only [spinRadialMat]
    have h_inner_base : ∀ (w₁ w₂ : TangentSpace 𝓘(ℝ, E) y), w₁ = w₂ →
        ⟪u_fr b (riemannianExp 𝓘(ℝ, E) M y w₁),
          (radialParallelBundle (spinCov P S) (isMetricCompatible_spinCov P S) y w₁)
            (u_fr a y)⟫_ℝ =
        ⟪u_fr b (riemannianExp 𝓘(ℝ, E) M y w₂),
          (radialParallelBundle (spinCov P S) (isMetricCompatible_spinCov P S) y w₂)
            (u_fr a y)⟫_ℝ := by
      rintro _ _ rfl; rfl
    exact hU.trans (h_inner_base _ _ hv_sum)
  refine ⟨{
    norm := normP
    spinFrame := u_fr
    isLocalFrame_spin := hu_frame.mono (inter_subset_right.trans inter_subset_right)
    orthonormal_spin := fun x hx ↦ hu_orth x hx.2.2
    spinRadialMat := spinRadialMat
    contDiffOn_spinRadialMat := hspinRadialMat_cd
    spinRadialMat_eq := hspinRadialMat_eq
  }, hnormP_center⟩

/-- A finite cover of `M` by `SpinFramePatch`es with a smooth partition of unity and radial
cutoffs. -/
structure SpinFrameCover (hdim : Module.finrank ℝ E = 4 * (k + 1))
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1))))
    (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P) where
  /-- Number of frame patches in the finite cover. -/
  numPatches : ℕ
  /-- Indexed family of spin normal frame patches covering `M`. -/
  patch : Fin numPatches → SpinFramePatch hdim o P S
  /-- Smooth partition of unity subordinate to the frame patches. -/
  pou : SmoothPartitionOfUnity (Fin numPatches) 𝓘(ℝ, E) M Set.univ
  subordinate : pou.IsSubordinate fun i ↦ (patch i).norm.baseSet
  /-- Smooth radial bump cutoff on each patch's normal ball. -/
  cutoff : ∀ _i : Fin numPatches, ContDiffBump (0 : EuclideanSpace ℝ (Fin (4 * (k + 1))))
  cutoff_rIn : ∀ i, (cutoff i).rIn = (patch i).norm.radius / 3
  cutoff_rOut : ∀ i, (cutoff i).rOut = 2 * (patch i).norm.radius / 3

namespace SpinFrameCover

variable {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
  (C : SpinFrameCover hdim o P S)

/-- Underlying `NormalFrameCover` sharing the exact `numPatches`, `pou`, `cutoff`, and
`norm` patches. -/
def normCover : NormalFrameCover hdim o where
  numPatches := C.numPatches
  patch := fun i ↦ (C.patch i).norm
  pou := C.pou
  subordinate := C.subordinate
  cutoff := C.cutoff
  cutoff_rIn := C.cutoff_rIn
  cutoff_rOut := C.cutoff_rOut

@[simp]
theorem normCover_numPatches : C.normCover.numPatches = C.numPatches :=
  rfl

@[simp]
theorem normCover_patch (i : Fin C.numPatches) : C.normCover.patch i = (C.patch i).norm :=
  rfl

@[simp]
theorem normCover_pou : C.normCover.pou = C.pou :=
  rfl

@[simp]
theorem normCover_cutoff (i : Fin C.numPatches) : C.normCover.cutoff i = C.cutoff i :=
  rfl

end SpinFrameCover

/-- Every closed oriented smooth Riemannian `4(k+1)`-manifold admits a `SpinFrameCover`. -/
theorem exists_spinFrameCover (hdim : Module.finrank ℝ E = 4 * (k + 1))
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1))))
    (P : SpinHermitianPair hD) (S : SpinCliffordConnection hD P) :
    Nonempty (SpinFrameCover hdim o P S) := by
  choose Q hQ_center using fun x : M ↦ exists_spinFramePatch hdim o P S x
  have hcov : (Set.univ : Set M) ⊆ ⋃ x : M, (Q x).norm.baseSet := fun x _ ↦ by
    have hx : (Q x).norm.center ∈ (Q x).norm.baseSet := (Q x).norm.center_mem_baseSet
    rw [hQ_center x] at hx
    exact Set.mem_iUnion.mpr ⟨x, hx⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (Q x).norm.baseSet)
    (fun x ↦ (Q x).norm.isOpen_baseSet) hcov
  let e : s ≃ Fin s.card := s.equivFin
  let patch : Fin s.card → SpinFramePatch hdim o P S := fun i ↦ Q (e.symm i).1
  have hcov' : (Set.univ : Set M) ⊆ ⋃ i : Fin s.card, (patch i).norm.baseSet := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs hx)
    refine Set.mem_iUnion.mpr ⟨e ⟨y, hy⟩, ?_⟩
    simpa [patch] using hxy
  obtain ⟨pou, hsub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (ι := Fin s.card)
    (I := 𝓘(ℝ, E)) (M := M) isClosed_univ (fun i ↦ (patch i).norm.baseSet)
    (fun i ↦ (patch i).norm.isOpen_baseSet) hcov'
  let cutoff : ∀ _i : Fin s.card, ContDiffBump (0 : EuclideanSpace ℝ (Fin (4 * (k + 1)))) :=
    fun i ↦ ⟨(patch i).norm.radius / 3, 2 * (patch i).norm.radius / 3,
      by linarith [(patch i).norm.radius_pos], by linarith [(patch i).norm.radius_pos]⟩
  exact ⟨⟨s.card, patch, pou, hsub, cutoff, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

end Existence

end IndexTheory

end
