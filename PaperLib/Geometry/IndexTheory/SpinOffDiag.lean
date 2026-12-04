/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinBounds
public import PaperLib.Geometry.IndexTheory.ParametrixOffDiag

/-!
# Off-Diagonal Spin Parametrix Bounds and Uniform `L¹` Bounds

Proves off-diagonal `C^m` `O(t^p)` derivative bounds for `spinParametrixTerm`, continuity helpers
for spinor sections and kernels, and uniform `L¹` bounds for
`spinKernelHSNorm P (spinParametrix C N t x z)`.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators Nat

open TauCeti IndexTheory

namespace PaperLib.Geometry.IndexTheory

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

/-! ### 1. Spinor frame coordinate helpers -/

section SpinFrameHelpers

/-- Squared Hilbert–Schmidt norm of a spin kernel expressed as the sum of squared column norms of
its local orthonormal frame coordinate matrix `spinFrameKernelCoord`. -/
theorem spinKernelHSNorm_sq_eq_sum_spinFrameKernelCoord
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Qx Py : SpinFramePatch hdim o P S) {x y : M}
    (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet)
    (A : SpinKernelFiber P x y) :
    spinKernelHSNorm P A ^ 2 =
      ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
        ‖spinFrameKernelCoord Qx Py hx hy A (EuclideanSpace.single a (1 : ℝ))‖ ^ 2 := by
  let eY := Py.spinBasisAt hy
  rw [spinKernelHSNorm_sq, spinKernelHSInner_eq_sum P eY]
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

/-- Frame coordinates of `A s` equal the frame matrix `spinFrameKernelCoord Qx Py hx hy A`
applied to the frame coordinates of `s`. -/
theorem spinFrameKernelCoord_comp_apply
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Qx Py : SpinFramePatch hdim o P S) {x y : M}
    (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet)
    (A : SpinKernelFiber P x y) (s : SpinSpace P y) :
    spinToFrame Qx hx (A s) = spinFrameKernelCoord Qx Py hx hy A (spinToFrame Py hy s) := by
  change (Qx.spinBasisAt hx).repr (A s) =
    (Qx.spinBasisAt hx).repr (A ((Py.spinBasisAt hy).repr.symm ((Py.spinBasisAt hy).repr s)))
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- Explicit `L²`-tuple formula for `spinToFrame Q hx s` in terms of real inner products with
`Q.spinFrame`. -/
theorem spinToFrame_eq_toLp
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) {x : M} (hx : x ∈ Q.norm.frameSet) (s : SpinSpace P x) :
    spinToFrame Q hx s = WithLp.toLp 2 (fun a ↦ ⟪Q.spinFrame a x, s⟫_ℝ) := by
  ext a
  change (Q.spinBasisAt hx).repr s a = ⟪Q.spinFrame a x, s⟫_ℝ
  rw [OrthonormalBasis.repr_apply_apply, Q.spinBasisAt_apply hx a]

/-- Left inverse identity `frameToSpin Q hx (spinToFrame Q hx s) = s`. -/
theorem frameToSpin_spinToFrame
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) {x : M} (hx : x ∈ Q.norm.frameSet) (s : SpinSpace P x) :
    frameToSpin Q hx (spinToFrame Q hx s) = s :=
  (Q.spinBasisAt hx).repr.symm_apply_apply s

/-- Right inverse identity `spinToFrame Q hx (frameToSpin Q hx v) = v`. -/
theorem spinToFrame_frameToSpin
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) {x : M} (hx : x ∈ Q.norm.frameSet)
    (v : SpinCoordSpace Fpos Fneg) :
    spinToFrame Q hx (frameToSpin Q hx v) = v :=
  (Q.spinBasisAt hx).repr.apply_symm_apply v

/-- The Hilbert–Schmidt norm of `spinFrameToKernel Qx Py hx hy F` is bounded by
`√(finrank ℝ (Fpos × Fneg)) * ‖F‖` for any real coordinate endomorphism `F`. -/
theorem spinKernelHSNorm_spinFrameToKernel_le
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Qx Py : SpinFramePatch hdim o P S) {x y : M}
    (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet)
    (F : SpinEndCoord Fpos Fneg) :
    spinKernelHSNorm P (spinFrameToKernel Qx Py hx hy F) ≤
      Real.sqrt (Module.finrank ℝ (Fpos × Fneg)) * ‖F‖ := by
  have hnorm : ‖spinFrameKernelCoord Qx Py hx hy (spinFrameToKernel Qx Py hx hy F)‖ ≤ ‖F‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F) fun v ↦ ?_
    let G : SpinSpace P y →L[ℝ] SpinSpace P x :=
      (frameToSpin Qx hx).comp (F.comp (spinToFrame Py hy))
    have hG : ∀ w : SpinSpace P y, ‖G w‖ ≤ ‖F‖ * ‖w‖ := fun w ↦ by
      change ‖(Qx.spinBasisAt hx).repr.symm (F ((Py.spinBasisAt hy).repr w))‖ ≤ ‖F‖ * ‖w‖
      rw [LinearIsometryEquiv.norm_map]
      calc ‖F ((Py.spinBasisAt hy).repr w)‖
          ≤ ‖F‖ * ‖(Py.spinBasisAt hy).repr w‖ := F.le_opNorm _
        _ = ‖F‖ * ‖w‖ := by rw [LinearIsometryEquiv.norm_map]
    let s : SpinSpace P y := frameToSpin Py hy v
    have hs : ‖s‖ = ‖v‖ := by
      change ‖(Py.spinBasisAt hy).repr.symm v‖ = ‖v‖
      rw [LinearIsometryEquiv.norm_map]
    have hval : ‖spinFrameKernelCoord Qx Py hx hy (spinFrameToKernel Qx Py hx hy F) v‖ =
        ‖(2⁻¹ : ℝ) • (G s - Complex.I • G (Complex.I • s))‖ := by
      rw [spinFrameKernelCoord_def]
      change ‖(Qx.spinBasisAt hx).repr (spinFrameToKernel Qx Py hx hy F s)‖ = _
      rw [LinearIsometryEquiv.norm_map, spinFrameToKernel_def]
      exact congrArg norm (PaperLib.LinearMap.linearPartComplex_apply G.toLinearMap s)
    rw [hval, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
    have hI : ‖Complex.I • G (Complex.I • s)‖ ≤ ‖F‖ * ‖v‖ := by
      rw [spinSpace_norm_smul_complex P x, Complex.norm_I, one_mul]
      calc ‖G (Complex.I • s)‖ ≤ ‖F‖ * ‖Complex.I • s‖ := hG _
        _ = ‖F‖ * ‖v‖ := by rw [spinSpace_norm_smul_complex P y, Complex.norm_I, one_mul, hs]
    calc (2⁻¹ : ℝ) * ‖G s - Complex.I • G (Complex.I • s)‖
        ≤ (2⁻¹ : ℝ) * (‖G s‖ + ‖Complex.I • G (Complex.I • s)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ (2⁻¹ : ℝ) * (‖F‖ * ‖v‖ + ‖F‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (add_le_add ((hG s).trans_eq (by rw [hs])) hI) (by positivity)
      _ = ‖F‖ * ‖v‖ := by ring
  exact (spinKernelHSNorm_le_of_spinFrameKernelCoord Qx Py hx hy _).trans
    (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))

/-- Local frame coordinates of a `C^0` spinor section `σ` are continuous on `Q.norm.frameSet`. -/
theorem continuousOn_spinToFrame_of_isSmoothSpinor
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 0 σ) :
    ContinuousOn (fun y ↦ WithLp.toLp 2 (fun a ↦ ⟪Q.spinFrame a y, σ y⟫_ℝ))
      Q.norm.frameSet := by
  refine (PiLp.continuous_toLp 2
      (fun _ : Fin (Module.finrank ℝ (Fpos × Fneg)) ↦ ℝ)).comp_continuousOn
    (continuousOn_pi.mpr fun a ↦ ?_)
  have h1 : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg)) 0
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y (Q.spinFrame a y))
      Q.norm.frameSet :=
    (Q.isLocalFrame_spin.contMDiffOn a).of_le (by simp)
  have h2 : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg)) 0
      (fun y ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) y (σ y))
      Q.norm.frameSet :=
    hσ.contMDiffOn
  exact (ContMDiffOn.inner_bundle (IB := 𝓘(ℝ, E)) (F := Fpos × Fneg)
    (E := SpinSpace P) (b := id) h1 h2).continuousOn

private theorem localSpinParametrixFrameEnd_mem_dom_coord
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches) (N : ℕ)
    {t : ℝ} (ht : 0 < t) {x y : M} (h : (y, x) ∈ (C.patch i).norm.dom) :
    ∃ A : SpinKernelFiber P x y,
      localSpinParametrixFrameEnd C i N t ((C.patch i).norm.chartToV y,
          (C.patch i).norm.logMap (y, x)) =
        spinFrameKernelCoord (C.patch i) (C.patch i)
          ((C.patch i).norm.snd_mem_frameSet_of_mem_dom h)
          ((C.patch i).norm.baseSet_subset_frameSet
            (((C.patch i).norm.mem_dom_iff (y, x)).mp h).1) A := by
  let Q := C.patch i
  have hy : y ∈ Q.norm.baseSet := ((Q.norm.mem_dom_iff (y, x)).mp h).1
  rcases ((Q.norm.mem_dom_iff (y, x)).mp h).2 with ⟨v, hv, hxv⟩
  change riemannianExp 𝓘(ℝ, E) M y v = x at hxv
  let e_y := Q.norm.frameBasisAt (Q.norm.baseSet_subset_frameSet hy)
  let ξ := e_y.repr v
  have hξ : ξ ∈ Metric.ball 0 Q.norm.radius := by
    rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
    simpa [Metric.mem_ball, dist_zero_right] using hv
  have hlog : Q.norm.logMap (y, x) = ξ := by
    rw [← hxv, Q.norm.logMap_eq y hy v hv, frameOrthonormalBasis_eq_frameBasisAt Q.norm]
  have hpt : riemannianExp 𝓘(ℝ, E) M y (e_y.repr.symm ξ) = x := by
    rw [LinearIsometryEquiv.symm_apply_apply, hxv]
  have hcast : ∀ {z₁ z₂ : M} (_hz : z₁ = z₂)
      (hz₁ : z₁ ∈ Q.norm.frameSet) (hz₂ : z₂ ∈ Q.norm.frameSet)
      (B₁ : SpinKernelFiber P z₁ y),
      localSpinParametrixFrameEnd C i N t (Q.norm.chartToV y, ξ) =
        spinFrameKernelCoord Q Q hz₁ (Q.norm.baseSet_subset_frameSet hy) B₁ →
      ∃ B₂ : SpinKernelFiber P z₂ y,
        localSpinParametrixFrameEnd C i N t (Q.norm.chartToV y, ξ) =
          spinFrameKernelCoord Q Q hz₂ (Q.norm.baseSet_subset_frameSet hy) B₂ := by
    rintro _ _ rfl _ _ B₁ hB₁
    exact ⟨B₁, hB₁⟩
  rw [hlog]
  exact hcast hpt _ _ _ (localSpinParametrixFrameEnd_eq_coord C i N ht hy hξ)

end SpinFrameHelpers

/-! ### 2. Off-diagonal `C^m` `O(t^p)` bounds and continuity helpers -/

section OffDiagAndContinuity

/-- **Off-diagonal `C^m` `O(t^p)` bound for a single spin parametrix term**:
if `Kx ⊆ Qx.norm.frameCoord` is compact and `Kz ⊆ M` is closed and disjoint from
`Qx.norm.chartFromV '' Kx`, then all `u`-derivatives up to order `m` of
`spinKernelInFrame Qx Py (spinParametrixTerm C i N t) · z` are bounded by `B * t ^ p`
uniformly for `t ∈ (0, T]`, `z ∈ Kz ∩ Py.norm.frameSet`, and `u ∈ Kx`. -/
theorem exists_bound_iteratedFDeriv_spinParametrixTerm_offDiag
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches) (N m p : ℕ) {T : ℝ} (hT : 0 < T)
    (Qx Py : SpinFramePatch hdim o P S)
    {Kx : Set (EuclideanSpace ℝ (Fin (4 * (k + 1))))} (hKx : IsCompact Kx)
    (hKx_sub : Kx ⊆ Qx.norm.frameCoord)
    {Kz : Set M} (hKz : IsClosed Kz)
    (hdisj : Disjoint (Qx.norm.chartFromV '' Kx) Kz) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioc 0 T, ∀ z ∈ Kz, z ∈ Py.norm.frameSet → ∀ u ∈ Kx, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j
        (fun u' ↦ spinKernelInFrame Qx Py (spinParametrixTerm C i N t) u' z) u‖ ≤
        B * t ^ p := by
  classical
  let V := EuclideanSpace ℝ (Fin (4 * (k + 1)))
  let Q := C.patch i
  let χ := C.cutoff i
  let KzP : Set M := Kz ∩ tsupport (C.pou i)
  have hKzP_comp : IsCompact KzP := (hKz.inter (isClosed_tsupport _)).isCompact
  have hKzP_sub : KzP ⊆ Q.norm.baseSet := fun _ hz ↦ C.normCover.tsupport_subset_baseSet i hz.2
  let Kv : Set V := Q.norm.chartToV '' KzP
  have hKv_comp : IsCompact Kv :=
    hKzP_comp.image_of_continuousOn
      (Q.norm.contMDiffOn_chartToV.continuousOn.mono
        (hKzP_sub.trans Q.norm.baseSet_subset_frameSet))
  let O : Set (V × V) :=
    {p : V × V | p.1 ∈ Qx.norm.frameCoord ∧ p.2 ∈ Q.norm.baseCoord ∧
      (Q.norm.chartFromV p.2, Qx.norm.chartFromV p.1) ∈ Q.norm.dom}
  have hO_open : IsOpen O := by
    have h1 : IsOpen (Qx.norm.frameCoord ×ˢ Q.norm.baseCoord) :=
      Qx.norm.isOpen_frameCoord.prod Q.norm.isOpen_baseCoord
    have hcont : ContinuousOn (fun p : V × V ↦ (Q.norm.chartFromV p.2, Qx.norm.chartFromV p.1))
        (Qx.norm.frameCoord ×ˢ Q.norm.baseCoord) :=
      (Q.norm.contMDiffOn_chartFromV.continuousOn.comp continuousOn_snd
        fun _ (hp : _ ∈ Qx.norm.frameCoord ×ˢ Q.norm.baseCoord) ↦ hp.2).prodMk
        (Qx.norm.contMDiffOn_chartFromV_frameCoord.continuousOn.comp continuousOn_fst
          fun _ (hp : _ ∈ Qx.norm.frameCoord ×ˢ Q.norm.baseCoord) ↦ hp.1)
    have hEq : O = (Qx.norm.frameCoord ×ˢ Q.norm.baseCoord) ∩
        (fun p : V × V ↦ (Q.norm.chartFromV p.2, Qx.norm.chartFromV p.1)) ⁻¹' Q.norm.dom := by
      ext p; simp [O, Set.mem_prod, and_assoc]
    rw [hEq]
    exact hcont.isOpen_inter_preimage h1 Q.norm.isOpen_dom
  let K_supp : Set (V × V) :=
    {p ∈ Kx ×ˢ Kv | (Qx.norm.chartFromV p.1, Q.norm.chartFromV p.2) ∈ C.normCover.paramSupport i}
  have hK_supp_sub_O : K_supp ⊆ O := fun p hp ↦ by
    rcases hp.1.2 with ⟨z, hz, hz_eq⟩
    have hz_base : z ∈ Q.norm.baseSet := hKzP_sub hz
    have hdom : (Q.norm.chartFromV p.2, Qx.norm.chartFromV p.1) ∈ Q.norm.dom :=
      C.normCover.paramSupport_subset_swap_dom i hp.2
    exact ⟨hKx_sub hp.1.1, hz_eq ▸ Q.norm.chartToV_mem_baseCoord hz_base, hdom⟩
  have hK_supp_comp : IsCompact K_supp := by
    have hcont : ContinuousOn (fun p : V × V ↦ (Qx.norm.chartFromV p.1, Q.norm.chartFromV p.2))
        (Kx ×ˢ Kv) :=
      (Qx.norm.contMDiffOn_chartFromV_frameCoord.continuousOn.comp continuousOn_fst
        fun _ (hp : _ ∈ Kx ×ˢ Kv) ↦ hKx_sub hp.1).prodMk
        (Q.norm.contMDiffOn_chartFromV.continuousOn.comp continuousOn_snd
          fun _ (hp : _ ∈ Kx ×ˢ Kv) ↦ by
            rcases hp.2 with ⟨z, hz, hz_eq⟩
            exact hz_eq ▸ Q.norm.chartToV_mem_baseCoord (hKzP_sub hz))
    have hcl : IsClosed K_supp :=
      hcont.preimage_isClosed_of_isClosed (hKx.prod hKv_comp).isClosed
        (C.normCover.isClosed_paramSupport i)
    exact (hKx.prod hKv_comp).of_isClosed_subset hcl fun _ hp ↦ hp.1
  let ψ : V × V → V := fun p ↦ Q.norm.logMap (Q.norm.chartFromV p.2, Qx.norm.chartFromV p.1)
  have hψ_cd : ContDiffOn ℝ ∞ ψ O := by
    rw [← contMDiffOn_iff_contDiffOn]
    refine Q.norm.contMDiffOn_logMap.comp ?_ fun _ (hp : _ ∈ O) ↦ hp.2.2
    exact (Q.norm.contMDiffOn_chartFromV.comp contDiff_snd.contMDiff.contMDiffOn
      fun _ (hp : _ ∈ O) ↦ hp.2.1).prodMk
      (Qx.norm.contMDiffOn_chartFromV_frameCoord.comp contDiff_fst.contMDiff.contMDiffOn
        fun _ (hp : _ ∈ O) ↦ hp.1)
  obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ > 0, ∀ p ∈ K_supp, δ ≤ ‖ψ p‖ := by
    by_cases hne : K_supp.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := hK_supp_comp.exists_isMinOn hne
        (hψ_cd.continuousOn.norm.mono hK_supp_sub_O)
      have hpos : 0 < ‖ψ p₀‖ := by
        refine norm_pos_iff.mpr fun h0 ↦ ?_
        have heq : Qx.norm.chartFromV p₀.1 = Q.norm.chartFromV p₀.2 :=
          (Q.norm.logMap_eq_zero_iff (hK_supp_sub_O hp₀).2.2).mp h0
        rcases hp₀.1.2 with ⟨z, hz, hzEq⟩
        have hz_eq : Q.norm.chartFromV p₀.2 = z := by
          rw [← hzEq]
          exact Q.norm.chartFromV_chartToV (Q.norm.baseSet_subset_frameSet (hKzP_sub hz))
        exact Set.disjoint_left.mp hdisj ⟨p₀.1, hp₀.1.1, heq.trans hz_eq⟩ hz.1
      exact ⟨‖ψ p₀‖, hpos, fun p hp ↦ hmin hp⟩
    · exact ⟨1, one_pos, fun p hp ↦ False.elim (hne ⟨p, hp⟩)⟩
  have hpair_maps : MapsTo (fun p : V × V ↦ (p.2, ψ p)) O Q.norm.paramDom := fun p hp ↦ by
    rcases ((Q.norm.mem_dom_iff _).mp hp.2.2).2 with ⟨w, hw, hxw⟩
    change riemannianExp 𝓘(ℝ, E) M (Q.norm.chartFromV p.2) w = Qx.norm.chartFromV p.1 at hxw
    refine ⟨hp.2.1, ?_⟩
    dsimp only [ψ]
    rw [← hxw, Q.norm.logMap_eq _ (Q.norm.chartFromV_mem_baseSet hp.2.1) w hw,
      Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
    simpa [Metric.mem_ball, dist_zero_right] using hw
  have hpair_cd : ContDiffOn ℝ ∞ (fun p : V × V ↦ (p.2, ψ p)) O :=
    contDiffOn_snd.prodMk hψ_cd
  have hjac_inv_cd : ContDiffOn ℝ ∞
      (fun p : V × V ↦ (Real.sqrt (Q.norm.jacobianCoord (p.2, ψ p)))⁻¹) O := by
    have hj : ContDiffOn ℝ ∞
        (fun p : V × V ↦ Real.sqrt (Q.norm.jacobianCoord (p.2, ψ p))) O :=
      fun p hp ↦ (Real.contDiffAt_sqrt
        (Q.norm.jacobianCoord_pos (hpair_maps hp)).ne').comp_contDiffWithinAt
        p ((Q.norm.contDiffOn_jacobianCoord.comp hpair_cd hpair_maps) p hp)
    exact hj.inv fun p hp ↦ (Real.sqrt_pos.mpr (Q.norm.jacobianCoord_pos (hpair_maps hp))).ne'
  have hQxQ_cd : ContDiffOn ℝ ∞ (fun p : V × V ↦
      spinMatToCLM (fun b a ↦ ⟪Qx.spinFrame b (Qx.norm.chartFromV p.1),
        Q.spinFrame a (Qx.norm.chartFromV p.1)⟫_ℝ)) O :=
    contDiffOn_spinMatToCLM fun b a ↦
      ((contDiff_apply ℝ (fun _ ↦ ℝ) a).comp
        (contDiff_apply ℝ (fun _ ↦ Fin _ → ℝ) b)).comp_contDiffOn
        ((contDiffOn_spinFrameInnerMatrix Qx Q).comp contDiffOn_fst
          fun p (hp : p ∈ O) ↦ ⟨hp.1, Q.norm.snd_mem_frameSet_of_mem_dom hp.2.2⟩)
  have hrad_cd : ContDiffOn ℝ ∞
      (fun p : V × V ↦ spinMatToCLM (Q.spinRadialMat (p.2, ψ p))) O :=
    (contDiffOn_spinMatToCLM Q.contDiffOn_spinRadialMat).comp hpair_cd hpair_maps
  let G : Fin (N + 1) → V × V → SpinEndCoord Fpos Fneg :=
    fun r p ↦ (Real.sqrt (Q.norm.jacobianCoord (p.2, ψ p)))⁻¹ •
      ((spinMatToCLM (fun b a ↦ ⟪Qx.spinFrame b (Qx.norm.chartFromV p.1),
          Q.spinFrame a (Qx.norm.chartFromV p.1)⟫_ℝ)).comp
        ((spinMatToCLM (Q.spinRadialMat (p.2, ψ p))).comp
          (χ (ψ p) • Q.spinTransportCoeffCoord r.1 (p.2, ψ p))))
  have hG_cd : ∀ r : Fin (N + 1), ContDiffOn ℝ ∞ (G r) O := fun r ↦
    hjac_inv_cd.smul (hQxQ_cd.clm_comp (hrad_cd.clm_comp
      ((χ.contDiff.comp_contDiffOn hψ_cd).smul
        ((Q.contDiffOn_spinTransportCoeffCoord r.1).comp hpair_cd hpair_maps))))
  let w : ℝ → ℝ := fun t ↦ ((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹
  have hw_nn : ∀ t, 0 ≤ w t := fun t ↦ by
    dsimp only [w]
    exact inv_nonneg.mpr (by rw [show 2 * (k + 1) = 2 * (k + 1) from rfl, pow_mul]; positivity)
  let wp : ℝ → ℝ := fun t ↦ w t * (max t 0)⁻¹ ^ p
  have hwp_nn : ∀ t, 0 ≤ wp t := fun t ↦
    mul_nonneg (hw_nn t) (pow_nonneg (inv_nonneg.mpr (le_max_right t 0)) p)
  have hgauss_ann : ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ t u v, (t, u, v) ∈ Set.Ioc 0 T ×ˢ K_supp → 0 < t →
      ∀ l ≤ m, wp t * ‖iteratedFDeriv ℝ l (scaledGaussian (4 * (k + 1)) t) (ψ (u, v))‖ ≤
        Cg * t ^ 2 := by
    choose C_l hCl_nn hCl_le using fun l : Fin (m + 1) ↦
      inv_pow_mul_norm_iteratedFDeriv_scaledGaussian_annulus_le (4 * (k + 1)) l.1
        (2 * (k + 1) + p) hδ_pos
    let Cmax : ℝ := ((4 * Real.pi) ^ (2 * (k + 1)))⁻¹ * ∑ l : Fin (m + 1), C_l l
    refine ⟨Cmax, by
      have : 0 ≤ ∑ l : Fin (m + 1), C_l l := Finset.sum_nonneg fun l _ ↦ hCl_nn l
      positivity, fun t u v hS ht l hl ↦ ?_⟩
    have hwp_eq : wp t = ((4 * Real.pi) ^ (2 * (k + 1)))⁻¹ * (t⁻¹) ^ (2 * (k + 1) + p) := by
      dsimp only [wp, w]
      rw [max_eq_left ht.le, mul_pow (4 * Real.pi) t, mul_inv, ← inv_pow t, mul_assoc, ← pow_add]
    rw [hwp_eq, mul_assoc]
    have h1 := hCl_le ⟨l, Nat.lt_succ_of_le hl⟩ ht (ψ (u, v)) (hδ_le (u, v) hS.2)
    have h2 : C_l ⟨l, Nat.lt_succ_of_le hl⟩ ≤ ∑ r : Fin (m + 1), C_l r :=
      Finset.single_le_sum (f := C_l) (fun r _ ↦ hCl_nn r) (Finset.mem_univ _)
    calc ((4 * Real.pi) ^ (2 * (k + 1)))⁻¹ *
            ((t⁻¹) ^ (2 * (k + 1) + p) *
              ‖iteratedFDeriv ℝ l (scaledGaussian (4 * (k + 1)) t) (ψ (u, v))‖)
        ≤ ((4 * Real.pi) ^ (2 * (k + 1)))⁻¹ * (C_l ⟨l, Nat.lt_succ_of_le hl⟩ * t ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ((4 * Real.pi) ^ (2 * (k + 1)))⁻¹ * ((∑ r : Fin (m + 1), C_l r) * t ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (sq_nonneg t)) (by positivity)
      _ = Cmax * t ^ 2 := by dsimp only [Cmax]; ring
  choose B_r hBr_nn hBr_le using fun r : Fin (N + 1) ↦
    norm_iteratedFDeriv_smul_scaledGaussian_comp_le hO_open hK_supp_comp hK_supp_sub_O
      hψ_cd (hG_cd r) m hwp_nn hgauss_ann
  obtain ⟨Corth, hCorth_nn, hCorth_le⟩ :=
    opNorm_spinMatToCLM_le_of_entry_le_one (Module.finrank ℝ (Fpos × Fneg))
  let Btot : ℝ := Corth * T ^ 2 * ∑ r : Fin (N + 1), T ^ r.1 * B_r r
  have hBtot_nn : 0 ≤ Btot :=
    mul_nonneg (mul_nonneg hCorth_nn (sq_nonneg T))
      (Finset.sum_nonneg fun r _ ↦ mul_nonneg (pow_nonneg hT.le _) (hBr_nn r))
  refine ⟨Btot, hBtot_nn, fun t ht z hzKz hzPy u huKx j hj ↦ ?_⟩
  by_cases hsupp : (Qx.norm.chartFromV u, z) ∈ C.normCover.paramSupport i
  · have hz_tsupp : z ∈ tsupport (C.pou i) :=
      C.normCover.snd_mem_tsupport_of_mem_paramSupport i hsupp
    have hz_base : z ∈ Q.norm.baseSet := C.normCover.tsupport_subset_baseSet i hz_tsupp
    let v : V := Q.norm.chartToV z
    have hv_eq : Q.norm.chartFromV v = z :=
      Q.norm.chartFromV_chartToV (Q.norm.baseSet_subset_frameSet hz_base)
    have hpK : (u, v) ∈ K_supp := ⟨⟨huKx, ⟨z, ⟨hzKz, hz_tsupp⟩, rfl⟩⟩, by rwa [hv_eq]⟩
    have hpO : (u, v) ∈ O := hK_supp_sub_O hpK
    let Uv : Set V := {u' | (u', v) ∈ O}
    have hUv : IsOpen Uv := hO_open.preimage (continuous_id.prodMk continuous_const)
    have huUv : u ∈ Uv := hpO
    let Ry : SpinEndCoord Fpos Fneg →L[ℝ] SpinEndCoord Fpos Fneg :=
      ContinuousLinearMap.compL ℝ (SpinCoordSpace Fpos Fneg) (SpinCoordSpace Fpos Fneg)
        (SpinCoordSpace Fpos Fneg) |>.flip
          (spinMatToCLM (fun b a ↦ ⟪Q.spinFrame b z, Py.spinFrame a z⟫_ℝ))
    have hRy_norm : ‖Ry‖ ≤ Corth := by
      refine ContinuousLinearMap.opNorm_le_bound _ hCorth_nn fun L ↦ ?_
      have horth : ∀ b a, |⟪Q.spinFrame b z, Py.spinFrame a z⟫_ℝ| ≤ 1 := fun b a ↦ by
        calc |⟪Q.spinFrame b z, Py.spinFrame a z⟫_ℝ|
            ≤ ‖Q.spinFrame b z‖ * ‖Py.spinFrame a z‖ := abs_real_inner_le_norm _ _
          _ = 1 * 1 := by
              rw [(Q.orthonormal_spin z (Q.norm.baseSet_subset_frameSet hz_base)).1 b,
                (Py.orthonormal_spin z hzPy).1 a]
          _ = 1 := one_mul 1
      calc ‖Ry L‖
          = ‖L.comp (spinMatToCLM (fun b a ↦ ⟪Q.spinFrame b z, Py.spinFrame a z⟫_ℝ))‖ := rfl
        _ ≤ ‖L‖ * ‖spinMatToCLM (fun b a ↦ ⟪Q.spinFrame b z, Py.spinFrame a z⟫_ℝ)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖L‖ * Corth :=
            mul_le_mul_of_nonneg_left (hCorth_le _ horth) (norm_nonneg L)
        _ = Corth * ‖L‖ := by ring
    let f : Fin (N + 1) → V → SpinEndCoord Fpos Fneg :=
      fun r u' ↦ (C.pou i z * w t * t ^ r.1) •
        (scaledGaussian (4 * (k + 1)) t (ψ (u', v)) • G r (u', v))
    have hloc_eq : (fun u' ↦ spinKernelInFrame Qx Py (spinParametrixTerm C i N t) u' z) =ᶠ[𝓝 u]
        fun u' ↦ Ry (∑ r : Fin (N + 1), f r u') := by
      filter_upwards [hUv.mem_nhds huUv] with u' hu'
      have hdom' : (z, Qx.norm.chartFromV u') ∈ Q.norm.dom := by rw [← hv_eq]; exact hu'.2.2
      rw [spinKernelInFrame_of_mem Qx Py _ hu'.1 hzPy,
        spinParametrixTerm_of_mem_dom C i N t hdom', spinFrameKernelCoord_smul,
        spinFrameKernelCoord_change Qx Py Q (Qx.norm.chartFromV_mem_frameSet hu'.1)
          hzPy (Q.norm.snd_mem_frameSet_of_mem_dom hdom')
          (Q.norm.baseSet_subset_frameSet hz_base)]
      obtain ⟨A, hA⟩ := localSpinParametrixFrameEnd_mem_dom_coord C i N ht.1 hdom'
      rw [hA, spinFrameToKernel_spinFrameKernelCoord, ← hA]
      dsimp only [Ry, f, G, w, ψ, v, Q, χ,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
      rw [localSpinParametrixFrameEnd_def, localSpinParametrixPoly_def, hv_eq,
        ← Fin.sum_univ_eq_sum_range (fun r ↦ (t ^ r) •
          (C.patch i).spinTransportCoeffCoord r
            ((C.patch i).norm.chartToV z, (C.patch i).norm.logMap (z, Qx.norm.chartFromV u'))),
        Finset.smul_sum]
      ext s c
      simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
      refine congrArg (fun x : SpinCoordSpace Fpos Fneg ↦ x c)
        (Finset.sum_congr rfl fun r _ ↦ ?_)
      congr 1; ring
    have hgv : ContDiffOn ℝ ∞ (fun u' ↦ scaledGaussian (4 * (k + 1)) t (ψ (u', v))) Uv :=
      (contDiff_scaledGaussian (4 * (k + 1)) t).comp_contDiffOn
        (hψ_cd.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hz ↦ hz)
    have hGv : ∀ r : Fin (N + 1), ContDiffOn ℝ ∞ (fun u' ↦ G r (u', v)) Uv := fun r ↦
      (hG_cd r).comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hz ↦ hz
    have hcd_f : ∀ r : Fin (N + 1), ContDiffAt ℝ ∞ (f r) u := fun r ↦
      contDiffAt_const_smul_prod hUv huUv _ hgv (hGv r)
    have hsum_cd : ContDiffAt ℝ j (fun u' ↦ ∑ r : Fin (N + 1), f r u') u :=
      (ContDiffAt.sum fun r _ ↦ hcd_f r).of_le (by simp)
    rw [(hloc_eq.iteratedFDeriv ℝ j).eq_of_nhds,
      show (fun u' ↦ Ry (∑ r : Fin (N + 1), f r u')) =
        Ry ∘ (fun u' ↦ ∑ r : Fin (N + 1), f r u') from rfl,
      Ry.iteratedFDeriv_comp_left hsum_cd le_rfl]
    calc ‖Ry.compContinuousMultilinearMap
            (iteratedFDeriv ℝ j (fun u' ↦ ∑ r : Fin (N + 1), f r u') u)‖
        ≤ ‖Ry‖ * ‖iteratedFDeriv ℝ j (fun u' ↦ ∑ r : Fin (N + 1), f r u') u‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ Corth * ∑ r : Fin (N + 1), ‖iteratedFDeriv ℝ j (f r) u‖ := by
          refine mul_le_mul hRy_norm ?_ (norm_nonneg _) hCorth_nn
          rw [iteratedFDeriv_fun_sum_apply fun r _ ↦ (hcd_f r).of_le (by simp)]
          exact norm_sum_le _ _
      _ ≤ Corth * ∑ r : Fin (N + 1), (T ^ 2 * (T ^ r.1 * B_r r)) * t ^ p := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) hCorth_nn
          have hc_nn : 0 ≤ C.pou i z * w t * t ^ r.1 :=
            mul_nonneg (mul_nonneg (C.normCover.pou.nonneg i z) (hw_nn t)) (pow_nonneg ht.1.le _)
          rw [norm_iteratedFDeriv_const_smul_prod hUv huUv hc_nn hgv (hGv r) j]
          have hpou1 : C.pou i z ≤ 1 := C.normCover.pou.le_one i z
          have htpow : t ^ r.1 ≤ T ^ r.1 := pow_le_pow_left₀ ht.1.le ht.2 _
          have htsq : t ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ht.1.le ht.2 2
          have hwt_eq : w t = t ^ p * wp t := by
            dsimp only [wp]
            rw [max_eq_left ht.1.le, ← mul_assoc, mul_comm (t ^ p) (w t), mul_assoc,
              ← mul_pow, mul_inv_cancel₀ ht.1.ne', one_pow, mul_one]
          have hbr := hBr_le r t u v ⟨ht, hpK⟩ ht.1 hpK j hj
          calc C.pou i z * w t * t ^ r.1 *
                  ‖iteratedFDeriv ℝ j
                    (fun u' ↦ scaledGaussian (4 * (k + 1)) t (ψ (u', v)) • G r (u', v)) u‖
              = C.pou i z * t ^ r.1 * t ^ p * (wp t * ‖iteratedFDeriv ℝ j
                  (fun u' ↦ scaledGaussian (4 * (k + 1)) t (ψ (u', v)) • G r (u', v)) u‖) := by
                rw [hwt_eq]; ring
            _ ≤ 1 * T ^ r.1 * t ^ p * (B_r r * t ^ 2) :=
                mul_le_mul
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul hpou1 htpow (pow_nonneg ht.1.le _) zero_le_one)
                    (pow_nonneg ht.1.le p))
                  hbr (mul_nonneg (hwp_nn t) (norm_nonneg _))
                  (mul_nonneg (mul_nonneg zero_le_one (pow_nonneg hT.le _))
                    (pow_nonneg ht.1.le p))
            _ = (T ^ r.1 * B_r r) * t ^ 2 * t ^ p := by ring
            _ ≤ (T ^ r.1 * B_r r) * T ^ 2 * t ^ p :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left htsq (mul_nonneg (pow_nonneg hT.le _) (hBr_nn r)))
                  (pow_nonneg ht.1.le p)
            _ = T ^ 2 * (T ^ r.1 * B_r r) * t ^ p := by ring
      _ = Btot * t ^ p := by
          dsimp only [Btot]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          ring
  · have hopen : IsOpen {u' ∈ Qx.norm.frameCoord |
        (Qx.norm.chartFromV u', z) ∉ C.normCover.paramSupport i} :=
      (Qx.norm.contMDiffOn_chartFromV_frameCoord.continuousOn.prodMk
        continuousOn_const).isOpen_inter_preimage Qx.norm.isOpen_frameCoord
        (C.normCover.isClosed_paramSupport i).isOpen_compl
    have hev : (fun u' ↦ spinKernelInFrame Qx Py (spinParametrixTerm C i N t) u' z) =ᶠ[𝓝 u] 0 := by
      filter_upwards [hopen.mem_nhds ⟨hKx_sub huKx, hsupp⟩] with u' hu'
      rw [spinKernelInFrame_of_mem Qx Py _ hu'.1 hzPy,
        spinParametrixTerm_eq_zero_of_not_mem_paramSupport C i N t hu'.2, spinFrameKernelCoord_zero]
      rfl
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg hBtot_nn (pow_nonneg ht.1.le p)

/-- **Off-diagonal Hilbert–Schmidt `O(t^p)` bound for a single spin parametrix term**:
if `Kx ⊆ Qx.norm.frameCoord` is compact and `Kz ⊆ M` is closed and disjoint from
`Qx.norm.chartFromV '' Kx`, then `spinKernelHSNorm P (spinParametrixTerm C i N t · z)` is
bounded by `B * t ^ p` uniformly for `t ∈ (0, T]`, `z ∈ Kz`, and `u ∈ Kx`. -/
theorem exists_bound_hsNorm_spinParametrixTerm_offDiag
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches) (N p : ℕ) {T : ℝ} (hT : 0 < T)
    (Qx : SpinFramePatch hdim o P S)
    {Kx : Set (EuclideanSpace ℝ (Fin (4 * (k + 1))))} (hKx : IsCompact Kx)
    (hKx_sub : Kx ⊆ Qx.norm.frameCoord)
    {Kz : Set M} (hKz : IsClosed Kz)
    (hdisj : Disjoint (Qx.norm.chartFromV '' Kx) Kz) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioc 0 T, ∀ z ∈ Kz, ∀ u ∈ Kx,
      spinKernelHSNorm P (spinParametrixTerm C i N t (Qx.norm.chartFromV u) z) ≤ B * t ^ p := by
  obtain ⟨B₀, hB₀_nn, hB₀_le⟩ :=
    exists_bound_iteratedFDeriv_spinParametrixTerm_offDiag C i N 0 p hT Qx (C.patch i) hKx hKx_sub
      hKz hdisj
  let cdim : ℝ := Real.sqrt (Module.finrank ℝ (Fpos × Fneg))
  refine ⟨cdim * B₀, mul_nonneg (Real.sqrt_nonneg _) hB₀_nn, fun t ht z hzKz u huKx ↦ ?_⟩
  by_cases hz_fr : z ∈ (C.patch i).norm.frameSet
  · have h1 := spinKernelHSNorm_le_of_spinFrameKernelCoord Qx (C.patch i)
      (Qx.norm.chartFromV_mem_frameSet (hKx_sub huKx)) hz_fr
      (spinParametrixTerm C i N t (Qx.norm.chartFromV u) z)
    have h2 := hB₀_le t ht z hzKz hz_fr u huKx 0 le_rfl
    rw [norm_iteratedFDeriv_zero, spinKernelInFrame_of_mem Qx (C.patch i) _
      (hKx_sub huKx) hz_fr] at h2
    calc spinKernelHSNorm P (spinParametrixTerm C i N t (Qx.norm.chartFromV u) z)
        ≤ cdim * ‖spinFrameKernelCoord Qx (C.patch i)
            (Qx.norm.chartFromV_mem_frameSet (hKx_sub huKx)) hz_fr
            (spinParametrixTerm C i N t (Qx.norm.chartFromV u) z)‖ := h1
      _ ≤ cdim * (B₀ * t ^ p) := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = cdim * B₀ * t ^ p := by ring
  · have hnot : (Qx.norm.chartFromV u, z) ∉ C.normCover.paramSupport i := fun hmem ↦
      hz_fr ((C.patch i).norm.baseSet_subset_frameSet
        (((C.patch i).norm.mem_dom_iff (z, Qx.norm.chartFromV u)).mp
          (C.normCover.paramSupport_subset_swap_dom i hmem)).1)
    rw [spinParametrixTerm_eq_zero_of_not_mem_paramSupport C i N t hnot, spinKernelHSNorm_zero]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hB₀_nn) (pow_nonneg ht.1.le p)

/-- If a spin kernel `A` is jointly continuous in local frame coordinates on every pair of patches
in a cover `C`, then its Hilbert–Schmidt norm `(x, y) ↦ spinKernelHSNorm P (A x y)` is continuous
on `M × M`. -/
theorem continuous_spinKernelHSNorm_of_continuousOn
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S)
    {A : (x y : M) → SpinKernelFiber P x y}
    (hA : ∀ i j : Fin C.numPatches, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
        spinKernelInFrame (C.patch i) (C.patch j) A p.1 ((C.patch j).norm.chartFromV p.2))
      ((C.patch i).norm.frameCoord ×ˢ (C.patch j).norm.frameCoord)) :
    Continuous (fun p : M × M ↦ spinKernelHSNorm P (A p.1 p.2)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  obtain ⟨i, hi⟩ := C.normCover.exists_mem_support x₀
  obtain ⟨j, hj⟩ := C.normCover.exists_mem_support y₀
  let Pi := C.patch i
  let Pj := C.patch j
  have hx₀ : x₀ ∈ Pi.norm.frameSet :=
    Pi.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet i hi)
  have hy₀ : y₀ ∈ Pj.norm.frameSet :=
    Pj.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet j hj)
  have hcont_c : ContinuousOn (fun p : M × M ↦
      spinKernelInFrame Pi Pj A (Pi.norm.chartToV p.1) (Pj.norm.chartFromV (Pj.norm.chartToV p.2)))
      (Pi.norm.frameSet ×ˢ Pj.norm.frameSet) :=
    (hA i j).comp
      ((Pi.norm.contMDiffOn_chartToV.continuousOn.comp continuousOn_fst
        fun _ (hp : _ ∈ Pi.norm.frameSet ×ˢ Pj.norm.frameSet) ↦ hp.1).prodMk
        (Pj.norm.contMDiffOn_chartToV.continuousOn.comp continuousOn_snd
          fun _ (hp : _ ∈ Pi.norm.frameSet ×ˢ Pj.norm.frameSet) ↦ hp.2))
      fun _ (hp : _ ∈ Pi.norm.frameSet ×ˢ Pj.norm.frameSet) ↦
        ⟨Pi.norm.chartToV_mem_frameCoord hp.1, Pj.norm.chartToV_mem_frameCoord hp.2⟩
  have hsum_c : ContinuousOn (fun p : M × M ↦
      Real.sqrt (∑ s : Fin (Module.finrank ℝ (Fpos × Fneg)),
        ‖spinKernelInFrame Pi Pj A (Pi.norm.chartToV p.1)
          (Pj.norm.chartFromV (Pj.norm.chartToV p.2)) (EuclideanSpace.single s (1 : ℝ))‖ ^ 2))
      (Pi.norm.frameSet ×ˢ Pj.norm.frameSet) :=
    Real.continuous_sqrt.comp_continuousOn
      (continuousOn_finsetSum _ fun s _ ↦
        (((ContinuousLinearMap.apply ℝ (SpinCoordSpace Fpos Fneg)
          (EuclideanSpace.single s (1 : ℝ))).continuous.comp_continuousOn
          hcont_c).norm).pow 2)
  refine (hsum_c.continuousAt ((Pi.norm.isOpen_frameSet.prod Pj.norm.isOpen_frameSet).mem_nhds
    ⟨hx₀, hy₀⟩)).congr ?_
  filter_upwards [(Pi.norm.isOpen_frameSet.prod Pj.norm.isOpen_frameSet).mem_nhds ⟨hx₀, hy₀⟩]
    with p hp
  have hsq := spinKernelHSNorm_sq_eq_sum_spinFrameKernelCoord Pi Pj hp.1 hp.2 (A p.1 p.2)
  rw [← Real.sqrt_sq (spinKernelHSNorm_nonneg P (A p.1 p.2)), hsq]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Pj.norm.chartFromV_chartToV hp.2,
    spinKernelInFrame_of_mem Pi Pj A (Pi.norm.chartToV_mem_frameCoord hp.1) hp.2]
  have hcongr : ∀ {x' : M} (hx' : x' ∈ Pi.norm.frameSet), x' = p.1 →
      spinFrameKernelCoord Pi Pj hx' hp.2 (A x' p.2) =
        spinFrameKernelCoord Pi Pj hp.1 hp.2 (A p.1 p.2) := by
    rintro _ _ rfl; rfl
  rw [hcongr _ (Pi.norm.chartFromV_chartToV hp.1)]

/-- For a `C^0` spinor section `σ`, `z ↦ spinParametrix C N t x z (σ z)` is continuous on `M`
for every `t > 0` and `x : M`. -/
theorem continuous_spinParametrix_apply
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) {t : ℝ} (ht : 0 < t) (x : M)
    {σ : Π z : M, SpinSpace P z} (hσ : IsSmoothSpinor P 0 σ) :
    Continuous (fun z ↦ spinParametrix C N t x z (σ z)) := by
  obtain ⟨i, hi⟩ := C.normCover.exists_mem_support x
  let Qx := C.patch i
  have hx : x ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet i hi)
  have heq : (fun z ↦ spinParametrix C N t x z (σ z)) =
      (frameToSpin Qx hx) ∘ fun z ↦ spinToFrame Qx hx (spinParametrix C N t x z (σ z)) :=
    funext fun z ↦ (frameToSpin_spinToFrame Qx hx _).symm
  rw [heq]
  refine (frameToSpin Qx hx).continuous.comp ?_
  rw [continuous_iff_continuousAt]
  intro z₀
  obtain ⟨j, hj⟩ := C.normCover.exists_mem_support z₀
  let Py := C.patch j
  have hz₀ : z₀ ∈ Py.norm.frameSet :=
    Py.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet j hj)
  have hK_c : ContinuousOn
      (fun z ↦ spinKernelInFrame Qx Py (spinParametrix C N t) (Qx.norm.chartToV x) z)
      Py.norm.frameSet := by
    have hj_c := (contDiffOn_spinKernelInFrame_spinParametrix_joint C N Qx Py).continuousOn
    have hcomp := hj_c.comp
      (continuousOn_const.prodMk
        (continuousOn_const.prodMk Py.norm.contMDiffOn_chartToV.continuousOn))
      fun z hz ↦ ⟨ht, Qx.norm.chartToV_mem_frameCoord hx, Py.norm.chartToV_mem_frameCoord hz⟩
    exact hcomp.congr fun z hz ↦ by
      simp only [Function.comp_apply, Py.norm.chartFromV_chartToV hz]; rfl
  have hσ_c : ContinuousOn
      (fun z ↦ WithLp.toLp 2 (fun a ↦ ⟪Py.spinFrame a z, σ z⟫_ℝ)) Py.norm.frameSet :=
    continuousOn_spinToFrame_of_isSmoothSpinor Py hσ
  have heval : ContinuousOn (fun z ↦
      spinKernelInFrame Qx Py (spinParametrix C N t) (Qx.norm.chartToV x) z
        (WithLp.toLp 2 (fun a ↦ ⟪Py.spinFrame a z, σ z⟫_ℝ))) Py.norm.frameSet :=
    hK_c.clm_apply hσ_c
  refine (heval.continuousAt (Py.norm.isOpen_frameSet.mem_nhds hz₀)).congr ?_
  filter_upwards [Py.norm.isOpen_frameSet.mem_nhds hz₀] with z hz
  rw [spinFrameKernelCoord_comp_apply Qx Py hx hz, spinToFrame_eq_toLp Py hz (σ z),
    spinKernelInFrame_of_mem Qx Py _ (Qx.norm.chartToV_mem_frameCoord hx) hz]
  have hcongr : ∀ {x' : M} (hx' : x' ∈ Qx.norm.frameSet), x' = x →
      spinFrameKernelCoord Qx Py hx' hz (spinParametrix C N t x' z) =
        spinFrameKernelCoord Qx Py hx hz (spinParametrix C N t x z) := by
    rintro _ _ rfl; rfl
  rw [hcongr _ (Qx.norm.chartFromV_chartToV hx)]

/-- For a `C^0` spinor section `σ`, `z ↦ spinParametrixTerm C i N t x z (σ z)` is continuous
on `M` for every `t > 0` and `x : M`. -/
theorem continuous_spinParametrixTerm_apply
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches) (N : ℕ)
    {t : ℝ} (ht : 0 < t) (x : M) {σ : Π z : M, SpinSpace P z} (hσ : IsSmoothSpinor P 0 σ) :
    Continuous (fun z ↦ spinParametrixTerm C i N t x z (σ z)) := by
  let Q := C.patch i
  obtain ⟨r, hr⟩ := C.normCover.exists_mem_support x
  let Qx := C.patch r
  have hxQ : x ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet r hr)
  have heq : (fun z ↦ spinParametrixTerm C i N t x z (σ z)) =
      (frameToSpin Qx hxQ) ∘ fun z ↦ spinToFrame Qx hxQ (spinParametrixTerm C i N t x z (σ z)) :=
    funext fun z ↦ (frameToSpin_spinToFrame Qx hxQ _).symm
  rw [heq]
  refine (frameToSpin Qx hxQ).continuous.comp ?_
  rw [continuous_iff_continuousAt]
  intro z₀
  by_cases hdom : (z₀, x) ∈ Q.norm.dom
  · have hopen : IsOpen {z : M | (z, x) ∈ Q.norm.dom} :=
      Q.norm.isOpen_dom.preimage (continuous_id.prodMk continuous_const)
    have hlog_c : ContinuousOn (fun z ↦ (Q.norm.chartToV z, Q.norm.logMap (z, x)))
        {z : M | (z, x) ∈ Q.norm.dom} :=
      (Q.norm.contMDiffOn_chartToV.continuousOn.mono fun z hz ↦
          Q.norm.baseSet_subset_frameSet ((Q.norm.mem_dom_iff (z, x)).mp hz).1).prodMk
        (Q.norm.contMDiffOn_logMap.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hz ↦ hz)
    have hmaps : MapsTo (fun z ↦ (Q.norm.chartToV z, Q.norm.logMap (z, x)))
        {z : M | (z, x) ∈ Q.norm.dom} Q.norm.paramDom := fun z hz ↦ by
      rcases ((Q.norm.mem_dom_iff (z, x)).mp hz).2 with ⟨w, hw, hxw⟩
      change riemannianExp 𝓘(ℝ, E) M z w = x at hxw
      refine ⟨Q.norm.chartToV_mem_baseCoord ((Q.norm.mem_dom_iff (z, x)).mp hz).1, ?_⟩
      dsimp only
      rw [← hxw, Q.norm.logMap_eq z ((Q.norm.mem_dom_iff (z, x)).mp hz).1 w hw, Metric.mem_ball,
        dist_zero_right, LinearIsometryEquiv.norm_map]
      simpa [Metric.mem_ball, dist_zero_right] using hw
    have hend_c : ContinuousOn (fun z ↦ localSpinParametrixFrameEnd C i N t
        (Q.norm.chartToV z, Q.norm.logMap (z, x))) {z : M | (z, x) ∈ Q.norm.dom} :=
      (contDiffOn_localSpinParametrixFrameEnd C i N t).continuousOn.comp hlog_c hmaps
    have hσ_c : ContinuousOn
        (fun z ↦ WithLp.toLp 2 (fun a ↦ ⟪Q.spinFrame a z, σ z⟫_ℝ))
        {z : M | (z, x) ∈ Q.norm.dom} :=
      (continuousOn_spinToFrame_of_isSmoothSpinor Q hσ).mono fun z hz ↦
        Q.norm.baseSet_subset_frameSet ((Q.norm.mem_dom_iff (z, x)).mp hz).1
    let Mx : SpinEndCoord Fpos Fneg :=
      spinMatToCLM (fun b a ↦ ⟪Qx.spinFrame b x, Q.spinFrame a x⟫_ℝ)
    have hval_c : ContinuousOn (fun z ↦ (C.pou i z) •
        Mx (localSpinParametrixFrameEnd C i N t (Q.norm.chartToV z, Q.norm.logMap (z, x))
          (WithLp.toLp 2 (fun a ↦ ⟪Q.spinFrame a z, σ z⟫_ℝ))))
        {z : M | (z, x) ∈ Q.norm.dom} :=
      (C.pou i).2.continuous.continuousOn.smul
        (Mx.continuous.comp_continuousOn (hend_c.clm_apply hσ_c))
    refine (hval_c.continuousAt (hopen.mem_nhds hdom)).congr ?_
    filter_upwards [hopen.mem_nhds hdom] with z hz
    have hz_base : z ∈ Q.norm.baseSet := ((Q.norm.mem_dom_iff (z, x)).mp hz).1
    have hz_fr : z ∈ Q.norm.frameSet := Q.norm.baseSet_subset_frameSet hz_base
    have hxQ_fr : x ∈ Q.norm.frameSet := Q.norm.snd_mem_frameSet_of_mem_dom hz
    rw [spinParametrixTerm_of_mem_dom C i N t hz, smul_apply, map_smul]
    congr 1
    obtain ⟨A, hA⟩ := localSpinParametrixFrameEnd_mem_dom_coord C i N ht hz
    rw [hA, spinFrameToKernel_spinFrameKernelCoord, spinFrameKernelCoord_comp_apply Qx Q hxQ hz_fr,
      spinFrameKernelCoord_change Qx Q Q hxQ hz_fr hxQ_fr hz_fr,
      ← spinToFrame_eq_toLp Q hz_fr (σ z)]
    have hid : spinMatToCLM (fun b a ↦ ⟪Q.spinFrame b z, Q.spinFrame a z⟫_ℝ) =
        ContinuousLinearMap.id ℝ (SpinCoordSpace Fpos Fneg) := by
      have hcomp := (spinToFrame_comp_frameToSpin Q Q hz_fr hz_fr).symm
      rw [hcomp]
      ext v
      simp [spinToFrame_frameToSpin]
    rw [hid, ContinuousLinearMap.comp_id, ← hA]
    rfl
  · have hnot : (x, z₀) ∉ C.normCover.paramSupport i :=
      fun hm ↦ hdom (C.normCover.paramSupport_subset_swap_dom i hm)
    have hopen : IsOpen {z : M | (x, z) ∉ C.normCover.paramSupport i} :=
      (C.normCover.isClosed_paramSupport i).isOpen_compl.preimage
        (continuous_const.prodMk continuous_id)
    refine (continuousAt_const (y := (0 : SpinCoordSpace Fpos Fneg))).congr ?_
    filter_upwards [hopen.mem_nhds hnot] with z hz
    rw [spinParametrixTerm_eq_zero_of_not_mem_paramSupport C i N t hz,
      zero_apply, map_zero]

/-- The Hilbert–Schmidt norm `z ↦ spinKernelHSNorm P (spinParametrixTerm C i N t x z)` is
continuous on `M` for every `t > 0` and `x : M`. -/
theorem continuous_spinKernelHSNorm_spinParametrixTerm
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches) (N : ℕ)
    {t : ℝ} (ht : 0 < t) (x : M) :
    Continuous (fun z ↦ spinKernelHSNorm P (spinParametrixTerm C i N t x z)) := by
  let Q := C.patch i
  rw [continuous_iff_continuousAt]
  intro z₀
  by_cases hdom : (z₀, x) ∈ Q.norm.dom
  · have hopen : IsOpen {z : M | (z, x) ∈ Q.norm.dom} :=
      Q.norm.isOpen_dom.preimage (continuous_id.prodMk continuous_const)
    have hlog_c : ContinuousOn (fun z ↦ (Q.norm.chartToV z, Q.norm.logMap (z, x)))
        {z : M | (z, x) ∈ Q.norm.dom} :=
      (Q.norm.contMDiffOn_chartToV.continuousOn.mono fun z hz ↦
          Q.norm.baseSet_subset_frameSet ((Q.norm.mem_dom_iff (z, x)).mp hz).1).prodMk
        (Q.norm.contMDiffOn_logMap.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hz ↦ hz)
    have hmaps : MapsTo (fun z ↦ (Q.norm.chartToV z, Q.norm.logMap (z, x)))
        {z : M | (z, x) ∈ Q.norm.dom} Q.norm.paramDom := fun z hz ↦ by
      rcases ((Q.norm.mem_dom_iff (z, x)).mp hz).2 with ⟨w, hw, hxw⟩
      change riemannianExp 𝓘(ℝ, E) M z w = x at hxw
      refine ⟨Q.norm.chartToV_mem_baseCoord ((Q.norm.mem_dom_iff (z, x)).mp hz).1, ?_⟩
      dsimp only
      rw [← hxw, Q.norm.logMap_eq z ((Q.norm.mem_dom_iff (z, x)).mp hz).1 w hw, Metric.mem_ball,
        dist_zero_right, LinearIsometryEquiv.norm_map]
      simpa [Metric.mem_ball, dist_zero_right] using hw
    have hend_c : ContinuousOn (fun z ↦ localSpinParametrixFrameEnd C i N t
        (Q.norm.chartToV z, Q.norm.logMap (z, x))) {z : M | (z, x) ∈ Q.norm.dom} :=
      (contDiffOn_localSpinParametrixFrameEnd C i N t).continuousOn.comp hlog_c hmaps
    have hsum_c : ContinuousOn (fun z ↦ |C.pou i z| * Real.sqrt
        (∑ s : Fin (Module.finrank ℝ (Fpos × Fneg)),
          ‖localSpinParametrixFrameEnd C i N t (Q.norm.chartToV z, Q.norm.logMap (z, x))
            (EuclideanSpace.single s (1 : ℝ))‖ ^ 2)) {z : M | (z, x) ∈ Q.norm.dom} :=
      ((C.pou i).2.continuous.abs.continuousOn).mul
        (Real.continuous_sqrt.comp_continuousOn
          (continuousOn_finsetSum _ fun s _ ↦
            (((ContinuousLinearMap.apply ℝ (SpinCoordSpace Fpos Fneg)
              (EuclideanSpace.single s (1 : ℝ))).continuous.comp_continuousOn hend_c).norm).pow
              2))
    refine (hsum_c.continuousAt (hopen.mem_nhds hdom)).congr ?_
    filter_upwards [hopen.mem_nhds hdom] with z hz
    have hz_base : z ∈ Q.norm.baseSet := ((Q.norm.mem_dom_iff (z, x)).mp hz).1
    have hxQ : x ∈ Q.norm.frameSet := Q.norm.snd_mem_frameSet_of_mem_dom hz
    rw [spinParametrixTerm_of_mem_dom C i N t hz, spinKernelHSNorm_smul]
    congr 1
    obtain ⟨A, hA⟩ := localSpinParametrixFrameEnd_mem_dom_coord C i N ht hz
    rw [← Real.sqrt_sq (spinKernelHSNorm_nonneg P _),
      spinKernelHSNorm_sq_eq_sum_spinFrameKernelCoord Q Q hxQ
        (Q.norm.baseSet_subset_frameSet hz_base),
      hA, spinFrameToKernel_spinFrameKernelCoord, ← hA]
  · have hnot : (x, z₀) ∉ C.normCover.paramSupport i :=
      fun hm ↦ hdom (C.normCover.paramSupport_subset_swap_dom i hm)
    have hopen : IsOpen {z : M | (x, z) ∉ C.normCover.paramSupport i} :=
      (C.normCover.isClosed_paramSupport i).isOpen_compl.preimage
        (continuous_const.prodMk continuous_id)
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hopen.mem_nhds hnot] with z hz
    rw [spinParametrixTerm_eq_zero_of_not_mem_paramSupport C i N t hz, spinKernelHSNorm_zero]

end OffDiagAndContinuity

/-! ### 3. Uniform `L¹` bound for `spinParametrix C N` -/

section SpinL1Bounds

private theorem exists_bound_integral_spinKernelHSNorm_spinParametrixTerm
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (i : Fin C.numPatches) (N : ℕ) {T : ℝ} (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioc 0 T, ∀ x : M,
      Integrable (fun z ↦ spinKernelHSNorm P (spinParametrixTerm C i N t x z))
        (riemannianVolume 𝓘(ℝ, E) M) ∧
      ∫ z, spinKernelHSNorm P (spinParametrixTerm C i N t x z)
        ∂riemannianVolume 𝓘(ℝ, E) M ≤ B := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  let Q := C.patch i
  let V := EuclideanSpace ℝ (Fin (4 * (k + 1)))
  let cdim : ℝ := Real.sqrt (Module.finrank ℝ (Fpos × Fneg))
  have hint : ∀ t > 0, ∀ x : M,
      Integrable (fun z ↦ spinKernelHSNorm P (spinParametrixTerm C i N t x z))
        (riemannianVolume 𝓘(ℝ, E) M) := fun t ht x ↦
    (continuous_spinKernelHSNorm_spinParametrixTerm C i N ht x).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hloc : ∀ x₀ : M, ∃ W : Set M, IsOpen W ∧ x₀ ∈ W ∧ ∃ B₀ : ℝ, 0 ≤ B₀ ∧
      ∀ t ∈ Set.Ioc 0 T, ∀ x ∈ W,
        ∫ z, spinKernelHSNorm P (spinParametrixTerm C i N t x z)
          ∂riemannianVolume 𝓘(ℝ, E) M ≤ B₀ := by
    intro x₀
    by_cases hx₀_base : x₀ ∈ Q.norm.baseSet
    · let u₀ := Q.norm.chartToV x₀
      have hu₀_base : u₀ ∈ Q.norm.baseCoord := Q.norm.chartToV_mem_baseCoord hx₀_base
      have hu₀_fr : u₀ ∈ Q.norm.frameCoord :=
        Q.norm.chartToV_mem_frameCoord (Q.norm.baseSet_subset_frameSet hx₀_base)
      obtain ⟨L⟩ := exists_localLogInv Q.norm Q.norm hu₀_fr hu₀_base rfl
      let W : Set M := Q.norm.chartFromV '' Metric.ball u₀ L.uRad
      have hW_open : IsOpen W := by
        have hcb_sub : Metric.closedBall u₀ L.uRad ⊆ Q.norm.frameCoord :=
          (Metric.closedBall_subset_ball (by linarith [L.uRad_pos])).trans L.ball_u_subset
        exact isOpen_chartFromV_image_ball Q.norm (Metric.ball_subset_closedBall.trans hcb_sub)
      have hx₀_W : x₀ ∈ W :=
        ⟨u₀, Metric.mem_ball_self L.uRad_pos,
          Q.norm.chartFromV_chartToV (Q.norm.baseSet_subset_frameSet hx₀_base)⟩
      let Uhalf : Set M := Q.norm.frameSet ∩ Q.norm.chartToV ⁻¹' Metric.ball u₀ (L.vRad / 2)
      have hUhalf_open : IsOpen Uhalf :=
        Q.norm.contMDiffOn_chartToV.continuousOn.isOpen_inter_preimage
          Q.norm.isOpen_frameSet Metric.isOpen_ball
      let Kz : Set M := Uhalfᶜ
      have hKz_closed : IsClosed Kz := hUhalf_open.isClosed_compl
      have hcb_sub : Metric.closedBall u₀ L.uRad ⊆ Q.norm.frameCoord :=
        (Metric.closedBall_subset_ball (by linarith [L.uRad_pos])).trans L.ball_u_subset
      have hdisj : Disjoint (Q.norm.chartFromV '' Metric.closedBall u₀ L.uRad) Kz := by
        rw [Set.disjoint_left]
        rintro _ ⟨u, hu, rfl⟩ hnot
        exact hnot ⟨Q.norm.baseSet_subset_frameSet (L.diag_mem_ball u hu).1,
          (L.diag_mem_ball u hu).2⟩
      obtain ⟨Bfar, hBfar_nn, hBfar_le⟩ :=
        exists_bound_hsNorm_spinParametrixTerm_offDiag C i N 2 hT Q (isCompact_closedBall u₀ L.uRad)
          hcb_sub hKz_closed hdisj
      let B_tgt : Set (V × V) := Metric.ball u₀ (2 * L.uRad) ×ˢ Metric.ball 0 L.ξRad
      let K_near : Set (V × V) :=
        Metric.closedBall u₀ L.uRad ×ˢ Metric.closedBall 0 (L.ξRad / 2)
      have hK_near_comp : IsCompact K_near :=
        (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
      have hK_near_sub : K_near ⊆ B_tgt :=
        Set.prod_mono (Metric.closedBall_subset_ball (by linarith [L.uRad_pos]))
          (Metric.closedBall_subset_ball (by linarith [L.ξRad_pos]))
      have hpair_maps : MapsTo (fun q : V × V ↦ (L.ψ q, q.2)) B_tgt Q.norm.paramDom :=
        fun q hq ↦ by
        refine ⟨L.ψ_mem_baseCoord q hq, ?_⟩
        have hq2 : ‖q.2‖ < L.ξRad := by simpa [Metric.mem_ball, dist_zero_right] using hq.2
        rw [Metric.mem_ball, dist_zero_right]
        linarith [L.ξRad_lt_radius, Q.norm.radius_pos]
      have hpair_cd : ContDiffOn ℝ ∞ (fun q : V × V ↦ (L.ψ q, q.2)) B_tgt :=
        L.contDiffOn_ψ.prodMk contDiffOn_snd
      have hvol_cd : ContDiffOn ℝ ∞ (fun q : V × V ↦ Q.norm.chartVolDensity (L.ψ q)) B_tgt :=
        Q.norm.contDiffOn_chartVolDensity.comp L.contDiffOn_ψ fun q hq ↦ by
          have hv := L.ψ_mem_baseCoord q hq
          exact Q.norm.chartToV_chartFromV hv ▸
            Q.norm.chartToV_mem_frameCoord
              (Q.norm.baseSet_subset_frameSet (Q.norm.chartFromV_mem_baseSet hv))
      have hjac_sq_cd : ContDiffOn ℝ ∞
          (fun q : V × V ↦ Real.sqrt (Q.norm.jacobianCoord (L.ψ q, q.2))) B_tgt :=
        fun q hq ↦ (Real.contDiffAt_sqrt
          (Q.norm.jacobianCoord_pos (hpair_maps hq)).ne').comp_contDiffWithinAt
          q ((Q.norm.contDiffOn_jacobianCoord.comp hpair_cd hpair_maps) q hq)
      have hjac_inv_cd : ContDiffOn ℝ ∞
          (fun q : V × V ↦ (Real.sqrt (Q.norm.jacobianCoord (L.ψ q, q.2)))⁻¹) B_tgt :=
        hjac_sq_cd.inv fun q hq ↦
          (Real.sqrt_pos.mpr (Q.norm.jacobianCoord_pos (hpair_maps hq))).ne'
      have hrad_cd : ContDiffOn ℝ ∞
          (fun q : V × V ↦ spinMatToCLM (Q.spinRadialMat (L.ψ q, q.2))) B_tgt :=
        (contDiffOn_spinMatToCLM Q.contDiffOn_spinRadialMat).comp hpair_cd hpair_maps
      let Mfun : Fin (N + 1) → V × V → ℝ := fun r q ↦
        L.jac q * Q.norm.chartVolDensity (L.ψ q) *
          (Real.sqrt (Q.norm.jacobianCoord (L.ψ q, q.2)))⁻¹ *
          ‖spinMatToCLM (Q.spinRadialMat (L.ψ q, q.2))‖ *
          ‖Q.spinTransportCoeffCoord r.1 (L.ψ q, q.2)‖
      have hM_bound : ∀ r : Fin (N + 1), ∃ M_r : ℝ, 0 ≤ M_r ∧ ∀ q ∈ K_near, Mfun r q ≤ M_r :=
        fun r ↦ by
          have hcont : ContinuousOn (Mfun r) K_near :=
            (((((L.contDiffOn_jac.continuousOn.mul hvol_cd.continuousOn).mul
              hjac_inv_cd.continuousOn).mul hrad_cd.continuousOn.norm).mul
              ((Q.contDiffOn_spinTransportCoeffCoord r.1).continuousOn.comp hpair_cd.continuousOn
                hpair_maps).norm)).mono hK_near_sub
          obtain ⟨M_r, hM_r⟩ := hK_near_comp.exists_bound_of_continuousOn hcont
          exact ⟨max M_r 0, le_max_right _ _, fun q hq ↦
            (le_abs_self _).trans
              ((by simpa [Real.norm_eq_abs] using hM_r q hq : |Mfun r q| ≤ M_r).trans
              (le_max_left _ _))⟩
      choose M_r hMr_nn hMr_le using hM_bound
      let Mnear : ℝ := cdim * ∑ r : Fin (N + 1), T ^ r.1 * M_r r
      have hMnear_nn : 0 ≤ Mnear := mul_nonneg (Real.sqrt_nonneg _)
        (Finset.sum_nonneg fun r _ ↦ mul_nonneg (pow_nonneg hT.le _) (hMr_nn r))
      let volM : ℝ := (riemannianVolume 𝓘(ℝ, E) M Set.univ).toReal
      refine ⟨W, hW_open, hx₀_W, Mnear + Bfar * T ^ 2 * volM, by positivity,
        fun t ht x hxW ↦ ?_⟩
      rcases hxW with ⟨u, hu_ball, rfl⟩
      have hu_cb : u ∈ Metric.closedBall u₀ L.uRad := Metric.ball_subset_closedBall hu_ball
      have hu_open : u ∈ Metric.ball u₀ (2 * L.uRad) :=
        Metric.closedBall_subset_ball (by linarith [L.uRad_pos]) hu_cb
      let ηM : M → ℝ := Set.indicator Q.norm.frameSet (fun z ↦ L.bump (Q.norm.chartToV z))
      have hηM_cont : Continuous ηM := L.continuous_bump_chartToV
      have hnear_int : Integrable
          (fun z ↦ ηM z * spinKernelHSNorm P (spinParametrixTerm C i N t (Q.norm.chartFromV u) z))
          (riemannianVolume 𝓘(ℝ, E) M) :=
        (hηM_cont.mul
          (continuous_spinKernelHSNorm_spinParametrixTerm C i N ht.1
            _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hfar_int : Integrable
          (fun z ↦ (1 - ηM z) *
            spinKernelHSNorm P (spinParametrixTerm C i N t (Q.norm.chartFromV u) z))
          (riemannianVolume 𝓘(ℝ, E) M) :=
        ((continuous_const.sub hηM_cont).mul
          (continuous_spinKernelHSNorm_spinParametrixTerm C i N ht.1
            _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hsplit : ∫ z, spinKernelHSNorm P (spinParametrixTerm C i N t (Q.norm.chartFromV u) z)
            ∂riemannianVolume 𝓘(ℝ, E) M =
          (∫ z, ηM z * spinKernelHSNorm P (spinParametrixTerm C i N t (Q.norm.chartFromV u) z)
            ∂riemannianVolume 𝓘(ℝ, E) M) +
          (∫ z, (1 - ηM z) *
            spinKernelHSNorm P (spinParametrixTerm C i N t (Q.norm.chartFromV u) z)
            ∂riemannianVolume 𝓘(ℝ, E) M) := by
        rw [← integral_add hnear_int hfar_int]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); ring
      rw [hsplit]
      refine add_le_add ?_ ?_
      · have hsupp_fr : Function.support
            (fun z ↦ ηM z *
              spinKernelHSNorm P (spinParametrixTerm C i N t (Q.norm.chartFromV u) z)) ⊆
            Q.norm.frameSet := fun z hz ↦ by
          by_contra hnot
          have : ηM z = 0 := Set.indicator_of_notMem hnot _
          exact hz (by simp [this])
        rw [Q.norm.integral_eq_setIntegral_chartFromV_of_support_subset
          hnear_int.aestronglyMeasurable hsupp_fr]
        have hEq_v : ∀ v ∈ Q.norm.frameCoord,
            Q.norm.chartVolDensity v • (ηM (Q.norm.chartFromV v) *
              spinKernelHSNorm P
                (spinParametrixTerm C i N t (Q.norm.chartFromV u) (Q.norm.chartFromV v))) =
            Q.norm.chartVolDensity v * L.bump v *
              spinKernelHSNorm P
                (spinParametrixTerm C i N t (Q.norm.chartFromV u) (Q.norm.chartFromV v)) :=
          fun v hv ↦ by
            simp only [smul_eq_mul, ηM, Set.indicator_of_mem (Q.norm.chartFromV_mem_frameSet hv),
              Q.norm.chartToV_chartFromV_of_frameCoord hv, mul_assoc]
        rw [setIntegral_congr_fun Q.norm.isOpen_frameCoord.measurableSet hEq_v]
        have hsupp_ball : Function.support (fun v ↦ Q.norm.chartVolDensity v * L.bump v *
            spinKernelHSNorm P
              (spinParametrixTerm C i N t (Q.norm.chartFromV u) (Q.norm.chartFromV v))) ⊆
            Metric.ball u₀ L.vRad := fun v hv ↦ by
          by_contra hnot
          have h0 : L.bump v = 0 := L.bump.zero_of_le_dist (by
            rw [L.bump_rOut]; exact not_lt.mp hnot)
          exact hv (by simp [h0])
        rw [L.integral_eq_ball hu_cb hsupp_ball]
        have hpt_le : ∀ ξ ∈ Metric.ball (0 : V) L.ξRad,
            L.jac (u, ξ) • (Q.norm.chartVolDensity (L.ψ (u, ξ)) * L.bump (L.ψ (u, ξ)) *
              spinKernelHSNorm P (spinParametrixTerm C i N t (Q.norm.chartFromV u)
                (Q.norm.chartFromV (L.ψ (u, ξ))))) ≤
            Mnear * (((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹ * scaledGaussian (4 * (k + 1)) t ξ) := by
          intro ξ hξ
          simp only [smul_eq_mul]
          by_cases hmem_v : L.ψ (u, ξ) ∈ Metric.closedBall u₀ L.vRad
          · have hξ_half : ξ ∈ Metric.closedBall 0 (L.ξRad / 2) := by
              rw [Metric.mem_closedBall, dist_zero_right]
              exact L.norm_le_half_ξRad_of_ψ_mem u hu_cb ξ hξ hmem_v
            have hqK : (u, ξ) ∈ K_near := ⟨hu_cb, hξ_half⟩
            have hqB : (u, ξ) ∈ B_tgt := ⟨hu_open, hξ⟩
            have hdom : (Q.norm.chartFromV (L.ψ (u, ξ)), Q.norm.chartFromV u) ∈ Q.norm.dom :=
              L.pair_mem_dom (u, ξ) hqB
            have hlog : Q.norm.logMap (Q.norm.chartFromV (L.ψ (u, ξ)), Q.norm.chartFromV u) = ξ :=
              L.logMap_ψ (u, ξ) hqB
            have hchart : Q.norm.chartToV (Q.norm.chartFromV (L.ψ (u, ξ))) = L.ψ (u, ξ) :=
              Q.norm.chartToV_chartFromV (L.ψ_mem_baseCoord (u, ξ) hqB)
            rw [spinParametrixTerm_of_mem_dom C i N t hdom, spinKernelHSNorm_smul, hchart, hlog]
            have hhs := spinKernelHSNorm_spinFrameToKernel_le Q Q
              (Q.norm.snd_mem_frameSet_of_mem_dom hdom)
              (Q.norm.baseSet_subset_frameSet ((Q.norm.mem_dom_iff _).mp hdom).1)
              (localSpinParametrixFrameEnd C i N t (L.ψ (u, ξ), ξ))
            have hEnd_le : ‖localSpinParametrixFrameEnd C i N t (L.ψ (u, ξ), ξ)‖ ≤
                (((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹ * scaledGaussian (4 * (k + 1)) t ξ) *
                  ((Real.sqrt (Q.norm.jacobianCoord (L.ψ (u, ξ), ξ)))⁻¹ *
                    ‖spinMatToCLM (Q.spinRadialMat (L.ψ (u, ξ), ξ))‖ *
                    ∑ r : Fin (N + 1), T ^ r.1 *
                      ‖Q.spinTransportCoeffCoord r.1 (L.ψ (u, ξ), ξ)‖) := by
              rw [localSpinParametrixFrameEnd_def, norm_smul, Real.norm_of_nonneg (by
                have hj := Q.norm.jacobianCoord_pos (hpair_maps hqB)
                have hg := scaledGaussian_pos (4 * (k + 1)) t ξ
                have ht0 := ht.1
                positivity)]
              have hcomp_le := ContinuousLinearMap.opNorm_comp_le
                (spinMatToCLM (Q.spinRadialMat (L.ψ (u, ξ), ξ)))
                (localSpinParametrixPoly C i N t (L.ψ (u, ξ), ξ))
              have hpoly_le : ‖localSpinParametrixPoly C i N t (L.ψ (u, ξ), ξ)‖ ≤
                  ∑ r : Fin (N + 1), T ^ r.1 *
                    ‖Q.spinTransportCoeffCoord r.1 (L.ψ (u, ξ), ξ)‖ := by
                rw [localSpinParametrixPoly_def, norm_smul, Real.norm_of_nonneg (C.cutoff i).nonneg]
                calc C.cutoff i ξ * ‖∑ m ∈ Finset.range (N + 1),
                        (t ^ m) • Q.spinTransportCoeffCoord m (L.ψ (u, ξ), ξ)‖
                    ≤ 1 * ∑ m ∈ Finset.range (N + 1),
                        ‖(t ^ m) • Q.spinTransportCoeffCoord m (L.ψ (u, ξ), ξ)‖ :=
                      mul_le_mul (C.cutoff i).le_one (norm_sum_le _ _) (norm_nonneg _) zero_le_one
                  _ = ∑ r : Fin (N + 1),
                        t ^ r.1 * ‖Q.spinTransportCoeffCoord r.1 (L.ψ (u, ξ), ξ)‖ := by
                      rw [one_mul, ← Fin.sum_univ_eq_sum_range]
                      refine Finset.sum_congr rfl fun r _ ↦ ?_
                      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht.1.le _)]
                  _ ≤ ∑ r : Fin (N + 1),
                        T ^ r.1 * ‖Q.spinTransportCoeffCoord r.1 (L.ψ (u, ξ), ξ)‖ :=
                      Finset.sum_le_sum fun r _ ↦
                        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1.le ht.2 _) (norm_nonneg _)
              have hsc_nn : 0 ≤ ((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹ *
                  scaledGaussian (4 * (k + 1)) t ξ := by
                have hg := scaledGaussian_pos (4 * (k + 1)) t ξ; have ht0 := ht.1; positivity
              have hj_nn : 0 ≤ (Real.sqrt (Q.norm.jacobianCoord (L.ψ (u, ξ), ξ)))⁻¹ := by
                positivity
              calc (((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹ * scaledGaussian (4 * (k + 1)) t ξ *
                      (Real.sqrt (Q.norm.jacobianCoord (L.ψ (u, ξ), ξ)))⁻¹) *
                      ‖(spinMatToCLM (Q.spinRadialMat (L.ψ (u, ξ), ξ))).comp
                        (localSpinParametrixPoly C i N t (L.ψ (u, ξ), ξ))‖
                  ≤ (((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹ * scaledGaussian (4 * (k + 1)) t ξ *
                      (Real.sqrt (Q.norm.jacobianCoord (L.ψ (u, ξ), ξ)))⁻¹) *
                      (‖spinMatToCLM (Q.spinRadialMat (L.ψ (u, ξ), ξ))‖ *
                        ∑ r : Fin (N + 1),
                          T ^ r.1 * ‖Q.spinTransportCoeffCoord r.1 (L.ψ (u, ξ), ξ)‖) :=
                    mul_le_mul_of_nonneg_left
                      (hcomp_le.trans (mul_le_mul_of_nonneg_left hpoly_le (norm_nonneg _)))
                      (mul_nonneg hsc_nn hj_nn)
                _ = _ := by ring
            have hpb : |C.pou i (Q.norm.chartFromV (L.ψ (u, ξ)))| ≤ 1 := by
              rw [abs_of_nonneg (C.pou.nonneg i _)]; exact C.pou.le_one i _
            have hbu : L.bump (L.ψ (u, ξ)) ≤ 1 := L.bump.le_one
            have hsum_le : L.jac (u, ξ) * Q.norm.chartVolDensity (L.ψ (u, ξ)) *
                (cdim * ((Real.sqrt (Q.norm.jacobianCoord (L.ψ (u, ξ), ξ)))⁻¹ *
                  ‖spinMatToCLM (Q.spinRadialMat (L.ψ (u, ξ), ξ))‖ *
                  ∑ r : Fin (N + 1),
                    T ^ r.1 * ‖Q.spinTransportCoeffCoord r.1 (L.ψ (u, ξ), ξ)‖)) ≤
                Mnear := by
              have hEqS : L.jac (u, ξ) * Q.norm.chartVolDensity (L.ψ (u, ξ)) *
                  (cdim * ((Real.sqrt (Q.norm.jacobianCoord (L.ψ (u, ξ), ξ)))⁻¹ *
                    ‖spinMatToCLM (Q.spinRadialMat (L.ψ (u, ξ), ξ))‖ *
                    ∑ r : Fin (N + 1),
                      T ^ r.1 * ‖Q.spinTransportCoeffCoord r.1 (L.ψ (u, ξ), ξ)‖)) =
                  cdim * ∑ r : Fin (N + 1), T ^ r.1 * Mfun r (u, ξ) := by
                dsimp only [Mfun]; simp_rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ ↦ ?_; ring
              rw [hEqS]
              exact mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hMr_le r _ hqK)
                  (pow_nonneg hT.le _)) (Real.sqrt_nonneg _)
            have hsc_nn : 0 ≤ ((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹ *
                scaledGaussian (4 * (k + 1)) t ξ := by
              have hg := scaledGaussian_pos (4 * (k + 1)) t ξ; have ht0 := ht.1; positivity
            calc L.jac (u, ξ) * (Q.norm.chartVolDensity (L.ψ (u, ξ)) * L.bump (L.ψ (u, ξ)) *
                    (|C.pou i (Q.norm.chartFromV (L.ψ (u, ξ)))| *
                      spinKernelHSNorm P (spinFrameToKernel Q Q
                        (Q.norm.snd_mem_frameSet_of_mem_dom hdom)
                        (Q.norm.baseSet_subset_frameSet ((Q.norm.mem_dom_iff _).mp hdom).1)
                        (localSpinParametrixFrameEnd C i N t (L.ψ (u, ξ), ξ)))))
                ≤ L.jac (u, ξ) * (Q.norm.chartVolDensity (L.ψ (u, ξ)) * 1 *
                    (1 * (cdim * ((((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹ *
                        scaledGaussian (4 * (k + 1)) t ξ) *
                      ((Real.sqrt (Q.norm.jacobianCoord (L.ψ (u, ξ), ξ)))⁻¹ *
                        ‖spinMatToCLM (Q.spinRadialMat (L.ψ (u, ξ), ξ))‖ *
                        ∑ r : Fin (N + 1),
                          T ^ r.1 * ‖Q.spinTransportCoeffCoord r.1 (L.ψ (u, ξ), ξ)‖))))) := by
                  refine mul_le_mul_of_nonneg_left ?_ (L.jac_pos (u, ξ) hqB).le
                  refine mul_le_mul
                    (mul_le_mul_of_nonneg_left hbu (Q.norm.chartVolDensity_nonneg _))
                    ?_ (mul_nonneg (abs_nonneg _) (spinKernelHSNorm_nonneg P _))
                    (mul_nonneg (Q.norm.chartVolDensity_nonneg _) zero_le_one)
                  exact mul_le_mul hpb
                    (hhs.trans (mul_le_mul_of_nonneg_left hEnd_le (Real.sqrt_nonneg _)))
                    (spinKernelHSNorm_nonneg P _) zero_le_one
              _ = (L.jac (u, ξ) * Q.norm.chartVolDensity (L.ψ (u, ξ)) *
                    (cdim * ((Real.sqrt (Q.norm.jacobianCoord (L.ψ (u, ξ), ξ)))⁻¹ *
                      ‖spinMatToCLM (Q.spinRadialMat (L.ψ (u, ξ), ξ))‖ *
                      ∑ r : Fin (N + 1),
                        T ^ r.1 * ‖Q.spinTransportCoeffCoord r.1 (L.ψ (u, ξ), ξ)‖))) *
                    (((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹ *
                      scaledGaussian (4 * (k + 1)) t ξ) := by ring
              _ ≤ Mnear * (((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹ *
                    scaledGaussian (4 * (k + 1)) t ξ) :=
                  mul_le_mul_of_nonneg_right hsum_le hsc_nn
          · have h0 : L.bump (L.ψ (u, ξ)) = 0 := L.bump.zero_of_le_dist (by
              rw [L.bump_rOut]; exact (not_le.mp hmem_v).le)
            rw [h0, mul_zero, zero_mul, mul_zero]
            have hg := scaledGaussian_pos (4 * (k + 1)) t ξ; have ht0 := ht.1; positivity
        have hint_rhs : Integrable (fun ξ : V ↦
            Mnear * (((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹ *
              scaledGaussian (4 * (k + 1)) t ξ)) := by
          have hg : Integrable (scaledGaussian (4 * (k + 1)) t) := by
            have hEq : scaledGaussian (4 * (k + 1)) t =
                fun ξ : V ↦ Real.exp (-(1 / (4 * t)) * ‖ξ‖ ^ 2) := funext fun ξ ↦ by
              rw [scaledGaussian_eq_exp (4 * (k + 1)) ht.1 ξ]; congr 1; ring
            rw [hEq]
            exact integrable_exp_neg_mul_norm_sq (4 * (k + 1)) (by have := ht.1; positivity)
          exact (hg.const_mul _).const_mul _
        have hint_lhs : IntegrableOn (fun ξ : V ↦ L.jac (u, ξ) •
            (Q.norm.chartVolDensity (L.ψ (u, ξ)) * L.bump (L.ψ (u, ξ)) *
              spinKernelHSNorm P (spinParametrixTerm C i N t (Q.norm.chartFromV u)
                (Q.norm.chartFromV (L.ψ (u, ξ))))))
            (Metric.ball (0 : V) L.ξRad) volume := by
          refine hint_rhs.integrableOn.mono' ?_ ?_
          · have hcont_l : ContinuousOn (fun ξ : V ↦ L.jac (u, ξ) •
                (Q.norm.chartVolDensity (L.ψ (u, ξ)) * L.bump (L.ψ (u, ξ)) *
                  spinKernelHSNorm P (spinParametrixTerm C i N t (Q.norm.chartFromV u)
                    (Q.norm.chartFromV (L.ψ (u, ξ)))))) (Metric.ball 0 L.ξRad) := by
              have hψ_c : ContinuousOn (fun ξ ↦ L.ψ (u, ξ)) (Metric.ball 0 L.ξRad) :=
                L.contDiffOn_ψ.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
                  fun _ hξ ↦ ⟨hu_open, hξ⟩
              have hjac_c : ContinuousOn (fun ξ ↦ L.jac (u, ξ)) (Metric.ball 0 L.ξRad) :=
                L.contDiffOn_jac.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
                  fun _ hξ ↦ ⟨hu_open, hξ⟩
              have hvol_c : ContinuousOn (fun ξ ↦ Q.norm.chartVolDensity (L.ψ (u, ξ)))
                  (Metric.ball 0 L.ξRad) :=
                hvol_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
                  fun _ hξ ↦ ⟨hu_open, hξ⟩
              have hcf_c : ContinuousOn (fun ξ ↦ Q.norm.chartFromV (L.ψ (u, ξ)))
                  (Metric.ball 0 L.ξRad) :=
                Q.norm.contMDiffOn_chartFromV.continuousOn.comp hψ_c fun ξ hξ ↦
                  L.ψ_mem_baseCoord (u, ξ) ⟨hu_open, hξ⟩
              exact hjac_c.smul ((hvol_c.mul (L.bump.continuous.comp_continuousOn hψ_c)).mul
                ((continuous_spinKernelHSNorm_spinParametrixTerm C i N ht.1 _).comp_continuousOn
                  hcf_c))
            exact hcont_l.aestronglyMeasurable Metric.isOpen_ball.measurableSet
          · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with ξ hξ
            have hnn : 0 ≤ L.jac (u, ξ) • (Q.norm.chartVolDensity (L.ψ (u, ξ)) *
                L.bump (L.ψ (u, ξ)) *
                spinKernelHSNorm P (spinParametrixTerm C i N t (Q.norm.chartFromV u)
                  (Q.norm.chartFromV (L.ψ (u, ξ))))) := by
              simp only [smul_eq_mul]
              exact mul_nonneg (L.jac_pos (u, ξ) ⟨hu_open, hξ⟩).le
                (mul_nonneg (mul_nonneg (Q.norm.chartVolDensity_nonneg _) L.bump.nonneg)
                  (spinKernelHSNorm_nonneg P _))
            rw [Real.norm_of_nonneg hnn]
            exact hpt_le ξ hξ
        calc ∫ ξ in Metric.ball (0 : V) L.ξRad,
                L.jac (u, ξ) • (Q.norm.chartVolDensity (L.ψ (u, ξ)) * L.bump (L.ψ (u, ξ)) *
                  spinKernelHSNorm P (spinParametrixTerm C i N t (Q.norm.chartFromV u)
                    (Q.norm.chartFromV (L.ψ (u, ξ)))))
            ≤ ∫ ξ in Metric.ball (0 : V) L.ξRad,
                Mnear * (((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹ *
                  scaledGaussian (4 * (k + 1)) t ξ) :=
              setIntegral_mono_on hint_lhs hint_rhs.integrableOn
                Metric.isOpen_ball.measurableSet hpt_le
          _ ≤ ∫ ξ : V, Mnear * (((4 * Real.pi * t) ^ (2 * (k + 1)))⁻¹ *
                scaledGaussian (4 * (k + 1)) t ξ) :=
              setIntegral_le_integral hint_rhs (ae_of_all _ fun ξ ↦ by
                have hg := scaledGaussian_pos (4 * (k + 1)) t ξ; have ht0 := ht.1; positivity)
          _ = Mnear := by
              rw [integral_const_mul,
                integral_inv_four_pi_pow_mul_scaledGaussian_eq_one (k + 1) ht.1, mul_one]
      · have hle_const : ∀ z : M,
            (1 - ηM z) * spinKernelHSNorm P (spinParametrixTerm C i N t (Q.norm.chartFromV u) z) ≤
              Bfar * T ^ 2 := fun z ↦ by
          by_cases hzU : z ∈ Uhalf
          · have h1 : ηM z = 1 := by
              dsimp only [ηM]; rw [Set.indicator_of_mem hzU.1]
              exact L.bump.one_of_mem_closedBall (by
                rw [L.bump_rIn]; exact Metric.ball_subset_closedBall hzU.2)
            rw [h1, sub_self, zero_mul]; positivity
          · have h1m_le : 1 - ηM z ≤ 1 := by
              have hnn : 0 ≤ ηM z := Set.indicator_nonneg (fun _ _ ↦ L.bump.nonneg) z
              linarith
            have hfar_pt := hBfar_le t ht z hzU u hu_cb
            have htsq : t ^ 2 ≤ T ^ 2 := sq_le_sq' (by linarith [ht.1, ht.2]) ht.2
            calc (1 - ηM z) *
                    spinKernelHSNorm P (spinParametrixTerm C i N t (Q.norm.chartFromV u) z)
                ≤ 1 * (Bfar * t ^ 2) :=
                  mul_le_mul h1m_le hfar_pt (spinKernelHSNorm_nonneg P _) zero_le_one
              _ ≤ Bfar * T ^ 2 := by
                  rw [one_mul]; exact mul_le_mul_of_nonneg_left htsq hBfar_nn
        calc ∫ z, (1 - ηM z) *
                spinKernelHSNorm P (spinParametrixTerm C i N t (Q.norm.chartFromV u) z)
                ∂riemannianVolume 𝓘(ℝ, E) M
            ≤ ∫ _z : M, (Bfar * T ^ 2) ∂riemannianVolume 𝓘(ℝ, E) M :=
              integral_mono hfar_int (integrable_const _) hle_const
          _ = Bfar * T ^ 2 * volM := by
              rw [integral_const, smul_eq_mul, Measure.real, mul_comm]
    · obtain ⟨r, hr⟩ := C.normCover.exists_mem_support x₀
      let Qx := C.patch r
      have hx₀_Q : x₀ ∈ Qx.norm.frameSet :=
        Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet r hr)
      let u₀ := Qx.norm.chartToV x₀
      have hopen_u : IsOpen {u ∈ Qx.norm.frameCoord | Qx.norm.chartFromV u ∉ tsupport (C.pou i)} :=
        Qx.norm.contMDiffOn_chartFromV_frameCoord.continuousOn.isOpen_inter_preimage
          Qx.norm.isOpen_frameCoord (isClosed_tsupport _).isOpen_compl
      have hu₀_mem :
          u₀ ∈ {u ∈ Qx.norm.frameCoord | Qx.norm.chartFromV u ∉ tsupport (C.pou i)} :=
        ⟨Qx.norm.chartToV_mem_frameCoord hx₀_Q, fun hm ↦
          hx₀_base (C.normCover.tsupport_subset_baseSet i
            (by rwa [Qx.norm.chartFromV_chartToV hx₀_Q] at hm))⟩
      obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp (hopen_u.mem_nhds hu₀_mem)
      have hcb_sub : Metric.closedBall u₀ (ρ / 2) ⊆ Qx.norm.frameCoord := fun u hu ↦
        (hρ_sub (Metric.closedBall_subset_ball (by linarith) hu)).1
      let W : Set M := Qx.norm.chartFromV '' Metric.ball u₀ (ρ / 2)
      have hW_open : IsOpen W := isOpen_chartFromV_image_ball Qx.norm
        (Metric.ball_subset_closedBall.trans hcb_sub)
      have hx₀_W : x₀ ∈ W :=
        ⟨u₀, Metric.mem_ball_self (by linarith), Qx.norm.chartFromV_chartToV hx₀_Q⟩
      have hdisj : Disjoint (Qx.norm.chartFromV '' Metric.closedBall u₀ (ρ / 2))
          (tsupport (C.pou i)) := by
        rw [Set.disjoint_left]
        rintro _ ⟨u, hu, rfl⟩ hmem
        exact (hρ_sub (Metric.closedBall_subset_ball (by linarith) hu)).2 hmem
      obtain ⟨Boff, hBoff_nn, hBoff_le⟩ :=
        exists_bound_hsNorm_spinParametrixTerm_offDiag C i N 2 hT Qx
          (isCompact_closedBall u₀ (ρ / 2)) hcb_sub (isClosed_tsupport _) hdisj
      let volM : ℝ := (riemannianVolume 𝓘(ℝ, E) M Set.univ).toReal
      refine ⟨W, hW_open, hx₀_W, Boff * T ^ 2 * volM, by positivity, fun t ht x hxW ↦ ?_⟩
      rcases hxW with ⟨u, hu_ball, rfl⟩
      have hu_cb : u ∈ Metric.closedBall u₀ (ρ / 2) := Metric.ball_subset_closedBall hu_ball
      have hpt : ∀ z : M,
          spinKernelHSNorm P (spinParametrixTerm C i N t (Qx.norm.chartFromV u) z) ≤
            Boff * T ^ 2 := fun z ↦ by
        by_cases hzt : z ∈ tsupport (C.pou i)
        · exact (hBoff_le t ht z hzt u hu_cb).trans (mul_le_mul_of_nonneg_left
            (sq_le_sq' (by linarith [ht.1, ht.2]) ht.2) hBoff_nn)
        · have hnot : (Qx.norm.chartFromV u, z) ∉ C.normCover.paramSupport i := fun hm ↦
            hzt (C.normCover.snd_mem_tsupport_of_mem_paramSupport i hm)
          rw [spinParametrixTerm_eq_zero_of_not_mem_paramSupport C i N t hnot,
            spinKernelHSNorm_zero]
          positivity
      calc ∫ z, spinKernelHSNorm P (spinParametrixTerm C i N t (Qx.norm.chartFromV u) z)
              ∂riemannianVolume 𝓘(ℝ, E) M
          ≤ ∫ _z : M, (Boff * T ^ 2) ∂riemannianVolume 𝓘(ℝ, E) M :=
            integral_mono (hint t ht.1 _) (integrable_const _) hpt
        _ = Boff * T ^ 2 * volM := by rw [integral_const, smul_eq_mul, Measure.real, mul_comm]
  choose W hW_open hx_W B_x hBx_nn hBx_le using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W hW_open fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, hx_W x⟩
  refine ⟨∑ x₀ ∈ s, B_x x₀, Finset.sum_nonneg fun x₀ _ ↦ hBx_nn x₀, fun t ht x ↦
    ⟨hint t ht.1 x, ?_⟩⟩
  obtain ⟨x₀, hx₀s, hxW⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact (hBx_le x₀ t ht x hxW).trans
    (Finset.single_le_sum (f := B_x) (fun y _ ↦ hBx_nn y) hx₀s)

/-- **Uniform `L¹` bound for the global order-`N` spin heat parametrix**:
`∫ z, spinKernelHSNorm P (spinParametrix C N t x z) ∂riemannianVolume ≤ B` uniformly in
`t ∈ (0, T]` and `x : M`. -/
theorem exists_bound_integral_spinKernelHSNorm_spinParametrix
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) {T : ℝ} (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioc 0 T, ∀ x : M,
      Integrable (fun z ↦ spinKernelHSNorm P (spinParametrix C N t x z))
        (riemannianVolume 𝓘(ℝ, E) M) ∧
      ∫ z, spinKernelHSNorm P (spinParametrix C N t x z)
        ∂riemannianVolume 𝓘(ℝ, E) M ≤ B := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  choose B_i hBi_nn hBi_le using fun i : Fin C.numPatches ↦
    exists_bound_integral_spinKernelHSNorm_spinParametrixTerm C i N hT
  refine ⟨∑ i : Fin C.numPatches, B_i i, Finset.sum_nonneg fun i _ ↦ hBi_nn i, fun t ht x ↦ ?_⟩
  have hcont_hs : Continuous (fun z ↦ spinKernelHSNorm P (spinParametrix C N t x z)) := by
    have hcont_all := continuous_spinKernelHSNorm_of_continuousOn C (A := spinParametrix C N t)
      fun a b ↦ (contDiffOn_spinKernelInFrame_spinParametrix_joint C N
        (C.patch a) (C.patch b)).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨ht.1, hp.1, hp.2⟩
    exact hcont_all.comp (continuous_const.prodMk continuous_id)
  have hint_all : Integrable (fun z ↦ spinKernelHSNorm P (spinParametrix C N t x z))
      (riemannianVolume 𝓘(ℝ, E) M) :=
    hcont_hs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hint_all, ?_⟩
  have hsum_le : ∀ z : M, spinKernelHSNorm P (spinParametrix C N t x z) ≤
      ∑ i : Fin C.numPatches, spinKernelHSNorm P (spinParametrixTerm C i N t x z) := fun z ↦ by
    rw [spinParametrix_def]
    induction (Finset.univ : Finset (Fin C.numPatches)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (spinKernelHSNorm_add_le P _ _).trans (add_le_add le_rfl ih)
  calc ∫ z, spinKernelHSNorm P (spinParametrix C N t x z) ∂riemannianVolume 𝓘(ℝ, E) M
      ≤ ∫ z, (∑ i : Fin C.numPatches, spinKernelHSNorm P (spinParametrixTerm C i N t x z))
          ∂riemannianVolume 𝓘(ℝ, E) M :=
        integral_mono hint_all
          (integrable_finsetSum _ fun i _ ↦ (hBi_le i t ht x).1) hsum_le
    _ = ∑ i : Fin C.numPatches,
          ∫ z, spinKernelHSNorm P (spinParametrixTerm C i N t x z) ∂riemannianVolume 𝓘(ℝ, E) M :=
        integral_finsetSum _ fun i _ ↦ (hBi_le i t ht x).1
    _ ≤ ∑ i : Fin C.numPatches, B_i i := Finset.sum_le_sum fun i _ ↦ (hBi_le i t ht x).2

end SpinL1Bounds

end PaperLib.Geometry.IndexTheory

end
