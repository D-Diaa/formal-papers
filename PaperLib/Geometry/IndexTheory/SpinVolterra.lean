/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinCompBound
public import PaperLib.Geometry.IndexTheory.VolterraConv

/-!
# Regularity, Derivative Bounds, and Continuity for Spin Parametrix Volterra Convolutions

Establishes fiberwise continuity of `spinKernelHSNorm`, frame-fiber operator-norm bounds, and `C^m`
spatial regularity, exact `iteratedFDeriv` commutation, uniform Hilbert–Schmidt and derivative
bounds, and joint continuity for Volterra convolutions `spinKernelConv (spinParametrix C N) H` and
their `ε`-truncations `spinKernelConvTrunc ε (spinParametrix C N) H`.
-/

@[expose] public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators Nat

open TauCeti
open PaperLib (aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable
  continuousOn_iteratedFDeriv_snd_of_contDiffOn)

namespace IndexTheory

open PaperLib.Geometry.IndexTheory (SpinSpace spinFrameKernelCoord_comp_apply spinToFrame_eq_toLp
  exists_bound_integral_spinKernelHSNorm_spinParametrix)

section SpinFiberBounds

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

/-- Fiberwise continuity of `spinKernelHSNorm P` on a single `SpinKernelFiber P x y`. -/
theorem continuous_spinKernelHSNorm_fiber (P : SpinHermitianPair hD) (x y : M) :
    Continuous (fun A : SpinKernelFiber P x y ↦ spinKernelHSNorm P A) := by
  let _ : FiniteDimensional ℂ (SpinSpace P x) :=
    VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) x
  let _ : FiniteDimensional ℂ (SpinSpace P y) :=
    VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (SpinSpace P) y
  let _ : FiniteDimensional ℝ (SpinSpace P x) := spinSpace_finiteReal P x
  let _ : FiniteDimensional ℝ (SpinSpace P y) := spinSpace_finiteReal P y
  let _ : FiniteDimensional ℝ (SpinKernelFiber P x y) := Module.Finite.trans ℂ _
  let e := stdOrthonormalBasis ℝ (SpinSpace P y)
  let Φ : SpinKernelFiber P x y →ₗ[ℝ]
      PiLp 2 (fun _ : Fin (Module.finrank ℝ (SpinSpace P y)) ↦ SpinSpace P x) :=
    { toFun := fun A ↦ WithLp.toLp 2 (fun i ↦ A (e i))
      map_add' := fun A B ↦ by ext i; simp
      map_smul' := fun c A ↦ by ext i; simp }
  let Φc : SpinKernelFiber P x y →L[ℝ]
      PiLp 2 (fun _ : Fin (Module.finrank ℝ (SpinSpace P y)) ↦ SpinSpace P x) :=
    Φ.toContinuousLinearMap
  have hnorm : ∀ A : SpinKernelFiber P x y, ‖Φc A‖ = spinKernelHSNorm P A := fun A ↦ by
    have hsq : ‖Φc A‖ ^ 2 = (spinKernelHSNorm P A) ^ 2 := by
      rw [spinKernelHSNorm_sq, spinKernelHSInner_eq_sum P e, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖A (e i)‖ ^ 2 = _
      rw [real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg (Φc A), spinKernelHSNorm_nonneg P A]
  exact Φc.continuous.norm.congr hnorm

/-- Inverse continuous linear map recovering a spin fiber kernel from its `spinFrameKernelCoord`
matrix. -/
def spinFrameKernelCoordInv {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Qx Py : SpinFramePatch hdim o P S) {x y : M}
    (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet) :
    SpinEndCoord Fpos Fneg →L[ℝ] SpinKernelFiber P x y :=
  LinearMap.mkContinuous
    { toFun := spinFrameToKernel Qx Py hx hy
      map_add' := fun T₁ T₂ ↦ by
        ext v
        rw [add_apply]
        simp only [spinFrameToKernel_def, ContinuousLinearMap.coe_mk',
          PaperLib.LinearMap.linearPartComplex_apply, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.comp_apply, add_apply, map_add, smul_add,
          smul_sub]
        abel
      map_smul' := fun c T ↦ by
        ext v
        rw [RingHom.id_apply, smul_apply]
        have hI : ∀ w : SpinSpace P x, Complex.I • (c • w) = c • (Complex.I • w) := fun w ↦ by
          change (Complex.I : ℂ) • ((c : ℂ) • w) = (c : ℂ) • ((Complex.I : ℂ) • w)
          rw [smul_smul, smul_smul, mul_comm]
        simp only [spinFrameToKernel_def, ContinuousLinearMap.coe_mk',
          PaperLib.LinearMap.linearPartComplex_apply, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.comp_apply, smul_apply, map_smul, hI, smul_sub,
          smul_comm (2⁻¹ : ℝ) c] }
    1 fun T ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ ?_
      change ‖spinFrameToKernel Qx Py hx hy T v‖ ≤ ‖T‖ * ‖v‖
      rw [spinFrameToKernel_def, ContinuousLinearMap.coe_mk',
        PaperLib.LinearMap.linearPartComplex_apply]
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
      have hbd : ∀ w : SpinSpace P y,
          ‖frameToSpin Qx hx (T (spinToFrame Py hy w))‖ ≤ ‖T‖ * ‖w‖ := fun w ↦ by
        change ‖(Qx.spinBasisAt hx).repr.symm (T ((Py.spinBasisAt hy).repr w))‖ ≤ ‖T‖ * ‖w‖
        rw [LinearIsometryEquiv.norm_map]
        calc ‖T ((Py.spinBasisAt hy).repr w)‖
            ≤ ‖T‖ * ‖(Py.spinBasisAt hy).repr w‖ := T.le_opNorm _
          _ = ‖T‖ * ‖w‖ := by rw [LinearIsometryEquiv.norm_map]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (2⁻¹ : ℝ) * ‖(frameToSpin Qx hx) (T ((spinToFrame Py hy) v)) -
            Complex.I • frameToSpin Qx hx (T (spinToFrame Py hy (Complex.I • v)))‖
          ≤ (2⁻¹ : ℝ) * (‖(frameToSpin Qx hx) (T ((spinToFrame Py hy) v))‖ +
              ‖Complex.I • frameToSpin Qx hx (T (spinToFrame Py hy (Complex.I • v)))‖) := by
            gcongr; exact norm_sub_le _ _
        _ ≤ (2⁻¹ : ℝ) * (‖T‖ * ‖v‖ + ‖T‖ * ‖v‖) := by
            gcongr
            · exact hbd v
            · rw [spinSpace_norm_smul_complex P x, Complex.norm_I, one_mul]
              refine (hbd (Complex.I • v)).trans_eq ?_
              rw [spinSpace_norm_smul_complex P y, Complex.norm_I, one_mul]
        _ = ‖T‖ * ‖v‖ := by ring

@[simp]
theorem spinFrameKernelCoordInv_spinFrameKernelCoord {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Qx Py : SpinFramePatch hdim o P S) {x y : M}
    (hx : x ∈ Qx.norm.frameSet) (hy : y ∈ Py.norm.frameSet)
    (K : SpinKernelFiber P x y) :
    spinFrameKernelCoordInv Qx Py hx hy (spinFrameKernelCoord Qx Py hx hy K) = K := by
  rw [spinFrameKernelCoordInv, LinearMap.mkContinuous_apply]
  exact spinFrameToKernel_spinFrameKernelCoord Qx Py hx hy K

/-- On a single fiber `(x, y)`, the operator norm of a spin kernel is bounded by a constant
multiple of its Hilbert–Schmidt norm. -/
theorem exists_opNorm_le_mul_spinKernelHSNorm {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) (x y : M) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ A : SpinKernelFiber P x y, ‖A‖ ≤ c * spinKernelHSNorm P A := by
  obtain ⟨ix, hix⟩ := C.normCover.exists_mem_support x
  obtain ⟨iy, hiy⟩ := C.normCover.exists_mem_support y
  let Qx := C.patch ix
  let Py := C.patch iy
  have hx : x ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet ix hix)
  have hy : y ∈ Py.norm.frameSet :=
    Py.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet iy hiy)
  refine ⟨‖spinFrameKernelCoordInv Qx Py hx hy‖, ContinuousLinearMap.opNorm_nonneg _,
    fun A ↦ ?_⟩
  calc ‖A‖
      = ‖spinFrameKernelCoordInv Qx Py hx hy (spinFrameKernelCoord Qx Py hx hy A)‖ := by
        rw [spinFrameKernelCoordInv_spinFrameKernelCoord]
    _ ≤ ‖spinFrameKernelCoordInv Qx Py hx hy‖ * ‖spinFrameKernelCoord Qx Py hx hy A‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖spinFrameKernelCoordInv Qx Py hx hy‖ * spinKernelHSNorm P A :=
        mul_le_mul_of_nonneg_left (norm_spinFrameKernelCoord_le_spinKernelHSNorm Qx Py hx hy A)
          (ContinuousLinearMap.opNorm_nonneg _)

end SpinFiberBounds

section SpinParametrixVolterra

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

/-- Measurability of `s ↦ iteratedFDeriv ℝ j` of
`spinSpatialKernelComp (spinParametrix C N (t - s)) (H s)` on any `Set.Ioo a b ⊆ Set.Ioo 0 t`. -/
private theorem aestronglyMeasurable_iteratedFDeriv_spinParametrix_comp
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) {T : ℝ} {m : ℕ}
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    (Qx Py : SpinFramePatch hdim o P S)
    {t a b : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) (ha : 0 ≤ a) (hb : b ≤ t)
    {y : M} (hy : y ∈ Py.norm.frameSet)
    {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hu : u ∈ Qx.norm.frameCoord) (j : ℕ) :
    AEStronglyMeasurable
      (fun s ↦ iteratedFDeriv ℝ j
        (fun u' ↦ spinKernelInFrame Qx Py
          (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s)) u' y) u)
      (volume.restrict (Set.Ioo a b)) := by
  have hsub : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) t := fun s hs ↦
    ⟨lt_of_le_of_lt ha hs.1, lt_of_lt_of_le hs.2 hb⟩
  have hcont0 : ∀ u' ∈ Qx.norm.frameCoord,
      AEStronglyMeasurable
        (fun s ↦ spinKernelInFrame Qx Py
          (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s)) u' y)
        (volume.restrict (Set.Ioo a b)) := fun u' hu' ↦ by
    have hjoint := continuousOn_spinKernelInFrame_spinSpatialKernelComp_spinParametrix_joint
      C N hH Qx Py
    let gmap : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1))) := fun s ↦ (t - s, s, u', Py.norm.chartToV y)
    have hg_cont : Continuous gmap :=
      (continuous_const.sub continuous_id).prodMk
        (continuous_id.prodMk (continuous_const.prodMk continuous_const))
    have hmaps : Set.MapsTo gmap (Set.Ioo a b)
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioc (0 : ℝ) T ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord) :=
      fun s hs ↦ by
        have hs0 := hsub hs
        exact ⟨Set.mem_Ioi.mpr (sub_pos.mpr hs0.2), ⟨hs0.1, hs0.2.le.trans ht.2⟩,
          hu', Py.norm.chartToV_mem_frameCoord hy⟩
    exact ((hjoint.comp hg_cont.continuousOn hmaps).congr fun s _ ↦ by
      simp only [Function.comp_apply, gmap, Py.norm.chartFromV_chartToV hy]).aestronglyMeasurable
        measurableSet_Ioo
  have hdiff : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)),
      ContDiffOn ℝ (j : WithTop ℕ∞)
        (fun u' ↦ spinKernelInFrame Qx Py
          (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s)) u' y) Qx.norm.frameCoord := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs0 := hsub hs
    exact ((contDiffOn_spinKernelInFrame_spinSpatialKernelComp_spinParametrix C N hH Qx Py
      ⟨hs0.1, hs0.2.le.trans ht.2⟩ hy).comp (contDiffOn_const.prodMk contDiffOn_id)
      fun u' hu' ↦ ⟨Set.mem_Ioi.mpr (sub_pos.mpr hs0.2), hu'⟩).of_le
      (by norm_cast; exact le_top)
  exact aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable Qx.norm.isOpen_frameCoord
    hcont0 hdiff j le_rfl u hu

/-- Global uniform Hilbert–Schmidt `O(s²)` bound for
`spinSpatialKernelComp (spinParametrix C N τ) (H s)` across `τ, s ∈ (0, T]`. -/
theorem exists_bound_hsNorm_spinSpatialKernelComp_spinParametrix
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) {T : ℝ} (hT : 0 < T) {m : ℕ}
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ ∈ Set.Ioc (0 : ℝ) T, ∀ s ∈ Set.Ioc (0 : ℝ) T, ∀ x y : M,
      spinKernelHSNorm P (spinSpatialKernelComp (spinParametrix C N τ) (H s) x y) ≤
        B * s ^ 2 := by
  obtain ⟨Bk, hBk_nn, hBk⟩ := exists_bound_integral_spinKernelHSNorm_spinParametrix C N hT
  obtain ⟨BH, hBH_nn, hBH⟩ := hH.exists_bound_hsNorm C
  refine ⟨Bk * BH, mul_nonneg hBk_nn hBH_nn, fun τ hτ s hs x y ↦ ?_⟩
  have hint := integrable_spinParametrix_comp_regular C N hH hτ.1 hs x y
  have h1 := spinKernelHSNorm_integral_le P hint
  have hcont_c := continuous_spin_comp_regular_of_continuousOn C hH (A := spinParametrix C N τ)
    (fun a b ↦ (contDiffOn_spinKernelInFrame_spinParametrix_joint C N (C.patch a)
      (C.patch b)).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hp ↦ ⟨hτ.1, hp.1, hp.2⟩) hs x y
  have hmeas_lhs : ∀ z : M, True := fun _ ↦ trivial
  have hcont_hs :
      Continuous (fun z ↦ spinKernelHSNorm P ((spinParametrix C N τ x z).comp (H s z y))) :=
    (continuous_spinKernelHSNorm_fiber P x y).comp hcont_c
  have hint_hs : Integrable (fun z ↦ spinKernelHSNorm P (spinParametrix C N τ x z) * (BH * s ^ 2))
      (riemannianVolume 𝓘(ℝ, E) M) := (hBk τ hτ x).1.mul_const _
  have hle_pt : ∀ z : M,
      spinKernelHSNorm P ((spinParametrix C N τ x z).comp (H s z y)) ≤
        spinKernelHSNorm P (spinParametrix C N τ x z) * (BH * s ^ 2) := fun z ↦
    (spinKernelHSNorm_comp_le P (spinParametrix C N τ x z) (H s z y)).trans
      (mul_le_mul_of_nonneg_left (hBH s hs z y) (spinKernelHSNorm_nonneg P _))
  have hint_lhs : Integrable
      (fun z ↦ spinKernelHSNorm P ((spinParametrix C N τ x z).comp (H s z y)))
      (riemannianVolume 𝓘(ℝ, E) M) :=
    hint_hs.mono' hcont_hs.aestronglyMeasurable (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (spinKernelHSNorm_nonneg P _)]
      exact hle_pt z)
  calc spinKernelHSNorm P (spinSpatialKernelComp (spinParametrix C N τ) (H s) x y)
      ≤ ∫ z, spinKernelHSNorm P ((spinParametrix C N τ x z).comp (H s z y))
          ∂riemannianVolume 𝓘(ℝ, E) M := by rw [spinSpatialKernelComp_def]; exact h1
    _ ≤ ∫ z, spinKernelHSNorm P (spinParametrix C N τ x z) * (BH * s ^ 2)
          ∂riemannianVolume 𝓘(ℝ, E) M := integral_mono hint_lhs hint_hs hle_pt
    _ = (∫ z, spinKernelHSNorm P (spinParametrix C N τ x z) ∂riemannianVolume 𝓘(ℝ, E) M) *
          (BH * s ^ 2) := integral_mul_const _ _
    _ ≤ Bk * (BH * s ^ 2) := mul_le_mul_of_nonneg_right (hBk τ hτ x).2 (by positivity)
    _ = Bk * BH * s ^ 2 := by ring

/-- Continuity on `(0, t)` of `s ↦ spinSpatialKernelComp (spinParametrix C N (t - s)) (H s) x y`. -/
theorem continuousOn_spinSpatialKernelComp_spinParametrix_s
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) {T : ℝ} {m : ℕ}
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) (x y : M) :
    ContinuousOn (fun s ↦ spinSpatialKernelComp (spinParametrix C N (t - s)) (H s) x y)
      (Set.Ioo (0 : ℝ) t) := by
  obtain ⟨ix, hix⟩ := C.normCover.exists_mem_support x
  obtain ⟨iy, hiy⟩ := C.normCover.exists_mem_support y
  let Qx := C.patch ix
  let Py := C.patch iy
  have hx : x ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet ix hix)
  have hy : y ∈ Py.norm.frameSet :=
    Py.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet iy hiy)
  have hjoint := continuousOn_spinKernelInFrame_spinSpatialKernelComp_spinParametrix_joint
    C N hH Qx Py
  let gmap : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
      EuclideanSpace ℝ (Fin (4 * (k + 1))) :=
    fun s ↦ (t - s, s, Qx.norm.chartToV x, Py.norm.chartToV y)
  have hg_cont : ContinuousOn gmap (Set.Ioo (0 : ℝ) t) :=
    ((continuous_const.sub continuous_id).prodMk
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
  have hg_maps : Set.MapsTo gmap (Set.Ioo (0 : ℝ) t)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioc (0 : ℝ) T ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord) :=
    fun s hs ↦ ⟨Set.mem_Ioi.mpr (sub_pos.mpr hs.2), ⟨hs.1, hs.2.le.trans ht.2⟩,
      Qx.norm.chartToV_mem_frameCoord hx, Py.norm.chartToV_mem_frameCoord hy⟩
  have hcomp := (spinFrameKernelCoordInv Qx Py hx hy).continuous.comp_continuousOn
    (hjoint.comp hg_cont hg_maps)
  refine hcomp.congr fun s _ ↦ ?_
  symm
  change spinFrameKernelCoordInv Qx Py hx hy
      (spinKernelInFrame Qx Py (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s))
        (Qx.norm.chartToV x) (Py.norm.chartFromV (Py.norm.chartToV y))) = _
  rw [Py.norm.chartFromV_chartToV hy,
    spinKernelInFrame_of_mem Qx Py _ (Qx.norm.chartToV_mem_frameCoord hx) hy]
  have hcongr : ∀ {x' : M} (hx' : x' ∈ Qx.norm.frameSet), x' = x →
      spinFrameKernelCoordInv Qx Py hx hy (spinFrameKernelCoord Qx Py hx' hy
        (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s) x' y)) =
      spinSpatialKernelComp (spinParametrix C N (t - s)) (H s) x y := by
    rintro _ _ rfl
    exact spinFrameKernelCoordInv_spinFrameKernelCoord Qx Py hx hy _
  exact hcongr _ (Qx.norm.chartFromV_chartToV hx)

/-- `IntegrableOn` of `s ↦ spinSpatialKernelComp (spinParametrix C N (t - s)) (H s) x y` on any
subinterval `Set.Ioo a b ⊆ Set.Ioo 0 t`. -/
theorem integrableOn_spinSpatialKernelComp_spinParametrix
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) {T : ℝ} (hT : 0 < T) {m : ℕ}
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    {t a b : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) (ha : 0 ≤ a) (hb : b ≤ t) (x y : M) :
    IntegrableOn (fun s ↦ spinSpatialKernelComp (spinParametrix C N (t - s)) (H s) x y)
      (Set.Ioo a b) := by
  have hsub : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) t := fun s hs ↦
    ⟨lt_of_le_of_lt ha hs.1, lt_of_lt_of_le hs.2 hb⟩
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_hsNorm_spinSpatialKernelComp_spinParametrix C N hT hH
  obtain ⟨c, hc_nn, hc_le⟩ := exists_opNorm_le_mul_spinKernelHSNorm C x y
  have hmeas : AEStronglyMeasurable
      (fun s ↦ spinSpatialKernelComp (spinParametrix C N (t - s)) (H s) x y)
      (volume.restrict (Set.Ioo a b)) :=
    ((continuousOn_spinSpatialKernelComp_spinParametrix_s C N hH ht x y).mono
      hsub).aestronglyMeasurable measurableSet_Ioo
  have hconst : IntegrableOn (fun _ : ℝ ↦ c * (B * T ^ 2)) (Set.Ioo a b) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  refine hconst.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs0 : s ∈ Set.Ioo (0 : ℝ) t := hsub hs
  have hts : t - s ∈ Set.Ioc (0 : ℝ) T := ⟨sub_pos.mpr hs0.2, by linarith [hs0.1, ht.2]⟩
  have hsI : s ∈ Set.Ioc (0 : ℝ) T := ⟨hs0.1, hs0.2.le.trans ht.2⟩
  calc ‖spinSpatialKernelComp (spinParametrix C N (t - s)) (H s) x y‖
      ≤ c * spinKernelHSNorm P (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s) x y) :=
        hc_le _
    _ ≤ c * (B * s ^ 2) := mul_le_mul_of_nonneg_left (hB (t - s) hts s hsI x y) hc_nn
    _ ≤ c * (B * T ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.1.le hsI.2 2) hB_nn) hc_nn

/-- Global `O(t³)` Hilbert–Schmidt norm bound for `spinKernelConv (spinParametrix C N) H`. -/
theorem exists_bound_hsNorm_spinKernelConv_spinParametrix
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) {T : ℝ} (hT : 0 < T) {m : ℕ}
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ x y : M,
      spinKernelHSNorm P (spinKernelConv (spinParametrix C N) H t x y) ≤ B * t ^ 3 := by
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_hsNorm_spinSpatialKernelComp_spinParametrix C N hT hH
  refine ⟨B / 3, by positivity, fun t ht x y ↦ ?_⟩
  rw [spinKernelConv_def]
  have hint := integrableOn_spinSpatialKernelComp_spinParametrix C N hT hH ht le_rfl le_rfl x y
  have h1 := spinKernelHSNorm_integral_le P hint
  have hbd_int : IntegrableOn (fun s : ℝ ↦ B * s ^ 2) (Set.Ioo (0 : ℝ) t) :=
    (continuous_const.mul (continuous_pow 2)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have hmeas_lhs : AEStronglyMeasurable
      (fun s ↦ spinKernelHSNorm P (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s) x y))
      (volume.restrict (Set.Ioo (0 : ℝ) t)) :=
    ((continuous_spinKernelHSNorm_fiber P x y).comp_continuousOn
      (continuousOn_spinSpatialKernelComp_spinParametrix_s C N hH ht x y)).aestronglyMeasurable
        measurableSet_Ioo
  have hle_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) t)),
      spinKernelHSNorm P (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s) x y) ≤
        B * s ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hB (t - s) ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩ s ⟨hs.1, hs.2.le.trans ht.2⟩ x y
  have hint_lhs : IntegrableOn
      (fun s ↦ spinKernelHSNorm P (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s) x y))
      (Set.Ioo (0 : ℝ) t) :=
    hbd_int.mono' hmeas_lhs (hle_ae.mono fun s hs ↦ by
      rwa [Real.norm_of_nonneg (spinKernelHSNorm_nonneg P _)])
  have hsq_int : ∫ s in Set.Ioo (0 : ℝ) t, s ^ 2 = t ^ 3 / 3 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le, integral_pow]
    norm_num
  calc spinKernelHSNorm P (∫ s in Set.Ioo (0 : ℝ) t,
          spinSpatialKernelComp (spinParametrix C N (t - s)) (H s) x y)
      ≤ ∫ s in Set.Ioo (0 : ℝ) t,
          spinKernelHSNorm P (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s) x y) := h1
    _ ≤ ∫ s in Set.Ioo (0 : ℝ) t, B * s ^ 2 := integral_mono_ae hint_lhs hbd_int hle_ae
    _ = B * ∫ s in Set.Ioo (0 : ℝ) t, s ^ 2 := integral_const_mul B _
    _ = B / 3 * t ^ 3 := by rw [hsq_int]; ring

/-- Unified `C^m` spatial regularity and exact `iteratedFDeriv` commutation for integrals over
`Set.Ioo a b ⊆ Set.Ioo 0 t` of `spinSpatialKernelComp (spinParametrix C N (t - s)) (H s)`. -/
theorem contDiffOn_and_iteratedFDeriv_setIntegral_spinParametrix
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N m : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    (Qx Py : SpinFramePatch hdim o P S)
    {t a b : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) (ha : 0 ≤ a) (hb : b ≤ t)
    {y : M} (hy : y ∈ Py.norm.frameSet) :
    ContDiffOn ℝ (m : WithTop ℕ∞)
      (fun u ↦ ∫ s in Set.Ioo a b,
        spinKernelInFrame Qx Py (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s)) u y)
      Qx.norm.frameCoord ∧
    ∀ u ∈ Qx.norm.frameCoord, ∀ j ≤ m,
      iteratedFDeriv ℝ j
        (fun u' ↦ ∫ s in Set.Ioo a b,
          spinKernelInFrame Qx Py
            (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s)) u' y) u =
        ∫ s in Set.Ioo a b,
          iteratedFDeriv ℝ j
            (fun u' ↦ spinKernelInFrame Qx Py
              (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s)) u' y) u := by
  let F : EuclideanSpace ℝ (Fin (4 * (k + 1))) → ℝ → SpinEndCoord Fpos Fneg :=
    fun u s ↦ spinKernelInFrame Qx Py
      (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s)) u y
  have hsub_oo : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) t := fun s hs ↦
    ⟨lt_of_le_of_lt ha hs.1, lt_of_lt_of_le hs.2 hb⟩
  have hloc : ∀ u₀ ∈ Qx.norm.frameCoord, ∃ r > 0, Metric.ball u₀ r ⊆ Qx.norm.frameCoord ∧
      ContDiffOn ℝ (m : WithTop ℕ∞) (fun u ↦ ∫ s in Set.Ioo a b, F u s) (Metric.ball u₀ r) ∧
      ∀ u ∈ Metric.ball u₀ r, ∀ j ≤ m,
        iteratedFDeriv ℝ j (fun u' ↦ ∫ s in Set.Ioo a b, F u' s) u =
          ∫ s in Set.Ioo a b, iteratedFDeriv ℝ j (F · s) u := fun u₀ hu₀ ↦ by
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp Qx.norm.isOpen_frameCoord u₀ hu₀
    have hcb_sub : Metric.closedBall u₀ (ρ / 2) ⊆ Qx.norm.frameCoord := fun u hu ↦
      hρ_sub (Metric.closedBall_subset_ball (by linarith) hu)
    obtain ⟨B, hB_nn, hB_le⟩ := exists_bound_iteratedFDeriv_spinSpatialKernelComp_spinParametrix
      C N m hT hH Qx Py (isCompact_closedBall u₀ (ρ / 2)) hcb_sub
    have hF_diff : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)),
        ContDiffOn ℝ (m : WithTop ℕ∞) (F · s) (Metric.ball u₀ (ρ / 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs0 := hsub_oo hs
      have hcd := (contDiffOn_spinKernelInFrame_spinSpatialKernelComp_spinParametrix C N hH Qx Py
        ⟨hs0.1, hs0.2.le.trans ht.2⟩ hy).comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun u hu ↦ ⟨Set.mem_Ioi.mpr (sub_pos.mpr hs0.2),
          hcb_sub (Metric.ball_subset_closedBall hu)⟩)
      exact hcd.of_le (by norm_cast; exact le_top)
    have hF_meas : ∀ u ∈ Metric.ball u₀ (ρ / 2), ∀ i : ℕ, (i : WithTop ℕ∞) ≤ (m : ℕ∞) →
        AEStronglyMeasurable (fun s ↦ iteratedFDeriv ℝ i (F · s) u)
          (volume.restrict (Set.Ioo a b)) := fun u hu i _ ↦
      aestronglyMeasurable_iteratedFDeriv_spinParametrix_comp C N hH Qx Py ht ha hb hy
        (hcb_sub (Metric.ball_subset_closedBall hu)) i
    have hF_bd : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)),
        ∀ u ∈ Metric.ball u₀ (ρ / 2), ∀ i : ℕ, (i : WithTop ℕ∞) ≤ (m : ℕ∞) →
          ‖iteratedFDeriv ℝ i (F · s) u‖ ≤ B * T ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs u hu i hi
      have hs0 := hsub_oo hs
      have hi' : i ≤ m := by exact_mod_cast hi
      have h1 := hB_le (t - s) ⟨sub_pos.mpr hs0.2, by linarith [hs0.1, ht.2]⟩
        s ⟨hs0.1, hs0.2.le.trans ht.2⟩ y hy u (Metric.ball_subset_closedBall hu) i hi'
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hB_nn)
      exact pow_le_pow_left₀ hs0.1.le (hs0.2.le.trans ht.2) 2
    obtain ⟨hcd, hder⟩ := contDiffOn_integral_and_iteratedFDeriv_eq (n := (m : ℕ∞))
      Metric.isOpen_ball hF_diff hF_meas hF_bd
      (fun _ _ ↦ integrableOn_const (by simp [Real.volume_Ioo]))
    exact ⟨ρ / 2, by linarith, Metric.ball_subset_closedBall.trans hcb_sub, hcd,
      fun u hu j hj ↦ hder u hu j (by exact_mod_cast hj)⟩
  refine ⟨fun u₀ hu₀ ↦ ?_, fun u₀ hu₀ j hj ↦ ?_⟩
  · obtain ⟨r, hr, _, hcd, _⟩ := hloc u₀ hu₀
    exact (hcd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).contDiffWithinAt
  · obtain ⟨r, hr, _, _, hder⟩ := hloc u₀ hu₀
    exact hder u₀ (Metric.mem_ball_self hr) j hj

private theorem spinKernelInFrame_spinKernelConv_eq_integral
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) {T : ℝ} (hT : 0 < T) {m : ℕ}
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    (Qx Py : SpinFramePatch hdim o P S)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T)
    {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hu : u ∈ Qx.norm.frameCoord)
    {y : M} (hy : y ∈ Py.norm.frameSet) :
    spinKernelInFrame Qx Py (spinKernelConv (spinParametrix C N) H t) u y =
      ∫ s in Set.Ioo (0 : ℝ) t,
        spinKernelInFrame Qx Py (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s)) u y := by
  have hfun : spinKernelConv (spinParametrix C N) H t = fun x' y' ↦
      ∫ s in Set.Ioo (0 : ℝ) t,
        spinSpatialKernelComp (spinParametrix C N (t - s)) (H s) x' y' :=
    funext fun x' ↦ funext fun y' ↦ spinKernelConv_def (spinParametrix C N) H t x' y'
  rw [hfun]
  exact spinKernelInFrame_integral Qx Py hu hy
    (integrableOn_spinSpatialKernelComp_spinParametrix C N hT hH ht le_rfl le_rfl
      (Qx.norm.chartFromV u) y)

private theorem spinKernelInFrame_spinKernelConvTrunc_eq_integral
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) {T : ℝ} (hT : 0 < T) {m : ℕ}
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    (Qx Py : SpinFramePatch hdim o P S)
    {ε t : ℝ} (hε : 0 ≤ ε) (ht : t ∈ Set.Ioc (0 : ℝ) T)
    {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hu : u ∈ Qx.norm.frameCoord)
    {y : M} (hy : y ∈ Py.norm.frameSet) :
    spinKernelInFrame Qx Py (spinKernelConvTrunc ε (spinParametrix C N) H t) u y =
      ∫ s in Set.Ioo (0 : ℝ) (t - ε),
        spinKernelInFrame Qx Py (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s)) u y := by
  have hfun : spinKernelConvTrunc ε (spinParametrix C N) H t = fun x' y' ↦
      ∫ s in Set.Ioo (0 : ℝ) (t - ε),
        spinSpatialKernelComp (spinParametrix C N (t - s)) (H s) x' y' :=
    funext fun x' ↦ funext fun y' ↦ spinKernelConvTrunc_def ε (spinParametrix C N) H t x' y'
  rw [hfun]
  exact spinKernelInFrame_integral Qx Py hu hy
    (integrableOn_spinSpatialKernelComp_spinParametrix C N hT hH ht le_rfl (by linarith)
      (Qx.norm.chartFromV u) y)

theorem contDiffOn_spinKernelInFrame_spinKernelConv_spinParametrix
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N m : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    (Qx Py : SpinFramePatch hdim o P S)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) {y : M} (hy : y ∈ Py.norm.frameSet) :
    ContDiffOn ℝ (m : WithTop ℕ∞)
      (fun u ↦ spinKernelInFrame Qx Py (spinKernelConv (spinParametrix C N) H t) u y)
      Qx.norm.frameCoord :=
  (contDiffOn_and_iteratedFDeriv_setIntegral_spinParametrix C N m hT hH Qx Py
    ht le_rfl le_rfl hy).1.congr fun _ hu ↦
    spinKernelInFrame_spinKernelConv_eq_integral C N hT hH Qx Py ht hu hy

theorem iteratedFDeriv_spinKernelInFrame_spinKernelConv_spinParametrix
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N m : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    (Qx Py : SpinFramePatch hdim o P S)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) {y : M} (hy : y ∈ Py.norm.frameSet)
    {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hu : u ∈ Qx.norm.frameCoord)
    {j : ℕ} (hj : j ≤ m) :
    iteratedFDeriv ℝ j
        (fun u' ↦ spinKernelInFrame Qx Py (spinKernelConv (spinParametrix C N) H t) u' y) u =
      ∫ s in Set.Ioo (0 : ℝ) t,
        iteratedFDeriv ℝ j
          (fun u' ↦ spinKernelInFrame Qx Py
            (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s)) u' y) u := by
  have hEv :
      (fun u' ↦ spinKernelInFrame Qx Py (spinKernelConv (spinParametrix C N) H t) u' y) =ᶠ[𝓝 u]
      (fun u' ↦ ∫ s in Set.Ioo (0 : ℝ) t,
        spinKernelInFrame Qx Py
          (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s)) u' y) := by
    filter_upwards [Qx.norm.isOpen_frameCoord.mem_nhds hu] with u' hu'
    exact spinKernelInFrame_spinKernelConv_eq_integral C N hT hH Qx Py ht hu' hy
  rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hEv j).eq_of_nhds]
  exact (contDiffOn_and_iteratedFDeriv_setIntegral_spinParametrix C N m hT hH Qx Py
    ht le_rfl le_rfl hy).2 u hu j hj

theorem contDiffOn_spinKernelInFrame_spinKernelConvTrunc_spinParametrix
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N m : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    (Qx Py : SpinFramePatch hdim o P S)
    {ε t : ℝ} (hε : 0 ≤ ε) (ht : t ∈ Set.Ioc (0 : ℝ) T) {y : M} (hy : y ∈ Py.norm.frameSet) :
    ContDiffOn ℝ (m : WithTop ℕ∞)
      (fun u ↦ spinKernelInFrame Qx Py (spinKernelConvTrunc ε (spinParametrix C N) H t) u y)
      Qx.norm.frameCoord :=
  (contDiffOn_and_iteratedFDeriv_setIntegral_spinParametrix C N m hT hH Qx Py
    ht le_rfl (by linarith) hy).1.congr fun _ hu ↦
    spinKernelInFrame_spinKernelConvTrunc_eq_integral C N hT hH Qx Py hε ht hu hy

theorem iteratedFDeriv_spinKernelInFrame_spinKernelConvTrunc_spinParametrix
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N m : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    (Qx Py : SpinFramePatch hdim o P S)
    {ε t : ℝ} (hε : 0 ≤ ε) (ht : t ∈ Set.Ioc (0 : ℝ) T) {y : M} (hy : y ∈ Py.norm.frameSet)
    {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hu : u ∈ Qx.norm.frameCoord)
    {j : ℕ} (hj : j ≤ m) :
    iteratedFDeriv ℝ j
        (fun u' ↦ spinKernelInFrame Qx Py
          (spinKernelConvTrunc ε (spinParametrix C N) H t) u' y) u =
      ∫ s in Set.Ioo (0 : ℝ) (t - ε),
        iteratedFDeriv ℝ j
          (fun u' ↦ spinKernelInFrame Qx Py
            (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s)) u' y) u := by
  have hEv : (fun u' ↦
        spinKernelInFrame Qx Py (spinKernelConvTrunc ε (spinParametrix C N) H t) u' y) =ᶠ[𝓝 u]
      (fun u' ↦ ∫ s in Set.Ioo (0 : ℝ) (t - ε),
        spinKernelInFrame Qx Py
          (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s)) u' y) := by
    filter_upwards [Qx.norm.isOpen_frameCoord.mem_nhds hu] with u' hu'
    exact spinKernelInFrame_spinKernelConvTrunc_eq_integral C N hT hH Qx Py hε ht hu' hy
  rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hEv j).eq_of_nhds]
  exact (contDiffOn_and_iteratedFDeriv_setIntegral_spinParametrix C N m hT hH Qx Py
    ht le_rfl (by linarith) hy).2 u hu j hj

/-- Uniform `C^m` `O(t³)` derivative bound for `spinKernelConv (spinParametrix C N) H` on compact
`Kx ⊆ Qx.norm.frameCoord`. -/
theorem exists_bound_iteratedFDeriv_spinKernelConv_spinParametrix
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N m : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    (Qx Py : SpinFramePatch hdim o P S)
    {Kx : Set (EuclideanSpace ℝ (Fin (4 * (k + 1))))} (hKx : IsCompact Kx)
    (hKx_sub : Kx ⊆ Qx.norm.frameCoord) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ y ∈ Py.norm.frameSet, ∀ u ∈ Kx, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j
        (fun u' ↦ spinKernelInFrame Qx Py (spinKernelConv (spinParametrix C N) H t) u' y) u‖ ≤
        B * t ^ 3 := by
  obtain ⟨B, hB_nn, hB_le⟩ := exists_bound_iteratedFDeriv_spinSpatialKernelComp_spinParametrix
    C N m hT hH Qx Py hKx hKx_sub
  refine ⟨B / 3, by positivity, fun t ht y hy u hu j hj ↦ ?_⟩
  rw [iteratedFDeriv_spinKernelInFrame_spinKernelConv_spinParametrix C N m hT hH Qx Py ht hy
    (hKx_sub hu) hj]
  have hbd_int : IntegrableOn (fun s : ℝ ↦ B * s ^ 2) (Set.Ioo (0 : ℝ) t) :=
    (continuous_const.mul (continuous_pow 2)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have hmeas := aestronglyMeasurable_iteratedFDeriv_spinParametrix_comp C N hH Qx Py
    ht le_rfl le_rfl hy (hKx_sub hu) j
  have hle_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) t)),
      ‖iteratedFDeriv ℝ j
        (fun u' ↦ spinKernelInFrame Qx Py
          (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s)) u' y) u‖ ≤ B * s ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hB_le (t - s) ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩
      s ⟨hs.1, hs.2.le.trans ht.2⟩ y hy u hu j hj
  have hint_norm : IntegrableOn
      (fun s ↦ ‖iteratedFDeriv ℝ j
        (fun u' ↦ spinKernelInFrame Qx Py
          (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s)) u' y) u‖)
      (Set.Ioo (0 : ℝ) t) :=
    hbd_int.mono' hmeas.norm (hle_ae.mono fun s hs ↦ by rwa [Real.norm_of_nonneg (norm_nonneg _)])
  have hsq_int : ∫ s in Set.Ioo (0 : ℝ) t, s ^ 2 = t ^ 3 / 3 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le, integral_pow]
    norm_num
  calc ‖∫ s in Set.Ioo (0 : ℝ) t,
          iteratedFDeriv ℝ j
            (fun u' ↦ spinKernelInFrame Qx Py
              (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s)) u' y) u‖
      ≤ ∫ s in Set.Ioo (0 : ℝ) t,
          ‖iteratedFDeriv ℝ j
            (fun u' ↦ spinKernelInFrame Qx Py
              (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s)) u' y) u‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in Set.Ioo (0 : ℝ) t, B * s ^ 2 := integral_mono_ae hint_norm hbd_int hle_ae
    _ = B * ∫ s in Set.Ioo (0 : ℝ) t, s ^ 2 := integral_const_mul B _
    _ = B / 3 * t ^ 3 := by rw [hsq_int]; ring

/-- Uniform `O(t² · ε)` bound on all `u`-derivatives of order `0..m` for the tail
`(spinKernelConv (spinParametrix C N) H - spinKernelConvTrunc ε (spinParametrix C N) H)` and
`O(t³)` uniform bound for `spinKernelConvTrunc ε`. -/
theorem exists_bound_iteratedFDeriv_spinKernelConv_sub_trunc_spinParametrix
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N m : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    (Qx Py : SpinFramePatch hdim o P S)
    {Kx : Set (EuclideanSpace ℝ (Fin (4 * (k + 1))))} (hKx : IsCompact Kx)
    (hKx_sub : Kx ⊆ Qx.norm.frameCoord) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ ε : ℝ, 0 < ε → ε < t →
        ∀ y ∈ Py.norm.frameSet, ∀ u ∈ Kx, ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j
              (fun u' ↦ spinKernelInFrame Qx Py (spinKernelConv (spinParametrix C N) H t) u' y) u -
            iteratedFDeriv ℝ j
              (fun u' ↦ spinKernelInFrame Qx Py
                (spinKernelConvTrunc ε (spinParametrix C N) H t) u' y) u‖ ≤
            B * t ^ 2 * ε) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ ε : ℝ, 0 ≤ ε → ε < t →
        ∀ y ∈ Py.norm.frameSet, ∀ u ∈ Kx, ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j
            (fun u' ↦ spinKernelInFrame Qx Py
              (spinKernelConvTrunc ε (spinParametrix C N) H t) u' y) u‖ ≤ B * t ^ 3) := by
  obtain ⟨B, hB_nn, hB_le⟩ := exists_bound_iteratedFDeriv_spinSpatialKernelComp_spinParametrix
    C N m hT hH Qx Py hKx hKx_sub
  refine ⟨B, hB_nn, fun t ht ε hε hεt y hy u hu j hj ↦ ?_,
    fun t ht ε hε hεt y hy u hu j hj ↦ ?_⟩
  · rw [iteratedFDeriv_spinKernelInFrame_spinKernelConv_spinParametrix C N m hT hH Qx Py ht hy
        (hKx_sub hu) hj,
      iteratedFDeriv_spinKernelInFrame_spinKernelConvTrunc_spinParametrix C N m hT hH Qx Py hε.le
        ht hy (hKx_sub hu) hj]
    let g := fun s ↦ iteratedFDeriv ℝ j
      (fun u' ↦ spinKernelInFrame Qx Py
        (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s)) u' y) u
    have hmeas := aestronglyMeasurable_iteratedFDeriv_spinParametrix_comp C N hH Qx Py
      ht le_rfl le_rfl hy (hKx_sub hu) j
    have hg_int : IntegrableOn g (Set.Ioo (0 : ℝ) t) := by
      refine (integrableOn_const (C := B * t ^ 2) (by simp [Real.volume_Ioo])).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact (hB_le (t - s) ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩
        s ⟨hs.1, hs.2.le.trans ht.2⟩ y hy u hu j hj).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2.le 2) hB_nn)
    have h1 : Set.Ioo (0 : ℝ) t = Set.Ioc (0 : ℝ) (t - ε) ∪ Set.Ioo (t - ε) t :=
      (Set.Ioc_union_Ioo_eq_Ioo (by linarith) (by linarith)).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (t - ε)) (Set.Ioo (t - ε) t) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
    have hint1 : IntegrableOn g (Set.Ioc (0 : ℝ) (t - ε)) :=
      hg_int.mono_set (Set.Ioc_subset_Ioo_right (by linarith))
    have hint2 : IntegrableOn g (Set.Ioo (t - ε) t) :=
      hg_int.mono_set (Set.Ioo_subset_Ioo_left (by linarith))
    have hsplit : (∫ s in Set.Ioo (0 : ℝ) t, g s) - (∫ s in Set.Ioo (0 : ℝ) (t - ε), g s) =
        ∫ s in Set.Ioo (t - ε) t, g s := by
      have hadd : ∫ s in Set.Ioo (0 : ℝ) t, g s =
          (∫ s in Set.Ioc (0 : ℝ) (t - ε), g s) + (∫ s in Set.Ioo (t - ε) t, g s) := by
        rw [h1, setIntegral_union hdisj measurableSet_Ioo hint1 hint2]
      rw [hadd, integral_Ioc_eq_integral_Ioo, add_sub_cancel_left]
    change ‖(∫ s in Set.Ioo (0 : ℝ) t, g s) - (∫ s in Set.Ioo (0 : ℝ) (t - ε), g s)‖ ≤ _
    rw [hsplit]
    calc ‖∫ s in Set.Ioo (t - ε) t, g s‖
        ≤ ∫ s in Set.Ioo (t - ε) t, ‖g s‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Ioo (t - ε) t, (B * t ^ 2) := by
          refine integral_mono_ae hint2.norm (integrableOn_const (by simp [Real.volume_Ioo])) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hs0 : s ∈ Set.Ioo (0 : ℝ) t := ⟨by linarith [hs.1], hs.2⟩
          exact (hB_le (t - s) ⟨sub_pos.mpr hs0.2, by linarith [hs0.1, ht.2]⟩
            s ⟨hs0.1, hs0.2.le.trans ht.2⟩ y hy u hu j hj).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.1.le hs0.2.le 2) hB_nn)
      _ = B * t ^ 2 * ε := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]
          ring
  · rw [iteratedFDeriv_spinKernelInFrame_spinKernelConvTrunc_spinParametrix C N m hT hH Qx Py
        hε ht hy (hKx_sub hu) hj]
    let g := fun s ↦ iteratedFDeriv ℝ j
      (fun u' ↦ spinKernelInFrame Qx Py
        (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s)) u' y) u
    have hmeas := aestronglyMeasurable_iteratedFDeriv_spinParametrix_comp C N hH Qx Py
      (a := (0 : ℝ)) (b := t - ε) ht le_rfl (by linarith) hy (hKx_sub hu) j
    have hg_int : IntegrableOn g (Set.Ioo (0 : ℝ) (t - ε)) := by
      refine (integrableOn_const (C := B * t ^ 2) (by simp [Real.volume_Ioo])).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs0 : s ∈ Set.Ioo (0 : ℝ) t := ⟨hs.1, by linarith [hs.2]⟩
      exact (hB_le (t - s) ⟨sub_pos.mpr hs0.2, by linarith [hs0.1, ht.2]⟩
        s ⟨hs0.1, hs0.2.le.trans ht.2⟩ y hy u hu j hj).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.1.le hs0.2.le 2) hB_nn)
    calc ‖∫ s in Set.Ioo (0 : ℝ) (t - ε), g s‖
        ≤ ∫ s in Set.Ioo (0 : ℝ) (t - ε), ‖g s‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Ioo (0 : ℝ) (t - ε), (B * t ^ 2) := by
          refine integral_mono_ae hg_int.norm (integrableOn_const (by simp [Real.volume_Ioo])) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hs0 : s ∈ Set.Ioo (0 : ℝ) t := ⟨hs.1, by linarith [hs.2]⟩
          exact (hB_le (t - s) ⟨sub_pos.mpr hs0.2, by linarith [hs0.1, ht.2]⟩
            s ⟨hs0.1, hs0.2.le.trans ht.2⟩ y hy u hu j hj).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.1.le hs0.2.le 2) hB_nn)
      _ = (t - ε) * (B * t ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith), sub_zero]
      _ ≤ t * (B * t ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = B * t ^ 3 := by ring

/-- Joint continuity in `(t, u, w)` on `(0, T] × Qx.norm.frameCoord × Py.norm.frameCoord` for
`spinKernelConv (spinParametrix C N) H`. -/
theorem continuousOn_spinKernelInFrame_spinKernelConv_spinParametrix_joint
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) {T : ℝ} (hT : 0 < T) {m : ℕ}
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    (Qx Py : SpinFramePatch hdim o P S) :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
          EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
        spinKernelInFrame Qx Py (spinKernelConv (spinParametrix C N) H p.1)
          p.2.1 (Py.norm.chartFromV p.2.2))
      (Set.Ioc (0 : ℝ) T ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord) := by
  let D := Set.Ioc (0 : ℝ) T ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord
  obtain ⟨B, hB_nn, hB_le⟩ := exists_bound_hsNorm_spinSpatialKernelComp_spinParametrix C N hT hH
  have hjoint := continuousOn_spinKernelInFrame_spinSpatialKernelComp_spinParametrix_joint
    C N hH Qx Py
  let F : (ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) × EuclideanSpace ℝ (Fin (4 * (k + 1)))) → ℝ →
      SpinEndCoord Fpos Fneg :=
    fun p s ↦ spinKernelInFrame Qx Py
      (spinSpatialKernelComp (spinParametrix C N (p.1 - s)) (H s)) p.2.1 (Py.norm.chartFromV p.2.2)
  have hEq : ∀ p ∈ D,
      spinKernelInFrame Qx Py (spinKernelConv (spinParametrix C N) H p.1)
          p.2.1 (Py.norm.chartFromV p.2.2) =
        ∫ s in Set.Ioo (0 : ℝ) p.1, F p s := fun p hp ↦
    spinKernelInFrame_spinKernelConv_eq_integral C N hT hH Qx Py hp.1 hp.2.1
      (Py.norm.chartFromV_mem_frameSet hp.2.2)
  refine (continuousOn_setIntegral_Ioo_of_joint (D := D) (b := Prod.fst) (T := T)
    (B := B * T ^ 2) (by positivity) continuous_fst.continuousOn (fun p hp ↦ hp.1.2)
    ?_ ?_ ?_).congr hEq
  · intro p hp
    have hcont : ContinuousOn (F p) (Set.Ioo (0 : ℝ) p.1) :=
      hjoint.comp
        ((continuous_const.sub continuous_id).prodMk
          (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
        (fun s hs ↦ ⟨Set.mem_Ioi.mpr (sub_pos.mpr hs.2), ⟨hs.1, hs.2.le.trans hp.1.2⟩,
          hp.2.1, hp.2.2⟩)
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  · intro p hp s hs
    have hts : p.1 - s ∈ Set.Ioc (0 : ℝ) T := ⟨sub_pos.mpr hs.2, by linarith [hs.1, hp.1.2]⟩
    have hsT : s ∈ Set.Ioc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans hp.1.2⟩
    dsimp only [F]
    rw [spinKernelInFrame_of_mem Qx Py _ hp.2.1 (Py.norm.chartFromV_mem_frameSet hp.2.2)]
    refine (norm_spinFrameKernelCoord_le_spinKernelHSNorm Qx Py _ _ _).trans
      ((hB_le (p.1 - s) hts s hsT _ _).trans ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hsT.2 2) hB_nn
  · intro p₀ hp₀ s hs
    let gmap : (ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
          EuclideanSpace ℝ (Fin (4 * (k + 1)))) →
        ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
          EuclideanSpace ℝ (Fin (4 * (k + 1))) :=
      fun p ↦ (p.1 - s, s, p.2.1, p.2.2)
    have hg_cont : Continuous gmap :=
      (continuous_fst.sub continuous_const).prodMk
        (continuous_const.prodMk ((continuous_fst.comp continuous_snd).prodMk
          (continuous_snd.comp continuous_snd)))
    have hg_mem : gmap p₀ ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioc (0 : ℝ) T ×ˢ
        Qx.norm.frameCoord ×ˢ Py.norm.frameCoord :=
      ⟨Set.mem_Ioi.mpr (sub_pos.mpr hs.2), ⟨hs.1, hs.2.le.trans hp₀.1.2⟩, hp₀.2.1, hp₀.2.2⟩
    let U : Set (ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1)))) :=
      {p | s < p.1 ∧ p.2.1 ∈ Qx.norm.frameCoord ∧ p.2.2 ∈ Py.norm.frameCoord}
    have hU_open : IsOpen U :=
      (isOpen_Ioi.preimage continuous_fst).inter
        ((Qx.norm.isOpen_frameCoord.preimage (continuous_fst.comp continuous_snd)).inter
          (Py.norm.isOpen_frameCoord.preimage (continuous_snd.comp continuous_snd)))
    have hp₀_U : p₀ ∈ U := ⟨hs.2, hp₀.2.1, hp₀.2.2⟩
    have hcomp : ContinuousWithinAt (fun p ↦ F p s) U p₀ :=
      (hjoint (gmap p₀) hg_mem).comp hg_cont.continuousAt.continuousWithinAt
        fun p hp ↦ ⟨Set.mem_Ioi.mpr (sub_pos.mpr hp.1), ⟨hs.1, hs.2.le.trans hp₀.1.2⟩,
          hp.2.1, hp.2.2⟩
    exact (hcomp.continuousAt (hU_open.mem_nhds hp₀_U)).continuousWithinAt

/-- **Regularity preservation under spin parametrix Volterra convolution**: if `H` is
`(T, m)`-regular, then `spinKernelConv (spinParametrix C N) H` is `(T, m)`-regular. -/
theorem isRegularSpinKernelFamily_spinKernelConv_spinParametrix
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N : ℕ) {T : ℝ} (hT : 0 < T) {m : ℕ}
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H) :
    IsRegularSpinKernelFamily hdim o S T m (spinKernelConv (spinParametrix C N) H) where
  contDiffOn_x := fun t ht Qx Py y hy ↦
    contDiffOn_spinKernelInFrame_spinKernelConv_spinParametrix C N m hT hH Qx Py ht hy
  continuousOn_joint := fun Qx Py ↦
    continuousOn_spinKernelInFrame_spinKernelConv_spinParametrix_joint C N hT hH Qx Py
  exists_bound := fun Qx Py {Kx} hKx hKx_sub ↦ by
    obtain ⟨B, hB_nn, hB_le⟩ :=
      exists_bound_iteratedFDeriv_spinKernelConv_spinParametrix C N m hT hH Qx Py hKx hKx_sub
    refine ⟨B * T, by positivity, fun t ht y hy u hu j hj ↦ ?_⟩
    calc ‖iteratedFDeriv ℝ j
            (fun u' ↦ spinKernelInFrame Qx Py
              (spinKernelConv (spinParametrix C N) H t) u' y) u‖
        ≤ B * t ^ 3 := hB_le t ht y hy u hu j hj
      _ = B * t * t ^ 2 := by ring
      _ ≤ B * T * t ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hB_nn) (sq_nonneg t)

/-- Continuity in `t ∈ (0, T]` of `iteratedFDeriv ℝ j` of `spinKernelConv (spinParametrix C N) H`
at fixed `u ∈ Qx.norm.frameCoord`, `y ∈ Py.norm.frameSet`. -/
theorem continuousOn_iteratedFDeriv_spinKernelInFrame_spinKernelConv_spinParametrix_t
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N m : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    (Qx Py : SpinFramePatch hdim o P S)
    {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hu : u ∈ Qx.norm.frameCoord)
    {y : M} (hy : y ∈ Py.norm.frameSet) {j : ℕ} (hj : j ≤ m) :
    ContinuousOn
      (fun t ↦ iteratedFDeriv ℝ j
        (fun u' ↦ spinKernelInFrame Qx Py
          (spinKernelConv (spinParametrix C N) H t) u' y) u)
      (Set.Ioc (0 : ℝ) T) := by
  obtain ⟨B, hB_nn, hB_le⟩ := exists_bound_iteratedFDeriv_spinSpatialKernelComp_spinParametrix
    C N m hT hH Qx Py isCompact_singleton (Set.singleton_subset_iff.mpr hu)
  let F : ℝ → ℝ → ((EuclideanSpace ℝ (Fin (4 * (k + 1)))) [×j]→L[ℝ] SpinEndCoord Fpos Fneg) :=
    fun t s ↦ iteratedFDeriv ℝ j
      (fun u' ↦ spinKernelInFrame Qx Py
        (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s)) u' y) u
  have hEq : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      iteratedFDeriv ℝ j
        (fun u' ↦ spinKernelInFrame Qx Py
          (spinKernelConv (spinParametrix C N) H t) u' y) u =
        ∫ s in Set.Ioo (0 : ℝ) t, F t s := fun t ht ↦
    iteratedFDeriv_spinKernelInFrame_spinKernelConv_spinParametrix C N m hT hH Qx Py ht hy hu hj
  refine (continuousOn_setIntegral_Ioo_of_joint (D := Set.Ioc (0 : ℝ) T) (b := id) (T := T)
    (B := B * T ^ 2) (by positivity) continuous_id.continuousOn (fun _ ht ↦ ht.2)
    ?_ ?_ ?_).congr hEq
  · intro t ht
    exact aestronglyMeasurable_iteratedFDeriv_spinParametrix_comp C N hH Qx Py ht le_rfl le_rfl
      hy hu j
  · intro t ht s hs
    exact (hB_le (t - s) ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩
      s ⟨hs.1, hs.2.le.trans ht.2⟩ y hy u rfl j hj).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le (hs.2.le.trans ht.2) 2) hB_nn)
  · intro t₀ ht₀ s hs
    have hcd := contDiffOn_spinKernelInFrame_spinSpatialKernelComp_spinParametrix C N hH Qx Py
      ⟨hs.1, hs.2.le.trans ht₀.2⟩ hy
    have hcont_snd := continuousOn_iteratedFDeriv_snd_of_contDiffOn
      (isOpen_Ioi.prod Qx.norm.isOpen_frameCoord) hcd j
    let pmap : ℝ → ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) := fun t ↦ (t - s, u)
    have hpmap : ContinuousAt pmap t₀ :=
      (continuous_id.sub continuous_const).continuousAt.prodMk continuous_const.continuousAt
    let G : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) → _ := fun q ↦
      iteratedFDeriv ℝ j (fun u' ↦ spinKernelInFrame Qx Py
        (spinSpatialKernelComp (spinParametrix C N q.1) (H s)) u' y) q.2
    have hG_at : ContinuousAt G (pmap t₀) :=
      hcont_snd.continuousAt ((isOpen_Ioi.prod Qx.norm.isOpen_frameCoord).mem_nhds
        ⟨Set.mem_Ioi.mpr (sub_pos.mpr hs.2), hu⟩)
    exact (hG_at.comp hpmap).continuousWithinAt

/-- Continuity in `t ∈ (ε, T]` of `iteratedFDeriv ℝ j` of
`spinKernelConvTrunc ε (spinParametrix C N) H` at fixed `u ∈ Qx.norm.frameCoord`,
`y ∈ Py.norm.frameSet`. -/
theorem continuousOn_iteratedFDeriv_spinKernelInFrame_spinKernelConvTrunc_spinParametrix_t
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N m : ℕ) {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    (Qx Py : SpinFramePatch hdim o P S)
    {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hu : u ∈ Qx.norm.frameCoord)
    {y : M} (hy : y ∈ Py.norm.frameSet) {j : ℕ} (hj : j ≤ m) :
    ContinuousOn
      (fun t ↦ iteratedFDeriv ℝ j
        (fun u' ↦ spinKernelInFrame Qx Py
          (spinKernelConvTrunc ε (spinParametrix C N) H t) u' y) u)
      (Set.Ioc ε T) := by
  obtain ⟨B, hB_nn, hB_le⟩ := exists_bound_iteratedFDeriv_spinSpatialKernelComp_spinParametrix
    C N m hT hH Qx Py isCompact_singleton (Set.singleton_subset_iff.mpr hu)
  let F : ℝ → ℝ → ((EuclideanSpace ℝ (Fin (4 * (k + 1)))) [×j]→L[ℝ] SpinEndCoord Fpos Fneg) :=
    fun t s ↦ iteratedFDeriv ℝ j
      (fun u' ↦ spinKernelInFrame Qx Py
        (spinSpatialKernelComp (spinParametrix C N (t - s)) (H s)) u' y) u
  have hEq : ∀ t ∈ Set.Ioc ε T,
      iteratedFDeriv ℝ j
        (fun u' ↦ spinKernelInFrame Qx Py
          (spinKernelConvTrunc ε (spinParametrix C N) H t) u' y) u =
        ∫ s in Set.Ioo (0 : ℝ) (t - ε), F t s := fun t ht ↦
    iteratedFDeriv_spinKernelInFrame_spinKernelConvTrunc_spinParametrix C N m hT hH Qx Py hε.le
      ⟨hε.trans ht.1, ht.2⟩ hy hu hj
  refine (continuousOn_setIntegral_Ioo_of_joint (D := Set.Ioc ε T) (b := fun t ↦ t - ε)
    (T := T) (B := B * T ^ 2) (by positivity) (continuous_id.sub continuous_const).continuousOn
    (fun t ht ↦ by linarith [ht.2]) ?_ ?_ ?_).congr hEq
  · intro t ht
    exact aestronglyMeasurable_iteratedFDeriv_spinParametrix_comp C N hH Qx Py
      (a := (0 : ℝ)) (b := t - ε) ⟨hε.trans ht.1, ht.2⟩ le_rfl (by linarith) hy hu j
  · intro t ht s hs
    exact (hB_le (t - s) ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
      s ⟨hs.1, by linarith [hs.2, ht.2]⟩ y hy u rfl j hj).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le (by linarith [hs.2, ht.2]) 2) hB_nn)
  · intro t₀ ht₀ s hs
    have hcd := contDiffOn_spinKernelInFrame_spinSpatialKernelComp_spinParametrix C N hH Qx Py
      ⟨hs.1, by linarith [hs.2, ht₀.2]⟩ hy
    have hcont_snd := continuousOn_iteratedFDeriv_snd_of_contDiffOn
      (isOpen_Ioi.prod Qx.norm.isOpen_frameCoord) hcd j
    let pmap : ℝ → ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) := fun t ↦ (t - s, u)
    have hpmap : ContinuousAt pmap t₀ :=
      (continuous_id.sub continuous_const).continuousAt.prodMk continuous_const.continuousAt
    let G : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) → _ := fun q ↦
      iteratedFDeriv ℝ j (fun u' ↦ spinKernelInFrame Qx Py
        (spinSpatialKernelComp (spinParametrix C N q.1) (H s)) u' y) q.2
    have hG_at : ContinuousAt G (pmap t₀) :=
      hcont_snd.continuousAt ((isOpen_Ioi.prod Qx.norm.isOpen_frameCoord).mem_nhds
        ⟨Set.mem_Ioi.mpr (by linarith [hs.2]), hu⟩)
    exact (hG_at.comp hpmap).continuousWithinAt

/-- Smoothness (`IsSmoothSpinor P m`) in `x` of
`spinKernelConvTrunc ε (spinParametrix C N) H t · y v_y`. -/
theorem isSmoothSpinor_spinKernelConvTrunc_spinParametrix
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (N m : ℕ) {T : ℝ} (hT : 0 < T)
    {H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hH : IsRegularSpinKernelFamily hdim o S T m H)
    {ε t : ℝ} (hε : 0 ≤ ε) (ht : t ∈ Set.Ioc (0 : ℝ) T) (y : M) (v_y : SpinSpace P y) :
    IsSmoothSpinor P (m : WithTop ℕ∞)
      (fun x ↦ spinKernelConvTrunc ε (spinParametrix C N) H t x y v_y) := by
  obtain ⟨j, hj⟩ := C.normCover.exists_mem_support y
  let Py := C.patch j
  have hy : y ∈ Py.norm.frameSet :=
    Py.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet j hj)
  refine isSmoothSpinor_of_forall_frame (hdim := hdim) (o := o) (S := S) (by simp) fun x₀ ↦ ?_
  obtain ⟨i, hi⟩ := C.normCover.exists_mem_support x₀
  let Qx := C.patch i
  have hx₀ : x₀ ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet i hi)
  refine ⟨Qx, hx₀, ?_⟩
  let w_y : SpinCoordSpace Fpos Fneg := spinToFrame Py hy v_y
  have hcd_coord : ContDiffOn ℝ (m : WithTop ℕ∞)
      (fun u ↦ spinKernelInFrame Qx Py
        (spinKernelConvTrunc ε (spinParametrix C N) H t) u y w_y)
      Qx.norm.frameCoord :=
    (ContinuousLinearMap.apply ℝ (SpinCoordSpace Fpos Fneg) w_y).contDiff.comp_contDiffOn
      (contDiffOn_spinKernelInFrame_spinKernelConvTrunc_spinParametrix C N m hT hH Qx Py hε ht hy)
  have hcd_M : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, SpinCoordSpace Fpos Fneg) (m : WithTop ℕ∞)
      (fun x ↦ spinKernelInFrame Qx Py
        (spinKernelConvTrunc ε (spinParametrix C N) H t) (Qx.norm.chartToV x) y w_y)
      Qx.norm.frameSet :=
    hcd_coord.contMDiffOn.comp (Qx.norm.contMDiffOn_chartToV.of_le (by simp))
      fun _ hx ↦ Qx.norm.chartToV_mem_frameCoord hx
  refine (hcd_M.contMDiffAt (Qx.norm.isOpen_frameSet.mem_nhds hx₀)).congr_of_eventuallyEq ?_
  filter_upwards [Qx.norm.isOpen_frameSet.mem_nhds hx₀] with x hx
  rw [← spinToFrame_eq_toLp Qx hx,
    spinKernelInFrame_of_mem Qx Py _ (Qx.norm.chartToV_mem_frameCoord hx) hy]
  have hcongr : ∀ {x' : M} (hx' : x' ∈ Qx.norm.frameSet), x' = x →
      spinToFrame Qx hx (spinKernelConvTrunc ε (spinParametrix C N) H t x y v_y) =
      spinFrameKernelCoord Qx Py hx' hy
        (spinKernelConvTrunc ε (spinParametrix C N) H t x' y) w_y := by
    rintro x' hx' rfl
    exact spinFrameKernelCoord_comp_apply Qx Py hx' hy _ v_y
  exact hcongr _ (Qx.norm.chartFromV_chartToV hx)

end SpinParametrixVolterra

end IndexTheory

end
