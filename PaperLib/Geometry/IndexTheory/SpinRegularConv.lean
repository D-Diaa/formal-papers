/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinVolterra

/-!
# Regularity, Derivative Bounds, and Continuity for Regular Spin Volterra Convolutions

Establishes spatial composition and Volterra convolution regularity, exact `iteratedFDeriv`
commutation, pointwise Hilbert–Schmidt bounds, and joint continuity for pairs of
`(T, m)`-regular spin kernel families `A` and `H`.
-/

@[expose] public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators Nat

open TauCeti
open PaperLib (aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable)

namespace IndexTheory

section RegularSpinVolterra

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

private theorem integrable_spin_regular_comp_regular {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) {T : ℝ} {m₁ m₂ : ℕ}
    {A H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hA : IsRegularSpinKernelFamily hdim o S T m₁ A)
    (hH : IsRegularSpinKernelFamily hdim o S T m₂ H)
    {τ s : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) T) (hs : s ∈ Set.Ioc (0 : ℝ) T) (x y : M) :
    Integrable (fun z ↦ (A τ x z).comp (H s z y)) (riemannianVolume 𝓘(ℝ, E) M) := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  have hcont := continuous_spin_comp_regular_of_continuousOn C hH (A := A τ)
    (fun a b ↦ (hA.continuousOn_joint (C.patch a) (C.patch b)).comp
      (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨hτ, hp.1, hp.2⟩) hs x y
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Pointwise Hilbert–Schmidt norm bound for `spinSpatialKernelComp (A τ) (H s)` between two
regular spin kernel families, parameterized by arbitrary pointwise bounds `BA` and `BH`. -/
theorem spinKernelHSNorm_spatialKernelComp_le {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) {T : ℝ} {m₁ m₂ : ℕ}
    {A H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hA : IsRegularSpinKernelFamily hdim o S T m₁ A)
    (hH : IsRegularSpinKernelFamily hdim o S T m₂ H)
    {τ s : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) T) (hs : s ∈ Set.Ioc (0 : ℝ) T)
    {BA BH : ℝ} (hBA_nn : 0 ≤ BA) (_hBH_nn : 0 ≤ BH)
    (hBA : ∀ x z : M, spinKernelHSNorm P (A τ x z) ≤ BA)
    (hBH : ∀ z y : M, spinKernelHSNorm P (H s z y) ≤ BH) (x y : M) :
    spinKernelHSNorm P (spinSpatialKernelComp (A τ) (H s) x y) ≤
      (riemannianVolume 𝓘(ℝ, E) M).real Set.univ * (BA * BH) := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  have hint := integrable_spin_regular_comp_regular C hA hH hτ hs x y
  have h1 := spinKernelHSNorm_integral_le P hint
  have hcont_c := continuous_spin_comp_regular_of_continuousOn C hH (A := A τ)
    (fun a b ↦ (hA.continuousOn_joint (C.patch a) (C.patch b)).comp
      (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨hτ, hp.1, hp.2⟩) hs x y
  have hmeas_lhs : AEStronglyMeasurable
      (fun z ↦ spinKernelHSNorm P ((A τ x z).comp (H s z y)))
      (riemannianVolume 𝓘(ℝ, E) M) :=
    ((continuous_spinKernelHSNorm_fiber P x y).comp hcont_c).aestronglyMeasurable
  have hle_pt : ∀ z : M, spinKernelHSNorm P ((A τ x z).comp (H s z y)) ≤ BA * BH := fun z ↦
    (spinKernelHSNorm_comp_le P _ _).trans
      (mul_le_mul (hBA x z) (hBH z y) (spinKernelHSNorm_nonneg P _) hBA_nn)
  have hint_lhs : Integrable (fun z ↦ spinKernelHSNorm P ((A τ x z).comp (H s z y)))
      (riemannianVolume 𝓘(ℝ, E) M) :=
    (integrable_const (BA * BH)).mono' hmeas_lhs (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (spinKernelHSNorm_nonneg P _)]
      exact hle_pt z)
  calc spinKernelHSNorm P (spinSpatialKernelComp (A τ) (H s) x y)
      ≤ ∫ z, spinKernelHSNorm P ((A τ x z).comp (H s z y))
          ∂riemannianVolume 𝓘(ℝ, E) M := by rw [spinSpatialKernelComp_def]; exact h1
    _ ≤ ∫ _ : M, (BA * BH) ∂riemannianVolume 𝓘(ℝ, E) M :=
        integral_mono hint_lhs (integrable_const _) hle_pt
    _ = (riemannianVolume 𝓘(ℝ, E) M).real Set.univ * (BA * BH) := by
        rw [integral_const, smul_eq_mul]

/-- Joint continuity in `(τ, s, u, w)` of `spinSpatialKernelComp (A τ) (H s)` for two regular
spin kernel families `A` and `H`. -/
theorem continuousOn_spinKernelInFrame_spatialKernelComp_regular_joint
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {T : ℝ} (hT : 0 < T) {m₁ m₂ : ℕ}
    {A H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hA : IsRegularSpinKernelFamily hdim o S T m₁ A)
    (hH : IsRegularSpinKernelFamily hdim o S T m₂ H)
    (Qx Py : SpinFramePatch hdim o P S) :
    ContinuousOn
      (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
          EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
        spinKernelInFrame Qx Py (spinSpatialKernelComp (A p.1) (H p.2.1)) p.2.2.1
          (Py.norm.chartFromV p.2.2.2))
      (Set.Ioc (0 : ℝ) T ×ˢ Set.Ioc (0 : ℝ) T ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord) := by
  let A' : ℝ → ∀ x y : M, SpinKernelFiber P x y := fun τ ↦ A (min τ T)
  have hA'_cont : ∀ (P₁ P₂ : SpinFramePatch hdim o P S),
      ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
            EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
          spinKernelInFrame P₁ P₂ (A' p.1) p.2.1 (P₂.norm.chartFromV p.2.2))
        (Set.Ioi (0 : ℝ) ×ˢ P₁.norm.frameCoord ×ˢ P₂.norm.frameCoord) := fun P₁ P₂ ↦
    (hA.continuousOn_joint P₁ P₂).comp
      ((continuous_fst.min continuous_const).prodMk continuous_snd).continuousOn
      fun p hp ↦ ⟨⟨lt_min hp.1 hT, min_le_right _ _⟩, hp.2.1, hp.2.2⟩
  have hsub :
      (Set.Ioc (0 : ℝ) T ×ˢ Set.Ioc (0 : ℝ) T ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord) ⊆
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioc (0 : ℝ) T ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord) :=
    fun _ hp ↦ ⟨hp.1.1, hp.2⟩
  have hcomp :=
    (continuousOn_spinKernelInFrame_spinSpatialKernelComp_of_joint C hA'_cont hH Qx Py).mono hsub
  refine hcomp.congr fun p hp ↦ ?_
  have hmin : min p.1 T = p.1 := min_eq_left hp.1.2
  simp only [A', hmin]

/-- Continuity on `(0, t)` of `s ↦ spinSpatialKernelComp (A (t - s)) (H s) x y` for regular
`A, H`. -/
theorem continuousOn_spinSpatialKernelComp_regular_s
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {T : ℝ} (hT : 0 < T) {m₁ m₂ : ℕ}
    {A H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hA : IsRegularSpinKernelFamily hdim o S T m₁ A)
    (hH : IsRegularSpinKernelFamily hdim o S T m₂ H)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) (x y : M) :
    ContinuousOn (fun s ↦ spinSpatialKernelComp (A (t - s)) (H s) x y) (Set.Ioo (0 : ℝ) t) := by
  obtain ⟨ix, hix⟩ := C.normCover.exists_mem_support x
  obtain ⟨iy, hiy⟩ := C.normCover.exists_mem_support y
  let Qx := C.patch ix
  let Py := C.patch iy
  have hx : x ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet ix hix)
  have hy : y ∈ Py.norm.frameSet :=
    Py.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet iy hiy)
  have hjoint := continuousOn_spinKernelInFrame_spatialKernelComp_regular_joint C hT hA hH Qx Py
  let gmap : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
      EuclideanSpace ℝ (Fin (4 * (k + 1))) :=
    fun s ↦ (t - s, s, Qx.norm.chartToV x, Py.norm.chartToV y)
  have hg_cont : ContinuousOn gmap (Set.Ioo (0 : ℝ) t) :=
    ((continuous_const.sub continuous_id).prodMk
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
  have hcomp := (spinFrameKernelCoordInv Qx Py hx hy).continuous.comp_continuousOn
    (hjoint.comp hg_cont fun s hs ↦
      ⟨⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩, ⟨hs.1, hs.2.le.trans ht.2⟩,
        Qx.norm.chartToV_mem_frameCoord hx, Py.norm.chartToV_mem_frameCoord hy⟩)
  refine hcomp.congr fun s _ ↦ ?_
  symm
  change spinFrameKernelCoordInv Qx Py hx hy
      (spinKernelInFrame Qx Py (spinSpatialKernelComp (A (t - s)) (H s))
        (Qx.norm.chartToV x) (Py.norm.chartFromV (Py.norm.chartToV y))) = _
  rw [Py.norm.chartFromV_chartToV hy,
    spinKernelInFrame_of_mem Qx Py _ (Qx.norm.chartToV_mem_frameCoord hx) hy]
  have hcongr : ∀ {x' : M} (hx' : x' ∈ Qx.norm.frameSet), x' = x →
      spinFrameKernelCoordInv Qx Py hx hy (spinFrameKernelCoord Qx Py hx' hy
        (spinSpatialKernelComp (A (t - s)) (H s) x' y)) =
      spinSpatialKernelComp (A (t - s)) (H s) x y := by
    rintro _ _ rfl
    exact spinFrameKernelCoordInv_spinFrameKernelCoord Qx Py hx hy _
  exact hcongr _ (Qx.norm.chartFromV_chartToV hx)

/-- `IntegrableOn` of `s ↦ spinSpatialKernelComp (A (t - s)) (H s) x y` on
`Set.Ioo a b ⊆ Set.Ioo 0 t` for two regular spin kernel families `A` and `H`. -/
theorem integrableOn_spinSpatialKernelComp_regular
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {T : ℝ} (hT : 0 < T) {m₁ m₂ : ℕ}
    {A H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hA : IsRegularSpinKernelFamily hdim o S T m₁ A)
    (hH : IsRegularSpinKernelFamily hdim o S T m₂ H)
    {t a b : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) (ha : 0 ≤ a) (hb : b ≤ t) (x y : M) :
    IntegrableOn (fun s ↦ spinSpatialKernelComp (A (t - s)) (H s) x y) (Set.Ioo a b) := by
  have hsub : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) t := fun s hs ↦
    ⟨lt_of_le_of_lt ha hs.1, lt_of_lt_of_le hs.2 hb⟩
  obtain ⟨BA, hBA_nn, hBA⟩ := hA.exists_bound_hsNorm C
  obtain ⟨BH, hBH_nn, hBH⟩ := hH.exists_bound_hsNorm C
  obtain ⟨c, hc_nn, hc_le⟩ := exists_opNorm_le_mul_spinKernelHSNorm C x y
  have hmeas : AEStronglyMeasurable (fun s ↦ spinSpatialKernelComp (A (t - s)) (H s) x y)
      (volume.restrict (Set.Ioo a b)) :=
    ((continuousOn_spinSpatialKernelComp_regular_s C hT hA hH ht x y).mono
      hsub).aestronglyMeasurable measurableSet_Ioo
  let M_bd := c * ((riemannianVolume 𝓘(ℝ, E) M).real Set.univ * (BA * T ^ 2 * (BH * T ^ 2)))
  refine (integrableOn_const (C := M_bd) (by simp [Real.volume_Ioo])).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs0 := hsub hs
  have hts : t - s ∈ Set.Ioc (0 : ℝ) T := ⟨sub_pos.mpr hs0.2, by linarith [hs0.1, ht.2]⟩
  have hsT : s ∈ Set.Ioc (0 : ℝ) T := ⟨hs0.1, hs0.2.le.trans ht.2⟩
  have hhs := spinKernelHSNorm_spatialKernelComp_le C hA hH hts hsT
    (by positivity : 0 ≤ BA * T ^ 2) (by positivity : 0 ≤ BH * T ^ 2)
    (fun a b' ↦ (hBA (t - s) hts a b').trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hts.1.le hts.2 2) hBA_nn))
    (fun a b' ↦ (hBH s hsT a b').trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsT.1.le hsT.2 2) hBH_nn)) x y
  exact (hc_le _).trans (mul_le_mul_of_nonneg_left hhs hc_nn)

/-- Single-patch differentiation helper for `spinSpatialKernelComp (A τ) (H s)`. -/
private theorem contDiffOn_and_iteratedFDeriv_spin_regular_patch
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {T : ℝ} {m₁ m₂ : ℕ}
    {A H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hA : IsRegularSpinKernelFamily hdim o S T m₁ A)
    (hH : IsRegularSpinKernelFamily hdim o S T m₂ H)
    (Qx Py : SpinFramePatch hdim o P S) (r : Fin C.numPatches)
    {τ s : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) T) (hs : s ∈ Set.Ioc (0 : ℝ) T)
    {y : M} (hy : y ∈ Py.norm.frameSet)
    {u₀ : EuclideanSpace ℝ (Fin (4 * (k + 1)))} {ρ : ℝ}
    (hcb : Metric.closedBall u₀ ρ ⊆ Qx.norm.frameCoord)
    {MH : ℝ} (hMH_nn : 0 ≤ MH) (hMH_le : ∀ z : M, spinKernelHSNorm P (H s z y) ≤ MH) :
    let Pr := C.patch r
    let Fr : EuclideanSpace ℝ (Fin (4 * (k + 1))) → M → SpinEndCoord Fpos Fneg := fun u z ↦
      Set.indicator Pr.norm.frameSet (fun z ↦
        C.pou r z • (spinKernelInFrame Qx Pr (A τ) u z).comp
          (spinKernelInFrame Pr Py (H s) (Pr.norm.chartToV z) y)) z
    ContDiffOn ℝ (m₁ : WithTop ℕ∞)
      (fun u ↦ ∫ z, Fr u z ∂riemannianVolume 𝓘(ℝ, E) M) (Metric.ball u₀ ρ) ∧
    (∀ u ∈ Metric.ball u₀ ρ, ∀ j ≤ m₁,
      iteratedFDeriv ℝ j (fun u' ↦ ∫ z, Fr u' z ∂riemannianVolume 𝓘(ℝ, E) M) u =
        ∫ z, iteratedFDeriv ℝ j (Fr · z) u ∂riemannianVolume 𝓘(ℝ, E) M) ∧
    (∀ u ∈ Metric.ball u₀ ρ, ∀ j ≤ m₁,
      AEStronglyMeasurable (fun z ↦ iteratedFDeriv ℝ j (Fr · z) u)
        (riemannianVolume 𝓘(ℝ, E) M)) ∧
    (∀ z ∈ Pr.norm.frameSet, ∀ u ∈ Metric.ball u₀ ρ, ∀ j ≤ m₁,
      ‖iteratedFDeriv ℝ j (Fr · z) u‖ ≤
        MH * ‖iteratedFDeriv ℝ j (fun w ↦ spinKernelInFrame Qx Pr (A τ) w z) u‖) ∧
    (∀ z ∉ Pr.norm.frameSet, ∀ u ∈ Metric.ball u₀ ρ, ∀ j ≤ m₁,
      ‖iteratedFDeriv ℝ j (Fr · z) u‖ = 0) := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  let Pr := C.patch r
  let Fr : EuclideanSpace ℝ (Fin (4 * (k + 1))) → M → SpinEndCoord Fpos Fneg := fun u z ↦
    Set.indicator Pr.norm.frameSet (fun z ↦
      C.pou r z • (spinKernelInFrame Qx Pr (A τ) u z).comp
        (spinKernelInFrame Pr Py (H s) (Pr.norm.chartToV z) y)) z
  obtain ⟨Mr, hMr_nn, hMr_le⟩ := hA.exists_bound Qx Pr (isCompact_closedBall u₀ ρ) hcb
  have hFr_diff : ∀ z : M, ContDiffOn ℝ (m₁ : WithTop ℕ∞) (Fr · z) (Metric.ball u₀ ρ) := fun z ↦ by
    by_cases hz : z ∈ Pr.norm.frameSet
    · have hEq : (Fr · z) = fun u ↦
          (C.pou r z • spinKernelInFrame Qx Pr (A τ) u z).comp
            (spinKernelInFrame Pr Py (H s) (Pr.norm.chartToV z) y) := funext fun u ↦ by
        simp only [Fr, Set.indicator_of_mem hz, ContinuousLinearMap.smul_comp]
      rw [hEq]
      exact (((hA.contDiffOn_x τ hτ Qx Pr z hz).mono
        (Metric.ball_subset_closedBall.trans hcb)).const_smul _).clm_comp contDiffOn_const
    · have hEq : (Fr · z) = 0 := funext fun u ↦ by simp [Fr, Set.indicator_of_notMem hz]
      rw [hEq]; exact contDiffOn_const
  have hFr_meas0 : ∀ u ∈ Metric.ball u₀ ρ,
      AEStronglyMeasurable (Fr u) (riemannianVolume 𝓘(ℝ, E) M) := fun u hu ↦ by
    have hu_fr := hcb (Metric.ball_subset_closedBall hu)
    have hint := integrable_spin_regular_comp_regular C hA hH hτ hs (Qx.norm.chartFromV u) y
    have hEq_u : Fr u = fun z ↦ C.pou r z •
        spinFrameKernelCoord Qx Py (Qx.norm.chartFromV_mem_frameSet hu_fr) hy
          ((A τ (Qx.norm.chartFromV u) z).comp (H s z y)) := funext fun z ↦ by
      by_cases hz : z ∈ Pr.norm.frameSet
      · have hcongr : ∀ {z' : M} (hz' : z' ∈ Pr.norm.frameSet), z' = z →
            spinFrameKernelCoord Pr Py hz' hy (H s z' y) =
            spinFrameKernelCoord Pr Py hz hy (H s z y) := by rintro _ _ rfl; rfl
        simp only [Fr, Set.indicator_of_mem hz, spinKernelInFrame_of_mem Qx Pr (A τ) hu_fr hz,
          spinKernelInFrame_of_mem Pr Py (H s) (Pr.norm.chartToV_mem_frameCoord hz) hy]
        rw [hcongr _ (Pr.norm.chartFromV_chartToV hz),
          spinFrameKernelCoord_comp Qx Pr Py (Qx.norm.chartFromV_mem_frameSet hu_fr) hz hy]
      · have hp0 : C.pou r z = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
          hz (Pr.norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hmem))
        simp only [Fr, Set.indicator_of_notMem hz, hp0, zero_smul]
    rw [hEq_u]
    let L := spinCoordCLM Qx Py (Qx.norm.chartFromV_mem_frameSet hu_fr) hy
    exact (C.pou r).2.continuous.aestronglyMeasurable.smul
      (L.integrable_comp hint).aestronglyMeasurable
  have hFr_meas : ∀ u ∈ Metric.ball u₀ ρ, ∀ j : ℕ, (j : WithTop ℕ∞) ≤ (m₁ : ℕ∞) →
      AEStronglyMeasurable (fun z ↦ iteratedFDeriv ℝ j (Fr · z) u)
        (riemannianVolume 𝓘(ℝ, E) M) := fun u hu j hj ↦
    aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable Metric.isOpen_ball
      hFr_meas0 (ae_of_all _ hFr_diff) j (by exact_mod_cast hj) u hu
  have hpt_in : ∀ z ∈ Pr.norm.frameSet, ∀ u ∈ Metric.ball u₀ ρ, ∀ j ≤ m₁,
      ‖iteratedFDeriv ℝ j (Fr · z) u‖ ≤
        MH * ‖iteratedFDeriv ℝ j (fun w ↦ spinKernelInFrame Qx Pr (A τ) w z) u‖ :=
    fun z hz u hu j hj ↦ by
      let Bz := spinKernelInFrame Pr Py (H s) (Pr.norm.chartToV z) y
      let Lz : SpinEndCoord Fpos Fneg →L[ℝ] SpinEndCoord Fpos Fneg :=
        (ContinuousLinearMap.compL ℝ (SpinCoordSpace Fpos Fneg)
          (SpinCoordSpace Fpos Fneg) (SpinCoordSpace Fpos Fneg)).flip Bz |>.comp
            (C.pou r z • ContinuousLinearMap.id ℝ _)
      have hLz_norm : ‖Lz‖ ≤ MH := by
        refine ContinuousLinearMap.opNorm_le_bound _ hMH_nn fun L ↦ ?_
        change ‖(C.pou r z • L).comp Bz‖ ≤ MH * ‖L‖
        have hp_le : |C.pou r z| ≤ 1 := by
          rw [abs_of_nonneg (C.pou.nonneg r z)]
          exact (Finset.single_le_sum (f := fun l ↦ C.pou l z)
            (fun l _ ↦ C.pou.nonneg l z) (Finset.mem_univ r)).trans_eq
            (C.normCover.sum_pou_eq_one z)
        have hBz_le : ‖Bz‖ ≤ MH := by
          dsimp only [Bz]
          rw [spinKernelInFrame_of_mem Pr Py _ (Pr.norm.chartToV_mem_frameCoord hz) hy]
          exact (norm_spinFrameKernelCoord_le_spinKernelHSNorm Pr Py _ hy _).trans (hMH_le _)
        calc ‖(C.pou r z • L).comp Bz‖
            ≤ ‖C.pou r z • L‖ * ‖Bz‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ = |C.pou r z| * ‖L‖ * ‖Bz‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ 1 * ‖L‖ * MH :=
              mul_le_mul (mul_le_mul_of_nonneg_right hp_le (ContinuousLinearMap.opNorm_nonneg L))
                hBz_le (ContinuousLinearMap.opNorm_nonneg Bz)
                (mul_nonneg zero_le_one (ContinuousLinearMap.opNorm_nonneg L))
          _ = MH * ‖L‖ := by ring
      have hEq_z : (Fr · z) = Lz ∘ fun w ↦ spinKernelInFrame Qx Pr (A τ) w z :=
        funext fun w ↦ by
          simp only [Fr, Set.indicator_of_mem hz, Function.comp_apply, Lz, Bz,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
            ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
            ContinuousLinearMap.smul_comp, smul_apply]
      have hAcd : ContDiffAt ℝ (m₁ : WithTop ℕ∞)
          (fun w ↦ spinKernelInFrame Qx Pr (A τ) w z) u :=
        (hA.contDiffOn_x τ hτ Qx Pr z hz).contDiffAt
          (Qx.norm.isOpen_frameCoord.mem_nhds (hcb (Metric.ball_subset_closedBall hu)))
      rw [hEq_z]
      exact (Lz.norm_iteratedFDeriv_comp_left hAcd (by exact_mod_cast hj)).trans
        (mul_le_mul_of_nonneg_right hLz_norm (norm_nonneg _))
  have hpt_out : ∀ z ∉ Pr.norm.frameSet, ∀ u ∈ Metric.ball u₀ ρ, ∀ j ≤ m₁,
      ‖iteratedFDeriv ℝ j (Fr · z) u‖ = 0 := fun z hz u _ j _ ↦ by
    have hEq_z : (Fr · z) = 0 := funext fun w ↦ by simp [Fr, Set.indicator_of_notMem hz]
    rw [hEq_z, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
  have hFr_bd : ∀ᵐ z ∂riemannianVolume 𝓘(ℝ, E) M,
      ∀ u ∈ Metric.ball u₀ ρ, ∀ j : ℕ, (j : WithTop ℕ∞) ≤ (m₁ : ℕ∞) →
        ‖iteratedFDeriv ℝ j (Fr · z) u‖ ≤ MH * (Mr * τ ^ 2) :=
    ae_of_all _ fun z u hu j hj ↦ by
      by_cases hz : z ∈ Pr.norm.frameSet
      · exact (hpt_in z hz u hu j (by exact_mod_cast hj)).trans (mul_le_mul_of_nonneg_left
          (hMr_le τ hτ z hz u (Metric.ball_subset_closedBall hu) j (by exact_mod_cast hj)) hMH_nn)
      · rw [hpt_out z hz u hu j (by exact_mod_cast hj)]; positivity
  obtain ⟨hcd, hder⟩ := contDiffOn_integral_and_iteratedFDeriv_eq (n := (m₁ : ℕ∞))
    Metric.isOpen_ball (ae_of_all _ hFr_diff) hFr_meas hFr_bd
    (fun _ _ ↦ integrable_const _)
  exact ⟨hcd, fun u hu j hj ↦ hder u hu j (by exact_mod_cast hj),
    fun u hu j hj ↦ hFr_meas u hu j (by exact_mod_cast hj), hpt_in, hpt_out⟩

/-- `C^m` spatial regularity and explicit derivative bound for `spinSpatialKernelComp (A τ) (H s)`
driven solely by a constant `MH` bounding `spinKernelHSNorm P (H s z y)`. -/
theorem exists_bound_iteratedFDeriv_spinSpatialKernelComp_regular
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {T : ℝ} {m₁ m₂ : ℕ}
    {A : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hA : IsRegularSpinKernelFamily hdim o S T m₁ A)
    (Qx Py : SpinFramePatch hdim o P S)
    {Kx : Set (EuclideanSpace ℝ (Fin (4 * (k + 1))))} (hKx : IsCompact Kx)
    (hKx_sub : Kx ⊆ Qx.norm.frameCoord) :
    ∃ CA : ℝ, 0 ≤ CA ∧
      ∀ {H : ℝ → ∀ x y : M, SpinKernelFiber P x y},
        IsRegularSpinKernelFamily hdim o S T m₂ H →
        ∀ τ ∈ Set.Ioc (0 : ℝ) T, ∀ s ∈ Set.Ioc (0 : ℝ) T,
          ∀ {y : M}, y ∈ Py.norm.frameSet →
            ContDiffOn ℝ (m₁ : WithTop ℕ∞)
              (fun u ↦ spinKernelInFrame Qx Py (spinSpatialKernelComp (A τ) (H s)) u y)
              Qx.norm.frameCoord ∧
            ∀ {MH : ℝ}, 0 ≤ MH → (∀ z : M, spinKernelHSNorm P (H s z y) ≤ MH) →
              ∀ u ∈ Kx, ∀ j ≤ m₁,
                ‖iteratedFDeriv ℝ j
                  (fun u' ↦ spinKernelInFrame Qx Py
                    (spinSpatialKernelComp (A τ) (H s)) u' y) u‖ ≤
                  CA * τ ^ 2 * MH := by
  classical
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  have hcover_r : ∀ r : Fin C.numPatches,
      ∃ Br : ℝ, 0 ≤ Br ∧ ∀ τ ∈ Set.Ioc (0 : ℝ) T, ∀ z ∈ (C.patch r).norm.frameSet,
        ∀ u ∈ Kx, ∀ j ≤ m₁,
          ‖iteratedFDeriv ℝ j (fun u' ↦ spinKernelInFrame Qx (C.patch r) (A τ) u' z) u‖ ≤
            Br * τ ^ 2 := fun r ↦ hA.exists_bound Qx (C.patch r) hKx hKx_sub
  choose Br hBr_nn hBr_le using hcover_r
  let Vvol := (riemannianVolume 𝓘(ℝ, E) M).real Set.univ
  refine ⟨(∑ r : Fin C.numPatches, Br r) * Vvol,
    mul_nonneg (Finset.sum_nonneg fun r _ ↦ hBr_nn r) ENNReal.toReal_nonneg, ?_⟩
  intro H hH τ hτ s hs y hy
  obtain ⟨BH, hBH_nn, hBH_le⟩ := hH.exists_bound_hsNorm C
  refine ⟨fun u₀ hu₀ ↦ ?_, fun {MH} hMH_nn hMH_le u hu j hj ↦ ?_⟩
  · obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.isOpen_iff.mp Qx.norm.isOpen_frameCoord u₀ hu₀
    have hcb : Metric.closedBall u₀ (ρ₀ / 2) ⊆ Qx.norm.frameCoord := fun u hu ↦
      hρ₀_sub (Metric.closedBall_subset_ball (by linarith) hu)
    have hsum_cd : ContDiffOn ℝ (m₁ : WithTop ℕ∞)
        (fun u ↦ ∑ r : Fin C.numPatches,
          ∫ z, Set.indicator (C.patch r).norm.frameSet (fun z ↦
            C.pou r z • (spinKernelInFrame Qx (C.patch r) (A τ) u z).comp
              (spinKernelInFrame (C.patch r) Py (H s) ((C.patch r).norm.chartToV z) y)) z
            ∂riemannianVolume 𝓘(ℝ, E) M) (Metric.ball u₀ (ρ₀ / 2)) :=
      ContDiffOn.sum fun r _ ↦
        (contDiffOn_and_iteratedFDeriv_spin_regular_patch C hA hH Qx Py r hτ hs hy hcb
          (by positivity : 0 ≤ BH * s ^ 2) (fun z ↦ hBH_le s hs z y)).1
    have hcd' := hsum_cd.congr fun u hu ↦
      spinKernelInFrame_spinSpatialKernelComp_eq_sum C Qx Py
        (hcb (Metric.ball_subset_closedBall hu)) hy
        (integrable_spin_regular_comp_regular C hA hH hτ hs (Qx.norm.chartFromV u) y)
    exact (hcd'.contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith)))).contDiffWithinAt
  · obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ :=
      Metric.isOpen_iff.mp Qx.norm.isOpen_frameCoord u (hKx_sub hu)
    have hcb : Metric.closedBall u (ρ₀ / 2) ⊆ Qx.norm.frameCoord := fun u' hu' ↦
      hρ₀_sub (Metric.closedBall_subset_ball (by linarith) hu')
    have hu_mem : u ∈ Metric.ball u (ρ₀ / 2) := Metric.mem_ball_self (by linarith)
    have hterm_bd : ∀ r : Fin C.numPatches,
        let Fr := fun (u' : EuclideanSpace ℝ (Fin (4 * (k + 1)))) (z : M) ↦
          Set.indicator (C.patch r).norm.frameSet (fun z ↦
            C.pou r z • (spinKernelInFrame Qx (C.patch r) (A τ) u' z).comp
              (spinKernelInFrame (C.patch r) Py (H s) ((C.patch r).norm.chartToV z) y)) z
        ContDiffAt ℝ (j : WithTop ℕ∞)
          (fun u' ↦ ∫ z, Fr u' z ∂riemannianVolume 𝓘(ℝ, E) M) u ∧
        ‖iteratedFDeriv ℝ j (fun u' ↦ ∫ z, Fr u' z ∂riemannianVolume 𝓘(ℝ, E) M) u‖ ≤
          Br r * τ ^ 2 * MH * Vvol := fun r ↦ by
      obtain ⟨hcd, hder, hmeas, hpt_in, hpt_out⟩ :=
        contDiffOn_and_iteratedFDeriv_spin_regular_patch C hA hH Qx Py r hτ hs hy hcb
          hMH_nn hMH_le
      refine ⟨(hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hu_mem)).of_le
        (by exact_mod_cast hj), ?_⟩
      rw [hder u hu_mem j hj]
      let Fr := fun (u' : EuclideanSpace ℝ (Fin (4 * (k + 1)))) (z : M) ↦
        Set.indicator (C.patch r).norm.frameSet (fun z ↦
          C.pou r z • (spinKernelInFrame Qx (C.patch r) (A τ) u' z).comp
            (spinKernelInFrame (C.patch r) Py (H s) ((C.patch r).norm.chartToV z) y)) z
      have hbd_pt : ∀ z : M, ‖iteratedFDeriv ℝ j (Fr · z) u‖ ≤ Br r * τ ^ 2 * MH := fun z ↦ by
        by_cases hz : z ∈ (C.patch r).norm.frameSet
        · calc ‖iteratedFDeriv ℝ j (Fr · z) u‖
              ≤ MH * ‖iteratedFDeriv ℝ j (fun w ↦
                  spinKernelInFrame Qx (C.patch r) (A τ) w z) u‖ :=
                hpt_in z hz u hu_mem j hj
            _ ≤ MH * (Br r * τ ^ 2) :=
                mul_le_mul_of_nonneg_left (hBr_le r τ hτ z hz u hu j hj) hMH_nn
            _ = Br r * τ ^ 2 * MH := by ring
        · rw [hpt_out z hz u hu_mem j hj]
          exact mul_nonneg (mul_nonneg (hBr_nn r) (sq_nonneg τ)) hMH_nn
      have hint_u : Integrable (fun z ↦ ‖iteratedFDeriv ℝ j (Fr · z) u‖)
          (riemannianVolume 𝓘(ℝ, E) M) :=
        (integrable_const (Br r * τ ^ 2 * MH)).mono' (hmeas u hu_mem j hj).norm
          (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbd_pt z)
      calc ‖∫ z, iteratedFDeriv ℝ j (Fr · z) u ∂riemannianVolume 𝓘(ℝ, E) M‖
          ≤ ∫ z, ‖iteratedFDeriv ℝ j (Fr · z) u‖ ∂riemannianVolume 𝓘(ℝ, E) M :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ : M, (Br r * τ ^ 2 * MH) ∂riemannianVolume 𝓘(ℝ, E) M :=
            integral_mono hint_u (integrable_const _) hbd_pt
        _ = Br r * τ ^ 2 * MH * Vvol := by rw [integral_const, smul_eq_mul]; ring
    have hEv : (fun u' ↦ spinKernelInFrame Qx Py (spinSpatialKernelComp (A τ) (H s)) u' y) =ᶠ[𝓝 u]
        (fun u' ↦ ∑ r : Fin C.numPatches,
          ∫ z, Set.indicator (C.patch r).norm.frameSet (fun z ↦
            C.pou r z • (spinKernelInFrame Qx (C.patch r) (A τ) u' z).comp
              (spinKernelInFrame (C.patch r) Py (H s) ((C.patch r).norm.chartToV z) y)) z
            ∂riemannianVolume 𝓘(ℝ, E) M) := by
      filter_upwards [Qx.norm.isOpen_frameCoord.mem_nhds (hKx_sub hu)] with u' hu'
      exact spinKernelInFrame_spinSpatialKernelComp_eq_sum C Qx Py hu' hy
        (integrable_spin_regular_comp_regular C hA hH hτ hs (Qx.norm.chartFromV u') y)
    rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hEv j).eq_of_nhds,
      iteratedFDeriv_fun_sum_apply fun r _ ↦ (hterm_bd r).1]
    calc ‖∑ r : Fin C.numPatches, iteratedFDeriv ℝ j _ u‖
        ≤ ∑ r : Fin C.numPatches, ‖iteratedFDeriv ℝ j _ u‖ := norm_sum_le _ _
      _ ≤ ∑ r : Fin C.numPatches, Br r * τ ^ 2 * MH * Vvol :=
          Finset.sum_le_sum fun r _ ↦ (hterm_bd r).2
      _ = (∑ r : Fin C.numPatches, Br r) * Vvol * τ ^ 2 * MH := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]; ring

/-- Measurability helper for
`s ↦ iteratedFDeriv ℝ j (spinSpatialKernelComp (A (t - s)) (H s)) u`. -/
private theorem aestronglyMeasurable_iteratedFDeriv_spin_regular_comp
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {T : ℝ} (hT : 0 < T) {m₁ m₂ : ℕ}
    {A H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hA : IsRegularSpinKernelFamily hdim o S T m₁ A)
    (hH : IsRegularSpinKernelFamily hdim o S T m₂ H)
    (Qx Py : SpinFramePatch hdim o P S)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) {y : M} (hy : y ∈ Py.norm.frameSet)
    {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hu : u ∈ Qx.norm.frameCoord)
    {j : ℕ} (hj : j ≤ m₁) :
    AEStronglyMeasurable
      (fun s ↦ iteratedFDeriv ℝ j
        (fun u' ↦ spinKernelInFrame Qx Py (spinSpatialKernelComp (A (t - s)) (H s)) u' y) u)
      (volume.restrict (Set.Ioo (0 : ℝ) t)) := by
  have hcont0 : ∀ u' ∈ Qx.norm.frameCoord,
      AEStronglyMeasurable
        (fun s ↦ spinKernelInFrame Qx Py (spinSpatialKernelComp (A (t - s)) (H s)) u' y)
        (volume.restrict (Set.Ioo (0 : ℝ) t)) := fun u' hu' ↦ by
    have hjoint := continuousOn_spinKernelInFrame_spatialKernelComp_regular_joint C hT hA hH Qx Py
    let gmap : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1))) := fun s ↦ (t - s, s, u', Py.norm.chartToV y)
    have hg_cont : Continuous gmap :=
      (continuous_const.sub continuous_id).prodMk
        (continuous_id.prodMk (continuous_const.prodMk continuous_const))
    have hmaps : Set.MapsTo gmap (Set.Ioo (0 : ℝ) t)
        (Set.Ioc (0 : ℝ) T ×ˢ Set.Ioc (0 : ℝ) T ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord) :=
      fun s hs ↦
        ⟨⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩, ⟨hs.1, hs.2.le.trans ht.2⟩,
          hu', Py.norm.chartToV_mem_frameCoord hy⟩
    exact ((hjoint.comp hg_cont.continuousOn hmaps).congr fun s _ ↦ by
      simp only [Function.comp_apply, gmap, Py.norm.chartFromV_chartToV hy]).aestronglyMeasurable
        measurableSet_Ioo
  obtain ⟨_, _, hCA⟩ := exists_bound_iteratedFDeriv_spinSpatialKernelComp_regular
    (m₂ := m₂) C hA Qx Py isCompact_singleton (Set.singleton_subset_iff.mpr hu)
  have hdiff : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) t)),
      ContDiffOn ℝ (j : WithTop ℕ∞)
        (fun u' ↦ spinKernelInFrame Qx Py (spinSpatialKernelComp (A (t - s)) (H s)) u' y)
        Qx.norm.frameCoord := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact ((hCA hH (t - s) ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩
      s ⟨hs.1, hs.2.le.trans ht.2⟩ hy).1).of_le (by exact_mod_cast hj)
  exact aestronglyMeasurable_iteratedFDeriv_of_aestronglyMeasurable Qx.norm.isOpen_frameCoord
    hcont0 hdiff j le_rfl u hu

/-- Joint continuity in `(t, u, w)` for the Volterra convolution `spinKernelConv A H` of two
regular spin kernel families `A` and `H`. -/
theorem continuousOn_spinKernelInFrame_spinKernelConv_regular_joint
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {T : ℝ} (hT : 0 < T) {m₁ m₂ : ℕ}
    {A H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hA : IsRegularSpinKernelFamily hdim o S T m₁ A)
    (hH : IsRegularSpinKernelFamily hdim o S T m₂ H)
    (Qx Py : SpinFramePatch hdim o P S) :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
          EuclideanSpace ℝ (Fin (4 * (k + 1))) ↦
        spinKernelInFrame Qx Py (spinKernelConv A H p.1) p.2.1 (Py.norm.chartFromV p.2.2))
      (Set.Ioc (0 : ℝ) T ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord) := by
  let D := Set.Ioc (0 : ℝ) T ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord
  obtain ⟨BA, hBA_nn, hBA⟩ := hA.exists_bound_hsNorm C
  obtain ⟨BH, hBH_nn, hBH⟩ := hH.exists_bound_hsNorm C
  have hjoint := continuousOn_spinKernelInFrame_spatialKernelComp_regular_joint C hT hA hH Qx Py
  let M_bd := (riemannianVolume 𝓘(ℝ, E) M).real Set.univ * (BA * T ^ 2 * (BH * T ^ 2))
  let F : (ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
      EuclideanSpace ℝ (Fin (4 * (k + 1)))) → ℝ → SpinEndCoord Fpos Fneg :=
    fun p s ↦ spinKernelInFrame Qx Py
      (spinSpatialKernelComp (A (p.1 - s)) (H s)) p.2.1 (Py.norm.chartFromV p.2.2)
  have hEq : ∀ p ∈ D,
      spinKernelInFrame Qx Py (spinKernelConv A H p.1) p.2.1 (Py.norm.chartFromV p.2.2) =
        ∫ s in Set.Ioo (0 : ℝ) p.1, F p s := fun p hp ↦ by
    have hfun : spinKernelConv A H p.1 = fun x' y' ↦
        ∫ s in Set.Ioo (0 : ℝ) p.1, spinSpatialKernelComp (A (p.1 - s)) (H s) x' y' :=
      funext fun x' ↦ funext fun y' ↦ spinKernelConv_def A H p.1 x' y'
    rw [hfun]
    exact spinKernelInFrame_integral Qx Py hp.2.1 (Py.norm.chartFromV_mem_frameSet hp.2.2)
      (integrableOn_spinSpatialKernelComp_regular C hT hA hH hp.1 le_rfl le_rfl
        (Qx.norm.chartFromV p.2.1) (Py.norm.chartFromV p.2.2))
  refine (continuousOn_setIntegral_Ioo_of_joint (D := D) (b := Prod.fst) (T := T)
    (B := M_bd) (mul_nonneg ENNReal.toReal_nonneg (by positivity))
    continuous_fst.continuousOn (fun p hp ↦ hp.1.2) ?_ ?_ ?_).congr hEq
  · intro p hp
    let gmap : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin (4 * (k + 1))) ×
        EuclideanSpace ℝ (Fin (4 * (k + 1))) := fun s ↦ (p.1 - s, s, p.2.1, p.2.2)
    have hg_cont : Continuous gmap :=
      (continuous_const.sub continuous_id).prodMk
        (continuous_id.prodMk (continuous_const.prodMk continuous_const))
    have hmaps : Set.MapsTo gmap (Set.Ioo (0 : ℝ) p.1)
        (Set.Ioc (0 : ℝ) T ×ˢ Set.Ioc (0 : ℝ) T ×ˢ Qx.norm.frameCoord ×ˢ Py.norm.frameCoord) :=
      fun s hs ↦
        ⟨⟨sub_pos.mpr hs.2, by linarith [hs.1, hp.1.2]⟩,
          ⟨hs.1, hs.2.le.trans hp.1.2⟩, hp.2.1, hp.2.2⟩
    exact (hjoint.comp hg_cont.continuousOn hmaps).aestronglyMeasurable measurableSet_Ioo
  · intro p hp s hs
    have hts : p.1 - s ∈ Set.Ioc (0 : ℝ) T := ⟨sub_pos.mpr hs.2, by linarith [hs.1, hp.1.2]⟩
    have hsT : s ∈ Set.Ioc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans hp.1.2⟩
    dsimp only [F]
    rw [spinKernelInFrame_of_mem Qx Py _ hp.2.1 (Py.norm.chartFromV_mem_frameSet hp.2.2)]
    refine (norm_spinFrameKernelCoord_le_spinKernelHSNorm Qx Py _ _ _).trans ?_
    exact spinKernelHSNorm_spatialKernelComp_le C hA hH hts hsT
      (by positivity) (by positivity)
      (fun a b' ↦ (hBA (p.1 - s) hts a b').trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hts.1.le hts.2 2) hBA_nn))
      (fun a b' ↦ (hBH s hsT a b').trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsT.1.le hsT.2 2) hBH_nn)) _ _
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
    have hg_mem : gmap p₀ ∈ Set.Ioc (0 : ℝ) T ×ˢ Set.Ioc (0 : ℝ) T ×ˢ
        Qx.norm.frameCoord ×ˢ Py.norm.frameCoord :=
      ⟨⟨sub_pos.mpr hs.2, by linarith [hs.1, hp₀.1.2]⟩,
        ⟨hs.1, hs.2.le.trans hp₀.1.2⟩, hp₀.2.1, hp₀.2.2⟩
    have hcomp : ContinuousWithinAt (fun p ↦ F p s) (D ∩ {p | s < p.1}) p₀ :=
      (hjoint (gmap p₀) hg_mem).comp hg_cont.continuousAt.continuousWithinAt
        fun p hp ↦ ⟨⟨sub_pos.mpr hp.2, by linarith [hs.1, hp.1.1.2]⟩,
          ⟨hs.1, hs.2.le.trans hp₀.1.2⟩, hp.1.2.1, hp.1.2.2⟩
    refine hcomp.mono_of_mem_nhdsWithin ?_
    exact inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds ((isOpen_Ioi.preimage continuous_fst).mem_nhds hs.2))

/-- `C^m` spatial regularity and exact `iteratedFDeriv` commutation for `spinKernelConv A H`
of two regular spin kernel families `A` and `H`. -/
theorem contDiffOn_and_iteratedFDeriv_spinKernelConv_regular
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {T : ℝ} (hT : 0 < T) {m₁ m₂ : ℕ}
    {A H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hA : IsRegularSpinKernelFamily hdim o S T m₁ A)
    (hH : IsRegularSpinKernelFamily hdim o S T m₂ H)
    (Qx Py : SpinFramePatch hdim o P S)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) {y : M} (hy : y ∈ Py.norm.frameSet) :
    ContDiffOn ℝ (m₁ : WithTop ℕ∞)
      (fun u ↦ spinKernelInFrame Qx Py (spinKernelConv A H t) u y) Qx.norm.frameCoord ∧
    ∀ u ∈ Qx.norm.frameCoord, ∀ j ≤ m₁,
      iteratedFDeriv ℝ j
        (fun u' ↦ spinKernelInFrame Qx Py (spinKernelConv A H t) u' y) u =
        ∫ s in Set.Ioo (0 : ℝ) t,
          iteratedFDeriv ℝ j
            (fun u' ↦ spinKernelInFrame Qx Py
              (spinSpatialKernelComp (A (t - s)) (H s)) u' y) u := by
  let F : EuclideanSpace ℝ (Fin (4 * (k + 1))) → ℝ → SpinEndCoord Fpos Fneg :=
    fun u s ↦ spinKernelInFrame Qx Py (spinSpatialKernelComp (A (t - s)) (H s)) u y
  obtain ⟨BH, hBH_nn, hBH_le⟩ := hH.exists_bound_hsNorm C
  have hloc : ∀ u₀ ∈ Qx.norm.frameCoord, ∃ r > 0, Metric.closedBall u₀ r ⊆ Qx.norm.frameCoord ∧
      ContDiffOn ℝ (m₁ : WithTop ℕ∞) (fun u ↦ ∫ s in Set.Ioo (0 : ℝ) t, F u s)
        (Metric.ball u₀ r) ∧
      ∀ u ∈ Metric.ball u₀ r, ∀ j ≤ m₁,
        iteratedFDeriv ℝ j (fun u' ↦ ∫ s in Set.Ioo (0 : ℝ) t, F u' s) u =
          ∫ s in Set.Ioo (0 : ℝ) t, iteratedFDeriv ℝ j (F · s) u := fun u₀ hu₀ ↦ by
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp Qx.norm.isOpen_frameCoord u₀ hu₀
    have hcb : Metric.closedBall u₀ (ρ / 2) ⊆ Qx.norm.frameCoord := fun u hu ↦
      hρ_sub (Metric.closedBall_subset_ball (by linarith) hu)
    obtain ⟨CA, hCA_nn, hCA⟩ := exists_bound_iteratedFDeriv_spinSpatialKernelComp_regular
      (m₂ := m₂) C hA Qx Py (isCompact_closedBall u₀ (ρ / 2)) hcb
    have hF_diff : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) t)),
        ContDiffOn ℝ (m₁ : WithTop ℕ∞) (F · s) (Metric.ball u₀ (ρ / 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact ((hCA hH (t - s) ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩
        s ⟨hs.1, hs.2.le.trans ht.2⟩ hy).1).mono (Metric.ball_subset_closedBall.trans hcb)
    have hF_meas : ∀ u ∈ Metric.ball u₀ (ρ / 2), ∀ i : ℕ, (i : WithTop ℕ∞) ≤ (m₁ : ℕ∞) →
        AEStronglyMeasurable (fun s ↦ iteratedFDeriv ℝ i (F · s) u)
          (volume.restrict (Set.Ioo (0 : ℝ) t)) := fun u hu i hi ↦
      aestronglyMeasurable_iteratedFDeriv_spin_regular_comp C hT hA hH Qx Py ht hy
        (hcb (Metric.ball_subset_closedBall hu)) (by exact_mod_cast hi)
    have hF_bd : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) t)),
        ∀ u ∈ Metric.ball u₀ (ρ / 2), ∀ i : ℕ, (i : WithTop ℕ∞) ≤ (m₁ : ℕ∞) →
          ‖iteratedFDeriv ℝ i (F · s) u‖ ≤ CA * T ^ 2 * (BH * T ^ 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs u hu i hi
      have hts : t - s ∈ Set.Ioc (0 : ℝ) T := ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩
      have hsT : s ∈ Set.Ioc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans ht.2⟩
      have h1 := (hCA hH (t - s) hts s hsT hy).2 (by positivity : 0 ≤ BH * T ^ 2)
        (fun z ↦ (hBH_le s hsT z y).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsT.1.le hsT.2 2) hBH_nn))
        u (Metric.ball_subset_closedBall hu) i (by exact_mod_cast hi)
      refine h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hts.1.le hts.2 2) hCA_nn) (by positivity))
    obtain ⟨hcd, hder⟩ := contDiffOn_integral_and_iteratedFDeriv_eq (n := (m₁ : ℕ∞))
      Metric.isOpen_ball hF_diff hF_meas hF_bd
      (fun _ _ ↦ integrableOn_const (by simp [Real.volume_Ioo]))
    exact ⟨ρ / 2, by linarith, hcb, hcd, fun u hu j hj ↦ hder u hu j (by exact_mod_cast hj)⟩
  have hEq : ∀ u ∈ Qx.norm.frameCoord,
      spinKernelInFrame Qx Py (spinKernelConv A H t) u y =
        ∫ s in Set.Ioo (0 : ℝ) t, F u s := fun u hu ↦ by
    have hfun : spinKernelConv A H t = fun x' y' ↦
        ∫ s in Set.Ioo (0 : ℝ) t, spinSpatialKernelComp (A (t - s)) (H s) x' y' :=
      funext fun x' ↦ funext fun y' ↦ spinKernelConv_def A H t x' y'
    rw [hfun]
    exact spinKernelInFrame_integral Qx Py hu hy
      (integrableOn_spinSpatialKernelComp_regular C hT hA hH ht le_rfl le_rfl
        (Qx.norm.chartFromV u) y)
  refine ⟨fun u₀ hu₀ ↦ ?_, fun u₀ hu₀ j hj ↦ ?_⟩
  · obtain ⟨r, hr, hcb, hcd, _⟩ := hloc u₀ hu₀
    have hcd' : ContDiffOn ℝ (m₁ : WithTop ℕ∞)
        (fun u ↦ spinKernelInFrame Qx Py (spinKernelConv A H t) u y) (Metric.ball u₀ r) :=
      hcd.congr fun u hu ↦ hEq u (hcb (Metric.ball_subset_closedBall hu))
    exact (hcd'.contDiffAt (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self hr))).contDiffWithinAt
  · obtain ⟨r, hr, _, _, hder⟩ := hloc u₀ hu₀
    have hEv : (fun u' ↦ spinKernelInFrame Qx Py (spinKernelConv A H t) u' y) =ᶠ[𝓝 u₀]
        (fun u' ↦ ∫ s in Set.Ioo (0 : ℝ) t, F u' s) := by
      filter_upwards [Qx.norm.isOpen_frameCoord.mem_nhds hu₀] with u' hu'
      exact hEq u' hu'
    rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hEv j).eq_of_nhds]
    exact hder u₀ (Metric.mem_ball_self hr) j hj

/-- Regularity preservation under Volterra convolution of two regular spin kernel families. -/
theorem isRegularSpinKernelFamily_spinKernelConv_regular
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {T : ℝ} (hT : 0 < T) {m₁ m₂ : ℕ}
    {A H : ℝ → ∀ x y : M, SpinKernelFiber P x y}
    (hA : IsRegularSpinKernelFamily hdim o S T m₁ A)
    (hH : IsRegularSpinKernelFamily hdim o S T m₂ H) :
    IsRegularSpinKernelFamily hdim o S T m₁ (spinKernelConv A H) where
  contDiffOn_x := fun t ht Qx Py y hy ↦
    (contDiffOn_and_iteratedFDeriv_spinKernelConv_regular C hT hA hH Qx Py ht hy).1
  continuousOn_joint := fun Qx Py ↦
    continuousOn_spinKernelInFrame_spinKernelConv_regular_joint C hT hA hH Qx Py
  exists_bound := fun Qx Py {Kx} hKx hKx_sub ↦ by
    obtain ⟨CA, hCA_nn, hCA⟩ :=
      exists_bound_iteratedFDeriv_spinSpatialKernelComp_regular (m₂ := m₂) C hA Qx Py hKx hKx_sub
    obtain ⟨BH, hBH_nn, hBH_le⟩ := hH.exists_bound_hsNorm C
    refine ⟨CA * T ^ 2 * BH * T, by positivity, fun t ht y hy u hu j hj ↦ ?_⟩
    rw [(contDiffOn_and_iteratedFDeriv_spinKernelConv_regular C hT hA hH Qx Py ht hy).2
      u (hKx_sub hu) j hj]
    let g := fun s ↦ iteratedFDeriv ℝ j
      (fun u' ↦ spinKernelInFrame Qx Py (spinSpatialKernelComp (A (t - s)) (H s)) u' y) u
    have hmeas := aestronglyMeasurable_iteratedFDeriv_spin_regular_comp C hT hA hH Qx Py ht hy
      (hKx_sub hu) hj
    have hle_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) t)),
        ‖g s‖ ≤ CA * T ^ 2 * (BH * t ^ 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : t - s ∈ Set.Ioc (0 : ℝ) T := ⟨sub_pos.mpr hs.2, by linarith [hs.1, ht.2]⟩
      have hsT : s ∈ Set.Ioc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans ht.2⟩
      exact ((hCA hH (t - s) hts s hsT hy).2 (by positivity : 0 ≤ BH * t ^ 2)
        (fun z ↦ (hBH_le s hsT z y).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2.le 2) hBH_nn)) u hu j hj).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hts.1.le hts.2 2) hCA_nn) (by positivity))
    have hint_n : IntegrableOn (fun s ↦ ‖g s‖) (Set.Ioo (0 : ℝ) t) :=
      (integrableOn_const (C := CA * T ^ 2 * (BH * t ^ 2)) (by simp [Real.volume_Ioo])).mono'
        hmeas.norm (hle_ae.mono fun s hs ↦ by rwa [Real.norm_of_nonneg (norm_nonneg _)])
    calc ‖∫ s in Set.Ioo (0 : ℝ) t, g s‖
        ≤ ∫ s in Set.Ioo (0 : ℝ) t, ‖g s‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Ioo (0 : ℝ) t, (CA * T ^ 2 * (BH * t ^ 2)) :=
          integral_mono_ae hint_n (integrableOn_const (by simp [Real.volume_Ioo])) hle_ae
      _ = t * (CA * T ^ 2 * (BH * t ^ 2)) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ht.1.le, sub_zero]
      _ ≤ T * (CA * T ^ 2 * (BH * t ^ 2)) :=
          mul_le_mul_of_nonneg_right ht.2 (by positivity)
      _ = CA * T ^ 2 * BH * T * t ^ 2 := by ring

end RegularSpinVolterra

end IndexTheory

end
