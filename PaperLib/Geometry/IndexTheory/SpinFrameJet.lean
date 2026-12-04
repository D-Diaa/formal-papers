/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinVolterra
public import PaperLib.Geometry.IndexTheory.FrameLaplacianJet

/-!
# Explicit 2-Jet Formula for `spinLaplacianFun` in Local Spin Frames

Constructs continuous linear 2-jet coefficient maps `spinLapJet0`, `spinLapJet1`, `spinLapJet2` on
each `SpinFramePatch Q` expressing `spinToFrame Q hx (spinLaplacianFun P S σ (Q.norm.chartFromV u))`
as an explicit `C^∞` linear combination of `(g u, fderiv ℝ g u, fderiv ℝ (fderiv ℝ g) u)` for any
`C^2` coordinate section `g`, together with 2-jet convergence, norm bounds, and Bochner integral
commutation.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Finset MeasureTheory Module Set Topology
open TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators

open TauCeti

namespace IndexTheory

open PaperLib.Geometry.IndexTheory (SpinSpace spinSpaceMetric spinClifford
  contMDiffOn_spinClifford_apply spinCov spinDiracFun spinDiracFun_eq_sum
  contMDiffOn_spinDiracFun spinDiracFun_congr_of_eventuallyEq spinLaplacianFun
  spinLaplacianFun_def frameToSpin_spinToFrame)

section SpinFrameLaplacianJet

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

private lemma contDiffOn_spinToFrame_section {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Q : SpinFramePatch hdim o P S)
    {s : Π x : M, SpinSpace P x}
    (hs : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg)) ∞
      (fun x ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) x (s x)) Q.norm.frameSet) :
    ContDiffOn ℝ ∞
      (fun u ↦ WithLp.toLp 2 (fun b : Fin (Module.finrank ℝ (Fpos × Fneg)) ↦
        ⟪Q.spinFrame b (Q.norm.chartFromV u), s (Q.norm.chartFromV u)⟫_ℝ) :
        EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinCoordSpace Fpos Fneg)
      Q.norm.frameCoord := by
  have hcoord : ContDiffOn ℝ ∞
      (fun u b ↦ ⟪Q.spinFrame b (Q.norm.chartFromV u), s (Q.norm.chartFromV u)⟫_ℝ)
      Q.norm.frameCoord := by
    refine contDiffOn_pi.mpr fun b ↦ ?_
    have hmet_M : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun z ↦ ⟪Q.spinFrame b z, s z⟫_ℝ)
        Q.norm.frameSet := fun z hz ↦ by
      have hc := (((spinSpaceMetric P).contMDiff z).clm_bundle_apply
        ((Q.isLocalFrame_spin.contMDiffOn b).contMDiffAt
          (Q.norm.isOpen_frameSet.mem_nhds hz))).clm_bundle_apply
        (hs.contMDiffAt (Q.norm.isOpen_frameSet.mem_nhds hz))
      have hc2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
          (fun m ↦ (((spinSpaceMetric P).inner m) (Q.spinFrame b m)) (s m)) z := by
        simpa only [contMDiffAt_section_iff, Bundle.Trivial.fiberBundle_trivializationAt',
          Bundle.Trivial.trivialization_apply] using hc
      exact hc2.contMDiffWithinAt
    exact contMDiffOn_iff_contDiffOn.mp
      (hmet_M.comp Q.norm.contMDiffOn_chartFromV_frameCoord fun _ hu ↦
        Q.norm.chartFromV_mem_frameSet hu)
  exact (EuclideanSpace.equiv
    (Fin (Module.finrank ℝ (Fpos × Fneg))) ℝ).symm.contDiff.comp_contDiffOn hcoord

/-- Frame coordinates of `c(e_i) ψ_a` at `Q.norm.chartFromV u`. -/
def spinFrameCliffordVec {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S)
    (i : Fin (4 * (k + 1))) (a : Fin (Module.finrank ℝ (Fpos × Fneg)))
    (u : EuclideanSpace ℝ (Fin (4 * (k + 1)))) : SpinCoordSpace Fpos Fneg :=
  WithLp.toLp 2 (fun b ↦ ⟪Q.spinFrame b (Q.norm.chartFromV u),
    spinClifford P (Q.norm.chartFromV u) (Q.norm.frame i (Q.norm.chartFromV u))
      (Q.spinFrame a (Q.norm.chartFromV u))⟫_ℝ)

theorem spinFrameCliffordVec_eq_spinToFrame {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Q : SpinFramePatch hdim o P S)
    (i : Fin (4 * (k + 1))) (a : Fin (Module.finrank ℝ (Fpos × Fneg)))
    {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hu : u ∈ Q.norm.frameCoord) :
    spinFrameCliffordVec Q i a u =
      spinToFrame Q (Q.norm.chartFromV_mem_frameSet hu)
        (spinClifford P (Q.norm.chartFromV u) (Q.norm.frame i (Q.norm.chartFromV u))
          (Q.spinFrame a (Q.norm.chartFromV u))) := by
  ext b
  change ⟪Q.spinFrame b (Q.norm.chartFromV u), _⟫_ℝ =
    (Q.spinBasisAt (Q.norm.chartFromV_mem_frameSet hu)).repr _ b
  rw [OrthonormalBasis.repr_apply_apply, Q.spinBasisAt_apply]

theorem contDiffOn_spinFrameCliffordVec {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Q : SpinFramePatch hdim o P S)
    (i : Fin (4 * (k + 1))) (a : Fin (Module.finrank ℝ (Fpos × Fneg))) :
    ContDiffOn ℝ ∞ (spinFrameCliffordVec Q i a) Q.norm.frameCoord :=
  contDiffOn_spinToFrame_section Q
    (s := fun z ↦ spinClifford P z (Q.norm.frame i z) (Q.spinFrame a z))
    (contMDiffOn_spinClifford_apply P Q.norm.isOpen_frameSet
      (Q.norm.isLocalFrame.contMDiffOn i) (Q.isLocalFrame_spin.contMDiffOn a))

/-- Frame coordinates of `∑ i, c(e_i) ∇_{e_i} ψ_a` at `Q.norm.chartFromV u`. -/
def spinFrameCovCliffordVec {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) (a : Fin (Module.finrank ℝ (Fpos × Fneg)))
    (u : EuclideanSpace ℝ (Fin (4 * (k + 1)))) : SpinCoordSpace Fpos Fneg :=
  WithLp.toLp 2 (fun b ↦ ⟪Q.spinFrame b (Q.norm.chartFromV u),
    ∑ i : Fin (4 * (k + 1)), spinClifford P (Q.norm.chartFromV u)
      (Q.norm.frame i (Q.norm.chartFromV u))
      (spinCov P S (Q.spinFrame a) (Q.norm.chartFromV u)
        (Q.norm.frame i (Q.norm.chartFromV u)))⟫_ℝ)

theorem spinFrameCovCliffordVec_eq_spinToFrame {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Q : SpinFramePatch hdim o P S)
    (a : Fin (Module.finrank ℝ (Fpos × Fneg)))
    {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hu : u ∈ Q.norm.frameCoord) :
    spinFrameCovCliffordVec Q a u =
      spinToFrame Q (Q.norm.chartFromV_mem_frameSet hu)
        (∑ i : Fin (4 * (k + 1)), spinClifford P (Q.norm.chartFromV u)
          (Q.norm.frame i (Q.norm.chartFromV u))
          (spinCov P S (Q.spinFrame a) (Q.norm.chartFromV u)
            (Q.norm.frame i (Q.norm.chartFromV u)))) := by
  ext b
  change ⟪Q.spinFrame b (Q.norm.chartFromV u), _⟫_ℝ =
    (Q.spinBasisAt (Q.norm.chartFromV_mem_frameSet hu)).repr _ b
  rw [OrthonormalBasis.repr_apply_apply, Q.spinBasisAt_apply]

theorem contDiffOn_spinFrameCovCliffordVec {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (Q : SpinFramePatch hdim o P S)
    (a : Fin (Module.finrank ℝ (Fpos × Fneg))) :
    ContDiffOn ℝ ∞ (spinFrameCovCliffordVec Q a) Q.norm.frameCoord := by
  have hdir := contMDiffOn_spinDiracFun P S Q.norm.isOpen_frameSet
    (Q.isLocalFrame_spin.contMDiffOn a)
  refine contDiffOn_spinToFrame_section Q
    (s := fun z ↦ ∑ i : Fin (4 * (k + 1)), spinClifford P z (Q.norm.frame i z)
      (spinCov P S (Q.spinFrame a) z (Q.norm.frame i z))) ?_
  refine hdir.congr fun z hz ↦ ?_
  congr 1
  rw [spinDiracFun_eq_sum P S (Q.spinFrame a) (Q.norm.frameBasisAt hz)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Q.norm.frameBasisAt_apply hz i]

/-- Zero-order coefficient map of `spinDiracFun` in `Q.spinFrame`. -/
def spinDiracJet0 {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) (u : EuclideanSpace ℝ (Fin (4 * (k + 1)))) :
    SpinCoordSpace Fpos Fneg →L[ℝ] SpinCoordSpace Fpos Fneg :=
  ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (Module.finrank ℝ (Fpos × Fneg)))
      a).toContinuousLinearMap).smulRight (spinFrameCovCliffordVec Q a u)

/-- First-order coefficient map of `spinDiracFun` in `Q.spinFrame`. -/
def spinDiracJet1 {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) (u : EuclideanSpace ℝ (Fin (4 * (k + 1)))) :
    (EuclideanSpace ℝ (Fin (4 * (k + 1))) →L[ℝ] SpinCoordSpace Fpos Fneg) →L[ℝ]
      SpinCoordSpace Fpos Fneg :=
  ∑ i : Fin (4 * (k + 1)), ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
    (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (Module.finrank ℝ (Fpos × Fneg)))
      a).toContinuousLinearMap).comp
        (ContinuousLinearMap.apply ℝ (SpinCoordSpace Fpos Fneg)
          (frameVecCoord Q.norm i u))).smulRight (spinFrameCliffordVec Q i a u)

@[simp]
theorem spinDiracJet0_apply {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) (u : EuclideanSpace ℝ (Fin (4 * (k + 1))))
    (w : SpinCoordSpace Fpos Fneg) :
    spinDiracJet0 Q u w =
      ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)), w a • spinFrameCovCliffordVec Q a u := by
  simp [spinDiracJet0, ContinuousLinearMap.smulRight_apply]

@[simp]
theorem spinDiracJet1_apply {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) (u : EuclideanSpace ℝ (Fin (4 * (k + 1))))
    (L : EuclideanSpace ℝ (Fin (4 * (k + 1))) →L[ℝ] SpinCoordSpace Fpos Fneg) :
    spinDiracJet1 Q u L =
      ∑ i : Fin (4 * (k + 1)), ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
        (L (frameVecCoord Q.norm i u) a) • spinFrameCliffordVec Q i a u := by
  simp [spinDiracJet1, ContinuousLinearMap.smulRight_apply]

theorem contDiffOn_spinDiracJet0 {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) :
    ContDiffOn ℝ ∞ (spinDiracJet0 Q) Q.norm.frameCoord := by
  refine ContDiffOn.sum fun a _ ↦ ?_
  let p_a := (EuclideanSpace.proj (𝕜 := ℝ)
    (ι := Fin (Module.finrank ℝ (Fpos × Fneg))) a).toContinuousLinearMap
  let L_a : SpinCoordSpace Fpos Fneg →L[ℝ]
      (SpinCoordSpace Fpos Fneg →L[ℝ] SpinCoordSpace Fpos Fneg) :=
    ContinuousLinearMap.smulRightL ℝ (SpinCoordSpace Fpos Fneg) (SpinCoordSpace Fpos Fneg) p_a
  exact L_a.contDiff.comp_contDiffOn (contDiffOn_spinFrameCovCliffordVec Q a)

theorem contDiffOn_spinDiracJet1 {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) :
    ContDiffOn ℝ ∞ (spinDiracJet1 Q) Q.norm.frameCoord := by
  refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun a _ ↦ ?_
  let V := EuclideanSpace ℝ (Fin (4 * (k + 1)))
  let W := SpinCoordSpace Fpos Fneg
  let p_a := (EuclideanSpace.proj (𝕜 := ℝ)
    (ι := Fin (Module.finrank ℝ (Fpos × Fneg))) a).toContinuousLinearMap
  let ev_v : V →L[ℝ] ((V →L[ℝ] W) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (V →L[ℝ] W) W ℝ p_a).comp
      (ContinuousLinearMap.apply ℝ W : V →L[ℝ] ((V →L[ℝ] W) →L[ℝ] W))
  let S_bil := ContinuousLinearMap.smulRightL ℝ (V →L[ℝ] W) W
  have hf : ContDiffOn ℝ ∞ (fun u ↦ ev_v (frameVecCoord Q.norm i u)) Q.norm.frameCoord :=
    ev_v.contDiff.comp_contDiffOn (contDiffOn_frameVecCoord Q.norm i)
  have hg : ContDiffOn ℝ ∞ (spinFrameCliffordVec Q i a) Q.norm.frameCoord :=
    contDiffOn_spinFrameCliffordVec Q i a
  exact (S_bil.contDiff.comp_contDiffOn hf).clm_apply hg

/-- First-order frame formula for `spinDiracFun P S σ` at `Q.norm.chartFromV u` when `σ`
agrees locally with `g ∘ Q.norm.chartToV` in the frame `Q.spinFrame` and `ContDiffAt ℝ 1 g u`. -/
theorem spinToFrame_spinDiracFun_eq {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))}
    (hu : u ∈ Q.norm.frameCoord)
    {σ : Π z : M, SpinSpace P z}
    {g : EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinCoordSpace Fpos Fneg}
    (hg : ContDiffAt ℝ 1 g u)
    (hσ : ∀ᶠ z in 𝓝 (Q.norm.chartFromV u),
      σ z = ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
        (g (Q.norm.chartToV z) a) • Q.spinFrame a z) :
    spinToFrame Q (Q.norm.chartFromV_mem_frameSet hu)
        (spinDiracFun P S σ (Q.norm.chartFromV u)) =
      spinDiracJet0 Q u (g u) + spinDiracJet1 Q u (fderiv ℝ g u) := by
  let x := Q.norm.chartFromV u
  have hx : x ∈ Q.norm.frameSet := Q.norm.chartFromV_mem_frameSet hu
  have hux : Q.norm.chartToV x = u := Q.norm.chartToV_chartFromV_of_frameCoord hu
  have hU_nhds : Q.norm.frameSet ∈ 𝓝 x := Q.norm.isOpen_frameSet.mem_nhds hx
  have hdg : DifferentiableAt ℝ g u := hg.differentiableAt (by norm_num)
  have hmd_ct : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * (k + 1))))
      Q.norm.chartToV x :=
    (Q.norm.contMDiffOn_chartToV.contMDiffAt hU_nhds).mdifferentiableAt (by simp)
  have hframe_md : ∀ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg))
        (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z (Q.spinFrame a z)) x :=
    fun a ↦ ((Q.isLocalFrame_spin.contMDiffOn a).contMDiffAt hU_nhds).mdifferentiableAt
      (by simp)
  have hcoeff_md : ∀ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun z ↦ g (Q.norm.chartToV z) a) x := fun a ↦ by
    let p_a := (EuclideanSpace.proj (𝕜 := ℝ)
      (ι := Fin (Module.finrank ℝ (Fpos × Fneg))) a).toContinuousLinearMap
    exact ((p_a.differentiableAt.comp (Q.norm.chartToV x) (hux ▸ hdg)).mdifferentiableAt).comp x
      hmd_ct
  have hterm_md : ∀ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg))
        (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z
          (g (Q.norm.chartToV z) a • Q.spinFrame a z)) x := fun a ↦
    (hcoeff_md a).smul_section (hframe_md a)
  let σloc : Π z : M, SpinSpace P z := fun z ↦
    ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)), (g (Q.norm.chartToV z) a) • Q.spinFrame a z
  have hσloc_md : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg))
      (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z (σloc z)) x := by
    simpa only [σloc] using MDifferentiableAt.sum_section (fun a _ ↦ hterm_md a)
  have hσ_md : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, Fpos × Fneg))
      (fun z ↦ TotalSpace.mk' (Fpos × Fneg) (E := SpinSpace P) z (σ z)) x :=
    hσloc_md.congr_of_eventuallyEq (hσ.mono fun z hz ↦ congrArg (TotalSpace.mk' _ z) hz)
  have hdir_eq : spinDiracFun P S σ x = spinDiracFun P S σloc x :=
    spinDiracFun_congr_of_eventuallyEq P S hσ_md hσloc_md hσ
  have hcov_loc : spinCov P S σloc x =
      ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
        (g u a • spinCov P S (Q.spinFrame a) x +
          (mvfderiv 𝓘(ℝ, E) (fun z ↦ g (Q.norm.chartToV z) a) x).smulRight
            (Q.spinFrame a x)) := by
    have hsum_cov := TauCeti.Manifold.covariantDerivative_sum (s := Finset.univ)
      (τ := fun a z ↦ g (Q.norm.chartToV z) a • Q.spinFrame a z)
      (spinCov P S).isCovariantDerivativeOnUniv (Set.mem_univ x) (fun a _ ↦ hterm_md a)
    have hσloc_eq : σloc =
        ∑ a ∈ Finset.univ, fun z ↦ g (Q.norm.chartToV z) a • Q.spinFrame a z := by
      funext z; simp [σloc]
    rw [hσloc_eq, hsum_cov]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change spinCov P S ((fun z ↦ g (Q.norm.chartToV z) a) • Q.spinFrame a) x = _
    rw [(spinCov P S).isCovariantDerivativeOnUniv.leibniz (hframe_md a) (hcoeff_md a)
      (Set.mem_univ x), hux]
  let bx := Q.norm.frameBasisAt hx
  have hbx_apply : ∀ i : Fin (4 * (k + 1)), bx i = Q.norm.frame i x := fun i ↦
    Q.norm.frameBasisAt_apply hx i
  rw [hdir_eq, spinDiracFun_eq_sum P S σloc bx]
  simp only [hbx_apply, hcov_loc, sum_apply, add_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.smulRight_apply, map_sum, map_add,
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm, spinDiracJet0_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [spinFrameCovCliffordVec_eq_spinToFrame Q a hu, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower]
  · rw [spinDiracJet1_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [spinFrameCliffordVec_eq_spinToFrame Q i a hu,
      ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower]
    congr 1
    let p_a := (EuclideanSpace.proj (𝕜 := ℝ)
      (ι := Fin (Module.finrank ℝ (Fpos × Fneg))) a).toContinuousLinearMap
    have hcomp := mvfderiv_comp_apply_of_differentiableAt (x := x)
      (hux ▸ (p_a.differentiableAt.comp u hdg)) hmd_ct (v := Q.norm.frame i x)
    have hfun : (p_a ∘ g) ∘ Q.norm.chartToV = fun z ↦ g (Q.norm.chartToV z) a := rfl
    rw [hfun, hux] at hcomp
    rw [hcomp, fderiv_comp u p_a.differentiableAt hdg, p_a.fderiv]
    simp only [ContinuousLinearMap.comp_apply, p_a, frameVecCoord_def]
    rfl

/-- Zero-order coefficient map `L₀(u)` in the 2-jet formula for `spinLaplacianFun`. -/
def spinLapJet0 {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) (u : EuclideanSpace ℝ (Fin (4 * (k + 1)))) :
    SpinCoordSpace Fpos Fneg →L[ℝ] SpinCoordSpace Fpos Fneg :=
  (spinDiracJet0 Q u).comp (spinDiracJet0 Q u) +
    (spinDiracJet1 Q u).comp ((ContinuousLinearMap.flip (fderiv ℝ (spinDiracJet0 Q) u)))

/-- First-order coefficient map `L₁(u)` in the 2-jet formula for `spinLaplacianFun`. -/
def spinLapJet1 {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) (u : EuclideanSpace ℝ (Fin (4 * (k + 1)))) :
    (EuclideanSpace ℝ (Fin (4 * (k + 1))) →L[ℝ] SpinCoordSpace Fpos Fneg) →L[ℝ]
      SpinCoordSpace Fpos Fneg :=
  (spinDiracJet0 Q u).comp (spinDiracJet1 Q u) +
    (spinDiracJet1 Q u).comp (ContinuousLinearMap.compL ℝ _ _ _ (spinDiracJet0 Q u)) +
    (spinDiracJet1 Q u).comp (ContinuousLinearMap.flip (fderiv ℝ (spinDiracJet1 Q) u))

/-- Second-order coefficient map `L₂(u)` in the 2-jet formula for `spinLaplacianFun`. -/
def spinLapJet2 {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) (u : EuclideanSpace ℝ (Fin (4 * (k + 1)))) :
    (EuclideanSpace ℝ (Fin (4 * (k + 1))) →L[ℝ]
      EuclideanSpace ℝ (Fin (4 * (k + 1))) →L[ℝ] SpinCoordSpace Fpos Fneg) →L[ℝ]
      SpinCoordSpace Fpos Fneg :=
  (spinDiracJet1 Q u).comp (ContinuousLinearMap.compL ℝ _ _ _ (spinDiracJet1 Q u))

private lemma contDiffOn_clm_comp {A B C D : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {s : Set A} {f : A → C →L[ℝ] D} {g : A → B →L[ℝ] C}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun x ↦ (f x).comp (g x)) s :=
  ((ContinuousLinearMap.compL ℝ B C D).contDiff.comp_contDiffOn hf).clm_apply hg

private lemma contDiffOn_clm_flip {A B C D : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {s : Set A} {f : A → B →L[ℝ] C →L[ℝ] D} (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun x ↦ (f x).flip) s := by
  let fl : (B →L[ℝ] C →L[ℝ] D) →L[ℝ] (C →L[ℝ] B →L[ℝ] D) :=
    LinearMap.mkContinuous
      { toFun := ContinuousLinearMap.flip
        map_add' := fun f g ↦ by ext c b; rfl
        map_smul' := fun r f ↦ by ext c b; rfl }
      1 (fun L ↦ by change ‖L.flip‖ ≤ 1 * ‖L‖; rw [one_mul, ContinuousLinearMap.opNorm_flip])
  exact fl.contDiff.comp_contDiffOn hf

private lemma contDiffOn_compL {A B C D : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {s : Set A} {f : A → C →L[ℝ] D} (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun x ↦ ContinuousLinearMap.compL ℝ B C D (f x)) s :=
  (ContinuousLinearMap.compL ℝ B C D).contDiff.comp_contDiffOn hf

theorem contDiffOn_spinLapJet0 {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) :
    ContDiffOn ℝ ∞ (spinLapJet0 Q) Q.norm.frameCoord := by
  have hj0 := contDiffOn_spinDiracJet0 Q
  have hj1 := contDiffOn_spinDiracJet1 Q
  have hdf0 : ContDiffOn ℝ ∞ (fderiv ℝ (spinDiracJet0 Q)) Q.norm.frameCoord := fun w hw ↦
    ((hj0.contDiffAt (Q.norm.isOpen_frameCoord.mem_nhds hw)).fderiv_right (m := ∞)
      (by simp)).contDiffWithinAt
  exact (contDiffOn_clm_comp hj0 hj0).add (contDiffOn_clm_comp hj1 (contDiffOn_clm_flip hdf0))

theorem contDiffOn_spinLapJet1 {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) :
    ContDiffOn ℝ ∞ (spinLapJet1 Q) Q.norm.frameCoord := by
  have hj0 := contDiffOn_spinDiracJet0 Q
  have hj1 := contDiffOn_spinDiracJet1 Q
  have hdf1 : ContDiffOn ℝ ∞ (fderiv ℝ (spinDiracJet1 Q)) Q.norm.frameCoord := fun w hw ↦
    ((hj1.contDiffAt (Q.norm.isOpen_frameCoord.mem_nhds hw)).fderiv_right (m := ∞)
      (by simp)).contDiffWithinAt
  have hA := contDiffOn_clm_comp hj0 hj1
  have hB := contDiffOn_clm_comp hj1
    (contDiffOn_compL (B := EuclideanSpace ℝ (Fin (4 * (k + 1)))) hj0)
  have hC := contDiffOn_clm_comp hj1 (contDiffOn_clm_flip hdf1)
  exact (hA.add hB).add hC

theorem contDiffOn_spinLapJet2 {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) :
    ContDiffOn ℝ ∞ (spinLapJet2 Q) Q.norm.frameCoord := by
  have hj1 := contDiffOn_spinDiracJet1 Q
  exact contDiffOn_clm_comp hj1
    (contDiffOn_compL (B := EuclideanSpace ℝ (Fin (4 * (k + 1)))) hj1)

/-- **2-jet continuous linear representation of `spinLaplacianFun`**: for any `C^2` coordinate map
`g` at `u ∈ Q.norm.frameCoord` matching `σ` near `Q.norm.chartFromV u` in `Q.spinFrame`,
`spinToFrame Q hx (spinLaplacianFun P S σ (Q.norm.chartFromV u))` equals
`spinLapJet0 Q u (g u) + spinLapJet1 Q u (fderiv ℝ g u) + spinLapJet2 Q u (fderiv² g u)`. -/
theorem spinLaplacianFun_eq_clm_jet {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))}
    (hu : u ∈ Q.norm.frameCoord)
    {σ : Π z : M, SpinSpace P z}
    {g : EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinCoordSpace Fpos Fneg}
    (hg : ContDiffAt ℝ 2 g u)
    (hσ : ∀ᶠ z in 𝓝 (Q.norm.chartFromV u),
      σ z = ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
        (g (Q.norm.chartToV z) a) • Q.spinFrame a z) :
    spinToFrame Q (Q.norm.chartFromV_mem_frameSet hu)
        (spinLaplacianFun P S σ (Q.norm.chartFromV u)) =
      spinLapJet0 Q u (g u) + spinLapJet1 Q u (fderiv ℝ g u) +
        spinLapJet2 Q u (fderiv ℝ (fderiv ℝ g) u) := by
  let V := EuclideanSpace ℝ (Fin (4 * (k + 1)))
  let W := SpinCoordSpace Fpos Fneg
  let x := Q.norm.chartFromV u
  have hx : x ∈ Q.norm.frameSet := Q.norm.chartFromV_mem_frameSet hu
  have hux : Q.norm.chartToV x = u := Q.norm.chartToV_chartFromV_of_frameCoord hu
  let h : V → W := fun w ↦ spinDiracJet0 Q w (g w) + spinDiracJet1 Q w (fderiv ℝ g w)
  have hj0_cd : ContDiffAt ℝ ∞ (spinDiracJet0 Q) u :=
    (contDiffOn_spinDiracJet0 Q).contDiffAt (Q.norm.isOpen_frameCoord.mem_nhds hu)
  have hj1_cd : ContDiffAt ℝ ∞ (spinDiracJet1 Q) u :=
    (contDiffOn_spinDiracJet1 Q).contDiffAt (Q.norm.isOpen_frameCoord.mem_nhds hu)
  have hfd_cd : ContDiffAt ℝ 1 (fderiv ℝ g) u :=
    hg.fderiv_right (m := 1) (by norm_num)
  have hh_cd : ContDiffAt ℝ 1 h u :=
    ((hj0_cd.of_le (by simp)).clm_apply (hg.of_le (by norm_num))).add
      ((hj1_cd.of_le (by simp)).clm_apply hfd_cd)
  obtain ⟨W₀, hW₀_nhds, hW₀_cd⟩ := hg.contDiffOn (n := 2) le_rfl (by simp)
  obtain ⟨s_g, hs_sub, hs_open, hu_sg⟩ := mem_nhds_iff.mp
    (Filter.inter_mem hW₀_nhds (Q.norm.isOpen_frameCoord.mem_nhds hu))
  have hg_on : ContDiffOn ℝ 2 g s_g := hW₀_cd.mono (hs_sub.trans Set.inter_subset_left)
  have hs_fc : s_g ⊆ Q.norm.frameCoord := hs_sub.trans Set.inter_subset_right
  have hct_cont : ContinuousAt Q.norm.chartToV x :=
    (Q.norm.contMDiffOn_chartToV.contMDiffAt (Q.norm.isOpen_frameSet.mem_nhds hx)).continuousAt
  have hev_eq : ∀ᶠ z in 𝓝 x,
      spinDiracFun P S σ z = ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
        (h (Q.norm.chartToV z) a) • Q.spinFrame a z := by
    have hpre : Q.norm.chartToV ⁻¹' s_g ∈ 𝓝 x :=
      hct_cont.preimage_mem_nhds (hs_open.mem_nhds (hux ▸ hu_sg))
    filter_upwards [Q.norm.isOpen_frameSet.mem_nhds hx, hpre,
      eventually_eventually_nhds.mpr hσ] with z hz_fr hz_sg hσ_z
    have hz_fc : Q.norm.chartToV z ∈ Q.norm.frameCoord := hs_fc hz_sg
    have hg_z : ContDiffAt ℝ 1 g (Q.norm.chartToV z) :=
      (hg_on.contDiffAt (hs_open.mem_nhds hz_sg)).of_le (by norm_num)
    have hσ_z' : ∀ᶠ z' in 𝓝 (Q.norm.chartFromV (Q.norm.chartToV z)),
        σ z' = ∑ a, (g (Q.norm.chartToV z') a) • Q.spinFrame a z' := by
      rwa [Q.norm.chartFromV_chartToV hz_fr]
    have h1 := spinToFrame_spinDiracFun_eq Q hz_fc hg_z hσ_z'
    have hto : spinToFrame Q hz_fr (spinDiracFun P S σ z) = h (Q.norm.chartToV z) := by
      have hy_fr := Q.norm.chartFromV_mem_frameSet hz_fc
      have hcongr : ∀ {z' : M} (hz' : z' ∈ Q.norm.frameSet),
          z' = Q.norm.chartFromV (Q.norm.chartToV z) →
          spinToFrame Q hz' (spinDiracFun P S σ z') =
            spinToFrame Q hy_fr (spinDiracFun P S σ (Q.norm.chartFromV (Q.norm.chartToV z))) := by
        rintro _ _ rfl; rfl
      rw [hcongr hz_fr (Q.norm.chartFromV_chartToV hz_fr).symm]
      exact h1
    have hsum := ((Q.spinBasisAt hz_fr).sum_repr' (spinDiracFun P S σ z)).symm
    conv_lhs => rw [hsum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Q.spinBasisAt_apply hz_fr a]
    congr 1
    rw [← Q.spinBasisAt_apply hz_fr a, ← OrthonormalBasis.repr_apply_apply]
    exact congrArg (fun v : W ↦ v a) hto
  have h2 := spinToFrame_spinDiracFun_eq Q hu hh_cd hev_eq
  have hfd_h : fderiv ℝ h u =
      (fderiv ℝ (spinDiracJet0 Q) u).flip (g u) +
        (spinDiracJet0 Q u).comp (fderiv ℝ g u) +
        (fderiv ℝ (spinDiracJet1 Q) u).flip (fderiv ℝ g u) +
        (spinDiracJet1 Q u).comp (fderiv ℝ (fderiv ℝ g) u) := by
    have hj0_da : DifferentiableAt ℝ (spinDiracJet0 Q) u := hj0_cd.differentiableAt (by simp)
    have hj1_da : DifferentiableAt ℝ (spinDiracJet1 Q) u := hj1_cd.differentiableAt (by simp)
    have hg_da : DifferentiableAt ℝ g u := hg.differentiableAt (by norm_num)
    have hfg_da : DifferentiableAt ℝ (fderiv ℝ g) u := hfd_cd.differentiableAt (by norm_num)
    have hd := (hj0_da.hasFDerivAt.clm_apply hg_da.hasFDerivAt).add
      (hj1_da.hasFDerivAt.clm_apply hfg_da.hasFDerivAt)
    have hh_eq : h = (fun y ↦ spinDiracJet0 Q y (g y)) +
        fun y ↦ spinDiracJet1 Q y (fderiv ℝ g y) := rfl
    rw [hh_eq, hd.fderiv]
    ext v a
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    abel_nf
  rw [spinLaplacianFun_def, h2, hfd_h]
  simp only [h, spinLapJet0, spinLapJet1, spinLapJet2, map_add,
    add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply]
  abel

/-- Convergence of `spinLaplacianFun` at `Q.norm.chartFromV u` from 2-jet convergence in
frame coordinates. -/
theorem tendsto_spinLaplacianFun_of_tendsto_jet {ι : Type*} {l : Filter ι}
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))}
    (hu : u ∈ Q.norm.frameCoord)
    {σ : ι → Π z : M, SpinSpace P z} {σ₀ : Π z : M, SpinSpace P z}
    {g : ι → EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinCoordSpace Fpos Fneg}
    {g₀ : EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinCoordSpace Fpos Fneg}
    (hg : ∀ᶠ i in l, ContDiffAt ℝ 2 (g i) u) (hg₀ : ContDiffAt ℝ 2 g₀ u)
    (hσ : ∀ᶠ i in l, ∀ᶠ z in 𝓝 (Q.norm.chartFromV u),
      σ i z = ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
        (g i (Q.norm.chartToV z) a) • Q.spinFrame a z)
    (hσ₀ : ∀ᶠ z in 𝓝 (Q.norm.chartFromV u),
      σ₀ z = ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
        (g₀ (Q.norm.chartToV z) a) • Q.spinFrame a z)
    (h0 : Tendsto (fun i ↦ g i u) l (𝓝 (g₀ u)))
    (h1 : Tendsto (fun i ↦ fderiv ℝ (g i) u) l (𝓝 (fderiv ℝ g₀ u)))
    (h2 : Tendsto (fun i ↦ fderiv ℝ (fderiv ℝ (g i)) u) l (𝓝 (fderiv ℝ (fderiv ℝ g₀) u))) :
    Tendsto (fun i ↦ spinLaplacianFun P S (σ i) (Q.norm.chartFromV u)) l
      (𝓝 (spinLaplacianFun P S σ₀ (Q.norm.chartFromV u))) := by
  have hx := Q.norm.chartFromV_mem_frameSet hu
  let back := frameToSpin Q hx
  have hback : ∀ s : SpinSpace P (Q.norm.chartFromV u), s = back (spinToFrame Q hx s) := fun s ↦
    (frameToSpin_spinToFrame Q hx s).symm
  have htend_frame : Tendsto (fun i ↦ spinToFrame Q hx (spinLaplacianFun P S (σ i)
        (Q.norm.chartFromV u))) l
      (𝓝 (spinToFrame Q hx (spinLaplacianFun P S σ₀ (Q.norm.chartFromV u)))) := by
    rw [spinLaplacianFun_eq_clm_jet Q hu hg₀ hσ₀]
    have hEv := (hg.and hσ).mono fun i ⟨hgi, hσi⟩ ↦
      spinLaplacianFun_eq_clm_jet Q hu hgi hσi
    rw [Filter.tendsto_congr' hEv]
    exact ((((spinLapJet0 Q u).continuous.tendsto _).comp h0).add
      (((spinLapJet1 Q u).continuous.tendsto _).comp h1)).add
      (((spinLapJet2 Q u).continuous.tendsto _).comp h2)
  have hres := (back.continuous.tendsto _).comp htend_frame
  change Tendsto (fun i ↦ back (spinToFrame Q hx (spinLaplacianFun P S (σ i)
    (Q.norm.chartFromV u)))) l
    (𝓝 (back (spinToFrame Q hx (spinLaplacianFun P S σ₀ (Q.norm.chartFromV u))))) at hres
  simp_rw [← hback] at hres
  exact hres

/-- `spinLaplacianFun` commutes with Bochner integration at `Q.norm.chartFromV u` whenever the
0, 1, 2-jets do. -/
theorem spinLaplacianFun_integral_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) {u : EuclideanSpace ℝ (Fin (4 * (k + 1)))}
    (hu : u ∈ Q.norm.frameCoord)
    {σ : α → Π z : M, SpinSpace P z}
    {g : α → EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinCoordSpace Fpos Fneg}
    (hG_cd : ContDiffAt ℝ 2 (fun w ↦ ∫ a, g a w ∂μ) u)
    (hg_cd : ∀ᵐ a ∂μ, ContDiffAt ℝ 2 (g a) u)
    (hσ_int : ∀ᶠ z in 𝓝 (Q.norm.chartFromV u),
      (∫ a, σ a z ∂μ) = ∑ b : Fin (Module.finrank ℝ (Fpos × Fneg)),
        ((∫ a, g a (Q.norm.chartToV z) ∂μ) b) • Q.spinFrame b z)
    (hσ_a : ∀ᵐ a ∂μ, ∀ᶠ z in 𝓝 (Q.norm.chartFromV u),
      σ a z = ∑ b : Fin (Module.finrank ℝ (Fpos × Fneg)),
        (g a (Q.norm.chartToV z) b) • Q.spinFrame b z)
    (hint0 : Integrable (fun a ↦ g a u) μ)
    (hint1 : Integrable (fun a ↦ fderiv ℝ (g a) u) μ)
    (hint2 : Integrable (fun a ↦ fderiv ℝ (fderiv ℝ (g a)) u) μ)
    (hf1 : fderiv ℝ (fun w ↦ ∫ a, g a w ∂μ) u = ∫ a, fderiv ℝ (g a) u ∂μ)
    (hf2 : fderiv ℝ (fderiv ℝ (fun w ↦ ∫ a, g a w ∂μ)) u =
      ∫ a, fderiv ℝ (fderiv ℝ (g a)) u ∂μ)
    (hint_lap : Integrable
      (fun a ↦ spinToFrame Q (Q.norm.chartFromV_mem_frameSet hu)
        (spinLaplacianFun P S (σ a) (Q.norm.chartFromV u))) μ) :
    spinLaplacianFun P S (fun z ↦ ∫ a, σ a z ∂μ) (Q.norm.chartFromV u) =
      ∫ a, spinLaplacianFun P S (σ a) (Q.norm.chartFromV u) ∂μ := by
  let _ : FiniteDimensional ℝ (SpinSpace P (Q.norm.chartFromV u)) := spinSpace_finiteReal P _
  let _ : CompleteSpace (SpinSpace P (Q.norm.chartFromV u)) := FiniteDimensional.completeSpace ℝ _
  have hx := Q.norm.chartFromV_mem_frameSet hu
  let back := frameToSpin Q hx
  have hback : ∀ s : SpinSpace P (Q.norm.chartFromV u), s = back (spinToFrame Q hx s) := fun s ↦
    (frameToSpin_spinToFrame Q hx s).symm
  have hi0 : Integrable (fun a ↦ spinLapJet0 Q u (g a u)) μ :=
    (spinLapJet0 Q u).integrable_comp hint0
  have hi1 : Integrable (fun a ↦ spinLapJet1 Q u (fderiv ℝ (g a) u)) μ :=
    (spinLapJet1 Q u).integrable_comp hint1
  have hi2 : Integrable (fun a ↦ spinLapJet2 Q u (fderiv ℝ (fderiv ℝ (g a)) u)) μ :=
    (spinLapJet2 Q u).integrable_comp hint2
  have hsum01 : (∫ a, spinLapJet0 Q u (g a u) ∂μ) +
      (∫ a, spinLapJet1 Q u (fderiv ℝ (g a) u) ∂μ) =
      ∫ a, spinLapJet0 Q u (g a u) + spinLapJet1 Q u (fderiv ℝ (g a) u) ∂μ :=
    (integral_add hi0 hi1).symm
  have hsum012 : (∫ a, spinLapJet0 Q u (g a u) + spinLapJet1 Q u (fderiv ℝ (g a) u) ∂μ) +
      (∫ a, spinLapJet2 Q u (fderiv ℝ (fderiv ℝ (g a)) u) ∂μ) =
      ∫ a, spinLapJet0 Q u (g a u) + spinLapJet1 Q u (fderiv ℝ (g a) u) +
        spinLapJet2 Q u (fderiv ℝ (fderiv ℝ (g a)) u) ∂μ :=
    (integral_add (hi0.add hi1) hi2).symm
  have hframe_eq : spinToFrame Q hx
        (spinLaplacianFun P S (fun z ↦ ∫ a, σ a z ∂μ) (Q.norm.chartFromV u)) =
      ∫ a, spinToFrame Q hx (spinLaplacianFun P S (σ a) (Q.norm.chartFromV u)) ∂μ := by
    rw [spinLaplacianFun_eq_clm_jet Q hu hG_cd hσ_int, hf1, hf2,
      ← (spinLapJet0 Q u).integral_comp_comm hint0,
      ← (spinLapJet1 Q u).integral_comp_comm hint1,
      ← (spinLapJet2 Q u).integral_comp_comm hint2,
      hsum01, hsum012]
    refine integral_congr_ae ((hg_cd.and hσ_a).mono fun a ⟨hga, hσa⟩ ↦ ?_)
    exact (spinLaplacianFun_eq_clm_jet Q hu hga hσa).symm
  rw [hback (spinLaplacianFun P S (fun z ↦ ∫ a, σ a z ∂μ) (Q.norm.chartFromV u)),
    hframe_eq, ← back.integral_comp_comm hint_lap]
  exact integral_congr_ae (ae_of_all _ fun a ↦ (hback _).symm)

end SpinFrameLaplacianJet

end IndexTheory

end
