/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.ParametrixHeat
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Parametric Differentiation and 2-Jet Formula for `frameHodgeLaplacian`

Provides two core analytic building blocks for the Volterra parametrix convolution and `C^2`
Weitzenböck frame identity:
- `TauCeti.contDiffOn_integral_and_iteratedFDeriv_eq`: clean wrapper around
  `hasFTaylorSeriesUpToOn_integral_of_le_bound` giving `ContDiffOn ℝ n` and exact interchange of
  `iteratedFDeriv ℝ i` (as well as `fderiv` and `fderiv ∘ fderiv`) with Bochner integration.
- `TauCeti.frameHodgeLaplacian_eq_clm_jet`: expresses `frameHodgeLaplacian P.frame (g ∘ P.chartToV)`
  at `P.chartFromV u` as an explicit continuous linear combination
  `frameLapJet0 P u (g u) + frameLapJet1 P u (fderiv ℝ g u) + frameLapJet2 P u (fderiv² g u)` of
  the 2-jet of `g`, together with 2-jet dependence, continuity, and integral-commutation lemmas.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators

namespace TauCeti

open PaperLib (NormalFramePatch)

/-! ### 1. Parametric `C^n` differentiation under Bochner integrals -/

section ParametricDiff

variable {α E' F' : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- On an open set `s`, `ContDiffOn ℝ n g s` (`n : ℕ∞`) yields `HasFTaylorSeriesUpToOn` whose
Taylor coefficients are literally `iteratedFDeriv ℝ i g x`. -/
theorem hasFTaylorSeriesUpToOn_iteratedFDeriv_of_isOpen {n : ℕ∞} {s : Set E'} (hs : IsOpen s)
    {g : E' → F'} (hg : ContDiffOn ℝ (n : WithTop ℕ∞) g s) :
    HasFTaylorSeriesUpToOn (n : WithTop ℕ∞) g (fun x i ↦ iteratedFDeriv ℝ i g x) s := by
  have hT := hg.ftaylorSeriesWithin hs.uniqueDiffOn
  refine ⟨fun x hx ↦ ?_, fun m hm x hx ↦ ?_, fun m hm ↦ ?_⟩
  · rw [← iteratedFDerivWithin_of_isOpen 0 hs hx]
    exact hT.zero_eq x hx
  · have hfd := hT.fderivWithin m hm x hx
    change HasFDerivWithinAt (fun y ↦ iteratedFDerivWithin ℝ m g s y)
      ((iteratedFDerivWithin ℝ (m + 1) g s x).curryLeft) s x at hfd
    rw [iteratedFDerivWithin_of_isOpen (m + 1) hs hx] at hfd
    refine hfd.congr (fun y hy ↦ ?_) ?_
    · exact (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := g) m hs hy).symm
    · exact (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := g) m hs hx).symm
  · refine (hT.cont m hm).congr fun y hy ↦ ?_
    exact (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := g) m hs hy).symm

/-- Iterated differentiation under a Bochner integral on an open set `s` for `n : ℕ∞`: gives both
`ContDiffOn ℝ n` and exact commutation of `iteratedFDeriv ℝ i` with `∫ a, · ∂μ`. -/
theorem contDiffOn_integral_and_iteratedFDeriv_eq {n : ℕ∞} {s : Set E'} (hs : IsOpen s)
    {F : E' → α → F'} {bound : ℕ → α → ℝ}
    (hF_diff : ∀ᵐ a ∂μ, ContDiffOn ℝ (n : WithTop ℕ∞) (F · a) s)
    (hF_meas : ∀ x ∈ s, ∀ i : ℕ, (i : WithTop ℕ∞) ≤ n →
      AEStronglyMeasurable (fun a ↦ iteratedFDeriv ℝ i (F · a) x) μ)
    (h_bound : ∀ᵐ a ∂μ, ∀ x ∈ s, ∀ i : ℕ, (i : WithTop ℕ∞) ≤ n →
      ‖iteratedFDeriv ℝ i (F · a) x‖ ≤ bound i a)
    (h_int : ∀ i : ℕ, (i : WithTop ℕ∞) ≤ n → Integrable (bound i) μ) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (fun x ↦ ∫ a, F x a ∂μ) s ∧
      ∀ x ∈ s, ∀ i : ℕ, (i : WithTop ℕ∞) ≤ n →
        iteratedFDeriv ℝ i (fun x ↦ ∫ a, F x a ∂μ) x =
          ∫ a, iteratedFDeriv ℝ i (F · a) x ∂μ := by
  have hT : HasFTaylorSeriesUpToOn (n : WithTop ℕ∞) (fun x ↦ ∫ a, F x a ∂μ)
      (fun x i ↦ ∫ a, iteratedFDeriv ℝ i (F · a) x ∂μ) s :=
    hasFTaylorSeriesUpToOn_integral_of_le_bound hs hF_meas h_bound h_int
      (hF_diff.mono fun a ha ↦ hasFTaylorSeriesUpToOn_iteratedFDeriv_of_isOpen hs ha)
  refine ⟨hT.contDiffOn, fun x hx i hi ↦ ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen i hs hx,
    ← hT.eq_iteratedFDerivWithin_of_uniqueDiffOn hi hs.uniqueDiffOn hx]

/-- Extract `fderiv` commutation from `iteratedFDeriv ℝ 1` commutation. -/
theorem fderiv_integral_of_iteratedFDeriv_eq [CompleteSpace F'] {F : E' → α → F'} {x : E'}
    (h1 : iteratedFDeriv ℝ 1 (fun u ↦ ∫ a, F u a ∂μ) x =
      ∫ a, iteratedFDeriv ℝ 1 (F · a) x ∂μ)
    (hint : Integrable (fun a ↦ iteratedFDeriv ℝ 1 (F · a) x) μ) :
    fderiv ℝ (fun u ↦ ∫ a, F u a ∂μ) x = ∫ a, fderiv ℝ (F · a) x ∂μ := by
  let e : (E' [×1]→L[ℝ] F') →L[ℝ] (E' →L[ℝ] F') :=
    (continuousMultilinearCurryFin1 ℝ E' F').toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ∀ g : E' → F', fderiv ℝ g x = e (iteratedFDeriv ℝ 1 g x) := fun g ↦ by
    ext v
    change fderiv ℝ g x v = iteratedFDeriv ℝ 1 g x (fun _ ↦ v)
    rw [iteratedFDeriv_one_apply]
  rw [hL, h1, ← e.integral_comp_comm hint]
  exact integral_congr_ae (ae_of_all _ fun a ↦ (hL (F · a)).symm)

/-- Extract `fderiv ∘ fderiv` commutation from `iteratedFDeriv ℝ 2` commutation. -/
theorem fderiv_fderiv_integral_of_iteratedFDeriv_eq [CompleteSpace F'] {F : E' → α → F'} {x : E'}
    (h2 : iteratedFDeriv ℝ 2 (fun u ↦ ∫ a, F u a ∂μ) x =
      ∫ a, iteratedFDeriv ℝ 2 (F · a) x ∂μ)
    (hint : Integrable (fun a ↦ iteratedFDeriv ℝ 2 (F · a) x) μ) :
    fderiv ℝ (fderiv ℝ (fun u ↦ ∫ a, F u a ∂μ)) x =
      ∫ a, fderiv ℝ (fderiv ℝ (F · a)) x ∂μ := by
  let e₁ := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ E') F').toContinuousLinearEquiv
  let e₂ := (continuousMultilinearCurryFin1 ℝ E' F').toContinuousLinearEquiv
  let e : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E') F' →L[ℝ] (E' →L[ℝ] E' →L[ℝ] F') :=
    (ContinuousLinearMap.compL ℝ E' (ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ E') F')
      (E' →L[ℝ] F') e₂.toContinuousLinearMap).comp e₁.toContinuousLinearMap
  have hL : ∀ g : E' → F', fderiv ℝ (fderiv ℝ g) x = e (iteratedFDeriv ℝ 2 g x) := fun g ↦ by
    ext v w
    change (fderiv ℝ (fderiv ℝ g) x v) w = iteratedFDeriv ℝ 2 g x (Fin.cons v (fun _ ↦ w))
    rw [iteratedFDeriv_two_apply]
    congr 1
  rw [hL, h2, ← e.integral_comp_comm hint]
  exact integral_congr_ae (ae_of_all _ fun a ↦ (hL (F · a)).symm)

end ParametricDiff

/-! ### 2. Explicit 2-jet continuous linear formula for `frameHodgeLaplacian` -/

section FrameLaplacianJet

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

/-- Locality of `frameHodgeLaplacian`: two `ExteriorSpace`-valued functions that agree on a
neighborhood of `x` have the same `frameHodgeLaplacian` at `x`. -/
theorem frameHodgeLaplacian_congr {n : ℕ}
    (F : Fin n → (x : M) → TangentSpace 𝓘(ℝ, E) x)
    {f g : M → ExteriorSpace n} {x : M} (h : f =ᶠ[𝓝 x] g) :
    frameHodgeLaplacian F f x = frameHodgeLaplacian F g x := by
  have hnhds : ∀ᶠ z in 𝓝 x, f =ᶠ[𝓝 z] g := eventually_eventually_nhds.mpr h
  have hcov2 : ∀ i : Fin n, frameExtCovDeriv₂ F i i f x = frameExtCovDeriv₂ F i i g x := fun i ↦ by
    rw [frameExtCovDeriv₂_def, frameExtCovDeriv₂_def]
    have h1 : frameExtCovDeriv F i f =ᶠ[𝓝 x] frameExtCovDeriv F i g :=
      hnhds.mono fun z hz ↦ frameExtCovDeriv_congr F i hz
    rw [frameExtCovDeriv_congr F i h1]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [frameExtCovDeriv_congr F p h]
  rw [frameHodgeLaplacian_def, frameHodgeLaplacian_def, frameRoughLaplacian_def,
    frameRoughLaplacian_def, h.self_of_nhds]
  congr 2
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ hcov2 i

/-- Coordinate expression of the `j`-th local frame vector field `P.frame j` pushed forward by
`P.chartToV` on `P.frameCoord`. -/
def frameVecCoord (P : NormalFramePatch hdim o) (j : Fin (4 * k))
    (u : EuclideanSpace ℝ (Fin (4 * k))) : EuclideanSpace ℝ (Fin (4 * k)) :=
  mvfderiv 𝓘(ℝ, E) P.chartToV (P.chartFromV u) (P.frame j (P.chartFromV u))

theorem frameVecCoord_def (P : NormalFramePatch hdim o) (j : Fin (4 * k))
    (u : EuclideanSpace ℝ (Fin (4 * k))) :
    frameVecCoord P j u =
      mvfderiv 𝓘(ℝ, E) P.chartToV (P.chartFromV u) (P.frame j (P.chartFromV u)) := by rfl

/-- Coordinate expression of the frame connection endomorphism `soAction (ω_j)` at `P.chartFromV u`
as a continuous linear endomorphism of `ExteriorSpace (4 * k)`. -/
def frameConnEndo (P : NormalFramePatch hdim o) (j : Fin (4 * k))
    (u : EuclideanSpace ℝ (Fin (4 * k))) :
    ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k) :=
  LinearMap.toContinuousLinearMap
    (soAction (fun p q ↦ frameConn P.frame j p q (P.chartFromV u)))

@[simp]
theorem frameConnEndo_apply (P : NormalFramePatch hdim o) (j : Fin (4 * k))
    (u : EuclideanSpace ℝ (Fin (4 * k))) (w : ExteriorSpace (4 * k)) :
    frameConnEndo P j u w =
      soAction (fun p q ↦ frameConn P.frame j p q (P.chartFromV u)) w := by rfl

theorem contDiffOn_frameVecCoord (P : NormalFramePatch hdim o) (j : Fin (4 * k)) :
    ContDiffOn ℝ ∞ (frameVecCoord P j) P.frameCoord := by
  have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k))) ∞
      (fun z ↦ mvfderiv 𝓘(ℝ, E) P.chartToV z (P.frame j z)) P.frameSet :=
    P.contMDiffOn_chartToV.contMDiffOn_mvfderiv_apply P.isOpen_frameSet
      (P.isLocalFrame.contMDiffOn j) (by simp)
  exact contMDiffOn_iff_contDiffOn.mp
    (h1.comp P.contMDiffOn_chartFromV_frameCoord fun _ hu ↦ P.chartFromV_mem_frameSet hu)

theorem contDiffOn_frameConnEndo (P : NormalFramePatch hdim o) (j : Fin (4 * k)) :
    ContDiffOn ℝ ∞ (frameConnEndo P j) P.frameCoord := by
  have hEq : frameConnEndo P j = fun u ↦
      ∑ p : Fin (4 * k), ∑ q : Fin (4 * k),
        frameConn P.frame j p q (P.chartFromV u) •
          LinearMap.toContinuousLinearMap (extWedge p * extContract q) := by
    ext u w S
    simp only [frameConnEndo_apply, soAction_def, LinearMap.sum_apply, LinearMap.smul_apply,
      sum_apply, smul_apply, LinearMap.coe_toContinuousLinearMap']
  rw [hEq]
  refine ContDiffOn.sum fun p _ ↦ ContDiffOn.sum fun q _ ↦ ?_
  have hc : ContDiffOn ℝ ∞ (fun u ↦ frameConn P.frame j p q (P.chartFromV u)) P.frameCoord :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_frameConn P.isOpen_frameSet P.isLocalFrame j p q).comp
        P.contMDiffOn_chartFromV_frameCoord fun _ hu ↦ P.chartFromV_mem_frameSet hu)
  exact hc.smul contDiffOn_const

/-- Zero-order coefficient map `L₀(u)` in the 2-jet formula for `frameHodgeLaplacian`. -/
def frameLapJet0 (P : NormalFramePatch hdim o) (u : EuclideanSpace ℝ (Fin (4 * k))) :
    ExteriorSpace (4 * k) →L[ℝ] ExteriorSpace (4 * k) :=
  -(∑ i : Fin (4 * k),
      (fderiv ℝ (frameConnEndo P i) u (frameVecCoord P i u) +
        (frameConnEndo P i u).comp (frameConnEndo P i u) -
        ∑ p : Fin (4 * k),
          frameConn P.frame i p i (P.chartFromV u) • frameConnEndo P p u)) +
    (((1 / 4 : ℝ) * ∑ i : Fin (4 * k), ∑ j : Fin (4 * k),
        frameCurv P.frame i j i j (P.chartFromV u)) •
      ContinuousLinearMap.id ℝ (ExteriorSpace (4 * k))) +
    ((1 / 8 : ℝ) • ∑ i : Fin (4 * k), ∑ j : Fin (4 * k), ∑ p : Fin (4 * k), ∑ q : Fin (4 * k),
      frameCurv P.frame i j p q (P.chartFromV u) •
        LinearMap.toContinuousLinearMap (cliffL i * cliffL j * cliffR p * cliffR q))

/-- First-order coefficient map `L₁(u)` in the 2-jet formula for `frameHodgeLaplacian`. -/
def frameLapJet1 (P : NormalFramePatch hdim o) (u : EuclideanSpace ℝ (Fin (4 * k))) :
    (EuclideanSpace ℝ (Fin (4 * k)) →L[ℝ] ExteriorSpace (4 * k)) →L[ℝ] ExteriorSpace (4 * k) :=
  -(∑ i : Fin (4 * k),
      (ContinuousLinearMap.apply ℝ (ExteriorSpace (4 * k))
          (fderiv ℝ (frameVecCoord P i) u (frameVecCoord P i u)) +
        ((2 : ℝ) • (frameConnEndo P i u).comp
          (ContinuousLinearMap.apply ℝ (ExteriorSpace (4 * k)) (frameVecCoord P i u))) -
        ∑ p : Fin (4 * k), frameConn P.frame i p i (P.chartFromV u) •
          ContinuousLinearMap.apply ℝ (ExteriorSpace (4 * k)) (frameVecCoord P p u)))

/-- Second-order coefficient map `L₂(u)` in the 2-jet formula for `frameHodgeLaplacian`. -/
def frameLapJet2 (P : NormalFramePatch hdim o) (u : EuclideanSpace ℝ (Fin (4 * k))) :
    (EuclideanSpace ℝ (Fin (4 * k)) →L[ℝ]
      EuclideanSpace ℝ (Fin (4 * k)) →L[ℝ] ExteriorSpace (4 * k)) →L[ℝ]
      ExteriorSpace (4 * k) :=
  -(∑ i : Fin (4 * k),
      (ContinuousLinearMap.apply ℝ (ExteriorSpace (4 * k)) (frameVecCoord P i u)).comp
        (ContinuousLinearMap.apply ℝ
          (EuclideanSpace ℝ (Fin (4 * k)) →L[ℝ] ExteriorSpace (4 * k)) (frameVecCoord P i u)))

@[simp]
theorem frameLapJet2_apply (P : NormalFramePatch hdim o) (u : EuclideanSpace ℝ (Fin (4 * k)))
    (B : EuclideanSpace ℝ (Fin (4 * k)) →L[ℝ]
      EuclideanSpace ℝ (Fin (4 * k)) →L[ℝ] ExteriorSpace (4 * k)) :
    frameLapJet2 P u B =
      -(∑ i : Fin (4 * k), B (frameVecCoord P i u) (frameVecCoord P i u)) := by
  simp [frameLapJet2]

/-- **2-jet continuous linear representation of `frameHodgeLaplacian`**: for any function `g` on
`EuclideanSpace ℝ (Fin (4 * k))` that is `C^2` at `u ∈ P.frameCoord`, `frameHodgeLaplacian P.frame
(g ∘ P.chartToV) (P.chartFromV u)` is given explicitly by `frameLapJet0`, `frameLapJet1`,
`frameLapJet2` applied to `(g u, fderiv ℝ g u, fderiv ℝ (fderiv ℝ g) u)`. -/
theorem frameHodgeLaplacian_eq_clm_jet (P : NormalFramePatch hdim o)
    {u : EuclideanSpace ℝ (Fin (4 * k))} (hu : u ∈ P.frameCoord)
    {g : EuclideanSpace ℝ (Fin (4 * k)) → ExteriorSpace (4 * k)} (hg : ContDiffAt ℝ 2 g u) :
    frameHodgeLaplacian P.frame (g ∘ P.chartToV) (P.chartFromV u) =
      frameLapJet0 P u (g u) + frameLapJet1 P u (fderiv ℝ g u) +
        frameLapJet2 P u (fderiv ℝ (fderiv ℝ g) u) := by
  let x := P.chartFromV u
  have hx : x ∈ P.frameSet := P.chartFromV_mem_frameSet hu
  have hux : P.chartToV x = u := P.chartToV_chartFromV_of_frameCoord hu
  have hU_nhds : P.frameSet ∈ 𝓝 x := P.isOpen_frameSet.mem_nhds hx
  have hchart_cont : ContinuousAt P.chartToV x :=
    (P.contMDiffOn_chartToV.contMDiffAt hU_nhds).continuousAt
  obtain ⟨W₀, hW₀_nhds, hW₀_cd⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨W, hW_sub, hW_open, huW⟩ := mem_nhds_iff.mp
    (Filter.inter_mem hW₀_nhds (P.isOpen_frameCoord.mem_nhds hu))
  have hW_cd : ContDiffOn ℝ 2 g W := hW₀_cd.mono (hW_sub.trans Set.inter_subset_left)
  let G : Fin (4 * k) → EuclideanSpace ℝ (Fin (4 * k)) → ExteriorSpace (4 * k) := fun j w ↦
    fderiv ℝ g w (frameVecCoord P j w) + frameConnEndo P j w (g w)
  have hG_ev : ∀ j : Fin (4 * k),
      frameExtCovDeriv P.frame j (g ∘ P.chartToV) =ᶠ[𝓝 x] G j ∘ P.chartToV := fun j ↦ by
    have hpre : P.chartToV ⁻¹' W ∈ 𝓝 x :=
      hchart_cont.preimage_mem_nhds (hW_open.mem_nhds (hux ▸ huW))
    filter_upwards [hU_nhds, hpre] with z hz hzW
    have hmd_ct : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k))) P.chartToV z :=
      (P.contMDiffOn_chartToV.contMDiffAt (P.isOpen_frameSet.mem_nhds hz)).mdifferentiableAt
        (by simp)
    have hdg : DifferentiableAt ℝ g (P.chartToV z) :=
      ((hW_cd.contDiffAt (hW_open.mem_nhds hzW)).differentiableAt (by norm_num))
    rw [frameExtCovDeriv_def, mvfderiv_comp_apply_of_differentiableAt hdg hmd_ct]
    simp only [G, Function.comp_apply, frameVecCoord_def, frameConnEndo_apply]
    rw [P.chartFromV_chartToV hz]
  have hG_fderiv : ∀ i j : Fin (4 * k),
      DifferentiableAt ℝ (G j) u ∧
      fderiv ℝ (G j) u (frameVecCoord P i u) =
        fderiv ℝ (fderiv ℝ g) u (frameVecCoord P i u) (frameVecCoord P j u) +
        fderiv ℝ g u (fderiv ℝ (frameVecCoord P j) u (frameVecCoord P i u)) +
        fderiv ℝ (frameConnEndo P j) u (frameVecCoord P i u) (g u) +
        frameConnEndo P j u (fderiv ℝ g u (frameVecCoord P i u)) := fun i j ↦ by
    have hdg : DifferentiableAt ℝ g u := hg.differentiableAt (by norm_num)
    have hddg : DifferentiableAt ℝ (fderiv ℝ g) u :=
      (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hdv : DifferentiableAt ℝ (frameVecCoord P j) u :=
      ((contDiffOn_frameVecCoord P j).contDiffAt
        (P.isOpen_frameCoord.mem_nhds hu)).differentiableAt (by simp)
    have hdA : DifferentiableAt ℝ (frameConnEndo P j) u :=
      ((contDiffOn_frameConnEndo P j).contDiffAt
        (P.isOpen_frameCoord.mem_nhds hu)).differentiableAt (by simp)
    have h1 := hddg.hasFDerivAt.clm_apply hdv.hasFDerivAt
    have h2 := hdA.hasFDerivAt.clm_apply hdg.hasFDerivAt
    have h12 := h1.add h2
    refine ⟨h12.differentiableAt, ?_⟩
    have hfd12 := h12.fderiv
    change fderiv ℝ (G j) u = _ at hfd12
    rw [hfd12]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    abel
  have hcov2 : ∀ i : Fin (4 * k),
      frameExtCovDeriv₂ P.frame i i (g ∘ P.chartToV) (P.chartFromV u) =
        fderiv ℝ (fderiv ℝ g) u (frameVecCoord P i u) (frameVecCoord P i u) +
        fderiv ℝ g u (fderiv ℝ (frameVecCoord P i) u (frameVecCoord P i u)) +
        (2 : ℝ) • frameConnEndo P i u (fderiv ℝ g u (frameVecCoord P i u)) -
        ∑ p : Fin (4 * k), frameConn P.frame i p i x • fderiv ℝ g u (frameVecCoord P p u) +
        fderiv ℝ (frameConnEndo P i) u (frameVecCoord P i u) (g u) +
        frameConnEndo P i u (frameConnEndo P i u (g u)) -
        ∑ p : Fin (4 * k), frameConn P.frame i p i x • frameConnEndo P p u (g u) := fun i ↦ by
    change frameExtCovDeriv₂ P.frame i i (g ∘ P.chartToV) x = _
    rw [frameExtCovDeriv₂_def, frameExtCovDeriv_congr P.frame i (hG_ev i), frameExtCovDeriv_def]
    have hmd_ct : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k))) P.chartToV x :=
      (P.contMDiffOn_chartToV.contMDiffAt hU_nhds).mdifferentiableAt (by simp)
    rw [mvfderiv_comp_apply_of_differentiableAt (hux ▸ (hG_fderiv i i).1) hmd_ct]
    have hv_eq : mvfderiv 𝓘(ℝ, E) P.chartToV x (P.frame i x) = frameVecCoord P i u := rfl
    rw [hux, hv_eq, (hG_fderiv i i).2]
    have hG_at : (G i ∘ P.chartToV) x =
        fderiv ℝ g u (frameVecCoord P i u) + frameConnEndo P i u (g u) := by
      simp [G, hux]
    rw [hG_at]
    have hso : soAction (fun p q ↦ frameConn P.frame i p q x)
        (fderiv ℝ g u (frameVecCoord P i u) + frameConnEndo P i u (g u)) =
        frameConnEndo P i u (fderiv ℝ g u (frameVecCoord P i u)) +
          frameConnEndo P i u (frameConnEndo P i u (g u)) := by
      change frameConnEndo P i u _ = _
      rw [map_add]
    rw [hso]
    have hsum_p : ∑ p : Fin (4 * k), frameConn P.frame i p i x •
          frameExtCovDeriv P.frame p (g ∘ P.chartToV) x =
        (∑ p : Fin (4 * k), frameConn P.frame i p i x • fderiv ℝ g u (frameVecCoord P p u)) +
          (∑ p : Fin (4 * k), frameConn P.frame i p i x • frameConnEndo P p u (g u)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [(hG_ev p).self_of_nhds, Function.comp_apply, hux, smul_add]
    rw [hsum_p, two_smul]
    abel
  rw [frameHodgeLaplacian_def, frameRoughLaplacian_def, Function.comp_apply, hux]
  simp_rw [hcov2]
  simp only [frameLapJet0, frameLapJet1, frameLapJet2_apply, add_apply, neg_apply, sub_apply,
    smul_apply, sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.apply_apply, LinearMap.coe_toContinuousLinearMap']
  simp only [Finset.sum_add_distrib, neg_add, sub_eq_add_neg, x]
  abel

/-- `frameHodgeLaplacian` at `P.chartFromV u` depends only on the 2-jet of `g` at `u`. -/
theorem frameHodgeLaplacian_eq_of_jet_eq (P : NormalFramePatch hdim o)
    {u : EuclideanSpace ℝ (Fin (4 * k))} (hu : u ∈ P.frameCoord)
    {g₁ g₂ : EuclideanSpace ℝ (Fin (4 * k)) → ExteriorSpace (4 * k)}
    (hg₁ : ContDiffAt ℝ 2 g₁ u) (hg₂ : ContDiffAt ℝ 2 g₂ u)
    (h0 : g₁ u = g₂ u) (h1 : fderiv ℝ g₁ u = fderiv ℝ g₂ u)
    (h2 : fderiv ℝ (fderiv ℝ g₁) u = fderiv ℝ (fderiv ℝ g₂) u) :
    frameHodgeLaplacian P.frame (g₁ ∘ P.chartToV) (P.chartFromV u) =
      frameHodgeLaplacian P.frame (g₂ ∘ P.chartToV) (P.chartFromV u) := by
  rw [frameHodgeLaplacian_eq_clm_jet P hu hg₁, frameHodgeLaplacian_eq_clm_jet P hu hg₂, h0, h1, h2]

/-- `frameHodgeLaplacian` at `P.chartFromV u` is continuous in the 2-jet of `g` at `u`. -/
theorem tendsto_frameHodgeLaplacian_of_tendsto_jet {ι : Type*} {l : Filter ι}
    (P : NormalFramePatch hdim o) {u : EuclideanSpace ℝ (Fin (4 * k))} (hu : u ∈ P.frameCoord)
    {g : ι → EuclideanSpace ℝ (Fin (4 * k)) → ExteriorSpace (4 * k)}
    {g₀ : EuclideanSpace ℝ (Fin (4 * k)) → ExteriorSpace (4 * k)}
    (hg : ∀ᶠ i in l, ContDiffAt ℝ 2 (g i) u) (hg₀ : ContDiffAt ℝ 2 g₀ u)
    (h0 : Tendsto (fun i ↦ g i u) l (𝓝 (g₀ u)))
    (h1 : Tendsto (fun i ↦ fderiv ℝ (g i) u) l (𝓝 (fderiv ℝ g₀ u)))
    (h2 : Tendsto (fun i ↦ fderiv ℝ (fderiv ℝ (g i)) u) l (𝓝 (fderiv ℝ (fderiv ℝ g₀) u))) :
    Tendsto (fun i ↦ frameHodgeLaplacian P.frame (g i ∘ P.chartToV) (P.chartFromV u)) l
      (𝓝 (frameHodgeLaplacian P.frame (g₀ ∘ P.chartToV) (P.chartFromV u))) := by
  rw [frameHodgeLaplacian_eq_clm_jet P hu hg₀]
  have hEv : (fun i ↦ frameHodgeLaplacian P.frame (g i ∘ P.chartToV) (P.chartFromV u)) =ᶠ[l]
      fun i ↦ frameLapJet0 P u (g i u) + frameLapJet1 P u (fderiv ℝ (g i) u) +
        frameLapJet2 P u (fderiv ℝ (fderiv ℝ (g i)) u) :=
    hg.mono fun i hi ↦ frameHodgeLaplacian_eq_clm_jet P hu hi
  rw [Filter.tendsto_congr' hEv]
  exact ((((frameLapJet0 P u).continuous.tendsto _).comp h0).add
    (((frameLapJet1 P u).continuous.tendsto _).comp h1)).add
    (((frameLapJet2 P u).continuous.tendsto _).comp h2)

/-- `frameHodgeLaplacian` commutes with Bochner integration whenever the 0, 1, 2-jets do. -/
theorem frameHodgeLaplacian_integral_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (P : NormalFramePatch hdim o) {u : EuclideanSpace ℝ (Fin (4 * k))} (hu : u ∈ P.frameCoord)
    {g : α → EuclideanSpace ℝ (Fin (4 * k)) → ExteriorSpace (4 * k)}
    (hG_cd : ContDiffAt ℝ 2 (fun w ↦ ∫ a, g a w ∂μ) u)
    (hg_cd : ∀ᵐ a ∂μ, ContDiffAt ℝ 2 (g a) u)
    (hint0 : Integrable (fun a ↦ g a u) μ)
    (hint1 : Integrable (fun a ↦ fderiv ℝ (g a) u) μ)
    (hint2 : Integrable (fun a ↦ fderiv ℝ (fderiv ℝ (g a)) u) μ)
    (hf1 : fderiv ℝ (fun w ↦ ∫ a, g a w ∂μ) u = ∫ a, fderiv ℝ (g a) u ∂μ)
    (hf2 : fderiv ℝ (fderiv ℝ (fun w ↦ ∫ a, g a w ∂μ)) u =
      ∫ a, fderiv ℝ (fderiv ℝ (g a)) u ∂μ) :
    frameHodgeLaplacian P.frame ((fun w ↦ ∫ a, g a w ∂μ) ∘ P.chartToV) (P.chartFromV u) =
      ∫ a, frameHodgeLaplacian P.frame (g a ∘ P.chartToV) (P.chartFromV u) ∂μ := by
  have hi0 : Integrable (fun a ↦ frameLapJet0 P u (g a u)) μ :=
    (frameLapJet0 P u).integrable_comp hint0
  have hi1 : Integrable (fun a ↦ frameLapJet1 P u (fderiv ℝ (g a) u)) μ :=
    (frameLapJet1 P u).integrable_comp hint1
  have hi2 : Integrable (fun a ↦ frameLapJet2 P u (fderiv ℝ (fderiv ℝ (g a)) u)) μ :=
    (frameLapJet2 P u).integrable_comp hint2
  have hsum01 : (∫ a, frameLapJet0 P u (g a u) ∂μ) +
      (∫ a, frameLapJet1 P u (fderiv ℝ (g a) u) ∂μ) =
      ∫ a, frameLapJet0 P u (g a u) + frameLapJet1 P u (fderiv ℝ (g a) u) ∂μ :=
    (integral_add hi0 hi1).symm
  have hsum012 : (∫ a, frameLapJet0 P u (g a u) + frameLapJet1 P u (fderiv ℝ (g a) u) ∂μ) +
      (∫ a, frameLapJet2 P u (fderiv ℝ (fderiv ℝ (g a)) u) ∂μ) =
      ∫ a, frameLapJet0 P u (g a u) + frameLapJet1 P u (fderiv ℝ (g a) u) +
        frameLapJet2 P u (fderiv ℝ (fderiv ℝ (g a)) u) ∂μ :=
    (integral_add (hi0.add hi1) hi2).symm
  rw [frameHodgeLaplacian_eq_clm_jet P hu hG_cd, hf1, hf2,
    ← (frameLapJet0 P u).integral_comp_comm hint0,
    ← (frameLapJet1 P u).integral_comp_comm hint1,
    ← (frameLapJet2 P u).integral_comp_comm hint2,
    hsum01, hsum012]
  refine integral_congr_ae (hg_cd.mono fun a ha ↦ ?_)
  exact (frameHodgeLaplacian_eq_clm_jet P hu ha).symm

end FrameLaplacianJet

end TauCeti

end
