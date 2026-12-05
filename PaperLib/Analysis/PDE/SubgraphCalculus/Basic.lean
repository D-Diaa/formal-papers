module

public import PaperLib.Analysis.PDE.LinearizedConvection
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Subgraph Domain Calculus, Boundary Traces, and Vertical Fubini Bridges

Foundational Euclidean coordinate embeddings, planar-vertical product equivalences, open and
closed subgraph domains, top/bottom boundary traces, outward normals, Bochner and interval-integral
Fubini bridges, and spatial/temporal surface-trace chain rules on `EuclideanSpace ℝ (Fin 2)` and
`EuclideanSpace ℝ (Fin 3)`.

## Main declarations

* Coordinates & embeddings: `SubgraphCalculus.embedPlanarVertical`, `SubgraphCalculus.projPlanar`,
  `SubgraphCalculus.planarVerticalEquiv`, `SubgraphCalculus.volume_preserving_planarVerticalEquiv`,
  `SubgraphCalculus.horizProjVec`, `SubgraphCalculus.horizGrad`.
* Subgraph domains & boundary traces: `SubgraphCalculus.subgraphSet`,
  `SubgraphCalculus.measurableSet_subgraphSet`, `SubgraphCalculus.isOpen_subgraphSet`,
  `SubgraphCalculus.subgraphClosedSet`, `SubgraphCalculus.isClosed_subgraphClosedSet`,
  `SubgraphCalculus.closure_subgraphSet_subset`, `surfaceEval`, `bottomEval`,
  `surfaceNormal`, `SubgraphCalculus.bottomNormal`, `surfaceFluxIntegrand`.
* Subgraph Fubini/Bochner bridges: `SubgraphCalculus.subgraphClosedSet_ae_eq_subgraphSet`,
  `SubgraphCalculus.integrableOn_subgraphSet_iff_planar_interval`,
  `SubgraphCalculus.setIntegral_subgraphSet_eq_integral_planar_interval`,
  `SubgraphCalculus.integrableOn_subgraphClosedSet_iff_planar_interval`,
  `SubgraphCalculus.setIntegral_subgraphClosedSet_eq_integral_planar_interval`.
* Surface-trace chain rules & regularity: `SubgraphCalculus.partialDeriv_surfaceEval`,
  `SubgraphCalculus.partialDeriv_bottomEval`, `SubgraphCalculus.hasDerivAt_time_surfaceEval`,
  `SubgraphCalculus.deriv_time_surfaceEval`, `SubgraphCalculus.contDiffOn_surfaceEval`,
  `SubgraphCalculus.contDiffOn_bottomEval`, `SubgraphCalculus.contDiffOn_surfaceNormal`,
  `SubgraphCalculus.contDiffOn_surfaceFluxIntegrand`.
* Witnesses: `SubgraphCalculus.saddleSurfaceWitness`,
  `SubgraphCalculus.surfaceNormal_saddleWitness`,
  `SubgraphCalculus.partialDeriv_surfaceEval_saddleWitness`,
  `SubgraphCalculus.deriv_time_surfaceEval_witness`,
  `SubgraphCalculus.setIntegral_parabolicSubgraph_witness`.
-/

@[expose] public section

noncomputable section

namespace SubgraphCalculus

open Filter InnerProductSpace MeasureTheory Metric PaperLib.Analysis.PDE Set TauCeti.PDE
  TopologicalSpace
open scoped ContDiff ENNReal RealInnerProductSpace Topology

/-! ### 1. Planar-Vertical Coordinates, Projections, and Volume Preservation -/

section Coordinates

/-- Embed a planar point `xy : EuclideanSpace ℝ (Fin 2)` and vertical coordinate `z : ℝ` as
`(xy₀, xy₁, z) : EuclideanSpace ℝ (Fin 3)`. -/
def embedPlanarVertical (xy : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm (Fin.snoc (WithLp.equiv 2 (Fin 2 → ℝ) xy) z)

theorem embedPlanarVertical_def (xy : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    embedPlanarVertical xy z =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm (Fin.snoc (WithLp.equiv 2 (Fin 2 → ℝ) xy) z) := rfl

theorem embedPlanarVertical_apply_castSucc (xy : EuclideanSpace ℝ (Fin 2)) (z : ℝ) (i : Fin 2) :
    embedPlanarVertical xy z i.castSucc = xy i := by simp [embedPlanarVertical_def]

@[simp, grind =] theorem embedPlanarVertical_apply_zero (xy : EuclideanSpace ℝ (Fin 2))
    (z : ℝ) : embedPlanarVertical xy z 0 = xy 0 := embedPlanarVertical_apply_castSucc xy z 0

@[simp, grind =] theorem embedPlanarVertical_apply_one (xy : EuclideanSpace ℝ (Fin 2))
    (z : ℝ) : embedPlanarVertical xy z 1 = xy 1 := embedPlanarVertical_apply_castSucc xy z 1

@[simp, grind =] theorem embedPlanarVertical_apply_two (xy : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    embedPlanarVertical xy z 2 = z :=
  Fin.snoc_last (α := fun _ ↦ ℝ) z (WithLp.equiv 2 (Fin 2 → ℝ) xy)

/-- Coordinate projection `p ↦ (p₀, p₁)` from `EuclideanSpace ℝ (Fin 3)` onto
`EuclideanSpace ℝ (Fin 2)`. -/
def projPlanar : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i : Fin 2 ↦ p i.castSucc)
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }

theorem projPlanar_def (p : EuclideanSpace ℝ (Fin 3)) :
    projPlanar p = (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i : Fin 2 ↦ p i.castSucc) := rfl

@[simp, grind =] theorem projPlanar_apply (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 2) :
    projPlanar p i = p i.castSucc := rfl

@[simp] theorem projPlanar_embedPlanarVertical (xy : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    projPlanar (embedPlanarVertical xy z) = xy := by
  ext i; simp [embedPlanarVertical_apply_castSucc]

@[simp] theorem embedPlanarVertical_projPlanar (p : EuclideanSpace ℝ (Fin 3)) :
    embedPlanarVertical (projPlanar p) (p 2) = p := by ext j; fin_cases j <;> simp

/-- Continuous linear equivalence `(xy, z) ≃ (xy₀, xy₁, z)` identifying
`EuclideanSpace ℝ (Fin 2) × ℝ` with `EuclideanSpace ℝ (Fin 3)`. -/
def planarVerticalEquiv : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q ↦ embedPlanarVertical q.1 q.2
      invFun := fun p ↦ (projPlanar p, p 2)
      map_add' := fun _ _ ↦ by ext j; fin_cases j <;> simp
      map_smul' := fun _ _ ↦ by ext j; fin_cases j <;> simp
      left_inv := fun _ ↦ by ext <;> simp
      right_inv := embedPlanarVertical_projPlanar }

@[simp, grind =]
theorem planarVerticalEquiv_apply (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    planarVerticalEquiv q = embedPlanarVertical q.1 q.2 := rfl

@[simp, grind =]
theorem planarVerticalEquiv_symm_apply (p : EuclideanSpace ℝ (Fin 3)) :
    planarVerticalEquiv.symm p = (projPlanar p, p 2) := rfl

/-- Joint `Cⁿ` smoothness of `(xy, z) ↦ embedPlanarVertical xy z`. -/
theorem contDiff_embedPlanarVertical {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ embedPlanarVertical q.1 q.2) :=
  planarVerticalEquiv.toContinuousLinearMap.contDiff

/-- Joint Fréchet differentiability of `(xy, z) ↦ embedPlanarVertical xy z` at `q`. -/
theorem hasFDerivAt_embedPlanarVertical (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ embedPlanarVertical p.1 p.2)
      planarVerticalEquiv.toContinuousLinearMap q :=
  planarVerticalEquiv.toContinuousLinearMap.hasFDerivAt

/-- Vertical derivative `d/dz (embedPlanarVertical xy z) = e₂`. -/
theorem hasDerivAt_embedPlanarVertical_vertical (xy : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ embedPlanarVertical xy t) (EuclideanSpace.single 2 (1 : ℝ)) z := by
  have hfun : (fun t : ℝ ↦ embedPlanarVertical xy t) =
      fun t ↦ embedPlanarVertical xy 0 + t • EuclideanSpace.single 2 (1 : ℝ) := by
    funext t; ext j; fin_cases j <;> simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single]
  rw [hfun]
  simpa only [one_smul] using
    ((hasDerivAt_id' z).smul_const (EuclideanSpace.single 2 (1 : ℝ))).const_add
      (embedPlanarVertical xy 0)

private def planarVerticalMeasurableEquiv :
    (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  (((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.prodCongr (MeasurableEquiv.refl ℝ)).trans
    MeasurableEquiv.prodComm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) (Fin.last 2)).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))

private lemma planarVerticalMeasurableEquiv_eq (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    planarVerticalMeasurableEquiv q = planarVerticalEquiv q := by
  ext j
  change ((Fin.last 2).insertNth (α := fun _ ↦ ℝ) q.2 (WithLp.equiv 2 (Fin 2 → ℝ) q.1)) j =
    (planarVerticalEquiv q) j
  fin_cases j
  · exact (Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) (Fin.last 2) _ _ 0).trans
      (embedPlanarVertical_apply_zero q.1 q.2).symm
  · exact (Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) (Fin.last 2) _ _ 1).trans
      (embedPlanarVertical_apply_one q.1 q.2).symm
  · exact (Fin.insertNth_apply_same (α := fun _ ↦ ℝ) (Fin.last 2) _ _).trans
      (embedPlanarVertical_apply_two q.1 q.2).symm

/-- The planar-vertical splitting `(xy, z) ↦ embedPlanarVertical xy z` preserves Lebesgue volume. -/
theorem volume_preserving_planarVerticalEquiv :
    MeasurePreserving planarVerticalEquiv volume volume := by
  have h1 : MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.prodCongr (MeasurableEquiv.refl ℝ))
      volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (PiLp.volume_preserving_ofLp (Fin 2)).prod (MeasurePreserving.id volume)
  have hswap : MeasurePreserving
      (⇑(MeasurableEquiv.prodComm : (Fin 2 → ℝ) × ℝ ≃ᵐ ℝ × (Fin 2 → ℝ))) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) (Fin.last 2)).symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) (Fin.last 2)).symm
  exact (((PiLp.volume_preserving_toLp (Fin 3)).comp h2).comp (hswap.comp h1)).congr
    planarVerticalEquiv.continuous.measurable (ae_of_all _ planarVerticalMeasurableEquiv_eq)

/-- Horizontal projection `v ↦ (v₀, v₁)` of a 3D vector field value. -/
def horizProjVec (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) := projPlanar v

theorem horizProjVec_def (v : EuclideanSpace ℝ (Fin 3)) : horizProjVec v = projPlanar v := rfl

@[simp, grind =]
theorem horizProjVec_apply (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 2) :
    horizProjVec v i = v i.castSucc := rfl

theorem horizProjVec_embedPlanarVertical (xy : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    horizProjVec (embedPlanarVertical xy z) = xy := projPlanar_embedPlanarVertical xy z

/-- Horizontal gradient `(∂₀ f, ∂₁ f)` of a 3D scalar function `f` at `p`. -/
def horizGrad (f : EuclideanSpace ℝ (Fin 3) → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i : Fin 2 ↦ partialDeriv i.castSucc f p)

theorem horizGrad_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    horizGrad f p =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i : Fin 2 ↦ partialDeriv i.castSucc f p) := rfl

@[simp, grind =]
theorem horizGrad_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (i : Fin 2) : horizGrad f p i = partialDeriv i.castSucc f p := rfl

theorem horizGrad_eq_projPlanar_spatialGrad (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : horizGrad f p = projPlanar (spatialGrad f p) := by
  ext i; simp [spatialGrad_apply]

theorem horizGrad_const (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    horizGrad (fun _ ↦ c) p = 0 := by ext i; simp

theorem horizGrad_congr_nhds {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (h : f =ᶠ[𝓝 p] g) : horizGrad f p = horizGrad g p := by
  ext i; exact partialDeriv_congr_nhds i.castSucc h

end Coordinates

/-! ### 2. Subgraph Domains, Boundary Traces, and Normals -/

section SubgraphDomains

/-- Open fluid subgraph domain `{p : EuclideanSpace ℝ (Fin 3) | -h < p 2 ∧ p 2 < η (projPlanar p)}`
bounded below by `z = -h` and above by `z = η(x, y)`. -/
def subgraphSet (h : ℝ) (η : EuclideanSpace ℝ (Fin 2) → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | -h < p 2 ∧ p 2 < η (projPlanar p)}

theorem subgraphSet_def (h : ℝ) (η : EuclideanSpace ℝ (Fin 2) → ℝ) :
    subgraphSet h η = {p | -h < p 2 ∧ p 2 < η (projPlanar p)} := rfl

@[simp, grind =]
theorem mem_subgraphSet_iff {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ subgraphSet h η ↔ -h < p 2 ∧ p 2 < η (projPlanar p) := Iff.rfl

private lemma measurable_projZ : Measurable (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable

private lemma continuous_projZ : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous

theorem measurableSet_subgraphSet {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : Measurable η) :
    MeasurableSet (subgraphSet h η) :=
  (measurableSet_lt measurable_const measurable_projZ).inter
    (measurableSet_lt measurable_projZ (hη.comp projPlanar.continuous.measurable))

theorem isOpen_subgraphSet {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : Continuous η) :
    IsOpen (subgraphSet h η) :=
  (isOpen_lt continuous_const continuous_projZ).inter
    (isOpen_lt continuous_projZ (hη.comp projPlanar.continuous))

/-- Closed subgraph domain `{p : EuclideanSpace ℝ (Fin 3) | -h ≤ p 2 ∧ p 2 ≤ η (projPlanar p)}`. -/
def subgraphClosedSet (h : ℝ) (η : EuclideanSpace ℝ (Fin 2) → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | -h ≤ p 2 ∧ p 2 ≤ η (projPlanar p)}

theorem subgraphClosedSet_def (h : ℝ) (η : EuclideanSpace ℝ (Fin 2) → ℝ) :
    subgraphClosedSet h η = {p | -h ≤ p 2 ∧ p 2 ≤ η (projPlanar p)} := rfl

@[simp, grind =]
theorem mem_subgraphClosedSet_iff {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ subgraphClosedSet h η ↔ -h ≤ p 2 ∧ p 2 ≤ η (projPlanar p) := Iff.rfl

theorem isClosed_subgraphClosedSet {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hη : Continuous η) : IsClosed (subgraphClosedSet h η) :=
  (isClosed_le continuous_const continuous_projZ).inter
    (isClosed_le continuous_projZ (hη.comp projPlanar.continuous))

theorem measurableSet_subgraphClosedSet {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hη : Measurable η) : MeasurableSet (subgraphClosedSet h η) :=
  (measurableSet_le measurable_const measurable_projZ).inter
    (measurableSet_le measurable_projZ (hη.comp projPlanar.continuous.measurable))

theorem subgraphSet_subset_subgraphClosedSet (h : ℝ) (η : EuclideanSpace ℝ (Fin 2) → ℝ) :
    subgraphSet h η ⊆ subgraphClosedSet h η := fun _ hp ↦ ⟨hp.1.le, hp.2.le⟩

theorem closure_subgraphSet_subset {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : Continuous η) :
    closure (subgraphSet h η) ⊆ subgraphClosedSet h η :=
  (isClosed_subgraphClosedSet hη).closure_subset_iff.mpr (subgraphSet_subset_subgraphClosedSet h η)

/-- Top free-surface trace `(xy) ↦ f (xy₀, xy₁, η xy)`. -/
def surfaceEval {α : Type*} (f : EuclideanSpace ℝ (Fin 3) → α)
    (η : EuclideanSpace ℝ (Fin 2) → ℝ) (xy : EuclideanSpace ℝ (Fin 2)) : α :=
  f (embedPlanarVertical xy (η xy))

theorem surfaceEval_def {α : Type*} (f : EuclideanSpace ℝ (Fin 3) → α)
    (η : EuclideanSpace ℝ (Fin 2) → ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    surfaceEval f η xy = f (embedPlanarVertical xy (η xy)) := rfl

@[simp, grind =] theorem surfaceEval_apply {α : Type*} (f : EuclideanSpace ℝ (Fin 3) → α)
    (η : EuclideanSpace ℝ (Fin 2) → ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    surfaceEval f η xy = f (embedPlanarVertical xy (η xy)) := rfl

/-- Flat bottom trace `(xy) ↦ f (xy₀, xy₁, -h)`. -/
def bottomEval {α : Type*} (f : EuclideanSpace ℝ (Fin 3) → α)
    (h : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) : α := f (embedPlanarVertical xy (-h))

theorem bottomEval_def {α : Type*} (f : EuclideanSpace ℝ (Fin 3) → α)
    (h : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    bottomEval f h xy = f (embedPlanarVertical xy (-h)) := rfl

@[simp, grind =] theorem bottomEval_apply {α : Type*} (f : EuclideanSpace ℝ (Fin 3) → α)
    (h : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    bottomEval f h xy = f (embedPlanarVertical xy (-h)) := rfl

/-- Unnormalized outward top-surface normal `(-∂₀ η, -∂₁ η, 1)` on `z = η(x, y)`. -/
def surfaceNormal (η : EuclideanSpace ℝ (Fin 2) → ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) := embedPlanarVertical (-spatialGrad η xy) 1

theorem surfaceNormal_def (η : EuclideanSpace ℝ (Fin 2) → ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    surfaceNormal η xy = embedPlanarVertical (-spatialGrad η xy) 1 := rfl

@[simp, grind =] theorem surfaceNormal_apply_zero (η : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xy : EuclideanSpace ℝ (Fin 2)) : surfaceNormal η xy 0 = -partialDeriv 0 η xy := by
  simp [surfaceNormal_def, spatialGrad_apply]

@[simp, grind =] theorem surfaceNormal_apply_one (η : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xy : EuclideanSpace ℝ (Fin 2)) : surfaceNormal η xy 1 = -partialDeriv 1 η xy := by
  simp [surfaceNormal_def, spatialGrad_apply]

@[simp, grind =] theorem surfaceNormal_apply_two (η : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xy : EuclideanSpace ℝ (Fin 2)) : surfaceNormal η xy 2 = 1 :=
  embedPlanarVertical_apply_two (-spatialGrad η xy) 1

/-- Outward unit normal `(0, 0, -1)` along the flat bottom boundary `z = -h`. -/
def bottomNormal : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (-1)

theorem bottomNormal_def :
    bottomNormal = EuclideanSpace.single (2 : Fin 3) (-1 : ℝ) := rfl

@[simp, grind =] theorem bottomNormal_apply_zero : bottomNormal 0 = 0 := by
  simp [bottomNormal_def, EuclideanSpace.single]

@[simp, grind =] theorem bottomNormal_apply_one : bottomNormal 1 = 0 := by
  simp [bottomNormal_def, EuclideanSpace.single]

@[simp, grind =] theorem bottomNormal_apply_two : bottomNormal 2 = -1 := by
  simp [bottomNormal_def, EuclideanSpace.single]

@[simp, grind =] theorem inner_bottomNormal_eq (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, bottomNormal⟫_ℝ = -v 2 := by
  rw [bottomNormal_def, EuclideanSpace.inner_single_right]; simp

theorem bottomNormal_inner_eq (v : EuclideanSpace ℝ (Fin 3)) : ⟪bottomNormal, v⟫_ℝ = -v 2 := by
  rw [real_inner_comm, inner_bottomNormal_eq]

/-- Top-surface flux integrand `⟪surfaceEval F η xy, surfaceNormal η xy⟫_ℝ`. -/
def surfaceFluxIntegrand (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (η : EuclideanSpace ℝ (Fin 2) → ℝ) (xy : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪surfaceEval F η xy, surfaceNormal η xy⟫_ℝ

theorem surfaceFluxIntegrand_def (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (η : EuclideanSpace ℝ (Fin 2) → ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    surfaceFluxIntegrand F η xy = ⟪surfaceEval F η xy, surfaceNormal η xy⟫_ℝ := rfl

@[simp, grind =] theorem surfaceFluxIntegrand_eq
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (η : EuclideanSpace ℝ (Fin 2) → ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    surfaceFluxIntegrand F η xy =
      F (embedPlanarVertical xy (η xy)) 2 -
        F (embedPlanarVertical xy (η xy)) 0 * partialDeriv 0 η xy -
        F (embedPlanarVertical xy (η xy)) 1 * partialDeriv 1 η xy := by
  rw [surfaceFluxIntegrand_def, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_three, surfaceEval_apply,
    surfaceNormal_apply_zero, surfaceNormal_apply_one, surfaceNormal_apply_two]
  ring

theorem surfaceFluxIntegrand_eq_surfaceEval
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (η : EuclideanSpace ℝ (Fin 2) → ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    surfaceFluxIntegrand F η xy =
      surfaceEval F η xy 2 -
        surfaceEval F η xy 0 * partialDeriv 0 η xy -
        surfaceEval F η xy 1 * partialDeriv 1 η xy := by simp [surfaceFluxIntegrand_eq]

theorem surfaceFluxIntegrand_eq_sub_inner
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (η : EuclideanSpace ℝ (Fin 2) → ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    surfaceFluxIntegrand F η xy =
      surfaceEval F η xy 2 - ⟪horizProjVec (surfaceEval F η xy), spatialGrad η xy⟫_ℝ := by
  rw [surfaceFluxIntegrand_eq_surfaceEval, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, horizProjVec_apply, spatialGrad_apply]
  change surfaceEval F η xy 2 - surfaceEval F η xy 0 * partialDeriv 0 η xy -
      surfaceEval F η xy 1 * partialDeriv 1 η xy =
    surfaceEval F η xy 2 - (partialDeriv 0 η xy * surfaceEval F η xy 0 +
      partialDeriv 1 η xy * surfaceEval F η xy 1)
  ring

end SubgraphDomains

/-! ### 3. Subgraph Fubini and Bochner/Interval-Integral Bridges -/

section SubgraphIntegrals

private lemma preimage_planarVerticalEquiv_subgraphSet (h : ℝ) (η : EuclideanSpace ℝ (Fin 2) → ℝ) :
    planarVerticalEquiv ⁻¹' subgraphSet h η =
      {q : EuclideanSpace ℝ (Fin 2) × ℝ | q.2 ∈ Set.Ioo (-h) (η q.1)} := by ext q; simp

private lemma volume_graph_eq_zero {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : Measurable g) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2) × ℝ))
      {q : EuclideanSpace ℝ (Fin 2) × ℝ | q.2 = g q.1} = 0 := by
  have hS : MeasurableSet {q : EuclideanSpace ℝ (Fin 2) × ℝ | q.2 = g q.1} := by
    rw [show {q : EuclideanSpace ℝ (Fin 2) × ℝ | q.2 = g q.1} =
        (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ q.2 - g q.1) ⁻¹' {0} by ext q; simp [sub_eq_zero]]
    exact (measurableSet_singleton (0 : ℝ)).preimage (measurable_snd.sub (hg.comp measurable_fst))
  rw [Measure.volume_eq_prod, Measure.prod_apply hS]
  have hzero : ∀ xy : EuclideanSpace ℝ (Fin 2),
      (volume : Measure ℝ) (Prod.mk xy ⁻¹' {q | q.2 = g q.1}) = 0 := fun xy ↦ by
    rw [show Prod.mk xy ⁻¹' {q : EuclideanSpace ℝ (Fin 2) × ℝ | q.2 = g q.1} = {g xy} by
      ext z; simp, measure_singleton]
  simp only [hzero, lintegral_zero]

private lemma volume_const_slice_eq_zero (c : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2) × ℝ))
      {q : EuclideanSpace ℝ (Fin 2) × ℝ | q.2 = c} = 0 := volume_graph_eq_zero measurable_const

private lemma preimage_subgraphSet_ae_eq_Ioc_prod {h : ℝ}
    {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : Measurable η) :
    {q : EuclideanSpace ℝ (Fin 2) × ℝ | q.2 ∈ Set.Ioo (-h) (η q.1)} =ᵐ[volume]
      {q : EuclideanSpace ℝ (Fin 2) × ℝ | q.2 ∈ Set.Ioc (-h) (η q.1)} := by
  have hsub : {q : EuclideanSpace ℝ (Fin 2) × ℝ | q.2 ∈ Set.Ioo (-h) (η q.1)} ⊆
      {q : EuclideanSpace ℝ (Fin 2) × ℝ | q.2 ∈ Set.Ioc (-h) (η q.1)} :=
    fun _ hq ↦ ⟨hq.1, hq.2.le⟩
  have hdiff : {q : EuclideanSpace ℝ (Fin 2) × ℝ | q.2 ∈ Set.Ioc (-h) (η q.1)} \
      {q : EuclideanSpace ℝ (Fin 2) × ℝ | q.2 ∈ Set.Ioo (-h) (η q.1)} ⊆
      {q : EuclideanSpace ℝ (Fin 2) × ℝ | q.2 = η q.1} := by
    rintro q ⟨hq_ioc, hq_not⟩
    change q.2 ∈ Set.Ioc (-h) (η q.1) at hq_ioc
    change ¬(q.2 ∈ Set.Ioo (-h) (η q.1)) at hq_not
    rw [Set.mem_Ioc] at hq_ioc; rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hq_not
    rcases hq_not with hle | hge
    · exfalso; linarith [hq_ioc.1]
    · exact le_antisymm hq_ioc.2 hge
  exact ae_eq_set.mpr
    ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty],
      measure_mono_null hdiff (volume_graph_eq_zero hη)⟩

/-- The closed subgraph `subgraphClosedSet h η` equals the open subgraph `subgraphSet h η`
almost everywhere with respect to 3D Lebesgue measure when `η` is measurable. -/
theorem subgraphClosedSet_ae_eq_subgraphSet {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hη : Measurable η) : subgraphClosedSet h η =ᵐ[volume] subgraphSet h η := by
  have hsub := subgraphSet_subset_subgraphClosedSet h η
  have hdiff_pre : planarVerticalEquiv ⁻¹' (subgraphClosedSet h η \ subgraphSet h η) ⊆
      {q : EuclideanSpace ℝ (Fin 2) × ℝ | q.2 = -h} ∪
        {q : EuclideanSpace ℝ (Fin 2) × ℝ | q.2 = η q.1} := by
    rintro q ⟨hq_cl, hq_op⟩
    simp only [mem_subgraphClosedSet_iff, planarVerticalEquiv_apply,
      embedPlanarVertical_apply_two, projPlanar_embedPlanarVertical, mem_subgraphSet_iff,
      not_and_or, not_lt] at hq_cl hq_op
    rcases hq_op with hle | hge
    · left; exact le_antisymm hle hq_cl.1
    · right; exact le_antisymm hq_cl.2 hge
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (subgraphClosedSet h η \ subgraphSet h η) = 0 := by
    rw [← volume_preserving_planarVerticalEquiv.measure_preimage
      ((measurableSet_subgraphClosedSet hη).diff (measurableSet_subgraphSet hη)).nullMeasurableSet]
    exact measure_mono_null hdiff_pre
      (measure_union_null (volume_const_slice_eq_zero (-h)) (volume_graph_eq_zero hη))
  exact ae_eq_set.mpr ⟨hvol, by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]⟩

/-- Integrability on `subgraphClosedSet h η` is equivalent to integrability on `subgraphSet h η`
whenever `η` is measurable. -/
theorem integrableOn_subgraphClosedSet_iff_subgraphSet {E : Type*} [NormedAddCommGroup E]
    {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : Measurable η)
    {f : EuclideanSpace ℝ (Fin 3) → E} :
    IntegrableOn f (subgraphClosedSet h η) volume ↔ IntegrableOn f (subgraphSet h η) volume :=
  integrableOn_congr_set_ae (subgraphClosedSet_ae_eq_subgraphSet hη)

/-- Set integrals over `subgraphClosedSet h η` and `subgraphSet h η` coincide whenever `η` is
measurable. -/
theorem setIntegral_subgraphClosedSet_eq_setIntegral_subgraphSet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : Measurable η)
    (f : EuclideanSpace ℝ (Fin 3) → E) :
    ∫ p in subgraphClosedSet h η, f p = ∫ p in subgraphSet h η, f p :=
  setIntegral_congr_set (subgraphClosedSet_ae_eq_subgraphSet hη)

private lemma indicator_Ioo_ae_eq_Ioc {E : Type*} [NormedAddCommGroup E]
    {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : Measurable η)
    (f : EuclideanSpace ℝ (Fin 3) → E) :
    (planarVerticalEquiv ⁻¹' subgraphSet h η).indicator
        (fun q ↦ f (embedPlanarVertical q.1 q.2)) =ᵐ[volume]
      fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        (Set.Ioc (-h) (η q.1)).indicator (fun z ↦ f (embedPlanarVertical q.1 z)) q.2 := by
  classical
  have heq_set : (planarVerticalEquiv ⁻¹' subgraphSet h η) =ᵐ[volume]
      {q : EuclideanSpace ℝ (Fin 2) × ℝ | q.2 ∈ Set.Ioc (-h) (η q.1)} := by
    rw [preimage_planarVerticalEquiv_subgraphSet]; exact preimage_subgraphSet_ae_eq_Ioc_prod hη
  filter_upwards [heq_set] with q hq
  change (if q ∈ planarVerticalEquiv ⁻¹' subgraphSet h η then
      f (embedPlanarVertical q.1 q.2) else 0) =
    (Set.Ioc (-h) (η q.1)).indicator (fun z ↦ f (embedPlanarVertical q.1 z)) q.2
  by_cases hp : q.2 ∈ Set.Ioc (-h) (η q.1)
  · simp [hq.mpr hp, hp]
  · simp [show q ∉ planarVerticalEquiv ⁻¹' subgraphSet h η from fun h1 ↦ hp (hq.mp h1), hp]

/-- Equivalence between `IntegrableOn f (subgraphSet h η) volume` and joint product integrability
of the vertical interval indicator `q ↦ (Set.Ioc (-h) (η q.1)).indicator ... q.2` on
`EuclideanSpace ℝ (Fin 2) × ℝ`. -/
theorem integrableOn_subgraphSet_iff_planar_interval {E : Type*} [NormedAddCommGroup E]
    {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : Measurable η)
    {f : EuclideanSpace ℝ (Fin 3) → E} :
    IntegrableOn f (subgraphSet h η) volume ↔
      Integrable (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        (Set.Ioc (-h) (η q.1)).indicator (fun z ↦ f (embedPlanarVertical q.1 z)) q.2) volume := by
  have hpre := volume_preserving_planarVerticalEquiv.integrableOn_comp_preimage
    planarVerticalEquiv.toHomeomorph.measurableEmbedding (f := f) (s := subgraphSet h η)
  have hmeas_pre : MeasurableSet (planarVerticalEquiv ⁻¹' subgraphSet h η) :=
    (measurableSet_subgraphSet hη).preimage planarVerticalEquiv.continuous.measurable
  rw [← hpre, ← integrable_indicator_iff hmeas_pre]
  exact integrable_congr (indicator_Ioo_ae_eq_Ioc hη f)

/-- Equivalence between `IntegrableOn f (subgraphClosedSet h η) volume` and joint product
integrability of the vertical interval indicator on `EuclideanSpace ℝ (Fin 2) × ℝ`. -/
theorem integrableOn_subgraphClosedSet_iff_planar_interval {E : Type*} [NormedAddCommGroup E]
    {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : Measurable η)
    {f : EuclideanSpace ℝ (Fin 3) → E} :
    IntegrableOn f (subgraphClosedSet h η) volume ↔
      Integrable (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        (Set.Ioc (-h) (η q.1)).indicator (fun z ↦ f (embedPlanarVertical q.1 z)) q.2) volume :=
  (integrableOn_subgraphClosedSet_iff_subgraphSet hη).trans
    (integrableOn_subgraphSet_iff_planar_interval hη)

private lemma integrable_planar_interval_indicator_prod {E : Type*} [NormedAddCommGroup E]
    {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : Measurable η)
    {f : EuclideanSpace ℝ (Fin 3) → E} (hf : IntegrableOn f (subgraphSet h η) volume) :
    Integrable (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      (Set.Ioc (-h) (η q.1)).indicator (fun z ↦ f (embedPlanarVertical q.1 z)) q.2)
      (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]; exact (integrableOn_subgraphSet_iff_planar_interval hη).mp hf

/-- **Subgraph Fubini/Bochner integral bridge (open subgraph).** When `η` is measurable,
`-h ≤ η xy` for all `xy`, and `f` is integrable on `subgraphSet h η`, the 3D set integral over
`subgraphSet h η` equals the iterated planar Bochner integral of the vertical interval integral. -/
theorem setIntegral_subgraphSet_eq_integral_planar_interval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : Measurable η)
    (hη_ge : ∀ xy : EuclideanSpace ℝ (Fin 2), -h ≤ η xy)
    {f : EuclideanSpace ℝ (Fin 3) → E} (hf : IntegrableOn f (subgraphSet h η) volume) :
    ∫ p in subgraphSet h η, f p =
      ∫ xy : EuclideanSpace ℝ (Fin 2), ∫ z in (-h)..(η xy), f (embedPlanarVertical xy z) := by
  have hmeas_pre : MeasurableSet (planarVerticalEquiv ⁻¹' subgraphSet h η) :=
    (measurableSet_subgraphSet hη).preimage planarVerticalEquiv.continuous.measurable
  have hpre := volume_preserving_planarVerticalEquiv.setIntegral_preimage_emb
    planarVerticalEquiv.toHomeomorph.measurableEmbedding f (subgraphSet h η)
  have hf_prod := integrable_planar_interval_indicator_prod hη hf
  rw [← hpre]
  change ∫ q in planarVerticalEquiv ⁻¹' subgraphSet h η, f (embedPlanarVertical q.1 q.2) = _
  rw [← integral_indicator hmeas_pre, integral_congr_ae (indicator_Ioo_ae_eq_Ioc hη f)]
  conv_lhs => rw [Measure.volume_eq_prod, integral_prod _ hf_prod]
  refine integral_congr_ae (ae_of_all _ fun xy ↦ ?_)
  dsimp only
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (hη_ge xy)]

/-- **Subgraph Fubini/Bochner integral bridge (closed subgraph).** Identical iterated integral
representation over `subgraphClosedSet h η`, since `z = -h` and `z = η xy` have vertical measure
zero. -/
theorem setIntegral_subgraphClosedSet_eq_integral_planar_interval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : Measurable η)
    (hη_ge : ∀ xy : EuclideanSpace ℝ (Fin 2), -h ≤ η xy)
    {f : EuclideanSpace ℝ (Fin 3) → E} (hf : IntegrableOn f (subgraphClosedSet h η) volume) :
    ∫ p in subgraphClosedSet h η, f p =
      ∫ xy : EuclideanSpace ℝ (Fin 2), ∫ z in (-h)..(η xy), f (embedPlanarVertical xy z) := by
  rw [setIntegral_subgraphClosedSet_eq_setIntegral_subgraphSet hη]
  exact setIntegral_subgraphSet_eq_integral_planar_interval hη hη_ge
    ((integrableOn_subgraphClosedSet_iff_subgraphSet hη).mp hf)

/-- Iterated planar integrability of vertical interval integrals induced by subgraph
integrability. -/
theorem integrable_planar_intervalIntegral_of_integrableOn_subgraphSet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : Measurable η)
    (hη_ge : ∀ xy : EuclideanSpace ℝ (Fin 2), -h ≤ η xy)
    {f : EuclideanSpace ℝ (Fin 3) → E} (hf : IntegrableOn f (subgraphSet h η) volume) :
    Integrable (fun xy : EuclideanSpace ℝ (Fin 2) ↦
      ∫ z in (-h)..(η xy), f (embedPlanarVertical xy z)) volume := by
  refine (integrable_planar_interval_indicator_prod hη hf).integral_prod_left.congr
    (ae_of_all _ fun xy ↦ ?_)
  dsimp only
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (hη_ge xy)]

/-- Almost-everywhere vertical `IntervalIntegrable` on `(-h)..(η xy)` induced by subgraph
integrability. -/
theorem ae_intervalIntegrable_of_integrableOn_subgraphSet
    {E : Type*} [NormedAddCommGroup E]
    {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : Measurable η)
    (hη_ge : ∀ xy : EuclideanSpace ℝ (Fin 2), -h ≤ η xy)
    {f : EuclideanSpace ℝ (Fin 3) → E} (hf : IntegrableOn f (subgraphSet h η) volume) :
    ∀ᵐ xy : EuclideanSpace ℝ (Fin 2) ∂volume,
      IntervalIntegrable (fun z ↦ f (embedPlanarVertical xy z)) volume (-h) (η xy) := by
  filter_upwards [(integrable_planar_interval_indicator_prod hη hf).prod_right_ae] with xy hxy
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hη_ge xy)]
  exact (integrable_indicator_iff measurableSet_Ioc).mp hxy

end SubgraphIntegrals

/-! ### 4. Surface-Trace Chain Rules and Regularity -/

section ChainRulesAndRegularity

private lemma embedPlanarVertical_single_add (i : Fin 2) (c : ℝ) :
    embedPlanarVertical (EuclideanSpace.single i (1 : ℝ)) c =
      EuclideanSpace.single i.castSucc (1 : ℝ) +
        c • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single]

/-- Spatial partial derivative chain rule on the surface trace `surfaceEval f η` for Banach-space
valued fields `f`. -/
theorem partialDeriv_surfaceEval_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin 3) → F} {η : EuclideanSpace ℝ (Fin 2) → ℝ}
    {xy : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (embedPlanarVertical xy (η xy)))
    (hη : DifferentiableAt ℝ η xy) (i : Fin 2) :
    partialDeriv i (surfaceEval f η) xy =
      partialDeriv i.castSucc f (embedPlanarVertical xy (η xy)) +
        partialDeriv i η xy • partialDeriv 2 f (embedPlanarVertical xy (η xy)) := by
  have hid : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) xy := hasFDerivAt_id xy
  have hΦ : HasFDerivAt (fun w ↦ embedPlanarVertical w (η w))
      (planarVerticalEquiv.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod (fderiv ℝ η xy))) xy :=
    ((hasFDerivAt_embedPlanarVertical (xy, η xy)).comp xy (hid.prodMk hη.hasFDerivAt) :
      HasFDerivAt ((fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ embedPlanarVertical p.1 p.2) ∘
        fun w ↦ (w, η w)) _ xy)
  have hcomp : HasFDerivAt (surfaceEval f η)
      ((fderiv ℝ f (embedPlanarVertical xy (η xy))).comp
        (planarVerticalEquiv.toContinuousLinearMap.comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod (fderiv ℝ η xy)))) xy :=
    hf.hasFDerivAt.comp xy hΦ
  rw [partialDeriv_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]
  change (fderiv ℝ f (embedPlanarVertical xy (η xy)))
      (embedPlanarVertical (EuclideanSpace.single i 1)
        (fderiv ℝ η xy (EuclideanSpace.single i 1))) = _
  rw [← partialDeriv_apply i η xy, embedPlanarVertical_single_add, map_add, map_smul]; rfl

/-- **Spatial partial derivative chain rule on `surfaceEval f η`:** for `i : Fin 2`,
`∂_i (f(·, η(·))) = ∂_i f(·, η(·)) + ∂_z f(·, η(·)) * ∂_i η`. -/
theorem partialDeriv_surfaceEval
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ}
    {xy : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (embedPlanarVertical xy (η xy)))
    (hη : DifferentiableAt ℝ η xy) (i : Fin 2) :
    partialDeriv i (surfaceEval f η) xy =
      partialDeriv i.castSucc f (embedPlanarVertical xy (η xy)) +
        partialDeriv 2 f (embedPlanarVertical xy (η xy)) * partialDeriv i η xy := by
  rw [partialDeriv_surfaceEval_smul hf hη i, smul_eq_mul, mul_comm]

/-- Spatial partial derivative on the flat bottom trace `bottomEval f h` for Banach-space valued
fields `f`. -/
theorem partialDeriv_bottomEval_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin 3) → F} {h : ℝ} {xy : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (embedPlanarVertical xy (-h))) (i : Fin 2) :
    partialDeriv i (bottomEval f h) xy =
      partialDeriv i.castSucc f (embedPlanarVertical xy (-h)) := by
  change partialDeriv i (surfaceEval f (fun _ ↦ -h)) xy = _
  simpa only [partialDeriv_const, zero_smul, add_zero] using
    partialDeriv_surfaceEval_smul (f := f) (η := fun _ ↦ -h) hf (differentiableAt_const (-h)) i

/-- Spatial partial derivative on the flat bottom trace `bottomEval f h`:
`∂_i (f(·, -h)) = ∂_i f(·, -h)`. -/
theorem partialDeriv_bottomEval
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} {h : ℝ} {xy : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f (embedPlanarVertical xy (-h))) (i : Fin 2) :
    partialDeriv i (bottomEval f h) xy =
      partialDeriv i.castSucc f (embedPlanarVertical xy (-h)) :=
  partialDeriv_bottomEval_smul hf i

/-- `HasDerivAt` temporal chain rule along a moving free surface `z = η(τ, xy)`. -/
theorem hasDerivAt_time_surfaceEval
    {f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {η : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {xy : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (t, embedPlanarVertical xy (η t xy)))
    (hη : DifferentiableAt ℝ (fun τ ↦ η τ xy) t) :
    HasDerivAt (fun τ ↦ f τ (embedPlanarVertical xy (η τ xy)))
      (deriv (fun τ ↦ f τ (embedPlanarVertical xy (η t xy))) t +
        partialDeriv 2 (f t) (embedPlanarVertical xy (η t xy)) * deriv (fun τ ↦ η τ xy) t) t := by
  let p₀ : EuclideanSpace ℝ (Fin 3) := embedPlanarVertical xy (η t xy)
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (1 : ℝ)
  let c : ℝ := deriv (fun τ ↦ η τ xy) t
  have hcurve : HasDerivAt (fun τ ↦ embedPlanarVertical xy (η τ xy)) (c • e₂) t := by
    simpa only [Function.comp_def] using
      (hasDerivAt_embedPlanarVertical_vertical xy (η t xy)).scomp t hη.hasDerivAt
  have hpair := (hasDerivAt_id' t).prodMk hcurve
  have hcomp : HasDerivAt (fun τ ↦ f τ (embedPlanarVertical xy (η τ xy)))
      (fderiv ℝ (Function.uncurry f) (t, p₀) (1, c • e₂)) t :=
    (hf.hasFDerivAt.comp_hasDerivAt t hpair :
      HasDerivAt ((Function.uncurry f) ∘ fun τ ↦ (τ, embedPlanarVertical xy (η τ xy))) _ t)
  have hslice_t : HasDerivAt (fun τ ↦ f τ p₀) (fderiv ℝ (Function.uncurry f) (t, p₀) (1, 0)) t :=
    (hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t p₀)) :
      HasDerivAt ((Function.uncurry f) ∘ fun τ ↦ (τ, p₀)) _ t)
  have hslice_z : HasFDerivAt (f t)
      ((fderiv ℝ (Function.uncurry f) (t, p₀)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)))) p₀ :=
    (hf.hasFDerivAt.comp p₀ ((hasFDerivAt_const t p₀).prodMk (hasFDerivAt_id p₀)) :
      HasFDerivAt (Function.uncurry f ∘ Prod.mk t) _ p₀)
  have hlin : fderiv ℝ (Function.uncurry f) (t, p₀) (1, c • e₂) =
      fderiv ℝ (Function.uncurry f) (t, p₀) (1, 0) +
        c * fderiv ℝ (Function.uncurry f) (t, p₀) (0, e₂) := by
    rw [show ((1 : ℝ), c • e₂) = ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) +
        c • ((0 : ℝ), e₂) by ext <;> simp, map_add, map_smul, smul_eq_mul]
  have hp2 : partialDeriv 2 (f t) p₀ = fderiv ℝ (Function.uncurry f) (t, p₀) (0, e₂) := by
    rw [partialDeriv_apply, hslice_z.fderiv]; rfl
  rw [hlin, ← hslice_t.deriv, ← hp2, mul_comm c] at hcomp; exact hcomp

/-- **Temporal derivative chain rule on `surfaceEval`:**
`d/dt [f(t, xy, η(t, xy))] = ∂_t f(t, xy, η(t, xy)) + ∂_z f(t, xy, η(t, xy)) * ∂_t η(t, xy)`. -/
theorem deriv_time_surfaceEval
    {f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {η : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {xy : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (t, embedPlanarVertical xy (η t xy)))
    (hη : DifferentiableAt ℝ (fun τ ↦ η τ xy) t) :
    deriv (fun τ ↦ f τ (embedPlanarVertical xy (η τ xy))) t =
      deriv (fun τ ↦ f τ (embedPlanarVertical xy (η t xy))) t +
        partialDeriv 2 (f t) (embedPlanarVertical xy (η t xy)) * deriv (fun τ ↦ η τ xy) t :=
  (hasDerivAt_time_surfaceEval hf hη).deriv

/-- `ContDiffOn` composition regularity for `surfaceEval f η`. -/
theorem contDiffOn_surfaceEval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin 3) → F} {η : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 3))} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hf : ContDiffOn ℝ n f U) (hη : ContDiffOn ℝ n η Ω)
    (hmaps : Set.MapsTo (fun xy ↦ embedPlanarVertical xy (η xy)) Ω U) :
    ContDiffOn ℝ n (surfaceEval f η) Ω :=
  hf.comp ((contDiff_embedPlanarVertical.contDiffOn).comp (contDiffOn_id.prodMk hη)
    (Set.mapsTo_univ _ _)) hmaps

/-- `ContDiffOn` composition regularity for `bottomEval f h`. -/
theorem contDiffOn_bottomEval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin 3) → F} {h : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 3))} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hf : ContDiffOn ℝ n f U) (hmaps : Set.MapsTo (fun xy ↦ embedPlanarVertical xy (-h)) Ω U) :
    ContDiffOn ℝ n (bottomEval f h) Ω := contDiffOn_surfaceEval hf contDiffOn_const hmaps

/-- `ContDiffAt` composition regularity for `surfaceEval f η`. -/
theorem contDiffAt_surfaceEval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin 3) → F} {η : EuclideanSpace ℝ (Fin 2) → ℝ}
    {xy : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ n f (embedPlanarVertical xy (η xy))) (hη : ContDiffAt ℝ n η xy) :
    ContDiffAt ℝ n (surfaceEval f η) xy :=
  hf.comp xy (contDiff_embedPlanarVertical.contDiffAt.comp xy (contDiffAt_id.prodMk hη))

/-- `ContDiffAt` composition regularity for `bottomEval f h`. -/
theorem contDiffAt_bottomEval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin 3) → F} {h : ℝ} {xy : EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiffAt ℝ n f (embedPlanarVertical xy (-h))) :
    ContDiffAt ℝ n (bottomEval f h) xy := contDiffAt_surfaceEval hf contDiffAt_const

/-- `ContDiff` global composition regularity for `surfaceEval f η`. -/
theorem contDiff_surfaceEval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin 3) → F} {η : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ n f) (hη : ContDiff ℝ n η) : ContDiff ℝ n (surfaceEval f η) :=
  hf.comp (contDiff_embedPlanarVertical.comp (contDiff_id.prodMk hη))

/-- `ContDiff` global composition regularity for `bottomEval f h`. -/
theorem contDiff_bottomEval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin 3) → F} {h : ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (bottomEval f h) := contDiff_surfaceEval hf contDiff_const

/-- `ContinuousOn` composition regularity for `surfaceEval f η`. -/
theorem continuousOn_surfaceEval {F : Type*} [TopologicalSpace F]
    {f : EuclideanSpace ℝ (Fin 3) → F} {η : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 3))} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hf : ContinuousOn f U) (hη : ContinuousOn η Ω)
    (hmaps : Set.MapsTo (fun xy ↦ embedPlanarVertical xy (η xy)) Ω U) :
    ContinuousOn (surfaceEval f η) Ω :=
  hf.comp (planarVerticalEquiv.continuous.continuousOn.comp (continuousOn_id.prodMk hη)
    (Set.mapsTo_univ _ _)) hmaps

/-- `ContinuousOn` composition regularity for `bottomEval f h`. -/
theorem continuousOn_bottomEval {F : Type*} [TopologicalSpace F]
    {f : EuclideanSpace ℝ (Fin 3) → F} {h : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 3))} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hf : ContinuousOn f U) (hmaps : Set.MapsTo (fun xy ↦ embedPlanarVertical xy (-h)) Ω U) :
    ContinuousOn (bottomEval f h) Ω := continuousOn_surfaceEval hf continuousOn_const hmaps

/-- `ContDiffOn` regularity for the unnormalized outward normal `surfaceNormal η` on an open
planar set `Ω`, lowering smoothness order by one (`m + 1 ≤ n`). -/
theorem contDiffOn_surfaceNormal {n m : WithTop ℕ∞}
    {η : EuclideanSpace ℝ (Fin 2) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hη : ContDiffOn ℝ n η Ω) (hΩ : IsOpen Ω) (hm : m + 1 ≤ n) :
    ContDiffOn ℝ m (surfaceNormal η) Ω := by
  have hgrad : ContDiffOn ℝ m (spatialGrad η) Ω := fun _ hx ↦
    (contDiffAt_spatialGrad (hη.contDiffAt (hΩ.mem_nhds hx)) hm).contDiffWithinAt
  have hfn : surfaceNormal η = fun xy ↦ embedPlanarVertical (-spatialGrad η xy) 1 :=
    funext (surfaceNormal_def η)
  rw [hfn]
  exact (contDiff_embedPlanarVertical.contDiffOn).comp
    (hgrad.neg.prodMk contDiffOn_const) (Set.mapsTo_univ _ _)

/-- `ContDiffOn` regularity for `surfaceFluxIntegrand F η` on an open planar set `Ω` when `F` is
`C^m` on `U` and `η` is `C^n` on `Ω` with `m + 1 ≤ n`. -/
theorem contDiffOn_surfaceFluxIntegrand {n m : WithTop ℕ∞}
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {η : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 3))} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hF : ContDiffOn ℝ m F U) (hη : ContDiffOn ℝ n η Ω) (hΩ : IsOpen Ω) (hm : m + 1 ≤ n)
    (hmaps : Set.MapsTo (fun xy ↦ embedPlanarVertical xy (η xy)) Ω U) :
    ContDiffOn ℝ m (surfaceFluxIntegrand F η) Ω := by
  have hfn : surfaceFluxIntegrand F η =
      fun xy ↦ ⟪surfaceEval F η xy, surfaceNormal η xy⟫_ℝ :=
    funext (surfaceFluxIntegrand_def F η)
  rw [hfn]
  exact (contDiffOn_surfaceEval hF (hη.of_le (le_trans le_self_add hm)) hmaps).inner ℝ
    (contDiffOn_surfaceNormal hη hΩ hm)

end ChainRulesAndRegularity

/-! ### 5. Benchmark Witnesses on Curved Surfaces and Subgraphs -/

section Witnesses

private lemma partialDeriv_coord_witness {d : ℕ} (k j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv k (fun y : EuclideanSpace ℝ (Fin d) ↦ y j) x = if j = k then 1 else 0 := by
  have h := partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) j) k x
  change partialDeriv k (fun y : EuclideanSpace ℝ (Fin d) ↦ y j) x =
    (EuclideanSpace.single k (1 : ℝ)) j at h
  rw [h]; simp [PiLp.single_apply]

/-- Smooth non-flat hyperbolic-paraboloid surface `η(x, y) = 1 + x₀² - x₁²`. -/
def saddleSurfaceWitness (xy : EuclideanSpace ℝ (Fin 2)) : ℝ := 1 + xy 0 ^ 2 - xy 1 ^ 2

theorem saddleSurfaceWitness_def (xy : EuclideanSpace ℝ (Fin 2)) :
    saddleSurfaceWitness xy = 1 + xy 0 ^ 2 - xy 1 ^ 2 := rfl

@[simp, grind =] theorem saddleSurfaceWitness_apply (xy : EuclideanSpace ℝ (Fin 2)) :
    saddleSurfaceWitness xy = 1 + xy 0 ^ 2 - xy 1 ^ 2 := rfl

private lemma partialDeriv_saddleSurfaceWitness (xy : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv 0 saddleSurfaceWitness xy = 2 * xy 0 ∧
      partialDeriv 1 saddleSurfaceWitness xy = -(2 * xy 1) := by
  have h0 : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) xy :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
  have h1 : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) xy :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
  have hfn : saddleSurfaceWitness =
      fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 + w 0 * w 0) - w 1 * w 1 := by
    ext w; simp [pow_two]
  have hstep : ∀ k : Fin 2, partialDeriv k saddleSurfaceWitness xy =
      partialDeriv k (fun w ↦ w 0 * w 0) xy - partialDeriv k (fun w ↦ w 1 * w 1) xy := by
    intro k; rw [hfn, partialDeriv_sub k ((differentiableAt_const 1).fun_add (h0.fun_mul h0))
      (h1.fun_mul h1), partialDeriv_add k (differentiableAt_const 1) (h0.fun_mul h0),
      partialDeriv_const, zero_add]
  exact ⟨by rw [hstep 0, partialDeriv_fun_mul 0 h0 h0, partialDeriv_fun_mul 0 h1 h1,
      partialDeriv_coord_witness, partialDeriv_coord_witness]; simp; ring,
    by rw [hstep 1, partialDeriv_fun_mul 1 h0 h0, partialDeriv_fun_mul 1 h1 h1,
      partialDeriv_coord_witness, partialDeriv_coord_witness]; simp; ring⟩

/-- Exact outward normal and flux integrand witness on the curved surface
`η(x, y) = 1 + x² - y²` with vector field `F(x, y, z) = (x, y, z)`. -/
theorem surfaceNormal_saddleWitness (xy : EuclideanSpace ℝ (Fin 2)) :
    surfaceNormal saddleSurfaceWitness xy 0 = -(2 * xy 0) ∧
      surfaceNormal saddleSurfaceWitness xy 1 = 2 * xy 1 ∧
      surfaceNormal saddleSurfaceWitness xy 2 = 1 ∧
      surfaceFluxIntegrand id saddleSurfaceWitness xy = 1 - xy 0 ^ 2 + xy 1 ^ 2 := by
  obtain ⟨hd0, hd1⟩ := partialDeriv_saddleSurfaceWitness xy
  refine ⟨?_, ?_, surfaceNormal_apply_two _ _, ?_⟩
  · rw [surfaceNormal_apply_zero, hd0]
  · rw [surfaceNormal_apply_one, hd1, neg_neg]
  · simp [surfaceFluxIntegrand_eq, hd0, hd1]; ring

/-- Chain-rule cancellation witness on `saddleSurfaceWitness`: for
`f(x, y, z) = z - x² + y²`, `surfaceEval f η = 1` and `partialDeriv i (surfaceEval f η) xy = 0`,
matching `partialDeriv_surfaceEval` term by term. -/
theorem partialDeriv_surfaceEval_saddleWitness (xy : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦ p 2 - p 0 ^ 2 + p 1 ^ 2
    partialDeriv i (surfaceEval f saddleSurfaceWitness) xy = 0 ∧
      partialDeriv i.castSucc f (embedPlanarVertical xy (saddleSurfaceWitness xy)) +
        partialDeriv 2 f (embedPlanarVertical xy (saddleSurfaceWitness xy)) *
          partialDeriv i saddleSurfaceWitness xy = 0 := by
  intro f
  have hf_cd : ContDiff ℝ ∞ f :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 2)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.pow 2)
  have hη_cd : ContDiff ℝ ∞ saddleSurfaceWitness := by
    have hfn : saddleSurfaceWitness =
        fun w : EuclideanSpace ℝ (Fin 2) ↦ 1 + w 0 ^ 2 - w 1 ^ 2 := rfl
    rw [hfn]
    exact (contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2)).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  have hconst : surfaceEval f saddleSurfaceWitness = fun _ ↦ (1 : ℝ) := by
    ext w; simp [f, surfaceEval_apply, saddleSurfaceWitness_apply]; ring
  have hzero : partialDeriv i (surfaceEval f saddleSurfaceWitness) xy = 0 := by
    rw [hconst, partialDeriv_const]
  have hchain := partialDeriv_surfaceEval (xy := xy)
    (hf_cd.differentiable (by simp) |>.differentiableAt)
    (hη_cd.differentiable (by simp) |>.differentiableAt) i
  exact ⟨hzero, by rw [← hchain, hzero]⟩

/-- Temporal surface chain-rule witness for `f(τ, p) = τ * p₂` and `η(τ, xy) = τ² + xy₀`. -/
theorem deriv_time_surfaceEval_witness (t : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    let f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun τ p ↦ τ * p 2
    let η : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun τ w ↦ τ ^ 2 + w 0
    deriv (fun τ ↦ f τ (embedPlanarVertical xy (η τ xy))) t = 3 * t ^ 2 + xy 0 := by
  intro f η
  have hf : DifferentiableAt ℝ (Function.uncurry f) (t, embedPlanarVertical xy (η t xy)) :=
    differentiableAt_fst.fun_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt.comp _ differentiableAt_snd)
  have hη_d : HasDerivAt (fun τ ↦ η τ xy) (2 * t) t := by
    simpa [η] using (hasDerivAt_pow 2 t).fun_add (hasDerivAt_const t (xy 0))
  rw [deriv_time_surfaceEval hf hη_d.differentiableAt]
  have hd1 : deriv (fun τ ↦ f τ (embedPlanarVertical xy (η t xy))) t = η t xy := by
    have hdt : HasDerivAt (fun τ ↦ τ * (embedPlanarVertical xy (η t xy)) 2)
        (1 * (embedPlanarVertical xy (η t xy)) 2) t := (hasDerivAt_id' t).mul_const _
    simp [f]
  have hd2 : partialDeriv 2 (f t) (embedPlanarVertical xy (η t xy)) = t := by
    have h2 : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2)
        (embedPlanarVertical xy (η t xy)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt
    rw [show f t = fun p : EuclideanSpace ℝ (Fin 3) ↦ t • p 2 by ext p; simp [f, smul_eq_mul],
      partialDeriv_const_smul 2 t h2, partialDeriv_coord_witness]
    simp
  rw [hd1, hd2, hη_d.deriv]; simp only [η]; ring

private def planarToProdEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma volume_preserving_planarToProdEquiv :
    MeasurePreserving planarToProdEquiv volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

/-- Subgraph Bochner/interval-integral witness over `{p | 0 < p₂ < 1 + p₀²}` intersected with the
unit planar square `(0, 1] × (0, 1]`: `∫_{subgraphSet 0 (1 + x²)} 1_{(0,1]²} = 4 / 3` (and
identically over `subgraphClosedSet`). -/
theorem setIntegral_parabolicSubgraph_witness :
    let η : EuclideanSpace ℝ (Fin 2) → ℝ := fun xy ↦ 1 + xy 0 ^ 2
    let f : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun p ↦ if p 0 ∈ Set.Ioc 0 1 ∧ p 1 ∈ Set.Ioc 0 1 then 1 else 0
    IntegrableOn f (subgraphSet 0 η) volume ∧
      ∫ p in subgraphSet 0 η, f p = (4 / 3 : ℝ) ∧
      ∫ p in subgraphClosedSet 0 η, f p = (4 / 3 : ℝ) := by
  intro η f
  have hη_meas : Measurable η :=
    (continuous_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2)).measurable
  have hη_ge : ∀ xy : EuclideanSpace ℝ (Fin 2), -0 ≤ η xy := fun xy ↦ by
    simp only [neg_zero, η]; positivity
  let B2 : Set (EuclideanSpace ℝ (Fin 2)) :=
    planarToProdEquiv ⁻¹' (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1)
  have hB2_meas : MeasurableSet B2 :=
    (measurableSet_Ioc.prod measurableSet_Ioc).preimage planarToProdEquiv.measurable
  have hB2_vol : (volume : Measure (EuclideanSpace ℝ (Fin 2))) B2 = 1 := by
    rw [volume_preserving_planarToProdEquiv.measure_preimage
      (measurableSet_Ioc.prod measurableSet_Ioc).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod]
    simp [Real.volume_Ioc]
  have hB3_fin : (volume : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) (B2 ×ˢ Set.Ioc (0 : ℝ) 2) < ⊤ :=
    by rw [Measure.volume_eq_prod, Measure.prod_prod, hB2_vol, Real.volume_Ioc]; norm_num
  let S3 : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    {q | q.1 ∈ B2 ∧ q.2 ∈ Set.Ioc (0 : ℝ) (η q.1)}
  have hS3_meas : MeasurableSet S3 :=
    (hB2_meas.preimage measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (hη_meas.comp measurable_fst)))
  have hS3_sub : S3 ⊆ B2 ×ˢ Set.Ioc (0 : ℝ) 2 := fun q hq ↦ by
    have h1 : q.1 0 ∈ Set.Ioc 0 1 ∧ q.1 1 ∈ Set.Ioc 0 1 := hq.1
    exact ⟨hq.1, hq.2.1, by linarith [hq.2.2, pow_le_one₀ (n := 2) h1.1.1.le h1.1.2]⟩
  have hS3_int : Integrable (S3.indicator (fun _ ↦ (1 : ℝ))) volume :=
    (integrable_indicator_iff hS3_meas).mpr
      ((integrableOn_const (C := (1 : ℝ)) hB3_fin.ne).mono_set hS3_sub)
  have hg_eq : (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      (Set.Ioc (-0 : ℝ) (η q.1)).indicator (fun z ↦ f (embedPlanarVertical q.1 z)) q.2) =
      S3.indicator (fun _ ↦ (1 : ℝ)) := by
    ext q; rw [neg_zero]
    by_cases h1 : q.1 0 ∈ Set.Ioc 0 1 ∧ q.1 1 ∈ Set.Ioc 0 1 <;>
      by_cases h2 : q.2 ∈ Set.Ioc (0 : ℝ) (η q.1)
    · rw [Set.indicator_of_mem h2, Set.indicator_of_mem (⟨h1, h2⟩ : q ∈ S3)]
      dsimp only [f]; rw [embedPlanarVertical_apply_zero, embedPlanarVertical_apply_one]
      split_ifs with h'
      · rfl
      · exact absurd h1 h'
    · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem (fun (hq : q ∈ S3) ↦ h2 hq.2)]
    · rw [Set.indicator_of_mem h2, Set.indicator_of_notMem (fun (hq : q ∈ S3) ↦ h1 hq.1)]
      dsimp only [f]; rw [embedPlanarVertical_apply_zero, embedPlanarVertical_apply_one]
      split_ifs with h'
      · exact absurd h' h1
      · rfl
    · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem (fun (hq : q ∈ S3) ↦ h2 hq.2)]
  have hf_int : IntegrableOn f (subgraphSet 0 η) volume :=
    (integrableOn_subgraphSet_iff_planar_interval hη_meas).mpr (hg_eq ▸ hS3_int)
  have hval : ∫ p in subgraphSet 0 η, f p = (4 / 3 : ℝ) := by
    rw [setIntegral_subgraphSet_eq_integral_planar_interval hη_meas hη_ge hf_int]
    have hinner : ∀ xy : EuclideanSpace ℝ (Fin 2),
        (∫ z in (-0 : ℝ)..(η xy), f (embedPlanarVertical xy z)) =
          if xy 0 ∈ Set.Ioc 0 1 ∧ xy 1 ∈ Set.Ioc 0 1 then 1 + xy 0 ^ 2 else 0 := fun xy ↦ by
      have hfn : (fun z : ℝ ↦ f (embedPlanarVertical xy z)) =
          fun _ ↦ if xy 0 ∈ Set.Ioc 0 1 ∧ xy 1 ∈ Set.Ioc 0 1 then (1 : ℝ) else 0 := by
        ext _; simp [f]
      rw [hfn, intervalIntegral.integral_const, smul_eq_mul, neg_zero, sub_zero]
      split_ifs <;> simp [η]
    simp_rw [hinner]
    have hcomp : (∫ xy : EuclideanSpace ℝ (Fin 2),
        if xy 0 ∈ Set.Ioc 0 1 ∧ xy 1 ∈ Set.Ioc 0 1 then 1 + xy 0 ^ 2 else 0) =
        ∫ p : ℝ × ℝ,
          if p.1 ∈ Set.Ioc 0 1 ∧ p.2 ∈ Set.Ioc 0 1 then 1 + p.1 ^ 2 else 0 := by
      rw [← volume_preserving_planarToProdEquiv.integral_comp'
        (fun p : ℝ × ℝ ↦
          if p.1 ∈ Set.Ioc 0 1 ∧ p.2 ∈ Set.Ioc 0 1 then 1 + p.1 ^ 2 else 0)]
      rfl
    rw [hcomp, show (fun p : ℝ × ℝ ↦
        if p.1 ∈ Set.Ioc 0 1 ∧ p.2 ∈ Set.Ioc 0 1 then 1 + p.1 ^ 2 else 0) =
        (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1).indicator (fun p : ℝ × ℝ ↦ 1 + p.1 ^ 2) by
      ext ⟨x, y⟩; simp [Set.indicator_apply],
      integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc),
      Measure.volume_eq_prod, setIntegral_prod]
    · have h_inner_y : ∀ x : ℝ, (∫ y in Set.Ioc (0 : ℝ) 1, (1 + x ^ 2)) = 1 + x ^ 2 := fun x ↦ by
        rw [setIntegral_const, measureReal_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal zero_le_one, one_smul]
      simp_rw [h_inner_y, ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ t + t ^ 3 / 3) (1 + x ^ 2) x := fun x _ ↦ by
        have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x := by
          simpa [show (3 : ℝ) * x ^ 2 / 3 = x ^ 2 by ring] using
            (hasDerivAt_pow 3 x).div_const (3 : ℝ)
        exact (hasDerivAt_id' x).add h3
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.add (continuous_id.pow 2)).intervalIntegrable 0 1)]
      norm_num
    · rw [← Measure.volume_eq_prod]
      have hcont : Continuous (fun p : ℝ × ℝ ↦ 1 + p.1 ^ 2) :=
        continuous_const.add (continuous_fst.pow 2)
      exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact ⟨hf_int, hval, by rwa [setIntegral_subgraphClosedSet_eq_setIntegral_subgraphSet hη_meas]⟩

end Witnesses

end SubgraphCalculus
