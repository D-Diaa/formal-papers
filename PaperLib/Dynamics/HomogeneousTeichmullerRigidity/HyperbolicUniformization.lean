module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.HomogeneousOrbit
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.HyperbolicCovering
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.FiniteVolume

import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Topology.Homotopy.Monodromy.BasepointChange

/-!
# Equivariant Hyperbolic Descent, Volume Fundamental Domains, and `SO⁺(n, 1)` Holonomy Lattices

Building on `TauCeti.hyperbolicUniversalCover` and `TauCeti.holonomyEquiv` (from
`HyperbolicCovering`), this module establishes the full geometric-measure bridge between complete
finite-volume hyperbolic manifolds and finite-covolume lattices in `SO⁺(n, 1)`:

1. **Equivariant descent and lifting of hyperbolic isometries**
   (`TauCeti.descendIsometryOfLorentzConj`,
   `TauCeti.inducesFundamentalGroupIso_descendIsometryOfLorentzConj`,
   `TauCeti.exists_lorentzLift_of_inducesFundamentalGroupIso`):
   an element `h ∈ O⁺(WithLp 2 (E' × ℝ))` conjugating `holonomyEquiv g₁ x₁ hdim₁` to
   `holonomyEquiv g₂ x₂ hdim₂ ∘ φ` descends uniquely to a smooth hyperbolic isometry
   `Φ : HyperbolicMetric.IsometryBetween g₁ g₂` inducing `φ : π₁(M₁, x₁) ≃* π₁(M₂, x₂)`;
   conversely, every such `Φ` lifts to a conjugating element `h ∈ O⁺(WithLp 2 (E' × ℝ))`.
2. **Local Riemannian isometry volume preservation and exact Borel fundamental domains**
   (`TauCeti.chartRiemannianVolume_image_of_inner_mfderiv_finrank`,
   `TauCeti.riemannianVolume_image_of_isLocalRiemannianIsometry`,
   `TauCeti.exists_borelFundamentalDomain_hyperbolicUniversalCover`):
   any local Riemannian isometry between equal-dimensional boundaryless Lindelöf manifolds
   preserves Riemannian volume on injective measurable sets (across distinct model spaces `E, F`
   of equal dimension); the universal cover `hyperbolicUniversalCover g x₀ hdim` admits an exact
   Borel fundamental domain `D ⊆ UpperHalfSpace E'` of hyperbolic volume equal to `vol(M, g)`.
3. **Explicit left Haar measure on `SO⁺(n, 1)` and finite-volume measure lattices**
   (`TauCeti.specialLorentzHaarMeasure`, `TauCeti.specialHolonomySubgroup`,
   `TauCeti.isMeasureLattice_specialHolonomySubgroup`,
   `TauCeti.isMulRightInvariant_specialLorentzHaarMeasure_of_finiteVolume`):
   pushing forward `riemannianVolume × μ_K` along the inverse Iwasawa homeomorphism produces a
   regular left Haar measure on `SO⁺(WithLp 2 (E' × ℝ))`; whenever `g.HasFiniteVolume`, the
   orientation-preserving holonomy subgroup `Γ⁺ = Γ ∩ SO⁺` (of index at most `2` in `Γ`) is a
   finite-covolume measure lattice (`Subgroup.IsMeasureLattice`) with respect to
   `specialLorentzHaarMeasure`, forcing unimodularity (`IsMulRightInvariant`) of `SO⁺(n, 1)`.

## Main declarations

- `TauCeti.descendIsometryOfLorentzConj`, `TauCeti.descendIsometryOfLorentzConj_comp`,
  `TauCeti.inducesFundamentalGroupIso_descendIsometryOfLorentzConj`,
  `TauCeti.exists_lorentzLift_of_inducesFundamentalGroupIso`.
- `TauCeti.chartRiemannianVolume_image_of_inner_mfderiv_finrank`,
  `TauCeti.riemannianVolume_image_of_isLocalRiemannianIsometry`,
  `TauCeti.exists_borelFundamentalDomain_hyperbolicUniversalCover`.
- `TauCeti.specialLorentzHaarMeasure`, `TauCeti.specialLorentzHaarMeasure_preimage_fst`,
  `TauCeti.specialHolonomySubgroup`, `TauCeti.isMeasureLattice_specialHolonomySubgroup`,
  `TauCeti.isMulRightInvariant_specialLorentzHaarMeasure_of_finiteVolume`.
-/

@[expose] public section

noncomputable section

open Bundle CategoryTheory FiberBundle Filter Manifold MeasureTheory Metric Riemannian.Tensor
  Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Pointwise

namespace TauCeti

/-- Pointwise multiplication law for `lorentzToUpperHalfSpaceIsom`. -/
private theorem lorentzToUpperHalfSpaceIsom_mul_apply {E' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    (g₁ g₂ : OrthochronousLorentz (WithLp 2 (E' × ℝ))) (q : UpperHalfSpace E') :
    lorentzToUpperHalfSpaceIsom (g₁ * g₂) q =
      lorentzToUpperHalfSpaceIsom g₁ (lorentzToUpperHalfSpaceIsom g₂ q) := by
  simp [lorentzToUpperHalfSpaceIsom_apply, mul_smul]

/-! ### 1. Equivariant Descent and Lifting of Hyperbolic Isometries -/

section EquivariantDescent

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [T3Space M₁] [ConnectedSpace M₁]
  [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [BoundarylessManifold I₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [T3Space M₂] [ConnectedSpace M₂]
  [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [BoundarylessManifold I₂ M₂]

local notation "P" => WithLp 2 (E' × ℝ)
local notation "J" => 𝓘(ℝ, P)

/-- **Equivariant descent of a Lorentz intertwiner to a smooth hyperbolic isometry**:
if `h ∈ O⁺(WithLp 2 (E' × ℝ))` conjugates `holonomyEquiv g₁ x₁ hdim₁` to
`holonomyEquiv g₂ x₂ hdim₂ ∘ φ`, then `lorentzToUpperHalfSpaceIsom h` descends to a global
smooth Riemannian isometry `Φ : HyperbolicMetric.IsometryBetween g₁ g₂`. -/
def descendIsometryOfLorentzConj
    (g₁ : HyperbolicMetric (I := I₁) (M := M₁)) (g₂ : HyperbolicMetric (I := I₂) (M := M₂))
    (x₁ : M₁) (x₂ : M₂)
    (hdim₁ : Module.finrank ℝ P = Module.finrank ℝ E₁)
    (hdim₂ : Module.finrank ℝ P = Module.finrank ℝ E₂)
    (φ : FundamentalGroup M₁ x₁ ≃* FundamentalGroup M₂ x₂)
    (h : OrthochronousLorentz P)
    (hconj : ∀ α : FundamentalGroup M₁ x₁,
      h * (holonomyEquiv (E' := E') g₁ x₁ hdim₁ α).1 * h⁻¹ =
        (holonomyEquiv (E' := E') g₂ x₂ hdim₂ (φ α)).1) :
    HyperbolicMetric.IsometryBetween g₁ g₂ := by
  let _ : RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x) := ⟨g₁.metric.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y) := ⟨g₂.metric.toRiemannianMetric⟩
  let p₁ := hyperbolicUniversalCover (E' := E') g₁ x₁ hdim₁
  let p₂ := hyperbolicUniversalCover (E' := E') g₂ x₂ hdim₂
  have hloc₁ : IsLocalRiemannianIsometry J I₁ p₁ :=
    isLocalRiemannianIsometry_hyperbolicUniversalCover g₁ x₁ hdim₁
  have hloc₂ : IsLocalRiemannianIsometry J I₂ p₂ :=
    isLocalRiemannianIsometry_hyperbolicUniversalCover g₂ x₂ hdim₂
  have hsurj₁ : Function.Surjective p₁ := surjective_hyperbolicUniversalCover g₁ x₁ hdim₁
  have hsurj₂ : Function.Surjective p₂ := surjective_hyperbolicUniversalCover g₂ x₂ hdim₂
  let hIso : Isom J (UpperHalfSpace E') := lorentzToUpperHalfSpaceIsom h
  have hconj_mem : ∀ γ ∈ holonomySubgroup g₁ x₁ hdim₁,
      h * γ * h⁻¹ ∈ holonomySubgroup g₂ x₂ hdim₂ := fun γ hγ ↦ by
    let α := (holonomyEquiv (E' := E') g₁ x₁ hdim₁).symm ⟨γ, hγ⟩
    have hα : (holonomyEquiv (E' := E') g₁ x₁ hdim₁ α).1 = γ :=
      congrArg Subtype.val ((holonomyEquiv (E' := E') g₁ x₁ hdim₁).apply_symm_apply ⟨γ, hγ⟩)
    rw [← hα, hconj α]
    exact (holonomyEquiv (E' := E') g₂ x₂ hdim₂ (φ α)).2
  have hconj_inv_mem : ∀ γ ∈ holonomySubgroup g₂ x₂ hdim₂,
      h⁻¹ * γ * h ∈ holonomySubgroup g₁ x₁ hdim₁ := fun γ hγ ↦ by
    let β := (holonomyEquiv (E' := E') g₂ x₂ hdim₂).symm ⟨γ, hγ⟩
    have hβ : (holonomyEquiv (E' := E') g₂ x₂ hdim₂ β).1 = γ :=
      congrArg Subtype.val ((holonomyEquiv (E' := E') g₂ x₂ hdim₂).apply_symm_apply ⟨γ, hγ⟩)
    have h1 := hconj (φ.symm β)
    rw [MulEquiv.apply_symm_apply, hβ] at h1
    have h2 : h⁻¹ * γ * h = (holonomyEquiv (E' := E') g₁ x₁ hdim₁ (φ.symm β)).1 := by
      rw [← h1]; group
    rw [h2]
    exact (holonomyEquiv (E' := E') g₁ x₁ hdim₁ (φ.symm β)).2
  have hwd : ∀ q₁ q₂ : UpperHalfSpace E', p₁ q₁ = p₁ q₂ → p₂ (hIso q₁) = p₂ (hIso q₂) := by
    intro q₁ q₂ hq
    obtain ⟨γ, hγ, rfl⟩ :=
      (hyperbolicUniversalCover_eq_iff_mem_holonomy_orbit g₁ x₁ hdim₁ q₁ q₂).mp hq
    have heq : hIso (lorentzToUpperHalfSpaceIsom γ q₁) =
        lorentzToUpperHalfSpaceIsom (h * γ * h⁻¹) (hIso q₁) := by
      simp [hIso, lorentzToUpperHalfSpaceIsom_apply, mul_smul]
    rw [heq]
    exact (hyperbolicUniversalCover_comp_holonomy g₂ x₂ hdim₂ (hconj_mem γ hγ) (hIso q₁)).symm
  have hwd_inv : ∀ q₁ q₂ : UpperHalfSpace E',
      p₂ q₁ = p₂ q₂ → p₁ (hIso.symm q₁) = p₁ (hIso.symm q₂) := by
    intro q₁ q₂ hq
    obtain ⟨γ, hγ, rfl⟩ :=
      (hyperbolicUniversalCover_eq_iff_mem_holonomy_orbit g₂ x₂ hdim₂ q₁ q₂).mp hq
    have hsymm : (hIso.symm : UpperHalfSpace E' → UpperHalfSpace E') =
        lorentzToUpperHalfSpaceIsom h⁻¹ :=
      funext fun q ↦ by
        apply hIso.injective
        simp [hIso, lorentzToUpperHalfSpaceIsom_apply, ← mul_smul]
    have heq : hIso.symm (lorentzToUpperHalfSpaceIsom γ q₁) =
        lorentzToUpperHalfSpaceIsom (h⁻¹ * γ * h) (hIso.symm q₁) := by
      simp [hsymm, lorentzToUpperHalfSpaceIsom_apply, mul_smul]
    rw [heq]
    exact (hyperbolicUniversalCover_comp_holonomy g₁ x₁ hdim₁ (hconj_inv_mem γ hγ)
      (hIso.symm q₁)).symm
  let f : M₁ → M₂ := fun x ↦ p₂ (hIso (hsurj₁ x).choose)
  let fInv : M₂ → M₁ := fun y ↦ p₁ (hIso.symm (hsurj₂ y).choose)
  have hf_comp : ∀ q : UpperHalfSpace E', f (p₁ q) = p₂ (hIso q) := fun q ↦
    hwd (hsurj₁ (p₁ q)).choose q (hsurj₁ (p₁ q)).choose_spec
  have hfInv_comp : ∀ q : UpperHalfSpace E', fInv (p₂ q) = p₁ (hIso.symm q) := fun q ↦
    hwd_inv (hsurj₂ (p₂ q)).choose q (hsurj₂ (p₂ q)).choose_spec
  have hleft : Function.LeftInverse fInv f := fun x ↦ by
    obtain ⟨q, rfl⟩ := hsurj₁ x
    rw [hf_comp, hfInv_comp, hIso.symm_apply_apply]
  have hright : Function.RightInverse fInv f := fun y ↦ by
    obtain ⟨q, rfl⟩ := hsurj₂ y
    rw [hfInv_comp, hf_comp, hIso.apply_symm_apply]
  have hlocD₁ : IsLocalDiffeomorph J I₁ ∞ p₁ :=
    isLocalDiffeomorph_of_mfderiv_eq hloc₁.contMDiff (by simp) fun q ↦
      ⟨(hloc₁.isInvertible_mfderiv q).choose, (hloc₁.isInvertible_mfderiv q).choose_spec⟩
  have hlocD₂ : IsLocalDiffeomorph J I₂ ∞ p₂ :=
    isLocalDiffeomorph_of_mfderiv_eq hloc₂.contMDiff (by simp) fun q ↦
      ⟨(hloc₂.isInvertible_mfderiv q).choose, (hloc₂.isInvertible_mfderiv q).choose_spec⟩
  have hf_smooth : ContMDiff I₁ I₂ ∞ f := fun x ↦ by
    obtain ⟨q, rfl⟩ := hsurj₁ x
    have hq := hlocD₁ q
    have hev : f =ᶠ[𝓝 (p₁ q)] (p₂ ∘ hIso ∘ hq.localInverse) := by
      filter_upwards [hq.localInverse.open_source.mem_nhds hq.localInverse_mem_source] with z hz
      simp only [Function.comp_apply, ← hf_comp, hq.localInverse_right_inv hz]
    have hsm : ContMDiffAt I₁ I₂ ∞ (p₂ ∘ hIso ∘ hq.localInverse) (p₁ q) :=
      (hloc₂.contMDiff _).comp _ ((hIso.contMDiff _).comp _ hq.contMDiffAt_localInverse)
    exact hsm.congr_of_eventuallyEq hev
  have hfInv_smooth : ContMDiff I₂ I₁ ∞ fInv := fun y ↦ by
    obtain ⟨q, rfl⟩ := hsurj₂ y
    have hq := hlocD₂ q
    have hev : fInv =ᶠ[𝓝 (p₂ q)] (p₁ ∘ hIso.symm ∘ hq.localInverse) := by
      filter_upwards [hq.localInverse.open_source.mem_nhds hq.localInverse_mem_source] with z hz
      simp only [Function.comp_apply, ← hfInv_comp, hq.localInverse_right_inv hz]
    have hsm : ContMDiffAt I₂ I₁ ∞ (p₁ ∘ hIso.symm ∘ hq.localInverse) (p₂ q) :=
      (hloc₁.contMDiff _).comp _ ((hIso.symm.contMDiff _).comp _ hq.contMDiffAt_localInverse)
    exact hsm.congr_of_eventuallyEq hev
  refine
    { toFun := f
      invFun := fInv
      left_inv := hleft
      right_inv := hright
      contMDiff_toFun := hf_smooth
      contMDiff_invFun := hfInv_smooth
      inner_mfderiv' := fun x v w ↦ ?_ }
  obtain ⟨q, rfl⟩ := hsurj₁ x
  let A := mfderivLinearIsometryEquiv hloc₁ q
  set v' := A.symm v
  set w' := A.symm w
  have hv' : mfderiv J I₁ p₁ q v' = v := by
    rw [← mfderivLinearIsometryEquiv_apply hloc₁ q]; exact A.apply_symm_apply v
  have hw' : mfderiv J I₁ p₁ q w' = w := by
    rw [← mfderivLinearIsometryEquiv_apply hloc₁ q]; exact A.apply_symm_apply w
  have hcomp_eq : f ∘ p₁ = p₂ ∘ hIso := funext hf_comp
  have hc1 : ∀ u : TangentSpace J q,
      mfderiv I₁ I₂ f (p₁ q) (mfderiv J I₁ p₁ q u) =
        mfderiv J I₂ (f ∘ p₁) q u := fun u ↦
    (mfderiv_comp_apply q (hf_smooth.mdifferentiableAt (by simp))
      (hloc₁.mdifferentiableAt q) u).symm
  have hloc_lhs : IsLocalRiemannianIsometry J I₂ (f ∘ p₁) :=
    hcomp_eq.symm ▸ hloc₂.comp hIso.isLocalRiemannianIsometry
  change ⟪mfderiv I₁ I₂ f (p₁ q) v, mfderiv I₁ I₂ f (p₁ q) w⟫_ℝ = ⟪v, w⟫_ℝ
  rw [← hv', ← hw', hc1 v', hc1 w', hloc_lhs.inner_mfderiv q v' w',
    ← hloc₁.inner_mfderiv q v' w']

@[simp]
theorem descendIsometryOfLorentzConj_comp
    (g₁ : HyperbolicMetric (I := I₁) (M := M₁)) (g₂ : HyperbolicMetric (I := I₂) (M := M₂))
    (x₁ : M₁) (x₂ : M₂)
    (hdim₁ : Module.finrank ℝ P = Module.finrank ℝ E₁)
    (hdim₂ : Module.finrank ℝ P = Module.finrank ℝ E₂)
    (φ : FundamentalGroup M₁ x₁ ≃* FundamentalGroup M₂ x₂)
    (h : OrthochronousLorentz P)
    (hconj : ∀ α : FundamentalGroup M₁ x₁,
      h * (holonomyEquiv (E' := E') g₁ x₁ hdim₁ α).1 * h⁻¹ =
        (holonomyEquiv (E' := E') g₂ x₂ hdim₂ (φ α)).1)
    (q : UpperHalfSpace E') :
    descendIsometryOfLorentzConj g₁ g₂ x₁ x₂ hdim₁ hdim₂ φ h hconj
      (hyperbolicUniversalCover (E' := E') g₁ x₁ hdim₁ q) =
      hyperbolicUniversalCover (E' := E') g₂ x₂ hdim₂ (lorentzToUpperHalfSpaceIsom h q) := by
  let p₁ := hyperbolicUniversalCover (E' := E') g₁ x₁ hdim₁
  let p₂ := hyperbolicUniversalCover (E' := E') g₂ x₂ hdim₂
  have hsurj₁ : Function.Surjective p₁ := surjective_hyperbolicUniversalCover g₁ x₁ hdim₁
  unfold descendIsometryOfLorentzConj
  set q₀ := (hsurj₁ (p₁ q)).choose
  change p₂ (lorentzToUpperHalfSpaceIsom h q₀) = p₂ (lorentzToUpperHalfSpaceIsom h q)
  have hq : p₁ q₀ = p₁ q := (hsurj₁ (p₁ q)).choose_spec
  obtain ⟨γ, hγ, heq⟩ :=
    (hyperbolicUniversalCover_eq_iff_mem_holonomy_orbit g₁ x₁ hdim₁ q₀ q).mp hq
  let α := (holonomyEquiv (E' := E') g₁ x₁ hdim₁).symm ⟨γ, hγ⟩
  have hα : (holonomyEquiv (E' := E') g₁ x₁ hdim₁ α).1 = γ :=
    congrArg Subtype.val ((holonomyEquiv (E' := E') g₁ x₁ hdim₁).apply_symm_apply ⟨γ, hγ⟩)
  have hγ' : h * γ * h⁻¹ ∈ holonomySubgroup g₂ x₂ hdim₂ := by
    rw [← hα, hconj α]; exact (holonomyEquiv (E' := E') g₂ x₂ hdim₂ (φ α)).2
  have hmove : lorentzToUpperHalfSpaceIsom h q =
      lorentzToUpperHalfSpaceIsom (h * γ * h⁻¹) (lorentzToUpperHalfSpaceIsom h q₀) := by
    rw [← heq]
    simp [lorentzToUpperHalfSpaceIsom_apply, mul_smul]
  rw [hmove]
  exact (hyperbolicUniversalCover_comp_holonomy g₂ x₂ hdim₂ hγ' _).symm

/-- Monodromy conjugation equivalence: if `Φ ∘ p₁ = p₂ ∘ hIso` and `c` is a path in `ℍⁿ` from
`p₀` to `hIso p₀` projecting to `γ : Path x₂ (Φ x₁)`, then `Φ_* α = γ_* β` holds if and only if
`h * ρ₁(α) * h⁻¹ = ρ₂(β)`. -/
private theorem fundamentalGroup_map_eq_iff_lorentz_conj
    (g₁ : HyperbolicMetric (I := I₁) (M := M₁)) (g₂ : HyperbolicMetric (I := I₂) (M := M₂))
    (x₁ : M₁) (x₂ : M₂)
    (hdim₁ : Module.finrank ℝ P = Module.finrank ℝ E₁)
    (hdim₂ : Module.finrank ℝ P = Module.finrank ℝ E₂)
    (Φ : HyperbolicMetric.IsometryBetween g₁ g₂)
    (h : OrthochronousLorentz P)
    (hlift : ∀ q : UpperHalfSpace E',
      Φ (hyperbolicUniversalCover (E' := E') g₁ x₁ hdim₁ q) =
        hyperbolicUniversalCover (E' := E') g₂ x₂ hdim₂ (lorentzToUpperHalfSpaceIsom h q))
    (c : Path (upperHalfSpaceBasePoint (E := E'))
      (lorentzToUpperHalfSpaceIsom h upperHalfSpaceBasePoint))
    (α : FundamentalGroup M₁ x₁) (β : FundamentalGroup M₂ x₂) :
    (let _ : RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x) := ⟨g₁.metric.toRiemannianMetric⟩
     let _ : RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y) := ⟨g₂.metric.toRiemannianMetric⟩
     FundamentalGroup.map (Φ.toDiffeomorph.toHomeomorph : C(M₁, M₂)) x₁ α =
       FundamentalGroup.fundamentalGroupMulEquivOfPath
         ((c.map (isCoveringMap_hyperbolicUniversalCover g₂ x₂ hdim₂).continuous).cast
           (hyperbolicUniversalCover_basePoint g₂ x₂ hdim₂).symm
           (by
             change Φ x₁ = hyperbolicUniversalCover (E' := E') g₂ x₂ hdim₂
               (lorentzToUpperHalfSpaceIsom h upperHalfSpaceBasePoint)
             rw [← hlift, hyperbolicUniversalCover_basePoint])) β) ↔
      h * (holonomyEquiv (E' := E') g₁ x₁ hdim₁ α).1 * h⁻¹ =
        (holonomyEquiv (E' := E') g₂ x₂ hdim₂ β).1 := by
  let _ : RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x) := ⟨g₁.metric.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y) := ⟨g₂.metric.toRiemannianMetric⟩
  let p₁ := hyperbolicUniversalCover (E' := E') g₁ x₁ hdim₁
  let p₂ := hyperbolicUniversalCover (E' := E') g₂ x₂ hdim₂
  have hcov₁ : IsCoveringMap p₁ := isCoveringMap_hyperbolicUniversalCover g₁ x₁ hdim₁
  have hcov₂ : IsCoveringMap p₂ := isCoveringMap_hyperbolicUniversalCover g₂ x₂ hdim₂
  have hreg₂ : Deck.IsRegular p₂ := isRegular_hyperbolicUniversalCover g₂ x₂ hdim₂
  let p₀ : UpperHalfSpace E' := upperHalfSpaceBasePoint
  let e₁ : p₁ ⁻¹' {x₁} := ⟨p₀, hyperbolicUniversalCover_basePoint g₁ x₁ hdim₁⟩
  let e₂ : p₂ ⁻¹' {x₂} := ⟨p₀, hyperbolicUniversalCover_basePoint g₂ x₂ hdim₂⟩
  let hIso : Isom J (UpperHalfSpace E') := lorentzToUpperHalfSpaceIsom h
  let fΦ : C(M₁, M₂) := Φ.toDiffeomorph.toHomeomorph
  have hfΦ_apply : ∀ x, fΦ x = Φ x := fun _ ↦ rfl
  have hp₂_hIso : p₂ (hIso p₀) = fΦ x₁ := by
    dsimp only [p₂, hIso, p₀]
    rw [hfΦ_apply, ← hlift, hyperbolicUniversalCover_basePoint]
  let γ : Path x₂ (fΦ x₁) :=
    (c.map hcov₂.continuous).cast (hyperbolicUniversalCover_basePoint g₂ x₂ hdim₂).symm
      hp₂_hIso.symm
  have hmon_c : hcov₂.monodromy (.mk γ) e₂ = ⟨hIso p₀, hp₂_hIso⟩ := by
    refine hcov₂.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk c) ?_
    rfl
  have hmon_lhs : (hcov₂.monodromy (FundamentalGroup.map fΦ x₁ α).toPath
      (hcov₂.monodromy (.mk γ) e₂) : UpperHalfSpace E') =
      hIso (lorentzToUpperHalfSpaceIsom (holonomyEquiv (E' := E') g₁ x₁ hdim₁ α).1⁻¹ p₀) := by
    obtain ⟨pα, hpα⟩ := Quotient.exists_rep α.asHom
    have hpα0 : (pα : C(unitInterval, M₁)) 0 = p₁ p₀ := by
      change pα 0 = hyperbolicUniversalCover (E' := E') g₁ x₁ hdim₁ upperHalfSpaceBasePoint
      rw [hyperbolicUniversalCover_basePoint, pα.source]
    let fLift := hcov₁.liftPath pα p₀ hpα0
    have hfLift0 : fLift 0 = p₀ := hcov₁.liftPath_zero pα p₀ hpα0
    have hfLift_comp : ∀ t, p₁ (fLift t) = pα t := fun t ↦
      congrFun (hcov₁.liftPath_lifts pα p₀ hpα0) t
    let Γ₁ : Path p₀ (fLift 1) := ⟨fLift, hfLift0, rfl⟩
    have hfLift1_mem : fLift 1 ∈ p₁ ⁻¹' {x₁} := by
      change p₁ (fLift 1) = x₁
      rw [hfLift_comp 1, pα.target]
    have hmon₁ : hcov₁.monodromy α.toPath e₁ = ⟨fLift 1, hfLift1_mem⟩ := by
      have hαeq : α.toPath = Path.Homotopic.Quotient.mk pα := hpα.symm
      rw [hαeq]
      refine hcov₁.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk Γ₁) ?_
      change Path.Homotopic.Quotient.mk (Γ₁.map hcov₁.continuous) =
        Path.Homotopic.Quotient.mk (pα.cast _ _)
      apply Quotient.sound
      have heqp : Γ₁.map hcov₁.continuous = pα.cast
          (hyperbolicUniversalCover_basePoint g₁ x₁ hdim₁) hfLift1_mem := by
        ext t
        exact hfLift_comp t
      rw [heqp]
    let Γ₂ : Path (hIso p₀) (hIso (fLift 1)) := Γ₁.map hIso.continuous
    have hfLift2_mem : hIso (fLift 1) ∈ p₂ ⁻¹' {fΦ x₁} := by
      change p₂ (hIso (fLift 1)) = fΦ x₁
      dsimp only [p₂, hIso]
      rw [hfΦ_apply, ← hlift]
      have h1 : hyperbolicUniversalCover (E' := E') g₁ x₁ hdim₁ (fLift 1) = pα 1 := hfLift_comp 1
      rw [h1, pα.target]
    have hmap₂ : hcov₂.monodromy (FundamentalGroup.map fΦ x₁ α).toPath
        (hcov₂.monodromy (.mk γ) e₂) = ⟨hIso (fLift 1), hfLift2_mem⟩ := by
      rw [hmon_c]
      refine hcov₂.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk Γ₂) ?_
      have hα_map : (FundamentalGroup.map fΦ x₁ α).toPath =
          Path.Homotopic.Quotient.mk (pα.map fΦ.continuous) := by
        change α.asHom.map fΦ = _
        rw [← hpα]; rfl
      rw [hα_map]
      change Path.Homotopic.Quotient.mk (Γ₂.map hcov₂.continuous) =
        Path.Homotopic.Quotient.mk ((pα.map fΦ.continuous).cast _ _)
      apply Quotient.sound
      have hp_eq : Γ₂.map hcov₂.continuous =
          (pα.map fΦ.continuous).cast hp₂_hIso hfLift2_mem := by
        ext t
        change p₂ (hIso (fLift t)) = fΦ (pα t)
        dsimp only [p₂, hIso]
        rw [hfΦ_apply, ← hlift]
        exact congrArg Φ (hfLift_comp t)
      rw [hp_eq]
    rw [congrArg Subtype.val hmap₂]
    have h1 : fLift 1 = (hcov₁.monodromy α.toPath e₁ : UpperHalfSpace E') :=
      (congrArg Subtype.val hmon₁).symm
    change hIso (fLift 1) = _
    rw [h1, ← holonomyEquiv_inv_smul_basePoint g₁ x₁ hdim₁ α]
  have hmon_rhs : ∀ β' : FundamentalGroup M₂ x₂,
      (hcov₂.monodromy (FundamentalGroup.fundamentalGroupMulEquivOfPath γ β').toPath
        (hcov₂.monodromy (.mk γ) e₂) : UpperHalfSpace E') =
        lorentzToUpperHalfSpaceIsom (holonomyEquiv (E' := E') g₂ x₂ hdim₂ β').1⁻¹ (hIso p₀) := by
    intro β'
    have hbase := hcov₂.monodromy_fundamentalGroupMulEquivOfPath_symm_apply γ
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ β') e₂
    rw [MulEquiv.symm_apply_apply] at hbase
    have hstep : hcov₂.monodromy (FundamentalGroup.fundamentalGroupMulEquivOfPath γ β').toPath
        (hcov₂.monodromy (.mk γ) e₂) =
        hcov₂.monodromy (.mk γ) (hcov₂.monodromy β'.toPath e₂) := by
      have h1 := congrArg (coveringFiberEquiv hcov₂ (.mk γ)) hbase
      rw [Equiv.apply_symm_apply, coveringFiberEquiv_apply] at h1
      exact h1.symm
    rw [hstep]
    let τ₂ : deck p₂ := (hreg₂.fundamentalGroupEquiv hcov₂ e₂ β').unop
    have hτ₂_pt : τ₂.1 p₀ = (hcov₂.monodromy β'.toPath e₂ : UpperHalfSpace E') :=
      hreg₂.fundamentalGroupEquiv_unop_apply hcov₂ e₂ β'
    have hτ₂_eq : deckToLorentz g₂ x₂ hdim₂ τ₂ = (holonomyEquiv (E' := E') g₂ x₂ hdim₂ β').1⁻¹ := by
      change deckToLorentz g₂ x₂ hdim₂ _ = (deckToLorentz g₂ x₂ hdim₂ τ₂⁻¹)⁻¹
      rw [map_inv, inv_inv]
    have hτ₂_mem : τ₂.1 (hIso p₀) ∈ p₂ ⁻¹' {fΦ x₁} := by
      change p₂ (τ₂.1 (hIso p₀)) = fΦ x₁
      have hc2 : p₂ (τ₂.1 (hIso p₀)) = p₂ (hIso p₀) := congrFun (deck.comp_eq τ₂) (hIso p₀)
      rw [hc2, hp₂_hIso]
    have hl : hcov₂.monodromy (.mk γ) (hcov₂.monodromy β'.toPath e₂) =
        ⟨τ₂.1 (hIso p₀), hτ₂_mem⟩ := by
      refine hcov₂.monodromy_eq_of_map_eq
        (Path.Homotopic.Quotient.mk ((c.map τ₂.1.continuous).cast hτ₂_pt.symm rfl)) ?_
      change Path.Homotopic.Quotient.mk (((c.map τ₂.1.continuous).cast hτ₂_pt.symm rfl).map
        hcov₂.continuous) = Path.Homotopic.Quotient.mk (γ.cast _ _)
      apply Quotient.sound
      have heq_p : ((c.map τ₂.1.continuous).cast hτ₂_pt.symm rfl).map hcov₂.continuous =
          γ.cast (hcov₂.monodromy β'.toPath e₂).2 hτ₂_mem := by
        ext t
        exact congrFun (deck.comp_eq τ₂) (c t)
      rw [heq_p]
    rw [congrArg Subtype.val hl, ← hτ₂_eq, lorentzToUpperHalfSpaceIsom_deckToLorentz]
  constructor
  · intro hfg
    have hfg' : FundamentalGroup.map fΦ x₁ α =
        FundamentalGroup.fundamentalGroupMulEquivOfPath γ β := hfg
    have hpt_eq : hIso (lorentzToUpperHalfSpaceIsom
        (holonomyEquiv (E' := E') g₁ x₁ hdim₁ α).1⁻¹ p₀) =
        lorentzToUpperHalfSpaceIsom (holonomyEquiv (E' := E') g₂ x₂ hdim₂ β).1⁻¹ (hIso p₀) := by
      rw [← hmon_lhs, hfg', hmon_rhs β]
    have hcomp_p₂ : ∀ q, p₂ (lorentzToUpperHalfSpaceIsom
        (h * (holonomyEquiv (E' := E') g₁ x₁ hdim₁ α).1⁻¹ * h⁻¹) q) = p₂ q := fun q ↦ by
      have hsymm : (hIso.symm : UpperHalfSpace E' → UpperHalfSpace E') =
          lorentzToUpperHalfSpaceIsom h⁻¹ :=
        funext fun u ↦ by
          apply hIso.injective
          simp [hIso, lorentzToUpperHalfSpaceIsom_apply, ← mul_smul]
      have h1 : lorentzToUpperHalfSpaceIsom
          (h * (holonomyEquiv (E' := E') g₁ x₁ hdim₁ α).1⁻¹ * h⁻¹) q =
          hIso (lorentzToUpperHalfSpaceIsom (holonomyEquiv (E' := E') g₁ x₁ hdim₁ α).1⁻¹
            (hIso.symm q)) := by
        simp [hIso, hsymm, lorentzToUpperHalfSpaceIsom_apply, mul_smul]
      rw [h1]
      dsimp only [p₂, hIso]
      rw [← hlift, hyperbolicUniversalCover_comp_holonomy g₁ x₁ hdim₁
        (inv_mem (holonomyEquiv (E' := E') g₁ x₁ hdim₁ α).2), hlift]
      change hyperbolicUniversalCover (E' := E') g₂ x₂ hdim₂ (hIso (hIso.symm q)) = _
      rw [hIso.apply_symm_apply]
    let τ' : deck p₂ :=
      ⟨(lorentzToUpperHalfSpaceIsom
          (h * (holonomyEquiv (E' := E') g₁ x₁ hdim₁ α).1⁻¹ * h⁻¹)).toDiffeomorph.toHomeomorph,
        funext hcomp_p₂⟩
    have hτ'_lor : deckToLorentz g₂ x₂ hdim₂ τ' =
        h * (holonomyEquiv (E' := E') g₁ x₁ hdim₁ α).1⁻¹ * h⁻¹ := by
      apply (upperHalfSpaceIsomMulEquivLorentz (E := E')).symm.injective
      apply RiemannianIsometry.ext
      intro q
      change lorentzToUpperHalfSpaceIsom (deckToLorentz g₂ x₂ hdim₂ τ') q = _
      rw [lorentzToUpperHalfSpaceIsom_deckToLorentz]
      rfl
    have hmem_τ' : h * (holonomyEquiv (E' := E') g₁ x₁ hdim₁ α).1⁻¹ * h⁻¹ ∈
        holonomySubgroup g₂ x₂ hdim₂ := ⟨τ', hτ'_lor⟩
    have hfix : (holonomyEquiv (E' := E') g₂ x₂ hdim₂ β).1 *
        (h * (holonomyEquiv (E' := E') g₁ x₁ hdim₁ α).1⁻¹ * h⁻¹) = 1 := by
      refine holonomySubgroup_free_action g₂ x₂ hdim₂
        (mul_mem (holonomyEquiv (E' := E') g₂ x₂ hdim₂ β).2 hmem_τ') (q := hIso p₀) ?_
      have hact : lorentzToUpperHalfSpaceIsom
          (h * (holonomyEquiv (E' := E') g₁ x₁ hdim₁ α).1⁻¹ * h⁻¹) (hIso p₀) =
          hIso (lorentzToUpperHalfSpaceIsom
            (holonomyEquiv (E' := E') g₁ x₁ hdim₁ α).1⁻¹ p₀) := by
        simp [hIso, lorentzToUpperHalfSpaceIsom_apply, mul_smul]
      rw [lorentzToUpperHalfSpaceIsom_mul_apply, hact, hpt_eq,
        ← lorentzToUpperHalfSpaceIsom_mul_apply, mul_inv_cancel,
        lorentzToUpperHalfSpaceIsom_apply, one_smul, hyperboloidToUpperHalfSpace_cayley]
    have hinv_eq : (h * (holonomyEquiv (E' := E') g₁ x₁ hdim₁ α).1 * h⁻¹)⁻¹ =
        (holonomyEquiv (E' := E') g₂ x₂ hdim₂ β).1⁻¹ := by
      calc (h * (holonomyEquiv (E' := E') g₁ x₁ hdim₁ α).1 * h⁻¹)⁻¹
          = h * (holonomyEquiv (E' := E') g₁ x₁ hdim₁ α).1⁻¹ * h⁻¹ := by group
        _ = (holonomyEquiv (E' := E') g₂ x₂ hdim₂ β).1⁻¹ := eq_inv_of_mul_eq_one_right hfix
    exact inv_injective hinv_eq
  · intro hconj_eq
    have hq_eq : (hcov₂.monodromy (FundamentalGroup.map fΦ x₁ α).toPath
        (hcov₂.monodromy (.mk γ) e₂) : UpperHalfSpace E') =
        (hcov₂.monodromy (FundamentalGroup.fundamentalGroupMulEquivOfPath γ β).toPath
          (hcov₂.monodromy (.mk γ) e₂) : UpperHalfSpace E') := by
      rw [hmon_lhs, hmon_rhs β, ← hconj_eq]
      have hinv : (h * (holonomyEquiv (E' := E') g₁ x₁ hdim₁ α).1 * h⁻¹)⁻¹ =
          h * (holonomyEquiv (E' := E') g₁ x₁ hdim₁ α).1⁻¹ * h⁻¹ := by group
      rw [hinv]
      simp [hIso, lorentzToUpperHalfSpaceIsom_apply, mul_smul]
    let e' : p₂ ⁻¹' {fΦ x₁} := hcov₂.monodromy (.mk γ) e₂
    have heq_f : hcov₂.monodromy (FundamentalGroup.map fΦ x₁ α).toPath e' =
        hcov₂.monodromy (FundamentalGroup.fundamentalGroupMulEquivOfPath γ β).toPath e' :=
      Subtype.ext hq_eq
    change FundamentalGroup.map fΦ x₁ α =
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ β
    apply (hreg₂.fundamentalGroupEquiv hcov₂ e').injective
    apply MulOpposite.unop_injective
    have hcancel := Deck.isCancelSMul hcov₂
    apply hcancel.right_cancel _ _ e'.1
    have h1 := hreg₂.fundamentalGroupEquiv_unop_apply hcov₂ e' (FundamentalGroup.map fΦ x₁ α)
    have h2 := hreg₂.fundamentalGroupEquiv_unop_apply hcov₂ e'
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ β)
    exact h1.trans ((congrArg Subtype.val heq_f).trans h2.symm)

/-- The descended isometry `descendIsometryOfLorentzConj` induces the given fundamental group
isomorphism `φ`. -/
theorem inducesFundamentalGroupIso_descendIsometryOfLorentzConj
    (g₁ : HyperbolicMetric (I := I₁) (M := M₁)) (g₂ : HyperbolicMetric (I := I₂) (M := M₂))
    (x₁ : M₁) (x₂ : M₂)
    (hdim₁ : Module.finrank ℝ P = Module.finrank ℝ E₁)
    (hdim₂ : Module.finrank ℝ P = Module.finrank ℝ E₂)
    (φ : FundamentalGroup M₁ x₁ ≃* FundamentalGroup M₂ x₂)
    (h : OrthochronousLorentz P)
    (hconj : ∀ α : FundamentalGroup M₁ x₁,
      h * (holonomyEquiv (E' := E') g₁ x₁ hdim₁ α).1 * h⁻¹ =
        (holonomyEquiv (E' := E') g₂ x₂ hdim₂ (φ α)).1) :
    HyperbolicMetric.InducesFundamentalGroupIso g₁ g₂ x₁ x₂ φ
      (descendIsometryOfLorentzConj g₁ g₂ x₁ x₂ hdim₁ hdim₂ φ h hconj) := by
  let _ : RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x) := ⟨g₁.metric.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y) := ⟨g₂.metric.toRiemannianMetric⟩
  rw [HyperbolicMetric.inducesFundamentalGroupIso_iff]
  let c : Path (upperHalfSpaceBasePoint (E := E'))
      (lorentzToUpperHalfSpaceIsom h upperHalfSpaceBasePoint) :=
    PathConnectedSpace.somePath _ _
  have hlift := descendIsometryOfLorentzConj_comp g₁ g₂ x₁ x₂ hdim₁ hdim₂ φ h hconj
  refine ⟨(c.map (isCoveringMap_hyperbolicUniversalCover g₂ x₂ hdim₂).continuous).cast
    (hyperbolicUniversalCover_basePoint g₂ x₂ hdim₂).symm
    (by rw [← hlift, hyperbolicUniversalCover_basePoint]), fun α ↦ ?_⟩
  exact (fundamentalGroup_map_eq_iff_lorentz_conj g₁ g₂ x₁ x₂ hdim₁ hdim₂
    (descendIsometryOfLorentzConj g₁ g₂ x₁ x₂ hdim₁ hdim₂ φ h hconj) h hlift c α (φ α)).mpr
    (hconj α)

/-- **Lifting of a hyperbolic isometry inducing `φ`**: every `Φ : IsometryBetween g₁ g₂`
inducing `φ : π₁(M₁, x₁) ≃* π₁(M₂, x₂)` lifts to an element `h ∈ O⁺(WithLp 2 (E' × ℝ))`
conjugating `holonomyEquiv g₁ x₁ hdim₁` to `holonomyEquiv g₂ x₂ hdim₂ ∘ φ`. -/
theorem exists_lorentzLift_of_inducesFundamentalGroupIso
    (g₁ : HyperbolicMetric (I := I₁) (M := M₁)) (g₂ : HyperbolicMetric (I := I₂) (M := M₂))
    (x₁ : M₁) (x₂ : M₂)
    (hdim₁ : Module.finrank ℝ P = Module.finrank ℝ E₁)
    (hdim₂ : Module.finrank ℝ P = Module.finrank ℝ E₂)
    (φ : FundamentalGroup M₁ x₁ ≃* FundamentalGroup M₂ x₂)
    (Φ : HyperbolicMetric.IsometryBetween g₁ g₂)
    (hΦ : HyperbolicMetric.InducesFundamentalGroupIso g₁ g₂ x₁ x₂ φ Φ) :
    ∃ h : OrthochronousLorentz P,
      (∀ q : UpperHalfSpace E',
        Φ (hyperbolicUniversalCover (E' := E') g₁ x₁ hdim₁ q) =
          hyperbolicUniversalCover (E' := E') g₂ x₂ hdim₂ (lorentzToUpperHalfSpaceIsom h q)) ∧
      (∀ α : FundamentalGroup M₁ x₁,
        h * (holonomyEquiv (E' := E') g₁ x₁ hdim₁ α).1 * h⁻¹ =
          (holonomyEquiv (E' := E') g₂ x₂ hdim₂ (φ α)).1) := by
  let _ : RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x) := ⟨g₁.metric.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y) := ⟨g₂.metric.toRiemannianMetric⟩
  rw [HyperbolicMetric.inducesFundamentalGroupIso_iff] at hΦ
  rcases hΦ with ⟨γ, hγ⟩
  let p₁ := hyperbolicUniversalCover (E' := E') g₁ x₁ hdim₁
  let p₂ := hyperbolicUniversalCover (E' := E') g₂ x₂ hdim₂
  have hcov₂ : IsCoveringMap p₂ := isCoveringMap_hyperbolicUniversalCover g₂ x₂ hdim₂
  let p₀ : UpperHalfSpace E' := upperHalfSpaceBasePoint
  have hγ0 : (γ : C(unitInterval, M₂)) 0 = p₂ p₀ := by
    change γ 0 = hyperbolicUniversalCover (E' := E') g₂ x₂ hdim₂ upperHalfSpaceBasePoint
    rw [hyperbolicUniversalCover_basePoint, γ.source]
  let c : Path p₀ (hcov₂.liftPath γ p₀ hγ0 1) :=
    ⟨hcov₂.liftPath γ p₀ hγ0, hcov₂.liftPath_zero γ p₀ hγ0, rfl⟩
  set q₂ := c 1
  have hq₂ : p₂ q₂ = Φ (p₁ p₀) := by
    have hl : p₂ (hcov₂.liftPath γ p₀ hγ0 1) = γ 1 := congrFun (hcov₂.liftPath_lifts γ p₀ hγ0) 1
    change p₂ (hcov₂.liftPath γ p₀ hγ0 1) = Φ (p₁ p₀)
    rw [hl, γ.target]
    exact congrArg Φ (hyperbolicUniversalCover_basePoint g₁ x₁ hdim₁).symm
  let M₂' := WithInteriorCharts I₂ M₂
  let g₂' := WithInteriorCharts.pullbackHyperbolicMetric I₂ M₂ g₂
  let _ : RiemannianBundle (fun y : M₂' ↦ TangentSpace 𝓘(ℝ, E₂) y) :=
    ⟨g₂'.metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E₂ (fun y : M₂' ↦ TangentSpace 𝓘(ℝ, E₂) y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, E₂)) (n := ∞) (F := E₂) (V := fun y : M₂' ↦ TangentSpace 𝓘(ℝ, E₂) y)
  let _ : MetricSpace M₂' := MetricSpace.ofRiemannianMetric 𝓘(ℝ, E₂) M₂'
  have _ : CompleteSpace M₂' := g₂'.complete
  let ψ : RiemannianIsometry I₂ 𝓘(ℝ, E₂) M₂ M₂' := WithInteriorCharts.riemannianIsometry I₂ M₂ g₂
  have hloc₁ : IsLocalRiemannianIsometry J 𝓘(ℝ, E₂) (ψ ∘ Φ ∘ p₁) :=
    (ψ.isLocalRiemannianIsometry.comp Φ.isLocalRiemannianIsometry).comp
      (isLocalRiemannianIsometry_hyperbolicUniversalCover g₁ x₁ hdim₁)
  have hloc₂ : IsLocalRiemannianIsometry J 𝓘(ℝ, E₂) (ψ ∘ p₂) :=
    ψ.isLocalRiemannianIsometry.comp
      (isLocalRiemannianIsometry_hyperbolicUniversalCover g₂ x₂ hdim₂)
  have hpt_eq : (ψ ∘ Φ ∘ p₁) p₀ = (ψ ∘ p₂) q₂ := congrArg ψ hq₂.symm
  have hL_aux : ∀ {y₁ y₂ : M₂'} (_hy : y₁ = y₂)
      (L₁ : TangentSpace J p₀ ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E₂) y₁)
      (L₂ : TangentSpace J q₂ ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E₂) y₂),
      ∃ L : TangentSpace J p₀ ≃ₗᵢ[ℝ] TangentSpace J q₂,
        ∀ v, TotalSpace.mk' E₂ y₂ (L₂ (L v)) = TotalSpace.mk' E₂ y₁ (L₁ v) := by
    rintro y₁ _ rfl L₁ L₂
    exact ⟨L₁.trans L₂.symm, fun v ↦ by simp⟩
  obtain ⟨L, hL_raw⟩ :=
    hL_aux hpt_eq (mfderivLinearIsometryEquiv hloc₁ p₀) (mfderivLinearIsometryEquiv hloc₂ q₂)
  let _ : MetricSpace (UpperHalfSpace E') :=
    MetricSpace.ofRiemannianMetric J (UpperHalfSpace E')
  have _ : CompleteSpace (UpperHalfSpace E') := UpperHalfSpace.completeSpace_of_riemannianMetric
  have hdev_loc : IsLocalRiemannianIsometry J J (developingMap p₀ q₂ L) :=
    isLocalRiemannianIsometry_developingMap (UpperHalfSpace.hasConstantSectionalCurvature (E := E'))
      p₀ q₂ L
  let Φtilde : Isom J (UpperHalfSpace E') := hdev_loc.toRiemannianIsometry
  have hΦtilde_eq : (Φtilde : UpperHalfSpace E' → UpperHalfSpace E') = developingMap p₀ q₂ L :=
    funext hdev_loc.coe_toRiemannianIsometry
  have hΦtilde_p₀ : Φtilde p₀ = q₂ := by rw [hΦtilde_eq, developingMap_basePoint]
  have hcomp' : (ψ ∘ p₂) ∘ Φtilde = ψ ∘ Φ ∘ p₁ := by
    refine eq_of_isLocalRiemannianIsometry_eq_at_point
      (hloc₂.comp Φtilde.isLocalRiemannianIsometry) hloc₁ p₀ fun v ↦ ?_
    have hmd := mfderiv_comp_apply (I := J) (I' := J) (I'' := 𝓘(ℝ, E₂)) p₀
      (hloc₂.mdifferentiableAt (Φtilde p₀)) (Φtilde.mdifferentiable p₀) v
    have hdΦ : mfderiv J J (Φtilde : UpperHalfSpace E' → UpperHalfSpace E') p₀ v = L v := by
      rw [hΦtilde_eq, mfderiv_developingMap_basePoint]; rfl
    have hL_spec : TotalSpace.mk' E₂ ((ψ ∘ p₂) q₂) (mfderiv J 𝓘(ℝ, E₂) (ψ ∘ p₂) q₂ (L v)) =
        TotalSpace.mk' E₂ ((ψ ∘ Φ ∘ p₁) p₀) (mfderiv J 𝓘(ℝ, E₂) (ψ ∘ Φ ∘ p₁) p₀ v) := by
      simpa only [mfderivLinearIsometryEquiv_apply] using hL_raw v
    change TotalSpace.mk' E₂ ((ψ ∘ p₂) (Φtilde p₀)) (mfderiv J 𝓘(ℝ, E₂) ((ψ ∘ p₂) ∘ Φtilde) p₀ v)
      = _
    rw [hmd, ← hL_spec]
    revert hdΦ
    generalize Φtilde p₀ = qx at hΦtilde_p₀ ⊢
    subst hΦtilde_p₀
    intro hdΦ
    rw [hdΦ]
  let h : OrthochronousLorentz P := upperHalfSpaceIsomMulEquivLorentz (E := E') Φtilde
  have hIso_eq : lorentzToUpperHalfSpaceIsom h = Φtilde :=
    (upperHalfSpaceIsomMulEquivLorentz (E := E')).symm_apply_apply Φtilde
  have hlift : ∀ q : UpperHalfSpace E', Φ (p₁ q) = p₂ (lorentzToUpperHalfSpaceIsom h q) := by
    intro q
    rw [hIso_eq]
    exact ψ.injective (congrFun hcomp'.symm q)
  refine ⟨h, hlift, fun α ↦ ?_⟩
  let c' : Path p₀ (lorentzToUpperHalfSpaceIsom h p₀) :=
    c.cast rfl (by rw [hIso_eq, hΦtilde_p₀]; rfl)
  let γ' : Path x₂ ((Φ.toDiffeomorph.toHomeomorph : C(M₁, M₂)) x₁) :=
    (c'.map hcov₂.continuous).cast (hyperbolicUniversalCover_basePoint g₂ x₂ hdim₂).symm
      (by
        change Φ x₁ = p₂ (lorentzToUpperHalfSpaceIsom h p₀)
        rw [← hlift]
        exact congrArg Φ (hyperbolicUniversalCover_basePoint g₁ x₁ hdim₁).symm)
  have hγ_eq : γ' = γ := by
    ext t
    exact congrFun (hcov₂.liftPath_lifts γ p₀ hγ0) t
  exact (fundamentalGroup_map_eq_iff_lorentz_conj g₁ g₂ x₁ x₂ hdim₁ hdim₂ Φ h hlift c' α
    (φ α)).mp (by
      change FundamentalGroup.map (Φ.toDiffeomorph.toHomeomorph : C(M₁, M₂)) x₁ α =
        FundamentalGroup.fundamentalGroupMulEquivOfPath γ' (φ α)
      rw [hγ_eq]
      exact hγ α)

end EquivariantDescent

/-! ### 2. Local Riemannian Isometry Volume Preservation and Exact Borel Fundamental Domain -/

section VolumeAndFundamentalDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- Chart-level volume preservation for a differentiable inner-product-preserving map between
equal-dimensional manifolds with possibly distinct model spaces `E` and `F`. -/
theorem chartRiemannianVolume_image_of_inner_mfderiv_finrank
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {Φ : M → N} {α : M} {β : N} {s : Set M}
    (hs : MeasurableSet s) (hΦs : MeasurableSet (Φ '' s)) (hinj : InjOn Φ s)
    (hsα : s ⊆ (chartAt H α).source) (hsβ : MapsTo Φ s (chartAt H' β).source)
    (hΦ : ∀ x ∈ s, MDifferentiableAt I J Φ x)
    (hinner : ∀ x ∈ s, ∀ v w : TangentSpace I x,
      ⟪mfderiv I J Φ x v, mfderiv I J Φ x w⟫_ℝ = ⟪v, w⟫_ℝ) :
    chartRiemannianVolume (I := J) β (Φ '' s) = chartRiemannianVolume (I := I) α s := by
  let bE := Module.finBasis ℝ E
  let bF := Module.finBasis ℝ F
  let eLin : E ≃ₗ[ℝ] F := bE.equiv bF (finCongr hdim)
  let e : E ≃L[ℝ] F := eLin.toContinuousLinearEquiv
  have he_basis : bE.map eLin = bF.reindex (finCongr hdim).symm := by
    ext i
    simp [eLin]
  have he_haar : Measure.map e bE.addHaar = bF.addHaar := by
    rw [Module.Basis.map_addHaar bE e]
    change (bE.map eLin).addHaar = bF.addHaar
    rw [he_basis, Module.Basis.addHaar_reindex]
  have hsα' : s ⊆ (extChartAt I α).source := by rwa [extChartAt_source]
  have hsβ' : Φ '' s ⊆ (extChartAt J β).source := by
    rw [extChartAt_source]; exact hsβ.image_subset
  rw [chartRiemannianVolume_apply β hΦs, chartRiemannianVolume_apply α hs,
    inter_eq_left.2 hsα', inter_eq_left.2 hsβ']
  let A := extChartAt I α '' s
  let g := e.symm ∘ extChartAt J β ∘ Φ ∘ (extChartAt I α).symm
  have hA : MeasurableSet A := hs.image_extChartAt α hsα'
  have hA_range : A ⊆ range I :=
    (image_mono hsα').trans ((extChartAt I α).image_source_eq_target.subset.trans
      (extChartAt_target_subset_range α))
  have himage : e '' (g '' A) = extChartAt J β '' (Φ '' s) := by
    ext z
    simp only [mem_image, A, g, Function.comp_apply]
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      rw [(extChartAt I α).left_inv (hsα' hx), e.apply_symm_apply]
      exact ⟨Φ x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨e.symm (extChartAt J β (Φ x)),
        ⟨extChartAt I α x, ⟨x, hx, rfl⟩, by rw [(extChartAt I α).left_inv (hsα' hx)]⟩,
        e.apply_symm_apply _⟩
  have hB_meas : MeasurableSet (extChartAt J β '' (Φ '' s)) := hΦs.image_extChartAt β hsβ'
  have hinjA : InjOn g A := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ h
    simp only [g, Function.comp_apply, (extChartAt I α).left_inv (hsα' hx),
      (extChartAt I α).left_inv (hsα' hx')] at h
    exact congrArg (extChartAt I α) (hinj hx hx' ((extChartAt J β).injOn
      (hsβ' (mem_image_of_mem Φ hx)) (hsβ' (mem_image_of_mem Φ hx')) (e.symm.injective h)))
  have hderiv (x : M) (hx : x ∈ s) :
      HasFDerivWithinAt g
        (e.symm.toContinuousLinearMap ∘L mfderiv J 𝓘(ℝ, F) (extChartAt J β) (Φ x) ∘L
          mfderiv I J Φ x ∘L
          mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (range I) (extChartAt I α x) :
            E →L[ℝ] E) (range I) (extChartAt I α x) :=
    e.symm.hasFDerivAt.comp_hasFDerivWithinAt (extChartAt I α x)
      ((hΦ x hx).hasMFDerivAt.hasFDerivWithinAt_of_mem_source (hsα hx) (hsβ hx))
  have hdens : ∀ x ∈ s,
      chartVolumeDensity (I := I) α x =
        |(e.symm.toContinuousLinearMap ∘L mfderiv J 𝓘(ℝ, F) (extChartAt J β) (Φ x) ∘L
          mfderiv I J Φ x ∘L
          mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (range I) (extChartAt I α x)).det| *
          chartVolumeDensity (I := J) β (Φ x) := fun x hx ↦ by
    have hα : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hsα hx
    have hβ : Φ x ∈ (trivializationAt F (TangentSpace J) β).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hsβ hx
    set bα := (trivializationAt E (TangentSpace I) α).basisAt bE hα
    set bβ := (trivializationAt F (TangentSpace J) β).basisAt bF hβ
    set L : E →L[ℝ] E := e.symm.toContinuousLinearMap ∘L
      mfderiv J 𝓘(ℝ, F) (extChartAt J β) (Φ x) ∘L mfderiv I J Φ x ∘L
      mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (range I) (extChartAt I α x)
    have hmat : LinearMap.toMatrix bα bβ (mfderiv I J Φ x).toLinearMap =
        Matrix.reindex (finCongr hdim) (Equiv.refl _)
          (LinearMap.toMatrix bE bE L.toLinearMap) := by
      ext k i
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
        LinearMap.toMatrix_apply, bα, bβ, Trivialization.basisAt, Module.Basis.map_apply,
        Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
        Trivialization.linearEquivAt_symm_apply, Trivialization.linearEquivAt_apply]
      rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hβ,
        ← Trivialization.symmL_apply (R := ℝ) _ hα, TangentBundle.symmL_trivializationAt (hsα hx),
        TangentBundle.continuousLinearMapAt_trivializationAt (hsβ hx)]
      have harg : (mfderiv J 𝓘(ℝ, F) (extChartAt J β) (Φ x)
          (mfderiv I J Φ x
            (mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (range I) (extChartAt I α x)
              (bE i))) : F) = e (L (bE i)) :=
        (e.apply_symm_apply _).symm
      change bF.repr (mfderiv J 𝓘(ℝ, F) (extChartAt J β) (Φ x)
        (mfderiv I J Φ x
          (mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (range I) (extChartAt I α x)
            (bE i))) : F) k = bE.repr (L (bE i)) ((finCongr hdim).symm k)
      rw [harg]
      have hrepr : bF.repr (e (L (bE i))) k =
          (bE.map eLin).repr (eLin (L (bE i))) ((finCongr hdim).symm k) := by
        rw [he_basis, Module.Basis.repr_reindex]
        change bF.repr (eLin (L (bE i))) k =
          (Finsupp.equivMapDomain (finCongr hdim).symm (bF.repr (eLin (L (bE i)))))
            ((finCongr hdim).symm k)
        simp [Finsupp.equivMapDomain_apply]
      rw [hrepr, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    have hform : innerₗ (TangentSpace I x) = LinearMap.BilinForm.comp
        (innerₗ (TangentSpace J (Φ x))) (mfderiv I J Φ x).toLinearMap
        (mfderiv I J Φ x).toLinearMap := by
      ext u v
      simp [hinner x hx]
    have hreind : (Matrix.reindex (finCongr hdim) (Equiv.refl _)
        (LinearMap.toMatrix bE bE L.toLinearMap)).transpose *
        (LinearMap.BilinForm.toMatrix bβ (innerₗ (TangentSpace J (Φ x)))) *
        Matrix.reindex (finCongr hdim) (Equiv.refl _)
          (LinearMap.toMatrix bE bE L.toLinearMap) =
        (LinearMap.toMatrix bE bE L.toLinearMap).transpose *
        (Matrix.reindex (finCongr hdim).symm (finCongr hdim).symm
          (LinearMap.BilinForm.toMatrix bβ (innerₗ (TangentSpace J (Φ x))))) *
        LinearMap.toMatrix bE bE L.toLinearMap := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm]
      refine Fintype.sum_equiv (finCongr hdim).symm _ _ fun k ↦ ?_
      congr 1
      refine Fintype.sum_equiv (finCongr hdim).symm _ _ fun l ↦ ?_
      simp
    have hdet : (chartGramMatrix (I := I) α x).det =
        L.det ^ 2 * (chartGramMatrix (I := J) β (Φ x)).det := by
      rw [chartGramMatrix_eq_toMatrix α hα, chartGramMatrix_eq_toMatrix β hβ, hform,
        LinearMap.BilinForm.toMatrix_comp bβ bα, hmat, hreind, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_transpose, Matrix.det_reindex_self, LinearMap.det_toMatrix,
        ContinuousLinearMap.det]
      ring
    rw [chartVolumeDensity_def, hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
      chartVolumeDensity_def]
    rfl
  have hpre : e ⁻¹' (extChartAt J β '' (Φ '' s)) = g '' A := by
    rw [← himage]
    exact Set.preimage_image_eq _ e.injective
  have hchange_e :
      ∫⁻ y in extChartAt J β '' (Φ '' s),
        ENNReal.ofReal (chartVolumeDensity (I := J) β ((extChartAt J β).symm y)) ∂bF.addHaar =
      ∫⁻ x in g '' A,
        ENNReal.ofReal (chartVolumeDensity (I := J) β ((extChartAt J β).symm (e x)))
          ∂bE.addHaar := by
    rw [← he_haar, ← lintegral_indicator hB_meas]
    change ∫⁻ y, _ ∂(Measure.map (e.toHomeomorph.toMeasurableEquiv) bE.addHaar) = _
    rw [MeasureTheory.lintegral_map_equiv _ e.toHomeomorph.toMeasurableEquiv,
      ← lintegral_indicator (hpre ▸ hB_meas.preimage e.continuous.measurable)]
    refine lintegral_congr fun x ↦ ?_
    change ((extChartAt J β '' (Φ '' s)).indicator
      (fun y ↦ ENNReal.ofReal (chartVolumeDensity (I := J) β ((extChartAt J β).symm y)))) (e x) =
      ((g '' A).indicator
        (fun x ↦ ENNReal.ofReal (chartVolumeDensity (I := J) β ((extChartAt J β).symm (e x))))) x
    by_cases hx : x ∈ g '' A
    · have hex : e x ∈ extChartAt J β '' (Φ '' s) := by rwa [← mem_preimage, hpre]
      rw [Set.indicator_of_mem hex, Set.indicator_of_mem hx]
    · have hex : e x ∉ extChartAt J β '' (Φ '' s) := by rwa [← mem_preimage, hpre]
      rw [Set.indicator_of_notMem hex, Set.indicator_of_notMem hx]
  rw [hchange_e, lintegral_image_eq_lintegral_abs_det_fderiv_mul bE.addHaar hA
    (f' := fun y ↦ fderivWithin ℝ g (range I) y) ?_ hinjA]
  · apply setLIntegral_congr_fun hA
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [(hderiv x hx).fderivWithin (I.uniqueDiffOn _ (hA_range (mem_image_of_mem _ hx))),
      (extChartAt I α).left_inv (hsα' hx)]
    simp only [g, Function.comp_apply, (extChartAt I α).left_inv (hsα' hx), e.apply_symm_apply,
      (extChartAt J β).left_inv (hsβ' (mem_image_of_mem Φ hx))]
    rw [hdens x hx, ENNReal.ofReal_mul (abs_nonneg _)]
    rfl
  · rintro _ ⟨x, hx, rfl⟩
    exact (hderiv x hx).differentiableWithinAt.hasFDerivWithinAt.mono hA_range

/-- **Local Riemannian isometry volume preservation** (across equal-dimensional model spaces):
if `f : M → N` is a local Riemannian isometry between Lindelöf boundaryless equal-dimensional
smooth Riemannian manifolds and `s ⊆ M` is measurable with `InjOn f s`, then `f '' s` has the
same Riemannian volume as `s`. -/
theorem riemannianVolume_image_of_isLocalRiemannianIsometry
    [LindelofSpace M] [LindelofSpace N]
    [BoundarylessManifold I M]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {f : M → N} (hf : IsLocalRiemannianIsometry I J f)
    {s : Set M} (hs : MeasurableSet s) (hinj : InjOn f s) :
    riemannianVolume J N (f '' s) = riemannianVolume I M s := by
  have hlocD : IsLocalDiffeomorph I J ∞ f :=
    isLocalDiffeomorph_of_mfderiv_eq hf.contMDiff (by simp) fun x ↦
      ⟨(hf.isInvertible_mfderiv x).choose, (hf.isInvertible_mfderiv x).choose_spec⟩
  have hopen_map : IsOpenMap f := hlocD.isLocalHomeomorph.isOpenMap
  have hcov_pt : ∀ x : M, ∃ U : Set M, x ∈ U ∧ IsOpen U ∧ U ⊆ (chartAt H x).source ∧
      MapsTo f U (chartAt H' (f x)).source ∧ U ⊆ (hlocD x).localInverse.target := fun x ↦ by
    let loc := hlocD x
    let U := (chartAt H x).source ∩ f ⁻¹' (chartAt H' (f x)).source ∩ loc.localInverse.target
    refine ⟨U, ⟨⟨mem_chart_source H x, mem_chart_source H' (f x)⟩,
      loc.localInverse_mem_target⟩, ?_, ?_, ?_, ?_⟩
    · exact ((chartAt H x).open_source.inter
        ((chartAt H' (f x)).open_source.preimage hf.contMDiff.continuous)).inter
        loc.localInverse.open_target
    · exact fun y hy ↦ hy.1.1
    · exact fun y hy ↦ hy.1.2
    · exact fun y hy ↦ hy.2
  choose U hxU hUopen hUsrc hUtgt hUloc using hcov_pt
  obtain ⟨t, ht, hcover⟩ := LindelofSpace.elim_nhds_subcover U fun x ↦ (hUopen x).mem_nhds (hxU x)
  rcases t.eq_empty_or_nonempty with rfl | hne
  · simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty] at hcover
    have hs_emp : s = ∅ := Set.eq_empty_of_subset (hcover.symm ▸ subset_univ s) rfl
    simp [hs_emp]
  · obtain ⟨seq, hseq⟩ := ht.exists_eq_range hne
    let A : ℕ → Set M := disjointed (fun k ↦ U (seq k))
    have hA_meas : ∀ k, MeasurableSet (A k) :=
      MeasurableSet.disjointed fun k ↦ (hUopen (seq k)).measurableSet
    have hA_disj : Pairwise (Function.onFun Disjoint A) := disjoint_disjointed _
    have hA_union : ⋃ k, A k = Set.univ := by
      rw [iUnion_disjointed, ← hcover]
      ext x
      simp [hseq]
    have hs_decomp : s = ⋃ k, s ∩ A k := by rw [← inter_iUnion, hA_union, inter_univ]
    have hfs_decomp : f '' s = ⋃ k, f '' (s ∩ A k) := by
      conv_lhs => rw [hs_decomp]
      exact image_iUnion
    have hfs_disj : Pairwise (Function.onFun Disjoint fun k ↦ f '' (s ∩ A k)) := fun i j hij ↦ by
      change Disjoint (f '' (s ∩ A i)) (f '' (s ∩ A j))
      rw [Set.disjoint_left]
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      have hba : a = b := hinj ha.1 hb.1 hab.symm
      subst hba
      exact Set.disjoint_left.mp (hA_disj hij) ha.2 hb.2
    have hfs_meas : ∀ k, MeasurableSet (f '' (s ∩ A k)) := fun k ↦ by
      let loc := hlocD (seq k)
      have hsub : s ∩ A k ⊆ U (seq k) := inter_subset_right.trans (disjointed_subset _ k)
      have heq : f '' (s ∩ A k) = f '' U (seq k) ∩ loc.localInverse ⁻¹' (s ∩ A k) := by
        ext y
        constructor
        · rintro ⟨a, ha, rfl⟩
          refine ⟨⟨a, hsub ha, rfl⟩, ?_⟩
          have haloc : a ∈ loc.localInverse.target := hUloc (seq k) (hsub ha)
          simpa [loc.localInverse_left_inv haloc] using ha
        · rintro ⟨⟨a, haU, rfl⟩, hpre⟩
          have haloc : a ∈ loc.localInverse.target := hUloc (seq k) haU
          rw [mem_preimage, loc.localInverse_left_inv haloc] at hpre
          exact ⟨a, hpre, rfl⟩
      have hopen_img : IsOpen (f '' U (seq k)) := hopen_map _ (hUopen (seq k))
      have hsub_src : f '' U (seq k) ⊆ loc.localInverse.source := by
        rintro _ ⟨a, haU, rfl⟩
        have haloc : a ∈ loc.localInverse.target := hUloc (seq k) haU
        have hmt : loc.localInverse.symm a ∈ loc.localInverse.source :=
          loc.localInverse.map_target haloc
        have hfa : f (loc.localInverse (loc.localInverse.symm a)) = loc.localInverse.symm a :=
          loc.localInverse_right_inv hmt
        have hri : loc.localInverse (loc.localInverse.symm a) = a :=
          loc.localInverse.right_inv haloc
        rw [hri] at hfa
        rwa [hfa]
      have hcont_on : ContinuousOn loc.localInverse (f '' U (seq k)) :=
        loc.localInverse.toOpenPartialHomeomorph.continuousOn.mono hsub_src
      have hmeas_sub : MeasurableSet
          ((Subtype.val : f '' U (seq k) → N) ⁻¹' (loc.localInverse ⁻¹' (s ∩ A k))) :=
        (hs.inter (hA_meas k)).preimage hcont_on.domRestrict.measurable
      have himg_eq : (Subtype.val : f '' U (seq k) → N) ''
          ((Subtype.val : f '' U (seq k) → N) ⁻¹' (loc.localInverse ⁻¹' (s ∩ A k))) =
          f '' U (seq k) ∩ loc.localInverse ⁻¹' (s ∩ A k) := by
        ext y
        constructor
        · rintro ⟨⟨z, hz⟩, hmem, rfl⟩; exact ⟨hz, hmem⟩
        · rintro ⟨hy1, hy2⟩; exact ⟨⟨y, hy1⟩, hy2, rfl⟩
      rw [heq, ← himg_eq]
      exact (MeasurableEmbedding.subtype_coe hopen_img.measurableSet).measurableSet_image.mpr
        hmeas_sub
    conv_lhs => rw [hfs_decomp]
    conv_rhs => rw [hs_decomp]
    rw [measure_iUnion hfs_disj hfs_meas,
      measure_iUnion (fun i j hij ↦ (hA_disj hij).mono inter_subset_right inter_subset_right)
        (fun k ↦ hs.inter (hA_meas k))]
    refine tsum_congr fun k ↦ ?_
    have hsub : s ∩ A k ⊆ U (seq k) := inter_subset_right.trans (disjointed_subset _ k)
    have hsub_src : s ∩ A k ⊆ (chartAt H (seq k)).source := hsub.trans (hUsrc (seq k))
    have hsub_tgt : MapsTo f (s ∩ A k) (chartAt H' (f (seq k))).source :=
      (hUtgt (seq k)).mono_left hsub
    rw [riemannianVolume_apply_of_subset (α := f (seq k)) hsub_tgt.image_subset,
      riemannianVolume_apply_of_subset (α := seq k) hsub_src]
    exact chartRiemannianVolume_image_of_inner_mfderiv_finrank hdim
      (hs.inter (hA_meas k)) (hfs_meas k) (hinj.mono inter_subset_left)
      hsub_src hsub_tgt (fun x _ ↦ hf.mdifferentiableAt x) (fun x _ ↦ hf.inner_mfderiv x)

end VolumeAndFundamentalDomain

section HyperbolicFundamentalDomain

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T3Space M] [ConnectedSpace M] [LindelofSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (UpperHalfSpace E')] [BorelSpace (UpperHalfSpace E')]

local notation "P" => WithLp 2 (E' × ℝ)
local notation "J" => 𝓘(ℝ, P)

/-- **Exact Borel Fundamental Domain for `hyperbolicUniversalCover`**:
constructs a Borel measurable set `D ⊆ UpperHalfSpace E'` that maps bijectively onto `M` under
`hyperbolicUniversalCover g x₀ hdim`, tiles `UpperHalfSpace E'` strictly under
`holonomySubgroup g x₀ hdim`, and has hyperbolic Riemannian volume equal to the total Riemannian
volume of `(M, g)`. -/
theorem exists_borelFundamentalDomain_hyperbolicUniversalCover
    (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.metric.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    let _ : IsContinuousRiemannianBundle P
        (fun q : UpperHalfSpace E' ↦ TangentSpace J q) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := J) (n := ∞) (F := P) (V := fun q : UpperHalfSpace E' ↦ TangentSpace J q)
    ∃ D : Set (UpperHalfSpace E'),
      MeasurableSet D ∧
      InjOn (hyperbolicUniversalCover (E' := E') g x₀ hdim) D ∧
      hyperbolicUniversalCover (E' := E') g x₀ hdim '' D = Set.univ ∧
      (∀ q : UpperHalfSpace E', ∃! γ : holonomySubgroup g x₀ hdim,
        lorentzToUpperHalfSpaceIsom γ.1⁻¹ q ∈ D) ∧
      riemannianVolume J (UpperHalfSpace E') D = riemannianVolume I M Set.univ := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let _ : IsContinuousRiemannianBundle P (fun q : UpperHalfSpace E' ↦ TangentSpace J q) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := J) (n := ∞) (F := P) (V := fun q : UpperHalfSpace E' ↦ TangentSpace J q)
  let p := hyperbolicUniversalCover (E' := E') g x₀ hdim
  have hloc : IsLocalRiemannianIsometry J I p :=
    isLocalRiemannianIsometry_hyperbolicUniversalCover g x₀ hdim
  have hcov : IsCoveringMap p := isCoveringMap_hyperbolicUniversalCover g x₀ hdim
  have hsurj : Function.Surjective p := surjective_hyperbolicUniversalCover g x₀ hdim
  have hsheet : ∀ x : M, ∃ (U : Set M) (W : Set (UpperHalfSpace E')),
      x ∈ U ∧ IsOpen U ∧ IsOpen W ∧ InjOn p W ∧ p '' W = U := fun x ↦ by
    obtain ⟨q, rfl⟩ := hsurj x
    obtain ⟨hdisc_fib, U, hqU, hUopen, hpreopen, H, hH⟩ := hcov (p q)
    let i := (H ⟨q, hqU⟩).2
    let W : Set (UpperHalfSpace E') :=
      (Subtype.val : p ⁻¹' U → UpperHalfSpace E') '' (H ⁻¹' (Set.univ ×ˢ {i}))
    refine ⟨U, W, hqU, hUopen, ?_, ?_, ?_⟩
    · have hsub : IsOpen (H ⁻¹' (Set.univ ×ˢ {i})) :=
        (isOpen_univ.prod (isOpen_discrete _)).preimage H.continuous
      exact hpreopen.isOpenMap_subtype_val _ hsub
    · rintro _ ⟨a, ⟨_, ha2⟩, rfl⟩ _ ⟨b, ⟨_, hb2⟩, rfl⟩ hab
      have hfst : (H a).1 = (H b).1 := Subtype.ext (by rw [hH a, hH b, hab])
      exact congrArg Subtype.val (H.injective (Prod.ext hfst (ha2.trans hb2.symm)))
    · ext y
      constructor
      · rintro ⟨_, ⟨a, _, rfl⟩, rfl⟩
        exact a.2
      · intro hy
        let a := H.symm (⟨y, hy⟩, i)
        refine ⟨a.1, ⟨a, ⟨trivial, ?_⟩, rfl⟩, ?_⟩
        · simp [a]
        · have h1 := hH a
          simpa [a] using h1.symm
  choose U W hxU hUopen hWopen hWinj hWimg using hsheet
  obtain ⟨t, ht, hcover⟩ := LindelofSpace.elim_nhds_subcover U fun x ↦ (hUopen x).mem_nhds (hxU x)
  have hne : t.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty] at hcover
    exact (Set.eq_empty_iff_forall_notMem.mp hcover.symm x₀) trivial
  obtain ⟨seq, hseq⟩ := ht.exists_eq_range hne
  let B : ℕ → Set M := disjointed (fun k ↦ U (seq k))
  have hB_meas : ∀ k, MeasurableSet (B k) :=
    MeasurableSet.disjointed fun k ↦ (hUopen (seq k)).measurableSet
  have hB_disj : Pairwise (Function.onFun Disjoint B) := disjoint_disjointed _
  have hB_union : ⋃ k, B k = Set.univ := by
    rw [iUnion_disjointed, ← hcover]
    ext x
    simp [hseq]
  let D : Set (UpperHalfSpace E') := ⋃ k, W (seq k) ∩ p ⁻¹' B k
  have hD_meas : MeasurableSet D :=
    MeasurableSet.iUnion fun k ↦ (hWopen (seq k)).measurableSet.inter
      ((hB_meas k).preimage hcov.continuous.measurable)
  have hD_inj : InjOn p D := by
    rintro a ha b hb hab
    rw [mem_iUnion] at ha hb
    rcases ha with ⟨ka, haW, haB⟩
    rcases hb with ⟨kb, hbW, hbB⟩
    have hkab : ka = kb := by
      by_contra hne_k
      have hmem : p a ∈ B kb := by rw [hab]; exact hbB
      exact Set.disjoint_left.mp (hB_disj hne_k) haB hmem
    subst hkab
    exact hWinj (seq ka) haW hbW hab
  have hD_img : p '' D = Set.univ := by
    ext y
    simp only [mem_image, mem_univ, iff_true]
    have hy : y ∈ ⋃ k, B k := by rw [hB_union]; trivial
    rw [mem_iUnion] at hy
    rcases hy with ⟨k, hk⟩
    have hyU : y ∈ U (seq k) := disjointed_subset _ k hk
    rw [← hWimg (seq k)] at hyU
    rcases hyU with ⟨q, hqW, rfl⟩
    exact ⟨q, mem_iUnion.mpr ⟨k, hqW, hk⟩, rfl⟩
  have hD_tile : ∀ q : UpperHalfSpace E', ∃! γ : holonomySubgroup g x₀ hdim,
      lorentzToUpperHalfSpaceIsom γ.1⁻¹ q ∈ D := fun q ↦ by
    have hmem : p q ∈ p '' D := by rw [hD_img]; trivial
    rcases hmem with ⟨d, hd, hpd⟩
    obtain ⟨γ, hγ, hγd⟩ :=
      (hyperbolicUniversalCover_eq_iff_mem_holonomy_orbit g x₀ hdim d q).mp hpd
    refine ⟨⟨γ, hγ⟩, ?_, ?_⟩
    · dsimp only
      have hinv : lorentzToUpperHalfSpaceIsom γ⁻¹ q = d := by
        rw [← hγd]; simp [lorentzToUpperHalfSpaceIsom_apply, ← mul_smul]
      rwa [hinv]
    · rintro ⟨γ', hγ'⟩ hmem'
      dsimp only at hmem'
      have hpeq : p (lorentzToUpperHalfSpaceIsom γ'⁻¹ q) = p d :=
        (hyperbolicUniversalCover_comp_holonomy g x₀ hdim (inv_mem hγ') q).trans hpd.symm
      have hd_eq : lorentzToUpperHalfSpaceIsom γ'⁻¹ q = d := hD_inj hmem' hd hpeq
      have hfix : lorentzToUpperHalfSpaceIsom (γ'⁻¹ * γ) d = d := by
        rw [lorentzToUpperHalfSpaceIsom_mul_apply, hγd, hd_eq]
      have h1 : γ'⁻¹ * γ = 1 :=
        holonomySubgroup_free_action g x₀ hdim (mul_mem (inv_mem hγ') hγ) hfix
      exact Subtype.ext (by
        have h2 : γ'⁻¹ = γ⁻¹ := eq_inv_of_mul_eq_one_left h1
        exact inv_injective h2)
  have hD_vol : riemannianVolume J (UpperHalfSpace E') D = riemannianVolume I M Set.univ := by
    rw [← hD_img]
    exact (riemannianVolume_image_of_isLocalRiemannianIsometry hdim hloc hD_meas hD_inj).symm
  exact ⟨D, hD_meas, hD_inj, hD_img, hD_tile, hD_vol⟩

end HyperbolicFundamentalDomain

/-! ### 3. Explicit Left Haar Measure on `SO⁺(n, 1)` and Finite-Volume Holonomy Lattices -/

section SpecialLorentzHaarAndLattice

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']

instance instCompactSpaceSpecialLorentzBaseStabilizer :
    CompactSpace (specialLorentzBaseStabilizer (WithLp 2 (E' × ℝ))) :=
  isCompact_iff_compactSpace.mp
    (isCompact_specialLorentzBaseStabilizer (V := WithLp 2 (E' × ℝ)))

instance instSecondCountableTopologyOrthochronousLorentz :
    SecondCountableTopology (OrthochronousLorentz (WithLp 2 (E' × ℝ))) :=
  (OrthochronousLorentz.isEmbedding_toCLM (V := WithLp 2 (E' × ℝ))).secondCountableTopology

instance instSecondCountableTopologySpecialOrthochronousLorentz :
    SecondCountableTopology (SpecialOrthochronousLorentz (WithLp 2 (E' × ℝ))) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

variable [MeasurableSpace (UpperHalfSpace E')] [BorelSpace (UpperHalfSpace E')]
  [MeasurableSpace (SpecialOrthochronousLorentz (WithLp 2 (E' × ℝ)))]
  [BorelSpace (SpecialOrthochronousLorentz (WithLp 2 (E' × ℝ)))]

local notation "P" => WithLp 2 (E' × ℝ)
local notation "J" => 𝓘(ℝ, P)
local notation "G" => SpecialOrthochronousLorentz P
local notation "K" => specialLorentzBaseStabilizer P

/-- The compact stabilizer `K` as a `PositiveCompacts` set (the whole compact group `K`). -/
def specialLorentzStabilizerPositiveCompacts : TopologicalSpace.PositiveCompacts K :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

/-- The canonical left-invariant Haar measure on `SO⁺(WithLp 2 (E' × ℝ))`, constructed as the
pushforward of `riemannianVolume J (UpperHalfSpace E') × μ_K` along the inverse Iwasawa
homeomorphism `UpperHalfSpace E' × K ≃ₜ SO⁺(WithLp 2 (E' × ℝ))`, where `μ_K` is normalized
probability Haar measure on the compact stabilizer `K`. -/
def specialLorentzHaarMeasure : Measure G := by
  let _ : IsContinuousRiemannianBundle P (fun q : UpperHalfSpace E' ↦ TangentSpace J q) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := J) (n := ∞) (F := P) (V := fun q : UpperHalfSpace E' ↦ TangentSpace J q)
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  let μK : Measure K := Measure.haarMeasure (specialLorentzStabilizerPositiveCompacts (E' := E'))
  exact Measure.map (specialLorentzHomeomorphUpperHalfSpaceProdK (E := E')).symm
    ((riemannianVolume J (UpperHalfSpace E')).prod μK)

/-- Product-set formula for `specialLorentzHaarMeasure` on `K`-right-invariant preimages of Borel
sets `D ⊆ UpperHalfSpace E'`. -/
theorem specialLorentzHaarMeasure_preimage_fst {D : Set (UpperHalfSpace E')}
    (hD : MeasurableSet D) :
    let _ : IsContinuousRiemannianBundle P (fun q : UpperHalfSpace E' ↦ TangentSpace J q) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := J) (n := ∞) (F := P) (V := fun q : UpperHalfSpace E' ↦ TangentSpace J q)
    specialLorentzHaarMeasure (E' := E')
      ((fun g : G ↦ (specialLorentzHomeomorphUpperHalfSpaceProdK g).1) ⁻¹' D) =
      riemannianVolume J (UpperHalfSpace E') D := by
  let _ : IsContinuousRiemannianBundle P (fun q : UpperHalfSpace E' ↦ TangentSpace J q) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := J) (n := ∞) (F := P) (V := fun q : UpperHalfSpace E' ↦ TangentSpace J q)
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  let μK : Measure K := Measure.haarMeasure (specialLorentzStabilizerPositiveCompacts (E' := E'))
  have hμK_univ : μK Set.univ = 1 :=
    Measure.haarMeasure_self (K₀ := specialLorentzStabilizerPositiveCompacts (E' := E'))
  let e := specialLorentzHomeomorphUpperHalfSpaceProdK (E := E')
  have hfst_meas : Measurable (fun g : G ↦ (e g).1) :=
    (continuous_fst.comp e.continuous).measurable
  have hpre : e.symm ⁻¹' ((fun g : G ↦ (e g).1) ⁻¹' D) = D ×ˢ (Set.univ : Set K) := by
    ext ⟨p, k⟩
    simp only [mem_preimage, e.apply_symm_apply, mem_prod, mem_univ, and_true]
  change Measure.map e.symm ((riemannianVolume J (UpperHalfSpace E')).prod μK) _ = _
  rw [Measure.map_apply e.symm.continuous.measurable (hD.preimage hfst_meas), hpre,
    Measure.prod_prod, hμK_univ, mul_one]

/-- `specialLorentzHaarMeasure` is left `SO⁺`-invariant. -/
instance instIsMulLeftInvariantSpecialLorentzHaarMeasure :
    (specialLorentzHaarMeasure (E' := E')).IsMulLeftInvariant := by
  let _ : IsContinuousRiemannianBundle P (fun q : UpperHalfSpace E' ↦ TangentSpace J q) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := J) (n := ∞) (F := P) (V := fun q : UpperHalfSpace E' ↦ TangentSpace J q)
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  let μH := riemannianVolume J (UpperHalfSpace E')
  let μK : Measure K := Measure.haarMeasure (specialLorentzStabilizerPositiveCompacts (E' := E'))
  have _ : SigmaFinite μH := inferInstance
  have _ : SigmaFinite μK := inferInstance
  let e := specialLorentzHomeomorphUpperHalfSpaceProdK (E := E')
  refine ⟨fun g₀ ↦ ?_⟩
  ext s hs
  change (Measure.map (g₀ * ·) (Measure.map e.symm (μH.prod μK))) s =
    (Measure.map e.symm (μH.prod μK)) s
  rw [Measure.map_map (continuous_const_mul g₀).measurable e.symm.continuous.measurable,
    Measure.map_apply ((continuous_const_mul g₀).comp e.symm.continuous).measurable hs,
    Measure.map_apply e.symm.continuous.measurable hs]
  have h1 : (μH.prod μK) (((g₀ * ·) ∘ e.symm) ⁻¹' s) =
      ∫⁻ p : UpperHalfSpace E', ∫⁻ k : K,
        (s.indicator 1) (g₀ * e.symm (p, k)) ∂μK ∂μH := by
    rw [← lintegral_indicator_one (hs.preimage
      ((continuous_const_mul g₀).comp e.symm.continuous).measurable),
      MeasureTheory.lintegral_prod _ (measurable_one.indicator
        (hs.preimage ((continuous_const_mul g₀).comp e.symm.continuous).measurable)).aemeasurable]
    rfl
  have h2 : (μH.prod μK) (e.symm ⁻¹' s) =
      ∫⁻ p : UpperHalfSpace E', ∫⁻ k : K, (s.indicator 1) (e.symm (p, k)) ∂μK ∂μH := by
    rw [← lintegral_indicator_one (hs.preimage e.symm.continuous.measurable),
      MeasureTheory.lintegral_prod _ (measurable_one.indicator
        (hs.preimage e.symm.continuous.measurable)).aemeasurable]
    rfl
  rw [h1, h2]
  have hcocycle : ∀ p : UpperHalfSpace E', ∃ k₀ : K, ∀ k : K,
      g₀ * e.symm (p, k) = e.symm (lorentzToUpperHalfSpaceIsom g₀.1 p, k₀ * k) := fun p ↦ by
    refine ⟨(e (g₀ * e.symm (p, 1))).2, fun k ↦ ?_⟩
    have hmul : g₀ * e.symm (p, k) = (g₀ * e.symm (p, 1)) * k.1 := by
      change g₀ * (upperHalfSpaceIwasawaSection p * k.1) =
        (g₀ * (upperHalfSpaceIwasawaSection p * 1)) * k.1
      group
    apply e.injective
    rw [e.apply_symm_apply, hmul, specialLorentzHomeomorphUpperHalfSpaceProdK_mul_right]
    refine Prod.ext ?_ rfl
    rw [specialLorentzHomeomorphUpperHalfSpaceProdK_mul_left_fst, e.apply_symm_apply]
  have hinner : ∀ p : UpperHalfSpace E',
      (∫⁻ k : K, (s.indicator 1) (g₀ * e.symm (p, k)) ∂μK) =
        ∫⁻ k : K, (s.indicator 1) (e.symm (lorentzToUpperHalfSpaceIsom g₀.1 p, k)) ∂μK :=
    fun p ↦ by
      obtain ⟨k₀, hk₀⟩ := hcocycle p
      simp_rw [hk₀]
      exact MeasureTheory.lintegral_mul_left_eq_self
        (fun k : K ↦ (s.indicator 1) (e.symm (lorentzToUpperHalfSpaceIsom g₀.1 p, k))) k₀
  simp_rw [hinner]
  have hmp : MeasurePreserving (lorentzToUpperHalfSpaceIsom g₀.1) μH μH :=
    (lorentzToUpperHalfSpaceIsom g₀.1).measurePreserving_riemannianVolume
  exact hmp.lintegral_comp
    ((measurable_one.indicator (hs.preimage e.symm.continuous.measurable)).lintegral_prod_right')

/-- `specialLorentzHaarMeasure` is a regular left Haar measure on `SO⁺(WithLp 2 (E' × ℝ))`. -/
instance instIsHaarMeasureSpecialLorentzHaarMeasure :
    (specialLorentzHaarMeasure (E' := E')).IsHaarMeasure := by
  let _ : IsContinuousRiemannianBundle P (fun q : UpperHalfSpace E' ↦ TangentSpace J q) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := J) (n := ∞) (F := P) (V := fun q : UpperHalfSpace E' ↦ TangentSpace J q)
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  let μH := riemannianVolume J (UpperHalfSpace E')
  let μK : Measure K := Measure.haarMeasure (specialLorentzStabilizerPositiveCompacts (E' := E'))
  let e := specialLorentzHomeomorphUpperHalfSpaceProdK (E := E')
  have hfin : IsFiniteMeasureOnCompacts (specialLorentzHaarMeasure (E' := E')) := by
    refine ⟨fun C hC ↦ ?_⟩
    change (Measure.map e.symm (μH.prod μK)) C < ⊤
    rw [Measure.map_apply e.symm.continuous.measurable hC.measurableSet]
    have hC' : IsCompact (e '' C) := hC.image e.continuous
    have heq : e.symm ⁻¹' C = e '' C := by
      ext x
      constructor
      · intro hx; exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
      · rintro ⟨a, ha, rfl⟩; simpa using ha
    rw [heq]
    exact hC'.measure_lt_top
  have hopen : (specialLorentzHaarMeasure (E' := E')).IsOpenPosMeasure := by
    refine ⟨fun U hU hUne ↦ ?_⟩
    change (Measure.map e.symm (μH.prod μK)) U ≠ 0
    rw [Measure.map_apply e.symm.continuous.measurable hU.measurableSet]
    have hU' : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
    rcases hUne with ⟨g, hg⟩
    have hmem : e g ∈ e.symm ⁻¹' U := by simpa using hg
    obtain ⟨V₁, V₂, hV₁, hV₂, hgV₁, hgV₂, hsub⟩ := isOpen_prod_iff.mp hU' (e g).1 (e g).2 hmem
    have hpos : 0 < (μH.prod μK) (V₁ ×ˢ V₂) := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos (hV₁.measure_pos μH ⟨_, hgV₁⟩).ne' (hV₂.measure_pos μK ⟨_, hgV₂⟩).ne'
    exact (hpos.trans_le (measure_mono hsub)).ne'
  exact
    { toIsMulLeftInvariant := inferInstance
      toIsOpenPosMeasure := hopen
      toIsFiniteMeasureOnCompacts := hfin }

instance instRegularSpecialLorentzHaarMeasure :
    (specialLorentzHaarMeasure (E' := E')).Regular := by
  obtain ⟨C, hC_comp, hC_nhds⟩ := exists_compact_mem_nhds (1 : G)
  exact Measure.regular_of_isMulLeftInvariant hC_comp
    ⟨1, mem_interior_iff_mem_nhds.mpr hC_nhds⟩ hC_comp.measure_lt_top.ne

/-- The **orientation-preserving holonomy subgroup** `Γ⁺ = Γ ∩ SO⁺(WithLp 2 (E' × ℝ))`, of index
at most `2` in `holonomySubgroup g x₀ hdim`. -/
def specialHolonomySubgroup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E) : Subgroup G :=
  (holonomySubgroup (E' := E') g x₀ hdim).comap (specialOrthochronousLorentzSubgroup P).subtype

/-- **Finite-volume hyperbolic manifolds yield measure lattices in `SO⁺(n, 1)`**:
if `(M, g)` is a complete connected boundaryless finite-volume hyperbolic manifold of dimension
`dim(E' × ℝ)`, then the orientation-preserving holonomy subgroup `Γ⁺ = Γ ∩ SO⁺` is a discrete,
countable, finite-covolume measure lattice (`Subgroup.IsMeasureLattice`) with respect to
`specialLorentzHaarMeasure`, with covolume at most `2 * vol(M)`. -/
theorem isMeasureLattice_specialHolonomySubgroup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T3Space M] [ConnectedSpace M] [LindelofSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    [MeasurableSpace M] [BorelSpace M]
    (g : HyperbolicMetric (I := I) (M := M)) (hfin : g.HasFiniteVolume) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E) :
    (specialHolonomySubgroup (E' := E') g x₀ hdim).IsMeasureLattice
      (specialLorentzHaarMeasure (E' := E')) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let _ : IsContinuousRiemannianBundle P (fun q : UpperHalfSpace E' ↦ TangentSpace J q) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := J) (n := ∞) (F := P) (V := fun q : UpperHalfSpace E' ↦ TangentSpace J q)
  let Γ := holonomySubgroup (E' := E') g x₀ hdim
  let Γpos := specialHolonomySubgroup (E' := E') g x₀ hdim
  let μG := specialLorentzHaarMeasure (E' := E')
  have hdiscΓ : DiscreteTopology Γ := discreteTopology_holonomySubgroup g x₀ hdim
  have hdisc : DiscreteTopology Γpos := by
    let ι : Γpos → Γ := fun γ ↦ ⟨γ.1.1, γ.2⟩
    have hι_inj : Function.Injective ι := fun a b hab ↦
      Subtype.ext (Subtype.ext (congrArg (fun x : Γ ↦ x.1) hab))
    have hι_cont : Continuous ι :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
    have hpre : ({x} : Set Γpos) = ι ⁻¹' {ι x} := by
      ext y; simp [hι_inj.eq_iff]
    rw [hpre]
    exact (isOpen_discrete _).preimage hι_cont
  have hcnt : Countable Γpos :=
    countable_univ_iff.mp isLindelof_univ.countable_of_discrete
  obtain ⟨D, hD_meas, hD_inj, hD_img, hD_tile, hD_vol⟩ :=
    exists_borelFundamentalDomain_hyperbolicUniversalCover (E' := E') g x₀ hdim
  have hD_lt_top : riemannianVolume J (UpperHalfSpace E') D < ⊤ := by
    rw [hD_vol]
    have _ : IsFiniteMeasure (riemannianVolume I M) :=
      (HyperbolicMetric.hasFiniteVolume_iff g).mp hfin
    exact measure_lt_top (riemannianVolume I M) Set.univ
  have hDpos : ∃ Dpos : Set (UpperHalfSpace E'), MeasurableSet Dpos ∧
      riemannianVolume J (UpperHalfSpace E') Dpos < ⊤ ∧
      (∀ q : UpperHalfSpace E', ∃! γ : Γpos,
        lorentzToUpperHalfSpaceIsom γ.1.1⁻¹ q ∈ Dpos) := by
    by_cases hall : ∀ γ ∈ Γ, γ ∈ specialOrthochronousLorentzSubgroup P
    · refine ⟨D, hD_meas, hD_lt_top, fun q ↦ ?_⟩
      obtain ⟨⟨γ, hγ⟩, hmem, huniq⟩ := hD_tile q
      refine ⟨⟨⟨γ, hall γ hγ⟩, hγ⟩, hmem, fun ⟨⟨γ', hγ'SO⟩, hγ'⟩ hmem' ↦ ?_⟩
      have heq := huniq ⟨γ', hγ'⟩ hmem'
      exact Subtype.ext (Subtype.ext (congrArg (fun x : Γ ↦ x.1) heq))
    · push Not at hall
      obtain ⟨γ₀, hγ₀Γ, hγ₀nSO⟩ := hall
      have hdetγ₀ : (OrthochronousLorentz.detHom γ₀ : ℝ) = -1 := by
        rcases OrthochronousLorentz.det_eq_one_or_neg_one γ₀ with h1 | hm1
        · exact absurd (mem_specialOrthochronousLorentzSubgroup.mpr h1) hγ₀nSO
        · exact hm1
      let φ₀ := lorentzToUpperHalfSpaceIsom γ₀
      let Dpos := D ∪ φ₀ '' D
      have hφ₀_img : φ₀ '' D = φ₀.symm ⁻¹' D :=
        congrFun (Set.image_eq_preimage_of_inverse
          (f := (φ₀ : UpperHalfSpace E' → UpperHalfSpace E'))
          (g := (φ₀.symm : UpperHalfSpace E' → UpperHalfSpace E'))
          φ₀.symm_apply_apply φ₀.apply_symm_apply) D
      have hγ₀D_meas : MeasurableSet (φ₀ '' D) := by
        rw [hφ₀_img]
        exact hD_meas.preimage φ₀.symm.continuous.measurable
      have hγ₀D_vol : riemannianVolume J (UpperHalfSpace E') (φ₀ '' D) =
          riemannianVolume J (UpperHalfSpace E') D := by
        rw [hφ₀_img]
        exact φ₀.symm.measurePreserving_riemannianVolume.measure_preimage hD_meas.nullMeasurableSet
      refine ⟨Dpos, hD_meas.union hγ₀D_meas, ?_, fun q ↦ ?_⟩
      · exact (measure_union_le D _).trans_lt
          (by rw [hγ₀D_vol]; exact ENNReal.add_lt_top.mpr ⟨hD_lt_top, hD_lt_top⟩)
      · obtain ⟨⟨γ, hγ⟩, hmem, huniq⟩ := hD_tile q
        by_cases hγSO : γ ∈ specialOrthochronousLorentzSubgroup P
        · refine ⟨⟨⟨γ, hγSO⟩, hγ⟩, Or.inl hmem, fun ⟨⟨γ', hγ'SO⟩, hγ'⟩ hmem' ↦ ?_⟩
          rcases hmem' with h1 | ⟨d, hd, hd_eq⟩
          · exact Subtype.ext (Subtype.ext (congrArg (fun x : Γ ↦ x.1) (huniq ⟨γ', hγ'⟩ h1)))
          · have hmem2 : lorentzToUpperHalfSpaceIsom (γ' * γ₀)⁻¹ q ∈ D := by
              have hact : lorentzToUpperHalfSpaceIsom (γ' * γ₀)⁻¹ q = d := by
                rw [mul_inv_rev, lorentzToUpperHalfSpaceIsom_mul_apply, ← hd_eq]
                simp [φ₀, lorentzToUpperHalfSpaceIsom_apply, ← mul_smul]
              rwa [hact]
            have heq : γ' * γ₀ = γ :=
              congrArg (fun x : Γ ↦ x.1) (huniq ⟨γ' * γ₀, mul_mem hγ' hγ₀Γ⟩ hmem2)
            have hdet1 : (OrthochronousLorentz.detHom (γ' * γ₀) : ℝ) = -1 := by
              rw [map_mul, Units.val_mul,
                mem_specialOrthochronousLorentzSubgroup.mp hγ'SO, hdetγ₀, one_mul]
            have hdet2 : (OrthochronousLorentz.detHom γ : ℝ) = 1 :=
              mem_specialOrthochronousLorentzSubgroup.mp hγSO
            rw [heq] at hdet1
            linarith
        · have hdetγ : (OrthochronousLorentz.detHom γ : ℝ) = -1 := by
            rcases OrthochronousLorentz.det_eq_one_or_neg_one γ with h1 | hm1
            · exact absurd (mem_specialOrthochronousLorentzSubgroup.mpr h1) hγSO
            · exact hm1
          have hγ_invSO : γ * γ₀⁻¹ ∈ specialOrthochronousLorentzSubgroup P := by
            rw [mem_specialOrthochronousLorentzSubgroup, map_mul, Units.val_mul, map_inv,
              Units.val_inv_eq_inv_val, hdetγ, hdetγ₀]
            norm_num
          have hmem_pos : lorentzToUpperHalfSpaceIsom (γ * γ₀⁻¹)⁻¹ q ∈ Dpos := by
            refine Or.inr ⟨lorentzToUpperHalfSpaceIsom γ⁻¹ q, hmem, ?_⟩
            rw [mul_inv_rev, inv_inv]
            simp [φ₀, lorentzToUpperHalfSpaceIsom_apply, mul_smul]
          have hγ_inv_mem : (⟨γ * γ₀⁻¹, hγ_invSO⟩ : G) ∈ Γpos :=
            mul_mem hγ (inv_mem hγ₀Γ)
          refine ⟨⟨⟨γ * γ₀⁻¹, hγ_invSO⟩, hγ_inv_mem⟩, hmem_pos,
            fun ⟨⟨γ', hγ'SO⟩, hγ'⟩ hmem' ↦ ?_⟩
          rcases hmem' with h1 | ⟨d, hd, hd_eq⟩
          · have heq : γ' = γ := congrArg (fun x : Γ ↦ x.1) (huniq ⟨γ', hγ'⟩ h1)
            have hdet' : (OrthochronousLorentz.detHom γ' : ℝ) = 1 :=
              mem_specialOrthochronousLorentzSubgroup.mp hγ'SO
            rw [heq] at hdet'
            linarith
          · have hmem2 : lorentzToUpperHalfSpaceIsom (γ' * γ₀)⁻¹ q ∈ D := by
              have hact : lorentzToUpperHalfSpaceIsom (γ' * γ₀)⁻¹ q = d := by
                rw [mul_inv_rev, lorentzToUpperHalfSpaceIsom_mul_apply, ← hd_eq]
                simp [φ₀, lorentzToUpperHalfSpaceIsom_apply, ← mul_smul]
              rwa [hact]
            have heq : γ' * γ₀ = γ :=
              congrArg (fun x : Γ ↦ x.1) (huniq ⟨γ' * γ₀, mul_mem hγ' hγ₀Γ⟩ hmem2)
            exact Subtype.ext (Subtype.ext (by change γ' = γ * γ₀⁻¹; rw [← heq]; group))
  obtain ⟨Dpos, hDpos_meas, hDpos_lt_top, hDpos_tile⟩ := hDpos
  let proj : G → UpperHalfSpace E' :=
    fun g ↦ (specialLorentzHomeomorphUpperHalfSpaceProdK g).1
  have hproj_meas : Measurable proj :=
    (continuous_fst.comp specialLorentzHomeomorphUpperHalfSpaceProdK.continuous).measurable
  let F : Set G := proj ⁻¹' Dpos
  have hF_meas : MeasurableSet F := hDpos_meas.preimage hproj_meas
  have hF_fund : IsFundamentalDomain Γpos F μG := by
    refine
      { nullMeasurableSet := hF_meas.nullMeasurableSet
        ae_covers := Filter.Eventually.of_forall fun x ↦ ?_
        aedisjoint := fun γ₁ γ₂ hne ↦ ?_ }
    · obtain ⟨γ, hγ, _⟩ := hDpos_tile (proj x)
      refine ⟨γ⁻¹, ?_⟩
      change proj (γ.1⁻¹ * x) ∈ Dpos
      rw [show proj (γ.1⁻¹ * x) = lorentzToUpperHalfSpaceIsom γ.1.1⁻¹ (proj x) from
        specialLorentzHomeomorphUpperHalfSpaceProdK_mul_left_fst γ.1⁻¹ x]
      exact hγ
    · refine Disjoint.aedisjoint ?_
      rw [Set.disjoint_left]
      rintro x ⟨a, haF, rfl⟩ ⟨b, hbF, hba⟩
      have hba' : γ₂.1 * b = γ₁.1 * a := hba
      have hp1 : proj (γ₁.1 * a) = lorentzToUpperHalfSpaceIsom γ₁.1.1 (proj a) :=
        specialLorentzHomeomorphUpperHalfSpaceProdK_mul_left_fst γ₁.1 a
      have hp2 : proj (γ₂.1 * b) = lorentzToUpperHalfSpaceIsom γ₂.1.1 (proj b) :=
        specialLorentzHomeomorphUpperHalfSpaceProdK_mul_left_fst γ₂.1 b
      have h1 : lorentzToUpperHalfSpaceIsom γ₁.1.1⁻¹ (proj (γ₁.1 * a)) ∈ Dpos := by
        rw [hp1, ← lorentzToUpperHalfSpaceIsom_mul_apply, inv_mul_cancel,
          lorentzToUpperHalfSpaceIsom_apply, one_smul, hyperboloidToUpperHalfSpace_cayley]
        exact haF
      have h2 : lorentzToUpperHalfSpaceIsom γ₂.1.1⁻¹ (proj (γ₁.1 * a)) ∈ Dpos := by
        rw [← hba', hp2, ← lorentzToUpperHalfSpaceIsom_mul_apply, inv_mul_cancel,
          lorentzToUpperHalfSpaceIsom_apply, one_smul, hyperboloidToUpperHalfSpace_cayley]
        exact hbF
      obtain ⟨_, _, huniq⟩ := hDpos_tile (proj (γ₁.1 * a))
      exact hne ((huniq γ₁ h1).trans (huniq γ₂ h2).symm)
  have hF_vol : μG F = riemannianVolume J (UpperHalfSpace E') Dpos :=
    specialLorentzHaarMeasure_preimage_fst hDpos_meas
  have hcov_eq : covolume Γpos G μG = μG F := hF_fund.covolume_eq_volume
  have hμG_ne_zero : μG ≠ 0 := by
    intro h0
    exact (isOpen_univ.measure_pos μG ⟨1, trivial⟩).ne' (by simp [h0])
  have hF_ne_zero : μG F ≠ 0 := hF_fund.measure_ne_zero (μ := μG) hμG_ne_zero
  have hF_ne_top : μG F ≠ ⊤ := by rw [hF_vol]; exact hDpos_lt_top.ne
  rw [Subgroup.isMeasureLattice_iff]
  exact ⟨hdisc, hcnt, ⟨F, hF_fund⟩, hcov_eq ▸ hF_ne_zero, hcov_eq ▸ hF_ne_top⟩

/-- **Unimodularity corollary**: whenever `(M, g)` is a finite-volume hyperbolic manifold of
dimension `dim(E' × ℝ)`, `specialLorentzHaarMeasure` on `SO⁺(WithLp 2 (E' × ℝ))` is also
right-invariant. -/
theorem isMulRightInvariant_specialLorentzHaarMeasure_of_finiteVolume
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T3Space M] [ConnectedSpace M] [LindelofSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    [MeasurableSpace M] [BorelSpace M]
    (g : HyperbolicMetric (I := I) (M := M)) (hfin : g.HasFiniteVolume) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E) :
    (specialLorentzHaarMeasure (E' := E')).IsMulRightInvariant :=
  Dynamics.isMulRightInvariant_of_isMeasureLattice
    (isMeasureLattice_specialHolonomySubgroup (E' := E') g hfin x₀ hdim)

end SpecialLorentzHaarAndLattice

end TauCeti
