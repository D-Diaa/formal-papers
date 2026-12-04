module

public import PaperLib.Geometry.Manifold.CartanCalculus
public import PaperLib.Geometry.Riemannian.AsymptoticVolume
public import PaperLib.Geometry.Riemannian.ConformalCompleteness
public import TauCeti.Geometry.Manifold.DeRham.AddCircle
public import TauCeti.Geometry.Manifold.DeRham.CompactSupport
public import TauCeti.Geometry.Manifold.DeRham.DegreeZero
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing
public import TauCeti.Geometry.Manifold.Orientation.AddCircle
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Divergence

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.AddCircle
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry

/-!
# Compactly Supported de Rham Cohomology, Poincaré Pairing, Conformal Volume Scaling, and Divergence

Bridges compactly supported de Rham cohomology, the Poincaré pairing, Cartan calculus, conformal
rescaling of Riemannian distance and geodesic-ball volume growth, and the divergence theorem on
oriented and Riemannian manifolds under standard Lean axioms.

## Main declarations

1. **Compactly supported wedge pairing and Poincaré duality bridge**:
   - `compactSupport_wedgePairing_wellDefined`,
     `compactSupport_wedgeIntegral_eq_zero_of_left_exact`,
     `compactSupport_wedgeIntegral_eq_zero_of_right_exact`,
     `compactSupport_wedgePairing_eq_poincarePairing`,
     `compactSupport_wedgePairing_neg_orientation`,
     `compactSupport_wedgePairing_diffeomorph_preserving`,
     `compactSupport_wedgePairing_lieDeriv_left_zero`.
2. **Circle Poincaré pairing and nondegeneracy**:
   - `addCircle_integral_timeFormCSClass`, `addCircle_poincarePairing_const_timeForm`,
     `addCircle_poincarePairing_const_timeForm_eq_homologyPeriod`,
     `addCircle_poincarePairing_timeForm_const`,
     `addCircle_poincarePairing_zero_one_nondegenerate`,
     `addCircle_poincarePairing_one_zero_nondegenerate`, `addCircle_poincarePairing_nondegenerate`.
3. **Conformal rescaling of geodesic balls, asymptotic volume ratio, and polynomial growth**:
   - `pathELength_constRescale`, `riemannianEDist_constRescale`, `riemannianDist_constRescale`,
     `mem_ball_constRescale_iff`, `riemannianVolume_constRescale_ball_ennreal`,
     `riemannianVolume_ballGrowth_scaling`, `modelBallVolume_zero_scaling`,
     `ballVolumeRatio_constRescale`, `asymptoticVolumeRatioAt_constRescale`,
     `asymptoticVolumeRatio_constRescale`, `hasPolynomialVolumeGrowth_constRescale_iff`.
4. **Cartan divergence identity and compactly supported cohomology**:
   - `riemannianVolumeSmoothForm`, `lieDeriv_riemannianVolumeSmoothForm_apply`,
     `lieDeriv_riemannianVolumeSmoothForm_eq_zero_iff`,
     `interior_riemannianVolumeSmoothForm_mem_compactlySupportedForms`,
     `lieDeriv_riemannianVolumeSmoothForm_mem_exactCompactlySupportedForms`,
     `divergence_lieDeriv_volume_cohomology_zero`.
5. **Non-vacuity witnesses**:
   - `witness_addCircle_poincarePairing`, `witness_euclideanThree_ballGrowth_scaling`,
     `witness_divergence_lieDeriv_volume_real`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function InnerProductSpace Manifold MeasureTheory Metric
  Module RiemannianGeometry Set TauCeti TauCeti.Manifold TauCeti.WithMetric Topology
open PaperLib.Geometry.Riemannian
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace Topology

namespace DifferentialGeometry.DeRhamCartanInterop

/-! ### 1. Compactly Supported Wedge Pairing and Poincaré Pairing Bridge -/

section CompactSupportWedgePairing

section ExactLieDeriv

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

/-- The Lie derivative of a closed smooth `k`-form along any smooth vector field is exact. -/
theorem smoothForm_lieDeriv_mem_exactForms
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : SmoothForm I M ℝ k} (hφ : φ ∈ closedForms I M k) :
    SmoothForm.lieDeriv X φ ∈ exactForms I M k := by
  cases k with
  | zero =>
    rw [SmoothForm.lieDeriv_zero_eq_interior_mextDeriv,
      (mem_closedForms_iff_mextDerivₗ_eq_zero I φ).mp hφ, SmoothForm.interior_zero]
    exact zero_mem _
  | succ k =>
    have hclosed : φ.IsClosed :=
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero φ).mpr
        ((mem_closedForms_iff_mextDerivₗ_eq_zero I φ).mp hφ)
    rw [SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed X hclosed, exactForms_succ]
    exact LinearMap.mem_range_self _ _

end ExactLieDeriv

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] {k l : ℕ}

/-- The top-form integral of the wedge of a closed form and a compactly supported closed form
equals the Poincaré pairing of their cohomology classes. -/
theorem compactSupport_wedgePairing_eq_poincarePairing
    (o : TauCeti.Manifold.Orientation I M (Fin (k + l)))
    (φ : closedForms I M k) (ψ : compactlySupportedClosedForms I M l) :
    integralTopForm o (SmoothForm.wedge φ.1 ψ.1).1 =
      poincarePairing I M o (deRhamCohomology.mk I k φ)
        (compactlySupportedDeRhamCohomology.mk I l ψ) := by
  rw [poincarePairing_mk, SmoothForm.coe_wedge]

/-- The wedge of an exact `k`-form with a compactly supported closed `l`-form integrates to `0`. -/
theorem compactSupport_wedgeIntegral_eq_zero_of_left_exact
    (o : TauCeti.Manifold.Orientation I M (Fin (k + l)))
    {φ : SmoothForm I M ℝ k} (hφ : φ ∈ exactForms I M k)
    {ψ : SmoothForm I M ℝ l} (hψ : ψ ∈ compactlySupportedClosedForms I M l) :
    integralTopForm o (SmoothForm.wedge φ ψ).1 = 0 :=
  integralTopForm_eq_zero_of_mem_exactCompactlySupportedForms o
    (SmoothForm.wedge_mem_exactCompactlySupportedForms_of_left_mem hφ hψ)

/-- The wedge of a closed `k`-form with a compactly supported exact `l`-form integrates to `0`. -/
theorem compactSupport_wedgeIntegral_eq_zero_of_right_exact
    (o : TauCeti.Manifold.Orientation I M (Fin (k + l)))
    {φ : SmoothForm I M ℝ k} (hφ : φ ∈ closedForms I M k)
    {ψ : SmoothForm I M ℝ l} (hψ : ψ ∈ exactCompactlySupportedForms I M l) :
    integralTopForm o (SmoothForm.wedge φ ψ).1 = 0 :=
  integralTopForm_eq_zero_of_mem_exactCompactlySupportedForms o
    (SmoothForm.wedge_mem_exactCompactlySupportedForms_of_right_mem hφ hψ)

/-- **Well-definedness of the compactly supported wedge pairing**: on an oriented boundaryless
`C^∞` manifold `(M, o)` of dimension `k + l`, `∫_M φ ∧ ψ` depends only on the de Rham class of
`φ` and the compactly supported de Rham class of `ψ`. -/
theorem compactSupport_wedgePairing_wellDefined
    (o : TauCeti.Manifold.Orientation I M (Fin (k + l)))
    {φ₁ φ₂ : closedForms I M k} (hφ : φ₁.1 - φ₂.1 ∈ exactForms I M k)
    {ψ₁ ψ₂ : compactlySupportedClosedForms I M l}
    (hψ : ψ₁.1 - ψ₂.1 ∈ exactCompactlySupportedForms I M l) :
    integralTopForm o (SmoothForm.wedge φ₁.1 ψ₁.1).1 =
      integralTopForm o (SmoothForm.wedge φ₂.1 ψ₂.1).1 := by
  have hφ_eq : deRhamCohomology.mk I k φ₁ = deRhamCohomology.mk I k φ₂ :=
    sub_eq_zero.mp <| by rw [← map_sub, deRhamCohomology.mk_eq_zero_iff]; exact hφ
  have hψ_eq : compactlySupportedDeRhamCohomology.mk I l ψ₁ =
      compactlySupportedDeRhamCohomology.mk I l ψ₂ :=
    (compactlySupportedDeRhamCohomology.mk_eq_mk_iff I l ψ₁ ψ₂).mpr hψ
  rw [compactSupport_wedgePairing_eq_poincarePairing,
    compactSupport_wedgePairing_eq_poincarePairing, hφ_eq, hψ_eq]

/-- Reversing the orientation negates the Poincaré pairing. -/
theorem compactSupport_wedgePairing_neg_orientation
    (o : TauCeti.Manifold.Orientation I M (Fin (k + l)))
    (x : deRhamCohomology I M k) (y : compactlySupportedDeRhamCohomology I M l) :
    poincarePairing I M (-o) x y = -poincarePairing I M o x y := by
  rw [poincarePairing_apply, poincarePairing_apply,
    compactlySupportedDeRhamCohomology.integral_neg, LinearMap.neg_apply]

/-- An orientation-preserving smooth diffeomorphism `Φ : M ≃ N` preserves the Poincaré pairing. -/
theorem compactSupport_wedgePairing_diffeomorph_preserving
    {H' N : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [BoundarylessManifold J N] [T2Space N] [SigmaCompactSpace N]
    (o : TauCeti.Manifold.Orientation I M (Fin (k + l)))
    (o' : TauCeti.Manifold.Orientation J N (Fin (k + l)))
    (Φ : M ≃ₘ⟮I, J⟯ N) (hΦ : ∀ x, o.IsOrientationPreservingAt o' Φ x)
    (x : deRhamCohomology J N k) (y : compactlySupportedDeRhamCohomology J N l) :
    poincarePairing I M o (deRhamCohomology.map Φ Φ.contMDiff k x)
        (compactlySupportedDeRhamCohomology.map Φ Φ.contMDiff
          (by simpa only [Diffeomorph.coe_toHomeomorph] using Φ.toHomeomorph.isProperMap) l y) =
      poincarePairing J N o' x y := by
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective J k x
  obtain ⟨ψ, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective J l y
  have hp : IsProperMap (Φ : M → N) := by
    simpa only [Diffeomorph.coe_toHomeomorph] using Φ.toHomeomorph.isProperMap
  rw [deRhamCohomology.map_mk, compactlySupportedDeRhamCohomology.map_mk,
    poincarePairing_apply, poincarePairing_apply,
    compactlySupportedDeRhamCohomology.wedge_mk, compactlySupportedDeRhamCohomology.wedge_mk]
  have hw : (⟨SmoothForm.wedge (closedForms.mpullback Φ Φ.contMDiff k φ).1
        (compactlySupportedClosedForms.mpullback Φ Φ.contMDiff hp l ψ).1,
        SmoothForm.wedge_mem_compactlySupportedClosedForms
          (closedForms.mpullback Φ Φ.contMDiff k φ).2
          (compactlySupportedClosedForms.mpullback Φ Φ.contMDiff hp l ψ).2⟩ :
        compactlySupportedClosedForms I M (k + l)) =
      compactlySupportedClosedForms.mpullback Φ Φ.contMDiff hp (k + l)
        ⟨SmoothForm.wedge φ.1 ψ.1,
          SmoothForm.wedge_mem_compactlySupportedClosedForms φ.2 ψ.2⟩ := by
    apply Subtype.ext; ext x v
    simp only [compactlySupportedClosedForms.coe_mpullback, closedForms.coe_mpullback,
      SmoothForm.mpullback_wedge]
  rw [hw, ← compactlySupportedDeRhamCohomology.map_mk]
  exact compactlySupportedDeRhamCohomology.integral_map_diffeomorph o o' Φ hΦ _

/-- The Lie derivative of any closed `k`-form pairs to `0` against every compactly supported
closed `l`-form. -/
theorem compactSupport_wedgeIntegral_lieDeriv_left_zero
    (o : TauCeti.Manifold.Orientation I M (Fin (k + l)))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : SmoothForm I M ℝ k} (hφ : φ ∈ closedForms I M k)
    (ψ : compactlySupportedClosedForms I M l) :
    integralTopForm o (SmoothForm.wedge (SmoothForm.lieDeriv X φ) ψ.1).1 = 0 :=
  compactSupport_wedgeIntegral_eq_zero_of_left_exact o
    (smoothForm_lieDeriv_mem_exactForms X hφ) ψ.2

/-- The Lie derivative of any closed `k`-form pairs to `0` under `poincarePairing` against every
compactly supported cohomology class in complementary degree `l`. -/
theorem compactSupport_wedgePairing_lieDeriv_left_zero
    (o : TauCeti.Manifold.Orientation I M (Fin (k + l)))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : SmoothForm I M ℝ k} (hφ : φ ∈ closedForms I M k)
    (y : compactlySupportedDeRhamCohomology I M l) :
    poincarePairing I M o
        (deRhamCohomology.mk I k
          ⟨SmoothForm.lieDeriv X φ,
            exactForms_le_closedForms I k (smoothForm_lieDeriv_mem_exactForms X hφ)⟩)
        y = 0 := by
  have hmk : deRhamCohomology.mk I k
      ⟨SmoothForm.lieDeriv X φ,
        exactForms_le_closedForms I k (smoothForm_lieDeriv_mem_exactForms X hφ)⟩ = 0 :=
    (deRhamCohomology.mk_eq_zero_iff I k _).mpr (smoothForm_lieDeriv_mem_exactForms X hφ)
  rw [hmk, map_zero, LinearMap.zero_apply]

end CompactSupportWedgePairing

/-! ### 2. Poincaré Pairing Nondegeneracy on `AddCircle T` -/

section AddCirclePairing

section WedgeZeroLeft

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma orientation_reindex_refl {m : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) : o.reindex (Equiv.refl (Fin m)) = o := by
  apply TauCeti.Manifold.Orientation.ext; intro x
  rw [TauCeti.Manifold.Orientation.orientationAt_reindex]
  have hm : Module.finrank ℝ (TangentSpace I x) = m := by simpa using o.finrank_tangentSpace_eq x
  let b := Module.finBasisOfFinrankEq ℝ (TangentSpace I x) hm
  rcases _root_.Orientation.eq_or_eq_neg (o.orientationAt x) b.orientation (by simp [hm]) with
    h | h
  · rw [h, ← Module.Basis.orientation_reindex]; rfl
  · rw [h, _root_.Orientation.reindex_neg, ← Module.Basis.orientation_reindex]; rfl

private lemma orientation_reindex_comp_symm {m n : ℕ} (e : Fin m ≃ Fin n)
    (o : TauCeti.Manifold.Orientation I M (Fin m)) : (o.reindex e).reindex e.symm = o := by
  apply TauCeti.Manifold.Orientation.ext; intro x
  rw [TauCeti.Manifold.Orientation.orientationAt_reindex,
    TauCeti.Manifold.Orientation.orientationAt_reindex]
  have hm : Module.finrank ℝ (TangentSpace I x) = m := by simpa using o.finrank_tangentSpace_eq x
  let b := Module.finBasisOfFinrankEq ℝ (TangentSpace I x) hm
  rcases _root_.Orientation.eq_or_eq_neg (o.orientationAt x) b.orientation (by simp [hm]) with
    h | h
  · rw [h, ← Module.Basis.orientation_reindex, ← Module.Basis.orientation_reindex]
    congr 1; ext i; simp
  · rw [h, _root_.Orientation.reindex_neg, _root_.Orientation.reindex_neg,
      ← Module.Basis.orientation_reindex, ← Module.Basis.orientation_reindex]
    congr 2; ext i; simp

private lemma integralTopForm_cast {m n : ℕ} (h : m = n)
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (φ : RoughForm I M ℝ m)
    (o' : TauCeti.Manifold.Orientation I M (Fin n)) (φ' : RoughForm I M ℝ n)
    (ho : o.reindex (finCongr h) = o') (hφ : ∀ x v, φ x (v ∘ finCongr h) = φ' x v) :
    integralTopForm o φ = integralTopForm o' φ' := by
  subst h
  have hoo : o = o' := (orientation_reindex_refl o).symm.trans ho
  subst hoo
  have hpp : φ = φ' := funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ hφ x v
  subst hpp; rfl

/-- On an oriented boundaryless manifold of dimension `n`, pairing a constant `0`-form class `r`
with any compactly supported top class `y` yields `r * ∫_M y`. -/
theorem poincarePairing_const_left [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    {n : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin n)) (r : ℝ)
    (y : compactlySupportedDeRhamCohomology I M n) :
    poincarePairing I M (o.reindex (finCongr (Nat.zero_add n).symm))
        (deRhamCohomology.const I M r) y =
      r * compactlySupportedDeRhamCohomology.integral o y := by
  obtain ⟨ψ, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective I n y
  rw [deRhamCohomology.const_eq_mk, poincarePairing_mk,
    compactlySupportedDeRhamCohomology.integral_mk,
    coe_closedFormsZeroEquiv_symm_apply, ← integralTopForm_smul]
  refine integralTopForm_cast (Nat.zero_add n) _ _ o (r • ψ.1.1)
    (orientation_reindex_comp_symm (finCongr (Nat.zero_add n).symm) o) fun x v ↦ ?_
  rw [RoughForm.ofFunction_wedge_apply]
  simp [LocallyConstant.coe_const, Function.const_apply]

end WedgeZeroLeft

variable (T : ℝ) [Fact (0 < T)]

/-- The time form `AddCircle.timeForm T` bundled as a closed smooth `1`-form on `AddCircle T`. -/
def addCircleTimeFormClosed : closedForms 𝓘(ℝ) (AddCircle T) 1 :=
  ⟨AddCircle.timeForm T, (mem_closedForms 𝓘(ℝ) _).mpr ((SmoothForm.isClosed_def _).mp
    (AddCircle.isClosed_timeForm T))⟩

/-- Definitional unfolding of `addCircleTimeFormClosed`. -/
@[simp, grind =]
theorem coe_addCircleTimeFormClosed :
    (addCircleTimeFormClosed T).1 = AddCircle.timeForm T := by
  unfold addCircleTimeFormClosed; rfl

/-- The de Rham cohomology class `[dt_T] ∈ H¹_dR(AddCircle T)` of the time form. -/
def addCircleTimeFormClass : deRhamCohomology 𝓘(ℝ) (AddCircle T) 1 :=
  deRhamCohomology.mk 𝓘(ℝ) 1 (addCircleTimeFormClosed T)

/-- Definitional unfolding of `addCircleTimeFormClass`. -/
theorem addCircleTimeFormClass_def :
    addCircleTimeFormClass T = deRhamCohomology.mk 𝓘(ℝ) 1 (addCircleTimeFormClosed T) := by
  rw [addCircleTimeFormClass]

/-- The time form `AddCircle.timeForm T` bundled as a compactly supported closed `1`-form on the
compact manifold `AddCircle T`. -/
def addCircleTimeFormCSClosed : compactlySupportedClosedForms 𝓘(ℝ) (AddCircle T) 1 :=
  ⟨AddCircle.timeForm T, (mem_compactlySupportedClosedForms 𝓘(ℝ)).mpr
    ⟨by simp [compactlySupportedForms_eq_top],
      coe_addCircleTimeFormClosed T ▸ (addCircleTimeFormClosed T).2⟩⟩

/-- Definitional unfolding of `addCircleTimeFormCSClosed`. -/
@[simp, grind =]
theorem coe_addCircleTimeFormCSClosed :
    (addCircleTimeFormCSClosed T).1 = AddCircle.timeForm T := by
  unfold addCircleTimeFormCSClosed; rfl

/-- The compactly supported de Rham cohomology class `[dt_T]_c ∈ H¹_c(AddCircle T)`. -/
def addCircleTimeFormCSClass : compactlySupportedDeRhamCohomology 𝓘(ℝ) (AddCircle T) 1 :=
  compactlySupportedDeRhamCohomology.mk 𝓘(ℝ) 1 (addCircleTimeFormCSClosed T)

/-- Definitional unfolding of `addCircleTimeFormCSClass`. -/
theorem addCircleTimeFormCSClass_def :
    addCircleTimeFormCSClass T =
      compactlySupportedDeRhamCohomology.mk 𝓘(ℝ) 1 (addCircleTimeFormCSClosed T) := by
  rw [addCircleTimeFormCSClass]

/-- The constant function `1` bundled as a compactly supported closed `0`-form on `AddCircle T`. -/
def addCircleOneCSClosed : compactlySupportedClosedForms 𝓘(ℝ) (AddCircle T) 0 :=
  ⟨((closedFormsZeroEquiv 𝓘(ℝ) (AddCircle T)).symm (LocallyConstant.const (AddCircle T) 1)).1,
    (mem_compactlySupportedClosedForms 𝓘(ℝ)).mpr
      ⟨by simp [compactlySupportedForms_eq_top],
        ((closedFormsZeroEquiv 𝓘(ℝ) (AddCircle T)).symm
          (LocallyConstant.const (AddCircle T) 1)).2⟩⟩

/-- Pointwise evaluation of `addCircleOneCSClosed` at any `(x, v)` equals `1`. -/
@[simp, grind =]
theorem addCircleOneCSClosed_apply (x : AddCircle T) (v : Fin 0 → TangentSpace 𝓘(ℝ) x) :
    (addCircleOneCSClosed T).1.1 x v = 1 := by
  have h0 : (addCircleOneCSClosed T).1.1 =
      ((closedFormsZeroEquiv 𝓘(ℝ) (AddCircle T)).symm
        (LocallyConstant.const (AddCircle T) 1)).1.1 := by
    unfold addCircleOneCSClosed; rfl
  rw [h0, coe_closedFormsZeroEquiv_symm_apply, RoughForm.ofFunction_apply]
  simp [LocallyConstant.coe_const]

/-- The compactly supported de Rham class `[1]_c ∈ H⁰_c(AddCircle T)` of the constant `1`. -/
def addCircleOneCSClass : compactlySupportedDeRhamCohomology 𝓘(ℝ) (AddCircle T) 0 :=
  compactlySupportedDeRhamCohomology.mk 𝓘(ℝ) 0 (addCircleOneCSClosed T)

/-- Definitional unfolding of `addCircleOneCSClass`. -/
theorem addCircleOneCSClass_def :
    addCircleOneCSClass T =
      compactlySupportedDeRhamCohomology.mk 𝓘(ℝ) 0 (addCircleOneCSClosed T) := by
  rw [addCircleOneCSClass]

/-- The canonical comparison map carries `[dt_T]_c` to `[dt_T]`. -/
@[simp]
theorem addCircle_toDeRhamCohomology_timeFormCSClass :
    compactlySupportedDeRhamCohomology.toDeRhamCohomology 𝓘(ℝ) (AddCircle T) 1
        (addCircleTimeFormCSClass T) =
      addCircleTimeFormClass T := by
  rw [addCircleTimeFormCSClass_def, compactlySupportedDeRhamCohomology.toDeRhamCohomology_mk,
    addCircleTimeFormClass_def]
  congr 1

/-- The canonical comparison map carries `[1]_c` to `const 1`. -/
@[simp]
theorem addCircle_toDeRhamCohomology_oneCSClass :
    compactlySupportedDeRhamCohomology.toDeRhamCohomology 𝓘(ℝ) (AddCircle T) 0
        (addCircleOneCSClass T) =
      deRhamCohomology.const 𝓘(ℝ) (AddCircle T) 1 := by
  rw [addCircleOneCSClass_def, compactlySupportedDeRhamCohomology.toDeRhamCohomology_mk,
    deRhamCohomology.const_eq_mk]
  congr 1

/-- The compactly supported cohomology integral of `[dt_T]_c` over `AddCircle T` equals `T`. -/
@[simp]
theorem addCircle_integral_timeFormCSClass :
    compactlySupportedDeRhamCohomology.integral (AddCircle.orientation T)
        (addCircleTimeFormCSClass T) =
      T := by
  rw [addCircleTimeFormCSClass_def, compactlySupportedDeRhamCohomology.integral_mk,
    coe_addCircleTimeFormCSClosed]
  exact AddCircle.integralTopForm_timeForm T

private lemma addCircle_orientation_reindex :
    (AddCircle.orientation T).reindex (finCongr (Nat.zero_add 1).symm) =
      AddCircle.orientation T := by
  rw [show finCongr (Nat.zero_add 1).symm = Equiv.refl (Fin 1) from rfl]
  exact orientation_reindex_refl (AddCircle.orientation T)

/-- The degree `(0, 1)` Poincaré pairing `⟨[1], [dt_T]_c⟩` on `AddCircle T` equals `T`. -/
@[simp]
theorem addCircle_poincarePairing_const_timeForm :
    poincarePairing 𝓘(ℝ) (AddCircle T) (AddCircle.orientation T)
        (deRhamCohomology.const 𝓘(ℝ) (AddCircle T) 1) (addCircleTimeFormCSClass T) =
      T := by
  conv_lhs => rw [← addCircle_orientation_reindex T]
  rw [poincarePairing_const_left, one_mul, addCircle_integral_timeFormCSClass]

/-- The degree `(0, 1)` Poincaré pairing `⟨[1], [dt_T]_c⟩` agrees with the singular-homology
period of `AddCircle.timeForm T` on `AddCircle.fundamentalClass T`. -/
theorem addCircle_poincarePairing_const_timeForm_eq_homologyPeriod :
    poincarePairing 𝓘(ℝ) (AddCircle T) (AddCircle.orientation T)
        (deRhamCohomology.const 𝓘(ℝ) (AddCircle T) 1) (addCircleTimeFormCSClass T) =
      TauCeti.homologyPeriodHom (AddCircle.timeForm T).1 (AddCircle.fundamentalClass T) := by
  rw [addCircle_poincarePairing_const_timeForm,
    AddCircle.homologyPeriodHom_timeForm_fundamentalClass]

/-- The degree `(1, 0)` Poincaré pairing `⟨[dt_T], [1]_c⟩` on `AddCircle T` equals `T`. -/
@[simp]
theorem addCircle_poincarePairing_timeForm_const :
    poincarePairing 𝓘(ℝ) (AddCircle T) (AddCircle.orientation T)
        (addCircleTimeFormClass T) (addCircleOneCSClass T) =
      T := by
  rw [addCircleTimeFormClass_def, addCircleOneCSClass_def, poincarePairing_mk]
  have hwedge : RoughForm.wedge ((addCircleTimeFormClosed T).1 : RoughForm 𝓘(ℝ) (AddCircle T) ℝ 1)
      (addCircleOneCSClosed T).1.1 = (AddCircle.timeForm T).1 := by
    funext x; refine ContinuousAlternatingMap.ext fun v ↦ ?_
    rw [← SmoothForm.coe_wedge, SmoothForm.wedge_apply_zero_right, coe_addCircleTimeFormClosed,
      addCircleOneCSClosed_apply, mul_one]
  rw [hwedge]; exact AddCircle.integralTopForm_timeForm T

private lemma addCircleTimeFormCSClass_span
    (y : compactlySupportedDeRhamCohomology 𝓘(ℝ) (AddCircle T) 1) :
    ∃ b : ℝ, y = b • addCircleTimeFormCSClass T := by
  have hT : T ≠ 0 := (Fact.out : 0 < T).ne'
  refine ⟨compactlySupportedDeRhamCohomology.integral (AddCircle.orientation T) y / T, ?_⟩
  apply compactlySupportedDeRhamCohomology.injective_integral (AddCircle.orientation T)
  rw [map_smul, addCircle_integral_timeFormCSClass, smul_eq_mul, div_mul_cancel₀ _ hT]

private lemma addCircleTimeFormClass_span (x : deRhamCohomology 𝓘(ℝ) (AddCircle T) 1) :
    ∃ a : ℝ, x = a • addCircleTimeFormClass T := by
  obtain ⟨y, rfl⟩ :=
    (compactlySupportedDeRhamCohomology.toDeRhamCohomology_bijective
      (I := 𝓘(ℝ)) (M := AddCircle T) 1).2 x
  obtain ⟨a, rfl⟩ := addCircleTimeFormCSClass_span T y
  exact ⟨a, by rw [map_smul, addCircle_toDeRhamCohomology_timeFormCSClass]⟩

private lemma addCircleOneCSClass_span
    (y : compactlySupportedDeRhamCohomology 𝓘(ℝ) (AddCircle T) 0) :
    ∃ b : ℝ, y = b • addCircleOneCSClass T := by
  obtain ⟨b, hb⟩ := deRhamCohomology.exists_eq_const
    (compactlySupportedDeRhamCohomology.toDeRhamCohomology 𝓘(ℝ) (AddCircle T) 0 y)
  refine ⟨b, ?_⟩
  apply (compactlySupportedDeRhamCohomology.toDeRhamCohomology_bijective
    (I := 𝓘(ℝ)) (M := AddCircle T) 0).1
  rw [hb, map_smul, addCircle_toDeRhamCohomology_oneCSClass, ← map_smul, smul_eq_mul, mul_one]

/-- Nondegeneracy and algebraic-dual bijectivity of the degree `(0, 1)` Poincaré pairing on
`AddCircle T`. -/
theorem addCircle_poincarePairing_zero_one_nondegenerate :
    let P := poincarePairing 𝓘(ℝ) (AddCircle T) (AddCircle.orientation T) (k := 0) (l := 1)
    (∀ x, (∀ y, P x y = 0) → x = 0) ∧ (∀ y, (∀ x, P x y = 0) → y = 0) ∧
    Function.Bijective P ∧ Function.Bijective P.flip := by
  intro P
  have hT : T ≠ 0 := (Fact.out : 0 < T).ne'
  have hconst (a : ℝ) (y : compactlySupportedDeRhamCohomology 𝓘(ℝ) (AddCircle T) 1) :
      P (deRhamCohomology.const 𝓘(ℝ) (AddCircle T) a) y =
        a * compactlySupportedDeRhamCohomology.integral (AddCircle.orientation T) y := by
    change poincarePairing 𝓘(ℝ) (AddCircle T) (AddCircle.orientation T)
      (k := 0) (l := 1) _ y = _
    conv_lhs => rw [← addCircle_orientation_reindex T]
    rw [poincarePairing_const_left]
  have hleft : ∀ x, (∀ y, P x y = 0) → x = 0 := by
    intro x hx; obtain ⟨a, rfl⟩ := deRhamCohomology.exists_eq_const x
    have h0 := hx (addCircleTimeFormCSClass T)
    rw [hconst, addCircle_integral_timeFormCSClass] at h0
    rcases mul_eq_zero.mp h0 with rfl | hT0
    · exact map_zero _
    · exact absurd hT0 hT
  have hright : ∀ y, (∀ x, P x y = 0) → y = 0 := by
    intro y hy; have h0 := hy (deRhamCohomology.const 𝓘(ℝ) (AddCircle T) 1)
    rw [hconst, one_mul] at h0
    exact (injective_iff_map_eq_zero _).mp
      (compactlySupportedDeRhamCohomology.injective_integral (AddCircle.orientation T)) y h0
  refine ⟨hleft, hright, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (injective_iff_map_eq_zero P).mpr fun x hx ↦
      hleft x fun y ↦ by rw [hx, LinearMap.zero_apply]
  · intro L
    refine ⟨deRhamCohomology.const 𝓘(ℝ) (AddCircle T) (L (addCircleTimeFormCSClass T) / T), ?_⟩
    ext y; obtain ⟨b, rfl⟩ := addCircleTimeFormCSClass_span T y
    rw [hconst, map_smul, addCircle_integral_timeFormCSClass, smul_eq_mul, map_smul, smul_eq_mul,
      mul_comm (L _ / T), mul_assoc, mul_comm T, div_mul_cancel₀ _ hT, mul_comm]
  · exact (injective_iff_map_eq_zero P.flip).mpr fun y hy ↦
      hright y fun x ↦ by simpa [LinearMap.flip_apply] using DFunLike.congr_fun hy x
  · intro L
    refine ⟨(L (deRhamCohomology.const 𝓘(ℝ) (AddCircle T) 1) / T) • addCircleTimeFormCSClass T, ?_⟩
    ext x; obtain ⟨a, rfl⟩ := deRhamCohomology.exists_eq_const x
    rw [LinearMap.flip_apply, hconst, map_smul, addCircle_integral_timeFormCSClass, smul_eq_mul,
      div_mul_cancel₀ _ hT,
      show deRhamCohomology.const 𝓘(ℝ) (AddCircle T) a =
        a • deRhamCohomology.const 𝓘(ℝ) (AddCircle T) 1 from by
          rw [← map_smul, smul_eq_mul, mul_one],
      map_smul, smul_eq_mul]

/-- Nondegeneracy and algebraic-dual bijectivity of the degree `(1, 0)` Poincaré pairing on
`AddCircle T`. -/
theorem addCircle_poincarePairing_one_zero_nondegenerate :
    let P := poincarePairing 𝓘(ℝ) (AddCircle T) (AddCircle.orientation T) (k := 1) (l := 0)
    (∀ x, (∀ y, P x y = 0) → x = 0) ∧ (∀ y, (∀ x, P x y = 0) → y = 0) ∧
    Function.Bijective P ∧ Function.Bijective P.flip := by
  intro P
  have hT : T ≠ 0 := (Fact.out : 0 < T).ne'
  have hpair : P (addCircleTimeFormClass T) (addCircleOneCSClass T) = T :=
    addCircle_poincarePairing_timeForm_const T
  have hleft : ∀ x, (∀ y, P x y = 0) → x = 0 := by
    intro x hx; obtain ⟨a, rfl⟩ := addCircleTimeFormClass_span T x
    have h0 := hx (addCircleOneCSClass T)
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hpair] at h0
    rcases mul_eq_zero.mp h0 with rfl | hT0
    · exact zero_smul ℝ _
    · exact absurd hT0 hT
  have hright : ∀ y, (∀ x, P x y = 0) → y = 0 := by
    intro y hy; obtain ⟨b, rfl⟩ := addCircleOneCSClass_span T y
    have h0 := hy (addCircleTimeFormClass T)
    rw [map_smul, smul_eq_mul, hpair] at h0
    rcases mul_eq_zero.mp h0 with rfl | hT0
    · exact zero_smul ℝ _
    · exact absurd hT0 hT
  refine ⟨hleft, hright, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (injective_iff_map_eq_zero P).mpr fun x hx ↦
      hleft x fun y ↦ by rw [hx, LinearMap.zero_apply]
  · intro L
    refine ⟨(L (addCircleOneCSClass T) / T) • addCircleTimeFormClass T, ?_⟩
    ext y; obtain ⟨b, rfl⟩ := addCircleOneCSClass_span T y
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hpair, div_mul_cancel₀ _ hT]
  · exact (injective_iff_map_eq_zero P.flip).mpr fun y hy ↦
      hright y fun x ↦ by simpa [LinearMap.flip_apply] using DFunLike.congr_fun hy x
  · intro L
    refine ⟨(L (addCircleTimeFormClass T) / T) • addCircleOneCSClass T, ?_⟩
    ext x; obtain ⟨a, rfl⟩ := addCircleTimeFormClass_span T x
    simp only [LinearMap.flip_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hpair,
      div_mul_cancel₀ _ hT]

/-- **Poincaré pairing nondegeneracy on `AddCircle T`**: in both complementary degree pairs
`(0, 1)` and `(1, 0)`, the Poincaré pairing on `AddCircle T` is left-nondegenerate,
right-nondegenerate, and induces linear isomorphisms onto the algebraic duals. -/
theorem addCircle_poincarePairing_nondegenerate :
    (let P₀₁ := poincarePairing 𝓘(ℝ) (AddCircle T) (AddCircle.orientation T) (k := 0) (l := 1)
    (∀ x, (∀ y, P₀₁ x y = 0) → x = 0) ∧ (∀ y, (∀ x, P₀₁ x y = 0) → y = 0) ∧
    Function.Bijective P₀₁ ∧ Function.Bijective P₀₁.flip) ∧
    (let P₁₀ := poincarePairing 𝓘(ℝ) (AddCircle T) (AddCircle.orientation T) (k := 1) (l := 0)
    (∀ x, (∀ y, P₁₀ x y = 0) → x = 0) ∧ (∀ y, (∀ x, P₁₀ x y = 0) → y = 0) ∧
    Function.Bijective P₁₀ ∧ Function.Bijective P₁₀.flip) :=
  ⟨addCircle_poincarePairing_zero_one_nondegenerate T,
    addCircle_poincarePairing_one_zero_nondegenerate T⟩

end AddCirclePairing

/-! ### 3. Conformal Rescaling of Geodesic Balls, AVR, and Polynomial Growth -/

section ConformalBallGrowth

section PathAndEDist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma enorm_curveVelocity_constRescale
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (γ : ℝ → M) (t : ℝ) :
    let g' := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
    ‖mfderiv 𝓘(ℝ, ℝ) I (toWithMetric g' ∘ γ) t (1 : TangentSpace 𝓘(ℝ, ℝ) t)‖ₑ =
      ENNReal.ofReal (Real.sqrt c) *
        ‖mfderiv 𝓘(ℝ, ℝ) I (toWithMetric g ∘ γ) t (1 : TangentSpace 𝓘(ℝ, ℝ) t)‖ₑ := by
  intro g'
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg c)]
  congr 1
  by_cases hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t
  · set v' := mfderiv 𝓘(ℝ, ℝ) I (toWithMetric g' ∘ γ) t (1 : TangentSpace 𝓘(ℝ, ℝ) t)
    set v := mfderiv 𝓘(ℝ, ℝ) I (toWithMetric g ∘ γ) t (1 : TangentSpace 𝓘(ℝ, ℝ) t)
    have hv' : mfderiv I I ofWithMetric (toWithMetric g' (γ t)) v' =
        mfderiv 𝓘(ℝ, ℝ) I γ t (1 : TangentSpace 𝓘(ℝ, ℝ) t) := by
      have hcomp := mfderiv_comp_apply t
        (WithMetric.hasMFDerivAt_toWithMetric (g := g') (γ t)).mdifferentiableAt hγ
        (1 : TangentSpace 𝓘(ℝ, ℝ) t)
      simpa only [v', hcomp] using
        WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (g := g') (γ t)
          (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : TangentSpace 𝓘(ℝ, ℝ) t))
    have hv : mfderiv I I ofWithMetric (toWithMetric g (γ t)) v =
        mfderiv 𝓘(ℝ, ℝ) I γ t (1 : TangentSpace 𝓘(ℝ, ℝ) t) := by
      have hcomp := mfderiv_comp_apply t
        (WithMetric.hasMFDerivAt_toWithMetric (g := g) (γ t)).mdifferentiableAt hγ
        (1 : TangentSpace 𝓘(ℝ, ℝ) t)
      simpa only [v, hcomp] using
        WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (g := g) (γ t)
          (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : TangentSpace 𝓘(ℝ, ℝ) t))
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
      WithMetric.inner_rescale (g := g) (hf := contMDiff_const) (hf_pos := fun _ ↦ hc),
      WithMetric.inner_def (g := g)]
    dsimp only [Function.comp_apply]
    rw [WithMetric.ofWithMetric_toWithMetric, WithMetric.ofWithMetric_toWithMetric, hv', hv,
      Real.sqrt_mul hc.le]
  · have hcomp' : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) I (toWithMetric g' ∘ γ) t := fun hc' ↦
      hγ <| (show ofWithMetric ∘ (toWithMetric g' ∘ γ) = γ from
        funext fun s ↦ WithMetric.ofWithMetric_toWithMetric (g := g') (γ s)) ▸
        (WithMetric.hasMFDerivAt_ofWithMetric
          (g := g') (toWithMetric g' (γ t))).mdifferentiableAt.comp t hc'
    have hcomp : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) I (toWithMetric g ∘ γ) t := fun hc₀ ↦
      hγ <| (show ofWithMetric ∘ (toWithMetric g ∘ γ) = γ from
        funext fun s ↦ WithMetric.ofWithMetric_toWithMetric (g := g) (γ s)) ▸
        (WithMetric.hasMFDerivAt_ofWithMetric
          (g := g) (toWithMetric g (γ t))).mdifferentiableAt.comp t hc₀
    rw [mfderiv_zero_of_not_mdifferentiableAt hcomp',
      mfderiv_zero_of_not_mdifferentiableAt hcomp]
    simp only [zero_apply, norm_zero, mul_zero]

/-- Under a constant conformal rescaling `g' = c g` (`c > 0`), the Riemannian path length of any
curve scales by `√c`. -/
theorem pathELength_constRescale
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (γ : ℝ → M) (a b : ℝ) :
    let g' := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
    _root_.Manifold.pathELength I (toWithMetric g' ∘ γ) a b =
      ENNReal.ofReal (Real.sqrt c) * _root_.Manifold.pathELength I (toWithMetric g ∘ γ) a b := by
  intro g'
  rw [_root_.Manifold.pathELength_eq_lintegral_mfderiv_Icc,
    _root_.Manifold.pathELength_eq_lintegral_mfderiv_Icc,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_congr_fun measurableSet_Icc fun t _ ↦
    enorm_curveVelocity_constRescale g hc γ t

/-- Under a constant conformal rescaling `g' = c g` (`c > 0`), the extended Riemannian distance
scales by `√c`. -/
theorem riemannianEDist_constRescale
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (x y : M) :
    let g' := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
    _root_.Manifold.riemannianEDist I (toWithMetric g' x) (toWithMetric g' y) =
      ENNReal.ofReal (Real.sqrt c) *
        _root_.Manifold.riemannianEDist I (toWithMetric g x) (toWithMetric g y) := by
  intro g'
  set s : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt c)
  have hs_pos : 0 < s := ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hc)
  have hs_ne_top : s ≠ ⊤ := ENNReal.ofReal_ne_top
  have hge : s * _root_.Manifold.riemannianEDist I (toWithMetric g x) (toWithMetric g y) ≤
      _root_.Manifold.riemannianEDist I (toWithMetric g' x) (toWithMetric g' y) := by
    refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ' h0 h1 hγ' ↦ ?_
    let γ : ℝ → M := ofWithMetric ∘ γ'
    have hγg : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (toWithMetric g ∘ γ) (Icc 0 1) :=
      ((WithMetric.contMDiff_toWithMetric (g := g) (k := 1)).comp
        (WithMetric.contMDiff_ofWithMetric (g := g') (k := 1))).comp_contMDiffOn hγ'
    have hle := _root_.Manifold.riemannianEDist_le_pathELength hγg
      (x := toWithMetric g x) (y := toWithMetric g y)
      (by simp [γ, h0]) (by simp [γ, h1]) zero_le_one
    calc s * _root_.Manifold.riemannianEDist I (toWithMetric g x) (toWithMetric g y)
        ≤ s * _root_.Manifold.pathELength I (toWithMetric g ∘ γ) 0 1 :=
          mul_le_mul_of_nonneg_left hle zero_le
      _ = _root_.Manifold.pathELength I (toWithMetric g' ∘ γ) 0 1 :=
          (pathELength_constRescale g hc γ 0 1).symm
      _ = _root_.Manifold.pathELength I γ' 0 1 := by
          rw [show toWithMetric g' ∘ γ = γ' from
            funext fun t ↦ WithMetric.toWithMetric_ofWithMetric g' (γ' t)]
  have hinv : s⁻¹ * _root_.Manifold.riemannianEDist I (toWithMetric g' x) (toWithMetric g' y) ≤
      _root_.Manifold.riemannianEDist I (toWithMetric g x) (toWithMetric g y) := by
    refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γg h0 h1 hγg ↦ ?_
    let γ : ℝ → M := ofWithMetric ∘ γg
    have hγ' : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (toWithMetric g' ∘ γ) (Icc 0 1) :=
      ((WithMetric.contMDiff_toWithMetric (g := g') (k := 1)).comp
        (WithMetric.contMDiff_ofWithMetric (g := g) (k := 1))).comp_contMDiffOn hγg
    have hle := _root_.Manifold.riemannianEDist_le_pathELength hγ'
      (x := toWithMetric g' x) (y := toWithMetric g' y)
      (by simp [γ, h0]) (by simp [γ, h1]) zero_le_one
    calc s⁻¹ * _root_.Manifold.riemannianEDist I (toWithMetric g' x) (toWithMetric g' y)
        ≤ s⁻¹ * _root_.Manifold.pathELength I (toWithMetric g' ∘ γ) 0 1 :=
          mul_le_mul_of_nonneg_left hle zero_le
      _ = s⁻¹ * (s * _root_.Manifold.pathELength I (toWithMetric g ∘ γ) 0 1) := by
          rw [pathELength_constRescale g hc γ 0 1]
      _ = _root_.Manifold.pathELength I γg 0 1 := by
          rw [← mul_assoc, show toWithMetric g ∘ γ = γg from
            funext fun t ↦ WithMetric.toWithMetric_ofWithMetric g (γg t),
            ENNReal.inv_mul_cancel hs_pos.ne' hs_ne_top, one_mul]
  refine le_antisymm ?_ hge
  calc _root_.Manifold.riemannianEDist I (toWithMetric g' x) (toWithMetric g' y)
      = (s * s⁻¹) * _root_.Manifold.riemannianEDist I (toWithMetric g' x) (toWithMetric g' y) := by
        rw [ENNReal.mul_inv_cancel hs_pos.ne' hs_ne_top, one_mul]
    _ = s * (s⁻¹ * _root_.Manifold.riemannianEDist I (toWithMetric g' x) (toWithMetric g' y)) :=
        mul_assoc _ _ _
    _ ≤ s * _root_.Manifold.riemannianEDist I (toWithMetric g x) (toWithMetric g y) :=
        mul_le_mul_of_nonneg_left hinv zero_le

end PathAndEDist

section MetricAndBalls

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Under a constant conformal rescaling `g' = c g` (`c > 0`), the intrinsic Riemannian distance
on `WithMetric g'` equals `√c` times the intrinsic Riemannian distance on `WithMetric g`. -/
theorem riemannianDist_constRescale
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (x y : M) :
    let g' := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
    let _ : MetricSpace (WithMetric g) := withMetricMetricSpace (I := I) g
    let _ : MetricSpace (WithMetric g') := withMetricMetricSpace (I := I) g'
    dist (toWithMetric g' x) (toWithMetric g' y) =
      Real.sqrt c * dist (toWithMetric g x) (toWithMetric g y) := by
  intro g' _ _
  have _ : IsRiemannianManifold I (WithMetric g) := ⟨fun _ _ ↦ rfl⟩
  have _ : IsRiemannianManifold I (WithMetric g') := ⟨fun _ _ ↦ rfl⟩
  rw [IsRiemannianManifold.dist_eq_toReal_riemannianEDist (I := I),
    IsRiemannianManifold.dist_eq_toReal_riemannianEDist (I := I),
    riemannianEDist_constRescale g hc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg c)]

/-- Membership in the geodesic ball of radius `r` for `c g` is equivalent to membership in the
geodesic ball of radius `r / √c` for `g`. -/
theorem mem_ball_constRescale_iff
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (p q : M) (r : ℝ) :
    let g' := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
    let _ : MetricSpace (WithMetric g) := withMetricMetricSpace (I := I) g
    let _ : MetricSpace (WithMetric g') := withMetricMetricSpace (I := I) g'
    toWithMetric g' q ∈ Metric.ball (toWithMetric g' p) r ↔
      toWithMetric g q ∈ Metric.ball (toWithMetric g p) (r / Real.sqrt c) := by
  intro g' _ _
  rw [Metric.mem_ball, Metric.mem_ball, riemannianDist_constRescale g hc, mul_comm,
    lt_div_iff₀ (Real.sqrt_pos.mpr hc)]

/-- The geodesic ball `Metric.ball (toWithMetric g' p) r` for `g' = c g` pulls back along the
identity map `WithMetric g → WithMetric g'` to `Metric.ball (toWithMetric g p) (r / √c)`. -/
theorem preimage_ball_constRescale
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (p : M) (r : ℝ) :
    let g' := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
    let _ : MetricSpace (WithMetric g) := withMetricMetricSpace (I := I) g
    let _ : MetricSpace (WithMetric g') := withMetricMetricSpace (I := I) g'
    (fun x : WithMetric g ↦ toWithMetric g' x.ofWithMetric) ⁻¹'
        Metric.ball (toWithMetric g' p) r =
      Metric.ball (toWithMetric g p) (r / Real.sqrt c) := by
  intro g' _ _
  ext ⟨x⟩; exact mem_ball_constRescale_iff g hc p x r

variable [LindelofSpace M]

/-- In `ℝ≥0∞`, the Riemannian volume of a geodesic ball `B_{c g}(p, r)` equals
`ENNReal.ofReal (c ^ (dim / 2))` times the Riemannian volume of `B_g(p, r / √c)`. -/
theorem riemannianVolume_constRescale_ball_ennreal
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (p : M) (r : ℝ) :
    let g' := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
    let _ : MetricSpace (WithMetric g) := withMetricMetricSpace (I := I) g
    let _ : MetricSpace (WithMetric g') := withMetricMetricSpace (I := I) g'
    TauCeti.riemannianVolume I (WithMetric g') (Metric.ball (toWithMetric g' p) r) =
      ENNReal.ofReal (c ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        TauCeti.riemannianVolume I (WithMetric g)
          (Metric.ball (toWithMetric g p) (r / Real.sqrt c)) := by
  intro g' _ _
  let ι : WithMetric g → WithMetric g' := fun x ↦ toWithMetric g' x.ofWithMetric
  have hι : Measurable ι :=
    (WithMetric.continuous_toWithMetric.comp WithMetric.continuous_ofWithMetric).measurable
  rw [WithMetric.riemannianVolume_rescale (g := g) (f := fun _ ↦ c)
      (hf := contMDiff_const) (hf_pos := fun _ ↦ hc),
    Measure.map_apply hι Metric.isOpen_ball.measurableSet,
    preimage_ball_constRescale g hc p r,
    withDensity_apply _ Metric.isOpen_ball.measurableSet, setLIntegral_const]

/-- **Geodesic ball volume scaling under constant conformal rescaling**:
`Vol_{c g}(B_{c g}(p, r)) = c ^ (n / 2) * Vol_g(B_g(p, r / √c))`. -/
theorem riemannianVolume_ballGrowth_scaling
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (p : M) (r : ℝ) :
    let g' := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
    let _ : MetricSpace (WithMetric g) := withMetricMetricSpace (I := I) g
    let _ : MetricSpace (WithMetric g') := withMetricMetricSpace (I := I) g'
    (TauCeti.riemannianVolume I (WithMetric g') (Metric.ball (toWithMetric g' p) r)).toReal =
      c ^ ((Module.finrank ℝ E : ℝ) / 2) *
        (TauCeti.riemannianVolume I (WithMetric g)
          (Metric.ball (toWithMetric g p) (r / Real.sqrt c))).toReal := by
  intro g' _ _
  have h := congrArg ENNReal.toReal (riemannianVolume_constRescale_ball_ennreal g hc p r)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hc.le _)] using h

end MetricAndBalls

section RatiosAndGrowth

/-- Flat Euclidean model ball volume scaling: for `1 ≤ n`, `c > 0`, and `r ≥ 0`,
`V_0^{(n)}(r) = c ^ (n / 2) * V_0^{(n)}(r / √c)`. -/
theorem modelBallVolume_zero_scaling {n : ℕ} (hn : 1 ≤ n) {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    modelBallVolume n 0 r = c ^ ((n : ℝ) / 2) * modelBallVolume n 0 (r / Real.sqrt c) := by
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  rw [modelBallVolume_zero_eq hn hr, modelBallVolume_zero_eq hn (div_nonneg hr hs.le), div_pow]
  have hpow : (Real.sqrt c) ^ n = c ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]; congr 1; ring
  rw [hpow]
  have hcp : c ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  field_simp [hcp]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M]

/-- The Euclidean geodesic-ball volume ratio scales by radial rescaling `r ↦ r / √c`. -/
theorem ballVolumeRatio_constRescale
    (hn : 1 ≤ Module.finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (p : M) (r : ℝ) :
    let g' := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
    let _ : MetricSpace (WithMetric g) := withMetricMetricSpace (I := I) g
    let _ : MetricSpace (WithMetric g') := withMetricMetricSpace (I := I) g'
    ballVolumeRatio I (WithMetric g') (toWithMetric g' p) r =
      ballVolumeRatio I (WithMetric g) (toWithMetric g p) (r / Real.sqrt c) := by
  intro g' _ _
  rcases le_or_gt r 0 with hr | hr
  · have hr' : r / Real.sqrt c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hr (Real.sqrt_nonneg c)
    rw [ballVolumeRatio_of_nonpos I (WithMetric g') (toWithMetric g' p) hr,
      ballVolumeRatio_of_nonpos I (WithMetric g) (toWithMetric g p) hr']
  · have hcp : c ^ ((Module.finrank ℝ E : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    rw [ballVolumeRatio_def, ballVolumeRatio_def,
      riemannianVolume_ballGrowth_scaling g hc p r,
      modelBallVolume_zero_scaling hn hc hr.le, mul_div_mul_left _ _ hcp]

/-- **Scale invariance of the pointwise asymptotic volume ratio**: for `1 ≤ dim M`,
`AVR_p(M, c g) = AVR_p(M, g)` for every `c > 0` and `p : M`. -/
theorem asymptoticVolumeRatioAt_constRescale
    (hn : 1 ≤ Module.finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (p : M) :
    let g' := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
    let _ : MetricSpace (WithMetric g) := withMetricMetricSpace (I := I) g
    let _ : MetricSpace (WithMetric g') := withMetricMetricSpace (I := I) g'
    asymptoticVolumeRatioAt I (WithMetric g') (toWithMetric g' p) =
      asymptoticVolumeRatioAt I (WithMetric g) (toWithMetric g p) := by
  intro g' _ _
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  rw [asymptoticVolumeRatioAt_def, asymptoticVolumeRatioAt_def]
  congr 1; ext t; constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r / Real.sqrt c, div_pos hr hs, (ballVolumeRatio_constRescale hn g hc p r).symm⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u * Real.sqrt c, mul_pos hu hs, ?_⟩
    rw [ballVolumeRatio_constRescale hn g hc p (u * Real.sqrt c), mul_div_cancel_right₀ _ hs.ne']

/-- **Scale invariance of the global asymptotic volume ratio**: on a complete boundaryless
manifold `(M, g)` of dimension `n ≥ 2` with `Ric_g ≥ 0`, `AVR(M, c g) = AVR(M, g)` for every
`c > 0`. -/
theorem asymptoticVolumeRatio_constRescale
    [I.Boundaryless] [Nonempty M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hcomp : let _ : MetricSpace (WithMetric g) := withMetricMetricSpace (I := I) g
      CompleteSpace (WithMetric g))
    (hRic : let _ : MetricSpace (WithMetric g) := withMetricMetricSpace (I := I) g
      ∀ (x : WithMetric g) (w : TangentSpace I x),
        0 ≤ (leviCivitaConnection I (WithMetric g)).ricciTensor x w w)
    {c : ℝ} (hc : 0 < c) :
    let g' := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
    let _ : MetricSpace (WithMetric g) := withMetricMetricSpace (I := I) g
    let _ : MetricSpace (WithMetric g') := withMetricMetricSpace (I := I) g'
    let _ : Nonempty (WithMetric g) := ⟨toWithMetric g (Classical.arbitrary M)⟩
    let _ : Nonempty (WithMetric g') := ⟨toWithMetric g' (Classical.arbitrary M)⟩
    asymptoticVolumeRatio I (WithMetric g') = asymptoticVolumeRatio I (WithMetric g) := by
  intro g' _ _ _ _
  have _ : CompleteSpace (WithMetric g) := hcomp
  have _ : T3Space (WithMetric g) := (WithMetric.homeomorph g).symm.t3Space
  have _ : IsRiemannianManifold I (WithMetric g) := ⟨fun _ _ ↦ rfl⟩
  let p₀ : M := (Classical.arbitrary (WithMetric g')).ofWithMetric
  have hmk : toWithMetric g' p₀ = Classical.arbitrary (WithMetric g') :=
    WithMetric.toWithMetric_ofWithMetric g' _
  rw [asymptoticVolumeRatio_def, ← hmk,
    asymptoticVolumeRatioAt_constRescale (by omega) g hc p₀,
    ← asymptoticVolumeRatio_eq_at hdim hRic (toWithMetric g p₀)]

/-- **Polynomial volume growth scaling under constant conformal rescaling**:
`(M, g)` has polynomial volume growth of order `1 + α` and constant `L` at `p` if and only if
`(M, c g)` has polynomial volume growth of order `1 + α` and constant
`c ^ ((n - (1 + α)) / 2) * L` at `p`. -/
theorem hasPolynomialVolumeGrowth_constRescale_iff
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (p : M) (α L : ℝ) :
    let g' := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
    let _ : MetricSpace (WithMetric g) := withMetricMetricSpace (I := I) g
    let _ : MetricSpace (WithMetric g') := withMetricMetricSpace (I := I) g'
    HasPolynomialVolumeGrowth I (WithMetric g) (toWithMetric g p) α L ↔
      HasPolynomialVolumeGrowth I (WithMetric g') (toWithMetric g' p) α
        (c ^ (((Module.finrank ℝ E : ℝ) - (1 + α)) / 2) * L) := by
  intro g' _ _
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set κ : ℝ := c ^ ((n - (1 + α)) / 2)
  have hκ_pos : 0 < κ := Real.rpow_pos_of_pos hc _
  have hs_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hratio : ∀ r > 0,
      (TauCeti.riemannianVolume I (WithMetric g') (Metric.ball (toWithMetric g' p) r)).toReal /
          r ^ (1 + α) =
        κ * ((TauCeti.riemannianVolume I (WithMetric g)
            (Metric.ball (toWithMetric g p) (r / Real.sqrt c))).toReal /
          (r / Real.sqrt c) ^ (1 + α)) := fun r hr ↦ by
    have hru : 0 < r / Real.sqrt c := div_pos hr hs_pos
    have hrpow : r ^ (1 + α) = c ^ ((1 + α) / 2) * (r / Real.sqrt c) ^ (1 + α) := by
      conv_lhs => rw [(mul_div_cancel₀ r hs_pos.ne').symm]
      rw [Real.mul_rpow hs_pos.le hru.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hc.le]
      congr 2; ring
    have hκ_eq : c ^ (n / 2) / c ^ ((1 + α) / 2) = κ := by
      change c ^ (n / 2) / c ^ ((1 + α) / 2) = c ^ ((n - (1 + α)) / 2)
      rw [← Real.rpow_sub hc]; congr 1; ring
    rw [riemannianVolume_ballGrowth_scaling g hc p r, hrpow, mul_div_mul_comm, hκ_eq]
  rw [hasPolynomialVolumeGrowth_iff, hasPolynomialVolumeGrowth_iff]
  constructor
  · rintro ⟨hL, ht⟩
    refine ⟨mul_pos hκ_pos hL,
      ((ht.comp (tendsto_id.atTop_div_const hs_pos)).const_mul κ).congr' ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (hratio r hr).symm
  · rintro ⟨hκL, ht⟩
    refine ⟨(mul_pos_iff_of_pos_left hκ_pos).mp hκL, ?_⟩
    have ht' := (ht.comp (tendsto_id.const_mul_atTop hs_pos)).const_mul κ⁻¹
    rw [inv_mul_cancel_left₀ hκ_pos.ne'] at ht'
    refine ht'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    simp only [Function.comp_apply, id_eq]
    rw [hratio _ (mul_pos hs_pos hu), mul_div_cancel_left₀ _ hs_pos.ne',
      inv_mul_cancel_left₀ hκ_pos.ne']

end RatiosAndGrowth

end ConformalBallGrowth

/-! ### 4. Cartan Divergence Identity on the Riemannian Volume Form -/

section DivergenceCohomology

section VolumeSmoothForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The Riemannian volume form of an oriented smooth Riemannian manifold bundled as a
`SmoothForm`. -/
def riemannianVolumeSmoothForm {m : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m)) :
    SmoothForm I M ℝ m :=
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using ‹IsManifold I ∞ M›
  ⟨TauCeti.riemannianVolumeForm o,
    (TauCeti.isSmoothForm_riemannianVolumeForm (n := ∞) o).mem_smoothBundleForms⟩

/-- The underlying rough form of `riemannianVolumeSmoothForm o` is
`TauCeti.riemannianVolumeForm o`. -/
@[simp, grind =]
theorem coe_riemannianVolumeSmoothForm {m : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) :
    (riemannianVolumeSmoothForm o : RoughForm I M ℝ m) = TauCeti.riemannianVolumeForm o := by
  unfold riemannianVolumeSmoothForm; rfl

/-- Pointwise evaluation of `riemannianVolumeSmoothForm o`. -/
theorem riemannianVolumeSmoothForm_apply {m : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (x : M) (v : Fin m → TangentSpace I x) :
    (riemannianVolumeSmoothForm o).1 x v = TauCeti.riemannianVolumeForm o x v := by
  rw [coe_riemannianVolumeSmoothForm]

/-- Every Riemannian volume form is closed as a top-degree smooth form. -/
theorem riemannianVolumeSmoothForm_isClosed {m : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) :
    (riemannianVolumeSmoothForm o).IsClosed :=
  SmoothForm.isClosed_of_finrank_le (by simpa using o.card_eq.symm.le) _

/-- `riemannianVolumeSmoothForm o` lies in `closedForms I M m`. -/
theorem riemannianVolumeSmoothForm_mem_closedForms {m : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) :
    riemannianVolumeSmoothForm o ∈ closedForms I M m :=
  (mem_closedForms I _).mpr ((SmoothForm.isClosed_def _).mp (riemannianVolumeSmoothForm_isClosed o))

/-- **Cartan's divergence identity**: `ℒ_X dVol = (div X) dVol` pointwise at every `x : M`. -/
theorem lieDeriv_riemannianVolumeSmoothForm_apply {m : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin (m + 1)))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (SmoothForm.lieDeriv X (riemannianVolumeSmoothForm o)).1 x =
      TauCeti.Manifold.divergence I X x • TauCeti.riemannianVolumeForm o x := by
  have h1 := congrArg Subtype.val
    (SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed X
      (riemannianVolumeSmoothForm_isClosed o))
  rw [TauCeti.mextDerivₗ_apply, SmoothForm.coe_interior, coe_riemannianVolumeSmoothForm,
    TauCeti.mextDeriv_interior_riemannianVolumeForm o
      (X.contMDiff.mdifferentiable (by simp))] at h1
  exact congrFun h1 x

/-- A smooth vector field preserves the Riemannian volume form (`ℒ_X dVol = 0`) if and only if
its Riemannian divergence vanishes identically. -/
theorem lieDeriv_riemannianVolumeSmoothForm_eq_zero_iff {m : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin (m + 1)))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    SmoothForm.lieDeriv X (riemannianVolumeSmoothForm o) = 0 ↔
      ∀ x, TauCeti.Manifold.divergence I X x = 0 := by
  constructor
  · intro h x
    have hx : (SmoothForm.lieDeriv X (riemannianVolumeSmoothForm o)).1 x = 0 := by
      rw [h]; rfl
    rw [lieDeriv_riemannianVolumeSmoothForm_apply] at hx
    have hm : Module.finrank ℝ (TangentSpace I x) = m + 1 := by
      simpa using o.finrank_tangentSpace_eq x
    let b : OrthonormalBasis (Fin (m + 1)) ℝ (TangentSpace I x) :=
      (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hm)
    have hval := congrArg (fun (α : TangentSpace I x [⋀^Fin (m + 1)]→L[ℝ] ℝ) ↦ α b) hx
    have hne : TauCeti.riemannianVolumeForm o x b ≠ 0 := fun hz ↦ by
      have habs := TauCeti.abs_riemannianVolumeForm_apply_orthonormal o x b
      rw [hz, abs_zero] at habs; exact zero_ne_one habs
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at hval
    exact (mul_eq_zero.mp hval).resolve_right hne
  · intro h; ext x v; rw [lieDeriv_riemannianVolumeSmoothForm_apply, h x, zero_smul]; rfl

/-- Contracting a compactly supported smooth vector field into the Riemannian volume form yields a
compactly supported `m`-form. -/
theorem interior_riemannianVolumeSmoothForm_mem_compactlySupportedForms {m : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin (m + 1)))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hc : HasCompactSupport (β := E) X) :
    (riemannianVolumeSmoothForm o).interior X ∈ compactlySupportedForms I M m := by
  rw [mem_compactlySupportedForms]
  refine hc.of_isClosed_subset (_root_.isClosed_tsupport _)
    (closure_minimal ?_ (_root_.isClosed_tsupport (α := E) X))
  intro x hx; by_contra hnx
  have hXx : X x = 0 := _root_.image_eq_zero_of_notMem_tsupport (α := E) hnx
  apply hx; ext v
  rw [SmoothForm.interior_apply, coe_riemannianVolumeSmoothForm, hXx]
  exact (TauCeti.riemannianVolumeForm o x).map_coord_zero 0 rfl

/-- For a compactly supported smooth vector field `X`, `ℒ_X dVol` is compactly supported exact. -/
theorem lieDeriv_riemannianVolumeSmoothForm_mem_exactCompactlySupportedForms {m : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin (m + 1)))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hc : HasCompactSupport (β := E) X) :
    SmoothForm.lieDeriv X (riemannianVolumeSmoothForm o) ∈
      exactCompactlySupportedForms I M (m + 1) := by
  rw [SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed X
    (riemannianVolumeSmoothForm_isClosed o), exactCompactlySupportedForms_succ]
  exact Submodule.mem_map_of_mem
    (interior_riemannianVolumeSmoothForm_mem_compactlySupportedForms o X hc)

end VolumeSmoothForm

/-- **Cohomological vanishing of `ℒ_X dVol` and the divergence theorem**: for any smooth compactly
supported vector field `X` on an oriented boundaryless Riemannian `(m + 1)`-manifold, the top form
`ℒ_X dVol = (div X) dVol` represents `0` in `H^{m+1}_c(M)`, has `integralTopForm = 0`, and
satisfies `∫_M div X dVol = 0`. -/
theorem divergence_lieDeriv_volume_cohomology_zero
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {m : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin (m + 1)))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hc : HasCompactSupport (β := E) X) :
    compactlySupportedDeRhamCohomology.mk I (m + 1)
        ⟨SmoothForm.lieDeriv X (riemannianVolumeSmoothForm o),
          exactCompactlySupportedForms_le_compactlySupportedClosedForms I (m + 1)
            (lieDeriv_riemannianVolumeSmoothForm_mem_exactCompactlySupportedForms o X hc)⟩ = 0 ∧
      integralTopForm o (SmoothForm.lieDeriv X (riemannianVolumeSmoothForm o)).1 = 0 ∧
      ∫ x, TauCeti.Manifold.divergence I X x ∂TauCeti.riemannianVolume I M = 0 := by
  have hex := lieDeriv_riemannianVolumeSmoothForm_mem_exactCompactlySupportedForms o X hc
  exact ⟨(compactlySupportedDeRhamCohomology.mk_eq_zero_iff I (m + 1) _).mpr hex,
    integralTopForm_eq_zero_of_mem_exactCompactlySupportedForms o hex,
    TauCeti.Manifold.integral_divergence_eq_zero (X.contMDiff.of_le (by simp)) hc⟩

end DivergenceCohomology

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for the Poincaré pairing on `AddCircle 1`: both pairings `(0, 1)` and
`(1, 0)` evaluate to `1` on nonzero canonical classes, and the pairing is nondegenerate. -/
theorem witness_addCircle_poincarePairing :
    let _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    compactlySupportedDeRhamCohomology.integral (AddCircle.orientation (1 : ℝ))
        (addCircleTimeFormCSClass (1 : ℝ)) = 1 ∧
      poincarePairing 𝓘(ℝ) (AddCircle (1 : ℝ)) (AddCircle.orientation (1 : ℝ))
          (deRhamCohomology.const 𝓘(ℝ) (AddCircle (1 : ℝ)) (1 : ℝ))
          (addCircleTimeFormCSClass (1 : ℝ)) = 1 ∧
      poincarePairing 𝓘(ℝ) (AddCircle (1 : ℝ)) (AddCircle.orientation (1 : ℝ))
          (addCircleTimeFormClass (1 : ℝ)) (addCircleOneCSClass (1 : ℝ)) = 1 ∧
      deRhamCohomology.const 𝓘(ℝ) (AddCircle (1 : ℝ)) (1 : ℝ) ≠ 0 ∧
      addCircleTimeFormCSClass (1 : ℝ) ≠ 0 ∧
      addCircleTimeFormClass (1 : ℝ) ≠ 0 ∧
      addCircleOneCSClass (1 : ℝ) ≠ 0 ∧
      ((let P₀₁ := poincarePairing 𝓘(ℝ) (AddCircle (1 : ℝ)) (AddCircle.orientation (1 : ℝ))
          (k := 0) (l := 1)
        (∀ x, (∀ y, P₀₁ x y = 0) → x = 0) ∧ (∀ y, (∀ x, P₀₁ x y = 0) → y = 0) ∧
        Function.Bijective P₀₁ ∧ Function.Bijective P₀₁.flip) ∧
       (let P₁₀ := poincarePairing 𝓘(ℝ) (AddCircle (1 : ℝ)) (AddCircle.orientation (1 : ℝ))
          (k := 1) (l := 0)
        (∀ x, (∀ y, P₁₀ x y = 0) → x = 0) ∧ (∀ y, (∀ x, P₁₀ x y = 0) → y = 0) ∧
        Function.Bijective P₁₀ ∧ Function.Bijective P₁₀.flip)) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have h01 := addCircle_poincarePairing_const_timeForm (1 : ℝ)
  have h10 := addCircle_poincarePairing_timeForm_const (1 : ℝ)
  refine ⟨addCircle_integral_timeFormCSClass (1 : ℝ), h01, h10, ?_, ?_, ?_, ?_,
    addCircle_poincarePairing_nondegenerate (1 : ℝ)⟩
  · intro h; rw [h, map_zero, LinearMap.zero_apply] at h01; exact zero_ne_one h01
  · intro h; rw [h, map_zero] at h01; exact zero_ne_one h01
  · intro h; rw [h, map_zero, LinearMap.zero_apply] at h10; exact zero_ne_one h10
  · intro h; rw [h, map_zero] at h10; exact zero_ne_one h10

/-- Non-vacuity witness for conformal geodesic-ball volume scaling on `EuclideanSpace ℝ (Fin 3)`
under rescaling by `c = 4`: ball volume at radius `r` scales by `8` with radius halved to `r / 2`,
cubic polynomial volume growth with constant `(4 / 3) * π` is preserved, and the pointwise
asymptotic volume ratio is invariant. -/
theorem witness_euclideanThree_ballGrowth_scaling :
    let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := 𝓡 3) (n := ∞) (F := EuclideanSpace ℝ (Fin 3))
      (V := fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace (𝓡 3) x)
    let g' := g.rescale (fun _ ↦ (4 : ℝ)) contMDiff_const (fun _ ↦ by norm_num)
    let _ : MetricSpace (WithMetric g) := withMetricMetricSpace (I := 𝓡 3) g
    let _ : MetricSpace (WithMetric g') := withMetricMetricSpace (I := 𝓡 3) g'
    (∀ r : ℝ,
      (TauCeti.riemannianVolume (𝓡 3) (WithMetric g') (Metric.ball (toWithMetric g' 0) r)).toReal =
        8 * (TauCeti.riemannianVolume (𝓡 3) (WithMetric g)
          (Metric.ball (toWithMetric g 0) (r / 2))).toReal) ∧
      HasPolynomialVolumeGrowth (𝓡 3) (WithMetric g) (toWithMetric g 0) 2 (4 / 3 * Real.pi) ∧
      HasPolynomialVolumeGrowth (𝓡 3) (WithMetric g') (toWithMetric g' 0) 2 (4 / 3 * Real.pi) ∧
      (∀ r : ℝ,
        ballVolumeRatio (𝓡 3) (WithMetric g') (toWithMetric g' 0) r =
          ballVolumeRatio (𝓡 3) (WithMetric g) (toWithMetric g 0) (r / 2)) ∧
      asymptoticVolumeRatioAt (𝓡 3) (WithMetric g') (toWithMetric g' 0) =
        asymptoticVolumeRatioAt (𝓡 3) (WithMetric g) (toWithMetric g 0) := by
  intro g g' _ _
  have hc : (0 : ℝ) < 4 := by norm_num
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpow8 : (4 : ℝ) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2) = 8 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hpow1 : (4 : ℝ) ^ (((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - (1 + 2)) / 2) =
      1 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have _ : IsRiemannianManifold (𝓡 3) (WithMetric g) := ⟨fun _ _ ↦ rfl⟩
  let Φ : RiemannianIsometry (𝓡 3) (𝓡 3) (WithMetric g) (EuclideanSpace ℝ (Fin 3)) :=
    { toDiffeomorph := WithMetric.diffeomorph g ∞
      inner_mfderiv' := fun x v w ↦ by
        rw [WithMetric.coe_diffeomorph, WithMetric.inner_def,
          Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
        rfl }
  have hmp : MeasurePreserving Φ (TauCeti.riemannianVolume (𝓡 3) (WithMetric g))
      (TauCeti.riemannianVolume (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
    Φ.measurePreserving_riemannianVolume
  have hvol_ball : ∀ r : ℝ,
      TauCeti.riemannianVolume (𝓡 3) (WithMetric g) (Metric.ball (toWithMetric g 0) r) =
        TauCeti.riemannianVolume (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Metric.ball 0 r) := by
    intro r
    have hΦ0 : Φ (toWithMetric g 0) = 0 := by
      change (WithMetric.diffeomorph g ∞) (toWithMetric g 0) = 0
      rw [WithMetric.coe_diffeomorph]
    have hpre : Φ ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r =
        Metric.ball (toWithMetric g 0) r := by
      ext x; simp only [mem_preimage, Metric.mem_ball]
      conv_lhs => rw [← hΦ0, (IsometryClass.isometry Φ).dist_eq]
    rw [← hpre, hmp.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet]
  have hgrowth_g :
      HasPolynomialVolumeGrowth (𝓡 3) (WithMetric g) (toWithMetric g 0) 2 (4 / 3 * Real.pi) := by
    have hbase := hasPolynomialVolumeGrowth_euclideanSpace_three
    rw [hasPolynomialVolumeGrowth_iff] at hbase ⊢
    refine ⟨hbase.1, hbase.2.congr fun r ↦ ?_⟩
    rw [hvol_ball r]
  have hgrowth_g' :
      HasPolynomialVolumeGrowth (𝓡 3) (WithMetric g') (toWithMetric g' 0) 2 (4 / 3 * Real.pi) := by
    have heq := (hasPolynomialVolumeGrowth_constRescale_iff g hc 0 2 (4 / 3 * Real.pi)).mp hgrowth_g
    rwa [hpow1, one_mul] at heq
  refine ⟨fun r ↦ ?_, hgrowth_g, hgrowth_g', fun r ↦ ?_, ?_⟩
  · have hs := riemannianVolume_ballGrowth_scaling g hc 0 r; rwa [hpow8, hsqrt4] at hs
  · have hb := ballVolumeRatio_constRescale (by rw [finrank_euclideanSpace_fin]; omega) g hc 0 r
    rwa [hsqrt4] at hb
  · exact asymptoticVolumeRatioAt_constRescale (by rw [finrank_euclideanSpace_fin]; omega) g hc 0

/-- Non-vacuity witness for `divergence_lieDeriv_volume_cohomology_zero` on `ℝ`: the smooth
compactly supported vector field `X(t) = t * smoothTransition(2 - t²)` satisfies `div X(0) = 1 ≠ 0`
(so `ℒ_X dVol ≠ 0`), yet `[ℒ_X dVol] = 0 ∈ H¹_c(ℝ)`, `∫_ℝ ℒ_X dVol = 0`, and
`∫_ℝ div X dt = 0`. -/
theorem witness_divergence_lieDeriv_volume_real :
    ∃ (X : Cₛ^∞⟮𝓘(ℝ); ℝ, (TangentSpace 𝓘(ℝ) : ℝ → Type _)⟯)
      (hc : HasCompactSupport (β := ℝ) X),
      TauCeti.Manifold.divergence 𝓘(ℝ) X 0 = 1 ∧
      SmoothForm.lieDeriv X (riemannianVolumeSmoothForm (M := ℝ)
        TauCeti.Manifold.Orientation.real) ≠ 0 ∧
      compactlySupportedDeRhamCohomology.mk 𝓘(ℝ) 1
        ⟨SmoothForm.lieDeriv X (riemannianVolumeSmoothForm (M := ℝ)
            TauCeti.Manifold.Orientation.real),
          exactCompactlySupportedForms_le_compactlySupportedClosedForms 𝓘(ℝ) 1
            (lieDeriv_riemannianVolumeSmoothForm_mem_exactCompactlySupportedForms
              TauCeti.Manifold.Orientation.real X hc)⟩ = 0 ∧
      integralTopForm TauCeti.Manifold.Orientation.real
        (SmoothForm.lieDeriv X (riemannianVolumeSmoothForm (M := ℝ)
          TauCeti.Manifold.Orientation.real)).1 = 0 ∧
      ∫ t : ℝ, TauCeti.Manifold.divergence 𝓘(ℝ) X t
        ∂TauCeti.riemannianVolume 𝓘(ℝ) ℝ = 0 := by
  let ψ : ℝ → ℝ := fun t ↦ Real.smoothTransition (2 - t ^ 2)
  let g0 : ℝ → ℝ := fun t ↦ t * ψ t
  let f : (t : ℝ) → TangentSpace 𝓘(ℝ) t := fun t ↦ g0 t
  have hf_smooth : ContDiff ℝ ∞ g0 :=
    contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2)))
  let X : Cₛ^∞⟮𝓘(ℝ); ℝ, (TangentSpace 𝓘(ℝ) : ℝ → Type _)⟯ :=
    ⟨f, fun x ↦ by
      rw [Bundle.contMDiffAt_section_iff]
      refine (contMDiffAt_iff_contDiffAt.mpr hf_smooth.contDiffAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ ?_)
      change (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) x ⟨y, f y⟩).2 = g0 y
      rw [TangentBundle.trivializationAt_apply_tangentCoordChange]
      simp [f]⟩
  have hX_supp : HasCompactSupport (β := ℝ) X := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
      fun t ht ↦ ?_
    by_contra hnot; apply ht
    have ht_gt : 2 < |t| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have h2le : 2 - t ^ 2 ≤ 0 := by
      have hsq : 4 < t ^ 2 := by nlinarith [sq_abs t]
      linarith
    change f t = 0
    simp only [f, g0, ψ, Real.smoothTransition.zero_of_nonpos h2le, mul_zero]; rfl
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, (X t : ℝ) = t := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have h1le : 1 ≤ 2 - t ^ 2 := by nlinarith [abs_lt.mp ht]
    change f t = t
    simp only [f, g0, ψ, Real.smoothTransition.one_of_one_le h1le, mul_one]; rfl
  have hderiv : fderiv ℝ (fun t : ℝ ↦ (X t : ℝ)) 0 = ContinuousLinearMap.id ℝ ℝ := by
    rw [Filter.EventuallyEq.fderiv_eq hnear, fderiv_fun_id]
  have hdiv0 : TauCeti.Manifold.divergence 𝓘(ℝ) X 0 = 1 := by
    have hX_coe : (⇑X : (t : ℝ) → TangentSpace 𝓘(ℝ) t) = f := rfl
    rw [hX_coe, TauCeti.Manifold.divergence_eq_trace_fderiv_model_space
        ((hf_smooth.differentiable (by simp)) 0)]
    change LinearMap.trace ℝ ℝ (fderiv ℝ (fun t : ℝ ↦ (X t : ℝ)) 0).toLinearMap = 1
    rw [hderiv]; simp
  have hlie_ne : SmoothForm.lieDeriv X (riemannianVolumeSmoothForm (M := ℝ)
      TauCeti.Manifold.Orientation.real) ≠ 0 := fun h0 ↦ by
    have hall := (lieDeriv_riemannianVolumeSmoothForm_eq_zero_iff
      TauCeti.Manifold.Orientation.real X).mp h0 0
    rw [hdiv0] at hall; exact one_ne_zero hall
  obtain ⟨hc1, hc2, hc3⟩ := divergence_lieDeriv_volume_cohomology_zero
    TauCeti.Manifold.Orientation.real X hX_supp
  exact ⟨X, hX_supp, hdiv0, hlie_ne, hc1, hc2, hc3⟩

end Witnesses

end DifferentialGeometry.DeRhamCartanInterop
