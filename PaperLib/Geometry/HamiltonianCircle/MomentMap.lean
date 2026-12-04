module

public import PaperLib.Geometry.HamiltonianCircle.FiberIntegration
public import PaperLib.Geometry.HamiltonianCircle.TrivialAction
public import TauCeti.Geometry.Manifold.DeRham.Circle
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold

import TauCeti.Analysis.Calculus.DifferentialForm.Flow
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Flow

/-!
# Hamiltonian Circle Moment Maps, Fixed-Point Criticality, and the Equivariant Symplectic Class

For a smooth ($C^\infty$) manifold `M` equipped with a smooth `Circle`-action and a smooth
two-form `σ : SmoothTwoForm I M`, this module develops the moment-map and Cartan-cohomology
foundations for Hamiltonian circle actions in the integral-generator normalization
`circleIntegralVectorField I M` ($X_{\mathbb{Z}} = 2\pi X_{\mathrm{unit}}$):

1. **Hamiltonian circle moment maps (`TauCeti.IsCircleMomentMap`)**: smooth functions `μ : M → ℝ`
   satisfying Hamilton's equation $\iota_{X_{\mathbb{Z}}} \sigma = -d\mu$, equivalent to
   `σ.IsHamiltonianVectorField (-μ) (circleIntegralVectorField I M)`. We establish pointwise and
   form-level identities ($\iota_{X_{\mathbb{Z}}} \sigma = -d\mu$, $d\mu(X_{\mathbb{Z}}) = 0$),
   infinitesimal invariance ($\mathcal{L}_{X_{\mathbb{Z}}} \mu = 0$ and, when `σ` is closed,
   $\mathcal{L}_{X_{\mathbb{Z}}} \sigma = 0$), global `Circle`-invariance of `μ` and (on
   boundaryless manifolds) of `σ`, functoriality under constant shifts, scalar rescaling,
   equivariant pullbacks, diagonal products, trivial-action constancy, and uniqueness up to
   additive constants on preconnected manifolds.
2. **Fixed-point / critical-point identification**: on boundaryless Hausdorff manifolds with
   fiberwise nondegenerate `σ`, `criticalPoints I μ = MulAction.fixedPoints Circle M`
   (`TauCeti.IsCircleMomentMap.criticalPoints_eq_fixedPoints`), together with local constancy and
   preconnected constancy of `μ` along smooth maps into $M^{S^1}$.
3. **Equivariant symplectic cochain and class**: the degree-two Cartan cocycle
   $\widetilde{\sigma}_\mu = \sigma - \mu\, u$
   (`TauCeti.IsCircleMomentMap.cartanSymplecticCocycle`), its cohomology class
   $[\widetilde{\sigma}_\mu] \in H^2_{S^1,\mathrm{dR}}(M)$
   (`TauCeti.IsCircleMomentMap.cartanSymplecticClass`), its even-algebra element
   (`TauCeti.IsCircleMomentMap.cartanSymplecticEven`), fiber restriction
   $f^*([\widetilde{\sigma}_\mu]) = [\sigma]_{\mathrm{dR}}$, fixed-point restriction
   $r_p([\widetilde{\sigma}_\mu]) = -\mu(p)\, u$, fixed-submanifold pullback decomposition, and
   constant-shift law $[\widetilde{\sigma}_{\mu + c}] = [\widetilde{\sigma}_\mu] - c\, u$.
4. **Non-compact sharpness witness (`Circle × ℝ`) (under standard Lean axioms)**: free left
   `Circle`-translation on
   the symplectic cylinder `(Circle × ℝ, dθ ∧ dp)` with moment map `x ↦ -2π x.2`, empty fixed and
   critical loci, and nonzero constant equivariant class `cartanConst _ (Circle × ℝ) 1 ≠ 0`.

## Main declarations

- `TauCeti.IsCircleMomentMap`, `TauCeti.isCircleMomentMap_iff`
- `TauCeti.IsCircleMomentMap.interior_eq_neg_mextDeriv`,
  `TauCeti.IsCircleMomentMap.lieDeriv_ofFunction_eq_zero`,
  `TauCeti.IsCircleMomentMap.lieDeriv_symplectic_eq_zero`
- `TauCeti.IsCircleMomentMap.smul_eq`, `TauCeti.IsCircleMomentMap.mpullback_smul_eq_self`
- `TauCeti.IsCircleMomentMap.add_const`, `TauCeti.IsCircleMomentMap.sub_const`,
  `TauCeti.IsCircleMomentMap.smul`, `TauCeti.IsCircleMomentMap.mpullback`,
  `TauCeti.IsCircleMomentMap.prod`, `TauCeti.isCircleMomentMap_const_of_trivial`,
  `TauCeti.IsCircleMomentMap.isCircleMomentMap_iff_exists_eq_add`
- `TauCeti.mem_fixedPoints_circle_iff_circleIntegralVectorField_eq_zero`,
  `TauCeti.IsCircleMomentMap.criticalPoints_eq_fixedPoints`,
  `TauCeti.IsCircleMomentMap.comp_apply_eq_of_mapsTo_fixedPoints`
- `TauCeti.IsCircleMomentMap.cartanSymplecticRaw`,
  `TauCeti.IsCircleMomentMap.cartanSymplecticCochain`,
  `TauCeti.IsCircleMomentMap.cartanSymplecticCocycle`,
  `TauCeti.IsCircleMomentMap.cartanSymplecticClass`,
  `TauCeti.IsCircleMomentMap.cartanSymplecticEven`
- `TauCeti.IsCircleMomentMap.cartanFiberRestrict_cartanSymplecticClass`,
  `TauCeti.IsCircleMomentMap.cartanFixedPtEval_cartanSymplecticClass`,
  `TauCeti.IsCircleMomentMap.cartanFixedPtRestrict_cartanSymplecticEven`,
  `TauCeti.equivariant_of_trivial_of_mapsTo_fixedPoints`,
  `TauCeti.IsCircleMomentMap.cartanTrivialEquiv_cartanMap_cartanSymplecticClass_zero`,
  `TauCeti.IsCircleMomentMap.cartanTrivialEquiv_cartanMap_cartanSymplecticClass_one`,
  `TauCeti.IsCircleMomentMap.cartanSymplecticClass_add_const`,
  `TauCeti.IsCircleMomentMap.cartanSymplecticEven_add_const`
- `TauCeti.cartanConst_ne_zero`, `TauCeti.not_compactSpace_cylinder`,
  `TauCeti.cylinderSymplecticForm`, `TauCeti.cylinderMomentMap`,
  `TauCeti.isSymplectic_cylinderSymplecticForm`,
  `TauCeti.isCircleMomentMap_cylinderMomentMap`,
  `TauCeti.fixedPoints_circle_cylinder_eq_empty`,
  `TauCeti.criticalPoints_cylinderMomentMap_eq_empty`,
  `TauCeti.cartanConst_one_cylinder_ne_zero`
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Polynomial Topology

namespace PaperLib.Geometry.Symplectic.HamiltonianCircle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Hamiltonian Circle Moment Maps and Symplectic Invariance -/

/-- A function `μ : M → ℝ` is a **Hamiltonian circle moment map** for `σ` (in the integral
generator normalization `circleIntegralVectorField I M`, i.e.,
$X_{\mathbb{Z}} = 2\pi X_{\mathrm{unit}}$) if `μ` is $C^\infty$ and satisfies Hamilton's equation
$\iota_{X_{\mathbb{Z}}} \sigma = -d\mu$, expressed via
`σ.IsHamiltonianVectorField (-μ) (circleIntegralVectorField I M)` (where
`TauCeti.SmoothTwoForm.IsHamiltonianVectorField f X` uses the sign convention
$\iota_X \sigma = df$). -/
structure IsCircleMomentMap {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M]
    (σ : SmoothTwoForm I M) (μ : M → ℝ) : Prop where
  /-- Smoothness ($C^\infty$) of the moment map `μ : M → ℝ`. -/
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ μ
  /-- Hamilton's equation $\iota_{X_{\mathbb{Z}}} \sigma = -d\mu$ in integral-generator
  normalization. -/
  isHamiltonianVectorField_neg :
    σ.IsHamiltonianVectorField (-μ) (circleIntegralVectorField I M)

section BoundarylessPullbackDeriv

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

/-- Time derivative of form pullback at the identity on a boundaryless manifold
(`BoundarylessManifold`), without requiring `I.Boundaryless`, `FiniteDimensional`, or `T2Space`. -/
private theorem hasDerivAt_mpullback_boundaryless_of_eq_id {k : ℕ}
    (α : RoughForm I M ℝ k) {ψ : ℝ → M → M} {V : (x : M) → TangentSpace I x} {t : ℝ} {y : M}
    (hid : ∀ᶠ x in 𝓝 y, ψ t x = x)
    (hsmooth : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I 2 (uncurry ψ) (t, y))
    (hvel : ∀ᶠ x in 𝓝 y,
      HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ ψ u x) t ((1 : ℝ →L[ℝ] ℝ).smulRight (V (ψ t x))))
    (hα : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) x (α x)) y) :
    HasDerivAt (fun u ↦ mpullback I I (ψ u) α y) (mlieDerivForm V α y) t := by
  have htgt : (extChartAt I y).target ∈ 𝓝 (extChartAt I y y) :=
    mem_interior_iff_mem_nhds.mp
      (I.isInteriorPoint_iff.mp (BoundarylessManifold.isInteriorPoint (I := I) (x := y)))
  have hrange : range I ∈ 𝓝 (extChartAt I y y) :=
    Filter.mem_of_superset htgt (extChartAt_target_subset_range y)
  let G : ℝ × E → E := fun p ↦ extChartAt I y (ψ p.1 ((extChartAt I y).symm p.2))
  let W : E → E := VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I y).symm V (range I)
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I 2 (extChartAt I y).symm (extChartAt I y y) :=
    (contMDiffWithinAt_extChartAt_symm_range_self (I := I) (n := 2) y).contMDiffAt hrange
  have hpair : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I) 2
      (fun p : ℝ × E ↦ (p.1, (extChartAt I y).symm p.2)) (t, extChartAt I y y) :=
    contMDiffAt_fst.prodMk (hsymm.comp (t, extChartAt I y y) contMDiffAt_snd)
  have hext : ContMDiffAt I 𝓘(ℝ, E) 2 (extChartAt I y) y :=
    (contMDiffOn_extChartAt (I := I) (n := 2) (x := y)).contMDiffAt (chart_source_mem_nhds H y)
  have hGsmooth : ContDiffAt ℝ 2 G (t, extChartAt I y y) := by
    have hcomp := hext.comp_of_eq
      (hsmooth.comp_of_eq hpair (Prod.ext rfl (extChartAt_to_inv y))) (by
        simp only [Function.comp_apply, uncurry_apply_pair, extChartAt_to_inv]
        exact hid.self_of_nhds)
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt] at hcomp
  have hGt_nhds : (fun z ↦ G (t, z)) =ᶠ[𝓝 (extChartAt I y y)] id := by
    have hid' : ∀ᶠ z in 𝓝 (extChartAt I y y),
        ψ t ((extChartAt I y).symm z) = (extChartAt I y).symm z :=
      (continuousAt_extChartAt_symm y).tendsto.eventually
        (p := fun x ↦ ψ t x = x) (by rwa [extChartAt_to_inv])
    filter_upwards [htgt, hid'] with z hz hz'
    simp only [G, hz', id_eq]
    exact (extChartAt I y).right_inv hz
  have hGt : G (t, extChartAt I y y) = extChartAt I y y := hGt_nhds.self_of_nhds
  have hvel' : ∀ᶠ z in 𝓝 (extChartAt I y y), HasDerivAt (fun u ↦ G (u, z)) (W z) t := by
    have h : ∀ᶠ z in 𝓝 (extChartAt I y y),
        HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ ψ u ((extChartAt I y).symm z)) t
            ((1 : ℝ →L[ℝ] ℝ).smulRight (V (ψ t ((extChartAt I y).symm z)))) ∧
          ψ t ((extChartAt I y).symm z) = (extChartAt I y).symm z :=
      (continuousAt_extChartAt_symm y).tendsto.eventually
        (p := fun x ↦ HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ ψ u x) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (V (ψ t x))) ∧ ψ t x = x)
        (by rw [extChartAt_to_inv]; exact hvel.and hid)
    filter_upwards [htgt, h] with z hz ⟨hzv, hzid⟩
    have hsrc : ψ t ((extChartAt I y).symm z) ∈ (extChartAt I y).source :=
      hzid.symm ▸ (extChartAt I y).map_target hz
    refine (hzv.hasDerivAt_extChartAt_comp hsrc).congr_deriv ?_
    conv_rhs => rw [← (extChartAt I y).right_inv hz, ← hzid]
    exact (VectorField.mpullbackWithin_extChartAt_symm_apply V hsrc).symm
  have hspatial : HasDerivAt (fun u ↦ fderiv ℝ (fun z ↦ G (u, z)) (extChartAt I y y))
      (fderiv ℝ W (G (t, extChartAt I y y)) ∘L
        fderiv ℝ (fun z ↦ G (t, z)) (extChartAt I y y)) t := by
    rw [hGt, hGt_nhds.fderiv_eq, fderiv_id, ContinuousLinearMap.comp_id]
    exact ContDiffAt.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt
      (by simpa only [minSmoothness_of_isRCLikeNormedField] using hGsmooth) hvel'
  have hα_diff : DifferentiableAt ℝ (α.inChartAt y) (extChartAt I y y) :=
    (α.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt hα).differentiableAt hrange
  have hflat := hasDerivAt_compContinuousLinearMap_fderiv («ω» := fun _ ↦ α.inChartAt y)
    (ψ := fun u z ↦ G (u, z)) (X := fun _ ↦ W) (x := extChartAt I y y) (t := t)
    (by rw [hGt]; exact hα_diff.comp (t, extChartAt I y y) differentiableAt_snd)
    (by rw [hGt]; exact hvel'.self_of_nhds)
    hspatial
  have hev_mpull : (fun u ↦ mpullback I I (ψ u) α y) =ᶠ[𝓝 t] fun u ↦
      (α.inChartAt y (G (u, extChartAt I y y))).compContinuousLinearMap
        (fderiv ℝ (fun z ↦ G (u, z)) (extChartAt I y y)) := by
    have hsmooth1 := hsmooth.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
    have hψdiff : ∀ᶠ u in 𝓝 t, MDifferentiableAt I I (ψ u) y := by
      have h := ((continuous_id.prodMk continuous_const).tendsto t).eventually
        ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hsmooth1)
      filter_upwards [h] with u hu
      exact (hu.comp_of_eq (contMDiffAt_const.prodMk contMDiffAt_id) rfl).mdifferentiableAt
        (by norm_num)
    have hcont : ContinuousAt (fun u ↦ ψ u y) t :=
      hsmooth1.continuousAt.comp (f := fun u : ℝ ↦ (u, y))
        (continuous_id.prodMk continuous_const).continuousAt
    have hsrc : ∀ᶠ u in 𝓝 t, ψ u y ∈ (extChartAt I y).source :=
      hcont.preimage_mem_nhds
        ((isOpen_extChartAt_source y).mem_nhds (hid.self_of_nhds.symm ▸ mem_extChartAt_source y))
    filter_upwards [hsrc, hψdiff] with u hu hψu
    rw [RoughForm.mpullback_eq_compContinuousLinearMap α y hψu hu, fderivWithin_of_mem_nhds hrange]
    simp only [G, extChartAt_to_inv]
    rfl
  refine (hflat.congr_of_eventuallyEq hev_mpull).congr_deriv ?_
  rw [deriv_const, zero_add, hGt, hGt_nhds.fderiv_eq, fderiv_id, mlieDerivForm_def]
  erw [lieDerivFormWithin_def, fderivWithin_of_mem_nhds hrange, fderivWithin_of_mem_nhds hrange]
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, lieDerivForm_def]
  rfl

end BoundarylessPullbackDeriv

section MomentMapAPI

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M]
  {σ : SmoothTwoForm I M} {μ μ' : M → ℝ}

/-- Unfolded characterization of `IsCircleMomentMap`. -/
theorem isCircleMomentMap_def (σ : SmoothTwoForm I M) (μ : M → ℝ) :
    IsCircleMomentMap I σ μ ↔
      ContMDiff I 𝓘(ℝ) ∞ μ ∧
        σ.IsHamiltonianVectorField (-μ) (circleIntegralVectorField I M) :=
  ⟨fun h ↦ ⟨h.contMDiff, h.isHamiltonianVectorField_neg⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Componentwise characterization of `IsCircleMomentMap`. -/
@[grind =]
theorem isCircleMomentMap_iff :
    IsCircleMomentMap I σ μ ↔
      ContMDiff I 𝓘(ℝ) ∞ μ ∧
        σ.IsHamiltonianVectorField (-μ) (circleIntegralVectorField I M) :=
  isCircleMomentMap_def σ μ

namespace IsCircleMomentMap

/-- Bundled smooth map `C^∞⟮I, M; ℝ⟯` underlying a Hamiltonian circle moment map. -/
def contMDiffMap (hμ : IsCircleMomentMap I σ μ) : C^∞⟮I, M; ℝ⟯ :=
  ⟨μ, hμ.contMDiff⟩

@[simp, grind =]
theorem coe_contMDiffMap (hμ : IsCircleMomentMap I σ μ) :
    (hμ.contMDiffMap : M → ℝ) = μ := rfl

@[simp, grind =]
theorem contMDiffMap_apply (hμ : IsCircleMomentMap I σ μ) (x : M) :
    hμ.contMDiffMap x = μ x := rfl

/-- A Hamiltonian circle moment map is continuous. -/
theorem continuous (hμ : IsCircleMomentMap I σ μ) : Continuous μ :=
  hμ.contMDiff.continuous

/-- A Hamiltonian circle moment map is differentiable everywhere on `M`. -/
theorem mdifferentiable (hμ : IsCircleMomentMap I σ μ) : MDifferentiable I 𝓘(ℝ) μ :=
  hμ.contMDiff.mdifferentiable (by simp)

/-- Pointwise differentiability of a Hamiltonian circle moment map. -/
theorem mdifferentiableAt (hμ : IsCircleMomentMap I σ μ) (x : M) :
    MDifferentiableAt I 𝓘(ℝ) μ x :=
  hμ.mdifferentiable x

/-- Pointwise Hamilton equation $\sigma_x(X_{\mathbb{Z}}(x), v) = -d\mu_x(v)$. -/
theorem eval₂_apply (hμ : IsCircleMomentMap I σ μ) (x : M) (v : TangentSpace I x) :
    SmoothBundleForm.eval₂ σ x (circleIntegralVectorField I M x) v = -mvfderiv I μ x v := by
  have h := SmoothTwoForm.isHamiltonianVectorField_iff.mp hμ.isHamiltonianVectorField_neg x v
  rw [h, mvfderiv_neg, neg_apply]

/-- Alternating two-form evaluation $\sigma_x(X_{\mathbb{Z}}(x), v) = -d\mu_x(v)$. -/
theorem apply_circleIntegralVectorField (hμ : IsCircleMomentMap I σ μ) (x : M)
    (v : TangentSpace I x) :
    σ.1 x ![circleIntegralVectorField I M x, v] = -mvfderiv I μ x v := by
  rw [← SmoothBundleForm.eval₂_apply, hμ.eval₂_apply]

/-- Radian-generator form of Hamilton's equation:
$\sigma_x(X_{\mathrm{unit}}(x), v) = -(2\pi)^{-1} d\mu_x(v)$. -/
theorem eval₂_circleUnitVectorField (hμ : IsCircleMomentMap I σ μ) (x : M)
    (v : TangentSpace I x) :
    SmoothBundleForm.eval₂ σ x (circleUnitVectorField I M x) v =
      -(2 * Real.pi)⁻¹ * mvfderiv I μ x v := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hrel : circleIntegralVectorField I M x = (2 * Real.pi) • circleUnitVectorField I M x :=
    congrArg (fun X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ ↦ X x)
      (circleIntegralVectorField_eq_smul I M)
  have hev := hμ.eval₂_apply x v
  rw [hrel, ← SmoothForm.bilinFormAt_apply, map_smul, LinearMap.smul_apply,
    SmoothForm.bilinFormAt_apply, smul_eq_mul] at hev
  calc SmoothBundleForm.eval₂ σ x (circleUnitVectorField I M x) v
      = (2 * Real.pi)⁻¹ * ((2 * Real.pi) *
          SmoothBundleForm.eval₂ σ x (circleUnitVectorField I M x) v) := by
        rw [← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]
    _ = -(2 * Real.pi)⁻¹ * mvfderiv I μ x v := by rw [hev]; ring

/-- Form-level Hamilton equation $\iota_{X_{\mathbb{Z}}} \sigma = -d\mu$ in `SmoothForm I M ℝ 1`. -/
theorem interior_eq_neg_mextDeriv (hμ : IsCircleMomentMap I σ μ) :
    σ.interior (circleIntegralVectorField I M) =
      -mextDerivₗ I 0 (SmoothForm.ofFunction hμ.contMDiffMap) := by
  apply SmoothForm.degreeOneEquiv.injective
  ext x v
  rw [SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.interior_apply]
  have hvec : Matrix.vecCons (circleIntegralVectorField I M x) ![v] =
      ![circleIntegralVectorField I M x, v] := by
    ext i; fin_cases i <;> rfl
  rw [hvec, hμ.apply_circleIntegralVectorField, map_neg, ContMDiffSection.coe_neg, Pi.neg_apply,
    neg_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, coe_contMDiffMap]

/-- Conservation of `μ` along its generating vector field: $d\mu_x(X_{\mathbb{Z}}(x)) = 0$. -/
theorem mvfderiv_circleIntegralVectorField_self (hμ : IsCircleMomentMap I σ μ) (x : M) :
    mvfderiv I μ x (circleIntegralVectorField I M x) = 0 := by
  have h := hμ.eval₂_apply x (circleIntegralVectorField I M x)
  rw [SmoothBundleForm.eval₂_self] at h
  exact neg_eq_zero.mp h.symm

/-- Infinitesimal `Circle`-invariance of the moment map as a `0`-form:
$\mathcal{L}_{X_{\mathbb{Z}}} \mu = 0$. -/
@[simp, grind =]
theorem lieDeriv_ofFunction_eq_zero (hμ : IsCircleMomentMap I σ μ) :
    SmoothForm.lieDeriv (circleIntegralVectorField I M)
      (SmoothForm.ofFunction hμ.contMDiffMap) = 0 := by
  rw [SmoothForm.lieDeriv_zero_eq_interior_mextDeriv]
  apply Subtype.ext; funext x; ext v
  rw [SmoothForm.interior_apply, Submodule.coe_zero, Pi.zero_apply]
  change (mextDerivₗ I 0 (SmoothForm.ofFunction hμ.contMDiffMap)).1 x
      (Matrix.vecCons (circleIntegralVectorField I M x) v) = 0
  have hvec : Matrix.vecCons (circleIntegralVectorField I M x) v =
      ![circleIntegralVectorField I M x] := by
    ext i; fin_cases i; rfl
  rw [hvec, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, coe_contMDiffMap,
    hμ.mvfderiv_circleIntegralVectorField_self]

/-- Infinitesimal `Circle`-invariance of a closed two-form admitting a moment map:
$\mathcal{L}_{X_{\mathbb{Z}}} \sigma = 0$. -/
theorem lieDeriv_symplectic_eq_zero (hμ : IsCircleMomentMap I σ μ) (hσ : σ.IsClosed) :
    SmoothForm.lieDeriv (circleIntegralVectorField I M) σ = 0 := by
  rw [SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed (circleIntegralVectorField I M) hσ,
    hμ.interior_eq_neg_mextDeriv, map_neg]
  have hd2 : mextDerivₗ I 1 (mextDerivₗ I 0 (SmoothForm.ofFunction hμ.contMDiffMap)) = 0 :=
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 0)
      (SmoothForm.ofFunction hμ.contMDiffMap)
  rw [hd2, neg_zero]

/-- Surjectivity witness for the integral exponential parameterization of `Circle`: every
`g : Circle` equals `mulInvariantExp ((Complex.arg g / (2 * π)) • circleIntegralGenerator)`. -/
private theorem mulInvariantExp_arg_div_two_pi_circleIntegralGenerator (g : Circle) :
    mulInvariantExp (I := 𝓡 1)
      ((Complex.arg (g : ℂ) / (2 * Real.pi)) • circleIntegralGenerator) = g := by
  rw [mulInvariantExp_circleIntegralGenerator,
    mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero), Circle.exp_arg]

/-- Global `Circle`-invariance of the moment map: $\mu(g \cdot x) = \mu(x)$ for all `g : Circle`
and `x : M`. -/
theorem smul_eq (hμ : IsCircleMomentMap I σ μ) (g : Circle) (x : M) :
    μ (g • x) = μ x := by
  have : ContMDiffSMul (𝓡 1) I 1 Circle M := ContMDiffSMul.of_le (M := M) ENat.LEInfty.out
  let γ : ℝ → M := fun t ↦ mulInvariantExp (I := 𝓡 1) (t • circleIntegralGenerator) • x
  have hcurve : IsMIntegralCurve γ (circleIntegralVectorField I M) :=
    isMIntegralCurve_mulInvariantExp_smul_smul (I := 𝓡 1) (I' := I) circleIntegralGenerator x
  have hcons := hμ.isHamiltonianVectorField_neg.apply_eq_of_isMIntegralCurve hcurve
    (fun t ↦ (hμ.mdifferentiableAt (γ t)).neg) 0 (Complex.arg (g : ℂ) / (2 * Real.pi))
  have hγ0 : γ 0 = x := by
    simp [γ]
  have hγt : γ (Complex.arg (g : ℂ) / (2 * Real.pi)) = g • x := by
    dsimp only [γ]
    rw [mulInvariantExp_arg_div_two_pi_circleIntegralGenerator]
  rw [hγt, hγ0, Pi.neg_apply, Pi.neg_apply, neg_inj] at hcons
  exact hcons

/-- Global `Circle`-invariance of a closed two-form admitting a moment map on a boundaryless
manifold: $(g \cdot)^* \sigma = \sigma$ for every `g : Circle`. -/
theorem mpullback_smul_eq_self [BoundarylessManifold I M]
    (hμ : IsCircleMomentMap I σ μ) (hσ : σ.IsClosed) (g : Circle) :
    SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g) σ = σ := by
  have : ContMDiffSMul (𝓡 1) I 1 Circle M := ContMDiffSMul.of_le (M := M) ENat.LEInfty.out
  let ψ : ℝ → M → M :=
    fun u x ↦ mulInvariantExp (I := 𝓡 1) (u • circleIntegralGenerator) • x
  have hψ_smooth : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (uncurry ψ) := by
    have hexp : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓡 1) ∞
        (fun p : ℝ × M ↦ Circle.exp (2 * Real.pi * p.1)) :=
      contMDiff_circleExp.comp (contMDiff_const.mul contMDiff_fst)
    refine ContMDiff.congr (hexp.smul contMDiff_snd) fun p ↦ ?_
    simp only [uncurry, ψ, mulInvariantExp_circleIntegralGenerator]
    rfl
  have hderiv0 : ∀ z : M, HasDerivAt (F := E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun s ↦ mpullback I I (ψ s) σ.1 z)
      (mlieDerivForm (circleIntegralVectorField I M) σ.1 z) 0 := fun z ↦
    hasDerivAt_mpullback_boundaryless_of_eq_id σ.1
      (Filter.Eventually.of_forall fun x ↦ by simp [ψ])
      ((hψ_smooth (0, z)).of_le ENat.LEInfty.out)
      (Filter.Eventually.of_forall fun x ↦
        isMIntegralCurve_mulInvariantExp_smul_smul (I := 𝓡 1) (I' := I)
          circleIntegralGenerator x 0)
      (σ.mdifferentiableAt z)
  have hderiv : ∀ (u : ℝ) (x : M), HasDerivAt (F := E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun s ↦ mpullback I I (ψ s) σ.1 x)
      (mpullback I I (ψ u) (mlieDerivForm (circleIntegralVectorField I M) σ.1) x) u := by
    intro u x
    refine hasDerivAt_mpullback_of_eq_comp (χ := fun s ↦ ψ (s - u)) (g := ψ u)
      (Filter.Eventually.of_forall fun s ↦ Filter.Eventually.of_forall fun y ↦ ?_)
      ((ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) (n := ∞) _).mdifferentiableAt (by simp))
      (Filter.Eventually.of_forall fun s ↦
        (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) (n := ∞) _).mdifferentiableAt (by simp))
      ?_
    · dsimp only [Function.comp_apply, ψ]
      rw [← mul_smul, ← mulInvariantExp_add_smul, sub_add_cancel]
    · have hd0 : HasDerivAt (F := E [⋀^Fin 2]→L[ℝ] ℝ) (fun s ↦ mpullback I I (ψ s) σ.1 (ψ u x))
          (mlieDerivForm (circleIntegralVectorField I M) σ.1 (ψ u x)) (u - u) := by
        rw [sub_self]
        exact hderiv0 (ψ u x)
      exact (HasDerivAt.scomp (h := fun s ↦ s - u) u hd0
        ((hasDerivAt_id u).sub_const u)).congr_deriv (one_smul ℝ _)
  have hlie0 : mlieDerivForm (circleIntegralVectorField I M) σ.1 = 0 := by
    have h0 := congrArg Subtype.val (hμ.lieDeriv_symplectic_eq_zero hσ)
    simpa only [SmoothForm.coe_lieDeriv, Submodule.coe_zero] using h0
  have heq_t := mpullback_eq_of_forall_mlieDerivForm_eq_zero hderiv (fun _ ↦ hlie0)
    (Complex.arg (g : ℂ) / (2 * Real.pi)) 0
  have hψ0 : ψ 0 = id := funext fun x ↦ by simp [ψ]
  have hψg : ψ (Complex.arg (g : ℂ) / (2 * Real.pi)) = fun x : M ↦ g • x := funext fun x ↦ by
    dsimp only [ψ]
    rw [mulInvariantExp_arg_div_two_pi_circleIntegralGenerator]
  apply Subtype.ext
  rw [SmoothForm.coe_mpullback, ← hψg, heq_t, hψ0, mpullback_id]

/-! #### Functoriality, Constructions, and Uniqueness -/

/-- Shifting a moment map by an additive constant `c : ℝ` yields a moment map for the same `σ`. -/
theorem add_const (hμ : IsCircleMomentMap I σ μ) (c : ℝ) :
    IsCircleMomentMap I σ (fun x ↦ μ x + c) where
  contMDiff := hμ.contMDiff.add contMDiff_const
  isHamiltonianVectorField_neg := SmoothTwoForm.isHamiltonianVectorField_iff.mpr fun x v ↦ by
    have hneg : -(fun y ↦ μ y + c) = (-μ) - fun _ ↦ c :=
      funext fun y ↦ by simp only [Pi.neg_apply, Pi.sub_apply]; ring
    rw [hneg, mvfderiv_sub (hμ.mdifferentiableAt x).neg mdifferentiableAt_const,
      sub_apply, mvfderiv_const, zero_apply, sub_zero]
    exact SmoothTwoForm.isHamiltonianVectorField_iff.mp hμ.isHamiltonianVectorField_neg x v

/-- Subtracting a constant `c : ℝ` from a moment map yields a moment map for the same `σ`. -/
theorem sub_const (hμ : IsCircleMomentMap I σ μ) (c : ℝ) :
    IsCircleMomentMap I σ (fun x ↦ μ x - c) := by
  simpa only [sub_eq_add_neg] using hμ.add_const (-c)

/-- Scalar rescaling of both the two-form `σ` and the moment map `μ` by `c : ℝ`. -/
theorem smul (hμ : IsCircleMomentMap I σ μ) (c : ℝ) :
    IsCircleMomentMap I (c • σ) (c • μ) where
  contMDiff := contMDiff_const.mul hμ.contMDiff
  isHamiltonianVectorField_neg := SmoothTwoForm.isHamiltonianVectorField_iff.mpr fun x v ↦ by
    have hneg : -(c • μ) = fun y ↦ c • (-μ) y := funext fun y ↦ by simp
    rw [hneg, mvfderiv_const_smul (hμ.mdifferentiableAt x).neg c, smul_apply,
      SmoothBundleForm.eval₂_apply, Submodule.coe_smul, Pi.smul_apply,
      ContinuousAlternatingMap.smul_apply, ← SmoothBundleForm.eval₂_apply]
    exact congrArg (c • ·)
      (SmoothTwoForm.isHamiltonianVectorField_iff.mp hμ.isHamiltonianVectorField_neg x v)

/-- Negating both `σ` and `μ` preserves `IsCircleMomentMap`. -/
theorem neg (hμ : IsCircleMomentMap I σ μ) :
    IsCircleMomentMap I (-σ) (-μ) := by
  simpa only [neg_one_smul] using hμ.smul (-1)

/-- **Equivariant pullback of circle moment maps.** Along a `Circle`-equivariant smooth map
`f : N → M`, a moment map `μ` for `σ` pulls back to `μ ∘ f` for `f^* σ`. -/
theorem mpullback {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold I' ∞ N]
    [MulAction Circle N] [ContMDiffSMul (𝓡 1) I' ∞ Circle N]
    (hμ : IsCircleMomentMap I σ μ) {f : N → M} (hf : ContMDiff I' I ∞ f)
    (heq : ∀ (g : Circle) (x : N), f (g • x) = g • f x) :
    IsCircleMomentMap I' (SmoothForm.mpullback f hf σ) (μ ∘ f) where
  contMDiff := hμ.contMDiff.comp hf
  isHamiltonianVectorField_neg := by
    have : ContMDiffSMul (𝓡 1) I' 1 Circle N := ContMDiffSMul.of_le (M := N) ENat.LEInfty.out
    have hrel : ∀ x : N,
        mfderiv I' I f x (circleIntegralVectorField I' N x) =
          circleIntegralVectorField I M (f x) := fun x ↦
      mfderiv_fundamentalVectorField_of_map_smul (I := 𝓡 1)
        ((hf x).mdifferentiableAt (by simp))
        (ContMDiffSMul.mdifferentiableAt_smul_const (I := 𝓡 1) (I' := I') x 1)
        (fun g ↦ heq g x) circleIntegralGenerator
    exact hμ.isHamiltonianVectorField_neg.mpullback hf
      (fun x ↦ (hμ.mdifferentiableAt (f x)).neg) hrel

/-- **Moment map of a diagonal product.** Given moment maps `μ₁` on `(M, σ)` and `μ₂` on
`(N, τ)`, `(x, y) ↦ μ₁ x + μ₂ y` is a moment map for `σ.prod τ` under the diagonal `Circle`-action
on `M × N`. -/
theorem prod {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [MulAction Circle N] [ContMDiffSMul (𝓡 1) J ∞ Circle N]
    {τ : SmoothTwoForm J N} {μ₂ : N → ℝ}
    (hμ : IsCircleMomentMap I σ μ) (hμ₂ : IsCircleMomentMap J τ μ₂) :
    IsCircleMomentMap (I.prod J) (σ.prod τ) (fun p ↦ μ p.1 + μ₂ p.2) where
  contMDiff := (hμ.contMDiff.comp contMDiff_fst).add (hμ₂.contMDiff.comp contMDiff_snd)
  isHamiltonianVectorField_neg := by
    have : ContMDiffSMul (𝓡 1) I 1 Circle M := ContMDiffSMul.of_le (M := M) ENat.LEInfty.out
    have : ContMDiffSMul (𝓡 1) J 1 Circle N := ContMDiffSMul.of_le (M := N) ENat.LEInfty.out
    have hneg : -(fun p : M × N ↦ μ p.1 + μ₂ p.2) = fun p ↦ (-μ) p.1 + (-μ₂) p.2 :=
      funext fun p ↦ by simp only [Pi.neg_apply]; ring
    have hvf : (circleIntegralVectorField (I.prod J) (M × N) :
        ∀ p : M × N, TangentSpace (I.prod J) p) =
      Manifold.prodVectorField (circleIntegralVectorField I M)
        (circleIntegralVectorField J N) :=
      fundamentalVectorField_prod (I := 𝓡 1) (I' := I) (J := J) circleIntegralGenerator
    rw [hneg, SmoothTwoForm.isHamiltonianVectorField_iff]
    intro p v
    have hp := SmoothTwoForm.isHamiltonianVectorField_iff.mp
      (hμ.isHamiltonianVectorField_neg.prod hμ₂.isHamiltonianVectorField_neg
        hμ.mdifferentiable.neg hμ₂.mdifferentiable.neg) p v
    rwa [← hvf] at hp

/-- Any two moment maps for the same two-form `σ` and `Circle`-action have difference with
identically zero manifold differential. -/
theorem mfderiv_sub_eq_zero (hμ : IsCircleMomentMap I σ μ) (hμ' : IsCircleMomentMap I σ μ')
    (x : M) : mfderiv I 𝓘(ℝ) (μ' - μ) x = 0 := by
  rw [← mvfderiv_eq_zero_iff, Pi.sub_def,
    mvfderiv_fun_sub (hμ'.mdifferentiableAt x) (hμ.mdifferentiableAt x), sub_eq_zero]
  ext v
  exact neg_inj.mp ((hμ'.eval₂_apply x v).symm.trans (hμ.eval₂_apply x v))

/-- The difference of any two moment maps for the same `σ` and `Circle`-action is locally
constant. -/
theorem isLocallyConstant_sub (hμ : IsCircleMomentMap I σ μ) (hμ' : IsCircleMomentMap I σ μ') :
    IsLocallyConstant (μ' - μ) :=
  (hμ'.mdifferentiable.sub hμ.mdifferentiable).isLocallyConstant_of_mfderiv_eq_zero
    (hμ.mfderiv_sub_eq_zero hμ')

/-- **Uniqueness of circle moment maps up to additive constants.** On a preconnected manifold,
the moment maps for `σ` are precisely the constant shifts `x ↦ μ x + c` of any given moment map
`μ`. -/
theorem isCircleMomentMap_iff_exists_eq_add [PreconnectedSpace M]
    (hμ : IsCircleMomentMap I σ μ) :
    IsCircleMomentMap I σ μ' ↔ ∃ c : ℝ, μ' = fun x ↦ μ x + c := by
  refine ⟨fun hμ' ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ hμ.add_const c⟩
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨0, funext fun x ↦ isEmptyElim x⟩
  refine ⟨μ' x₀ - μ x₀, funext fun x ↦ ?_⟩
  have hc : (μ' - μ) x = (μ' - μ) x₀ :=
    (hμ.isLocallyConstant_sub hμ').apply_eq_of_preconnectedSpace x x₀
  simp only [Pi.sub_apply] at hc
  linarith

/-- Under a trivial `Circle`-action, every moment map has vanishing differential and is locally
constant. -/
theorem isLocallyConstant_of_trivial (hμ : IsCircleMomentMap I σ μ)
    (htriv : ∀ (g : Circle) (x : M), g • x = x) : IsLocallyConstant μ := by
  refine hμ.mdifferentiable.isLocallyConstant_of_mfderiv_eq_zero fun x ↦ ?_
  rw [← mvfderiv_eq_zero_iff]
  ext v
  have hzero : circleIntegralVectorField I M x = 0 :=
    congrArg (fun X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ ↦ X x)
      (circleIntegralVectorField_eq_zero_of_trivial I htriv)
  have hev := hμ.eval₂_apply x v
  rw [hzero, ← SmoothForm.bilinFormAt_apply, map_zero, LinearMap.zero_apply] at hev
  simpa using neg_eq_zero.mp hev.symm

/-- Under a trivial `Circle`-action on a preconnected manifold, any moment map is constant. -/
theorem apply_eq_of_trivial [PreconnectedSpace M] (hμ : IsCircleMomentMap I σ μ)
    (htriv : ∀ (g : Circle) (x : M), g • x = x) (x y : M) : μ x = μ y :=
  (hμ.isLocallyConstant_of_trivial htriv).apply_eq_of_preconnectedSpace x y

end IsCircleMomentMap

/-- Adding a constant preserves `IsCircleMomentMap` in both directions. -/
theorem isCircleMomentMap_add_const_iff (c : ℝ) :
    IsCircleMomentMap I σ (fun x ↦ μ x + c) ↔ IsCircleMomentMap I σ μ :=
  ⟨fun h ↦ by simpa only [add_sub_cancel_right] using h.sub_const c, fun h ↦ h.add_const c⟩

/-- When `Circle` acts trivially on `M`, every constant function `fun _ ↦ c` is a moment map for
every smooth two-form `σ`. -/
theorem isCircleMomentMap_const_of_trivial (htriv : ∀ (g : Circle) (x : M), g • x = x)
    (σ : SmoothTwoForm I M) (c : ℝ) : IsCircleMomentMap I σ (fun _ ↦ c) where
  contMDiff := contMDiff_const
  isHamiltonianVectorField_neg := SmoothTwoForm.isHamiltonianVectorField_iff.mpr fun x v ↦ by
    have hzero : circleIntegralVectorField I M x = 0 :=
      congrArg (fun X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ ↦ X x)
        (circleIntegralVectorField_eq_zero_of_trivial I htriv)
    have hneg : -(fun _ : M ↦ c) = fun _ ↦ -c := rfl
    rw [hzero, ← SmoothForm.bilinFormAt_apply, map_zero, LinearMap.zero_apply, hneg,
      mvfderiv_const, zero_apply]

end MomentMapAPI

/-! ### 2. Fixed-Point / Critical-Point Identification and Fixed-Locus Constancy -/

section FixedPointsAndCriticalPoints

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M]
  {σ : SmoothTwoForm I M} {μ : M → ℝ}

/-- On a boundaryless Hausdorff manifold, `x` is fixed by `Circle` if and only if the integral
fundamental vector field `circleIntegralVectorField I M` vanishes at `x`. -/
theorem mem_fixedPoints_circle_iff_circleIntegralVectorField_eq_zero
    [BoundarylessManifold I M] [T2Space M] {x : M} :
    x ∈ MulAction.fixedPoints Circle M ↔ circleIntegralVectorField I M x = 0 := by
  have : ContMDiffSMul (𝓡 1) I 2 Circle M := ContMDiffSMul.of_le (M := M) ENat.LEInfty.out
  refine ⟨circleIntegralVectorField_eq_zero_of_mem_fixedPoints I, fun hx g ↦ ?_⟩
  have hexp := (mulInvariantExp_smul_smul_eq_iff (I := 𝓡 1) (I' := I)
    (ξ := circleIntegralGenerator) (x := x)).mpr hx
  have ht := hexp (Complex.arg (g : ℂ) / (2 * Real.pi))
  rwa [IsCircleMomentMap.mulInvariantExp_arg_div_two_pi_circleIntegralGenerator] at ht

namespace IsCircleMomentMap

/-- Every `Circle`-fixed point is a critical point of `μ`, without requiring nondegeneracy or
boundarylessness. -/
theorem fixedPoints_subset_criticalPoints (hμ : IsCircleMomentMap I σ μ) :
    MulAction.fixedPoints Circle M ⊆ criticalPoints I μ := by
  intro x hx
  rw [mem_criticalPoints]
  ext v
  have hzero := circleIntegralVectorField_eq_zero_of_mem_fixedPoints I hx
  have hev := hμ.eval₂_apply x v
  rw [hzero, ← SmoothForm.bilinFormAt_apply, map_zero, LinearMap.zero_apply] at hev
  simpa using neg_eq_zero.mp hev.symm

/-- At a point `x` where `σ` is fiberwise nondegenerate, `x` is a critical point of `μ` if and
only if `circleIntegralVectorField I M x = 0`. -/
theorem mem_criticalPoints_iff_circleIntegralVectorField_eq_zero (hμ : IsCircleMomentMap I σ μ)
    {x : M} (hnd : (σ.bilinFormAt x).Nondegenerate) :
    x ∈ criticalPoints I μ ↔ circleIntegralVectorField I M x = 0 := by
  rw [mem_criticalPoints]
  refine ⟨fun hx ↦ hnd.1 (circleIntegralVectorField I M x) fun v ↦ ?_, fun hx ↦ ?_⟩
  · rw [SmoothForm.bilinFormAt_apply, hμ.eval₂_apply, hx, zero_apply, neg_zero]
  · ext v
    have hev := hμ.eval₂_apply x v
    rw [hx, ← SmoothForm.bilinFormAt_apply, map_zero, LinearMap.zero_apply] at hev
    simpa using neg_eq_zero.mp hev.symm

/-- On a boundaryless Hausdorff manifold, at a point `x` where `σ` is nondegenerate, `x` is a
critical point of `μ` if and only if `x` is fixed by `Circle`. -/
theorem mem_criticalPoints_iff_mem_fixedPoints [BoundarylessManifold I M] [T2Space M]
    (hμ : IsCircleMomentMap I σ μ) {x : M} (hnd : (σ.bilinFormAt x).Nondegenerate) :
    x ∈ criticalPoints I μ ↔ x ∈ MulAction.fixedPoints Circle M :=
  (hμ.mem_criticalPoints_iff_circleIntegralVectorField_eq_zero hnd).trans
    mem_fixedPoints_circle_iff_circleIntegralVectorField_eq_zero.symm

/-- **Critical set of a circle moment map equals the fixed-point set.** On a boundaryless Hausdorff
manifold with fiberwise nondegenerate `σ`, $\mathrm{Crit}(\mu) = M^{S^1}$. -/
theorem criticalPoints_eq_fixedPoints [BoundarylessManifold I M] [T2Space M]
    (hμ : IsCircleMomentMap I σ μ) (hσ : σ.IsNondegenerate) :
    criticalPoints I μ = MulAction.fixedPoints Circle M :=
  Set.ext fun x ↦ hμ.mem_criticalPoints_iff_mem_fixedPoints (hσ.nondegenerate_bilinFormAt x)

/-- Along any smooth map `i : F → M` landing in $M^{S^1}$, `μ ∘ i` has identically zero manifold
differential. -/
theorem mfderiv_comp_eq_zero_of_mapsTo_fixedPoints
    {E' H' F : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace F] [ChartedSpace H' F]
    (hμ : IsCircleMomentMap I σ μ) {i : F → M} (hi : ContMDiff I' I ∞ i)
    (hi_fix : ∀ y : F, i y ∈ MulAction.fixedPoints Circle M) (y : F) :
    mfderiv I' 𝓘(ℝ) (μ ∘ i) y = 0 := by
  have hcrit : mfderiv I 𝓘(ℝ) μ (i y) = 0 :=
    mem_criticalPoints_iff_mfderiv_eq_zero.mp (hμ.fixedPoints_subset_criticalPoints (hi_fix y))
  rw [mfderiv_comp y (hμ.mdifferentiableAt (i y)) ((hi y).mdifferentiableAt (by simp)),
    hcrit, ContinuousLinearMap.zero_comp]

/-- Along any smooth map `i : F → M` landing in $M^{S^1}$, `μ ∘ i` is locally constant on `F`. -/
theorem isLocallyConstant_comp_of_mapsTo_fixedPoints
    {E' H' F : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold I' 1 F]
    (hμ : IsCircleMomentMap I σ μ) {i : F → M} (hi : ContMDiff I' I ∞ i)
    (hi_fix : ∀ y : F, i y ∈ MulAction.fixedPoints Circle M) :
    IsLocallyConstant (μ ∘ i) :=
  (hμ.contMDiff.comp hi |>.mdifferentiable (by simp)).isLocallyConstant_of_mfderiv_eq_zero
    (hμ.mfderiv_comp_eq_zero_of_mapsTo_fixedPoints hi hi_fix)

/-- Along any smooth map `i : F → M` from a preconnected smooth manifold `F` into $M^{S^1}$, the
moment map `μ` is constant on `i(F)`. -/
theorem comp_apply_eq_of_mapsTo_fixedPoints
    {E' H' F : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold I' 1 F]
    [PreconnectedSpace F] (hμ : IsCircleMomentMap I σ μ) {i : F → M} (hi : ContMDiff I' I ∞ i)
    (hi_fix : ∀ y : F, i y ∈ MulAction.fixedPoints Circle M) (y₁ y₂ : F) :
    μ (i y₁) = μ (i y₂) :=
  (hμ.isLocallyConstant_comp_of_mapsTo_fixedPoints hi hi_fix).apply_eq_of_preconnectedSpace y₁ y₂

/-- Along any smooth map `i : F → M` landing in $M^{S^1}$, `SmoothForm.ofFunction (μ ∘ i)` is a
closed `0`-form on `F`. -/
theorem ofFunction_comp_mem_closedForms_of_mapsTo_fixedPoints
    {E' H' F : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold I' ∞ F]
    (hμ : IsCircleMomentMap I σ μ) {i : F → M} (hi : ContMDiff I' I ∞ i)
    (hi_fix : ∀ y : F, i y ∈ MulAction.fixedPoints Circle M) :
    SmoothForm.ofFunction (hμ.contMDiffMap.comp ⟨i, hi⟩) ∈ closedForms I' F 0 := by
  rw [mem_closedForms_iff_mextDerivₗ_eq_zero]
  apply SmoothForm.degreeOneEquiv.injective
  ext y v
  rw [SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, map_zero, ContMDiffSection.coe_zero,
    Pi.zero_apply, zero_apply, mvfderiv_apply_eq_mfderiv_apply]
  change mfderiv I' 𝓘(ℝ) (μ ∘ i) y v = 0
  rw [hμ.mfderiv_comp_eq_zero_of_mapsTo_fixedPoints hi hi_fix y, zero_apply]

end IsCircleMomentMap

end FixedPointsAndCriticalPoints

/-! ### 3. Equivariant Symplectic Cochain, Cohomology Class, and Restriction Formulas -/

section EquivariantSymplecticClass

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M]
  {σ : SmoothTwoForm I M} {μ : M → ℝ}

/-- Convert `SmoothForm.IsClosed` into membership in `closedForms`. -/
theorem SmoothForm.IsClosed.mem_closedForms {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold I' ∞ N] {k : ℕ} {φ : SmoothForm I' N ℝ k}
    (hφ : φ.IsClosed) : φ ∈ closedForms I' N k :=
  (mem_closedForms_iff_mextDerivₗ_eq_zero I' φ).mpr
    ((SmoothForm.isClosed_iff_mextDerivₗ_eq_zero φ).mp hφ)

/-- Every map `i : F → N` from a type `F` with trivial `Circle`-action into $N^{S^1}$ is
`Circle`-equivariant. -/
theorem equivariant_of_trivial_of_mapsTo_fixedPoints {F N : Type*} [MulAction Circle F]
    [MulAction Circle N] (htriv : ∀ (g : Circle) (y : F), g • y = y) {i : F → N}
    (hi_fix : ∀ y : F, i y ∈ MulAction.fixedPoints Circle N) :
    ∀ (g : Circle) (y : F), i (g • y) = g • i y :=
  fun g y ↦ by rw [htriv g y, hi_fix y g]

namespace IsCircleMomentMap

/-- Raw graded differential-form family $\widetilde{\sigma}_\mu$ associated to a circle moment map:
$(\widetilde{\sigma}_\mu)_0 = -\mu$, $(\widetilde{\sigma}_\mu)_2 = \sigma$, and
$(\widetilde{\sigma}_\mu)_q = 0$ for $q \notin \{0, 2\}$. -/
def cartanSymplecticRaw (hμ : IsCircleMomentMap I σ μ) : CartanFormFamily I M
  | 0 => -SmoothForm.ofFunction hμ.contMDiffMap
  | 1 => 0
  | 2 => σ
  | _ + 3 => 0

@[simp, grind =]
theorem cartanSymplecticRaw_zero (hμ : IsCircleMomentMap I σ μ) :
    hμ.cartanSymplecticRaw 0 = -SmoothForm.ofFunction hμ.contMDiffMap := rfl

@[simp, grind =]
theorem cartanSymplecticRaw_one (hμ : IsCircleMomentMap I σ μ) :
    hμ.cartanSymplecticRaw 1 = 0 := rfl

@[simp, grind =]
theorem cartanSymplecticRaw_two (hμ : IsCircleMomentMap I σ μ) :
    hμ.cartanSymplecticRaw 2 = σ := rfl

@[simp, grind =]
theorem cartanSymplecticRaw_add_three (hμ : IsCircleMomentMap I σ μ) (n : ℕ) :
    hμ.cartanSymplecticRaw (n + 3) = 0 := rfl

@[grind =]
theorem cartanSymplecticRaw_of_ne (hμ : IsCircleMomentMap I σ μ) {q : ℕ}
    (hq0 : q ≠ 0) (hq2 : q ≠ 2) : hμ.cartanSymplecticRaw q = 0 :=
  match q with
  | 0 => absurd rfl hq0
  | 1 => rfl
  | 2 => absurd rfl hq2
  | _ + 3 => rfl

/-- When `σ` is closed, `hμ.cartanSymplecticRaw` belongs to the degree-two Cartan cochains
`cartanCochains I M 2`. -/
theorem cartanSymplecticRaw_mem_cochains (hμ : IsCircleMomentMap I σ μ) (hσ : σ.IsClosed) :
    hμ.cartanSymplecticRaw ∈ cartanCochains I M 2 := by
  rw [mem_cartanCochains_iff]
  refine ⟨fun q hq ↦ ?_, fun q ↦ ?_⟩
  · match q with
    | 0 => exact absurd ⟨Nat.zero_le 2, ⟨1, rfl⟩⟩ hq
    | 1 => rfl
    | 2 => exact absurd ⟨le_rfl, ⟨0, rfl⟩⟩ hq
    | _ + 3 => rfl
  · match q with
    | 0 => rw [cartanSymplecticRaw_zero, map_neg, hμ.lieDeriv_ofFunction_eq_zero, neg_zero]
    | 1 => exact map_zero _
    | 2 => exact hμ.lieDeriv_symplectic_eq_zero hσ
    | _ + 3 => exact map_zero _

/-- Bundled degree-two equivariant symplectic cochain
$\widetilde{\sigma}_\mu = \sigma - \mu\, u \in \Omega^2_{S^1}(M)$. -/
def cartanSymplecticCochain (hμ : IsCircleMomentMap I σ μ) (hσ : σ.IsClosed) :
    cartanCochains I M 2 :=
  ⟨hμ.cartanSymplecticRaw, hμ.cartanSymplecticRaw_mem_cochains hσ⟩

@[simp, grind =]
theorem coe_cartanSymplecticCochain (hμ : IsCircleMomentMap I σ μ) (hσ : σ.IsClosed) :
    (hμ.cartanSymplecticCochain hσ : CartanFormFamily I M) = hμ.cartanSymplecticRaw := rfl

/-- Equivariant closedness $d_{S^1} \widetilde{\sigma}_\mu = 0$ of the equivariant symplectic
cochain. -/
@[simp, grind =]
theorem cartanDiff_cartanSymplecticCochain (hμ : IsCircleMomentMap I σ μ) (hσ : σ.IsClosed) :
    cartanDiff I M 2 (hμ.cartanSymplecticCochain hσ) = 0 := by
  apply Subtype.ext; funext q
  simp only [coe_cartanDiff, coe_cartanSymplecticCochain, Submodule.coe_zero, Pi.zero_apply]
  match q with
  | 0 => rw [cartanDiffRaw_zero, cartanSymplecticRaw_one, SmoothForm.interior_zero, neg_zero]
  | 1 =>
    rw [cartanDiffRaw_succ, cartanSymplecticRaw_zero, cartanSymplecticRaw_two,
      hμ.interior_eq_neg_mextDeriv, map_neg, sub_neg_eq_add, neg_add_cancel]
  | 2 =>
    rw [cartanDiffRaw_succ, cartanSymplecticRaw_one, map_zero,
      cartanSymplecticRaw_add_three hμ 0, SmoothForm.interior_zero, sub_self]
  | 3 =>
    rw [cartanDiffRaw_succ, cartanSymplecticRaw_two,
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero σ).mp hσ,
      cartanSymplecticRaw_add_three hμ 1, SmoothForm.interior_zero, sub_self]
  | n + 4 =>
    rw [cartanDiffRaw_succ, cartanSymplecticRaw_add_three, map_zero,
      cartanSymplecticRaw_add_three hμ (n + 2), SmoothForm.interior_zero, sub_self]

/-- Bundled degree-two equivariant symplectic cocycle
$\widetilde{\sigma}_\mu \in \ker d_{S^1} \subseteq \Omega^2_{S^1}(M)$. -/
def cartanSymplecticCocycle (hμ : IsCircleMomentMap I σ μ) (hσ : σ.IsClosed) :
    cartanCocycles I M 2 :=
  ⟨hμ.cartanSymplecticCochain hσ, LinearMap.mem_ker.mpr (hμ.cartanDiff_cartanSymplecticCochain hσ)⟩

@[simp, grind =]
theorem coe_cartanSymplecticCocycle (hμ : IsCircleMomentMap I σ μ) (hσ : σ.IsClosed) :
    (hμ.cartanSymplecticCocycle hσ : cartanCochains I M 2) = hμ.cartanSymplecticCochain hσ := rfl

/-- **Equivariant symplectic class** $[\widetilde{\sigma}_\mu] \in H^2_{S^1,\mathrm{dR}}(M)$. -/
def cartanSymplecticClass (hμ : IsCircleMomentMap I σ μ) (hσ : σ.IsClosed) :
    cartanEquivCohomology I M 2 :=
  cartanEquivCohomology.mk I M 2 (hμ.cartanSymplecticCocycle hσ)

theorem cartanSymplecticClass_def (hμ : IsCircleMomentMap I σ μ) (hσ : σ.IsClosed) :
    hμ.cartanSymplecticClass hσ =
      cartanEquivCohomology.mk I M 2 (hμ.cartanSymplecticCocycle hσ) := rfl

/-- **Even-algebra equivariant symplectic element**
$[\widetilde{\sigma}_\mu] \in H^{\mathrm{even}}_{S^1,\mathrm{dR}}(M)$ in homogeneous degree `2`. -/
def cartanSymplecticEven (hμ : IsCircleMomentMap I σ μ) (hσ : σ.IsClosed) :
    CartanEvenEquivAlgebra I M :=
  cartanEvenOf I M 1 (hμ.cartanSymplecticClass hσ)

theorem cartanSymplecticEven_def (hμ : IsCircleMomentMap I σ μ) (hσ : σ.IsClosed) :
    hμ.cartanSymplecticEven hσ = cartanEvenOf I M 1 (hμ.cartanSymplecticClass hσ) := rfl

/-- Fiber restriction sends the equivariant symplectic class $[\widetilde{\sigma}_\mu]$ to the
ordinary de Rham class $[\sigma]_{\mathrm{dR}} \in H^2_{\mathrm{dR}}(M)$. -/
@[simp, grind =]
theorem cartanFiberRestrict_cartanSymplecticClass (hμ : IsCircleMomentMap I σ μ)
    (hσ : σ.IsClosed) :
    cartanFiberRestrict I M 2 (hμ.cartanSymplecticClass hσ) =
      deRhamCohomology.mk I 2 ⟨σ, SmoothForm.IsClosed.mem_closedForms I hσ⟩ := by
  rw [cartanSymplecticClass_def, cartanFiberRestrict_mk]
  rfl

/-- Pointwise fixed-point evaluation $\mathrm{ev}_{p, 1}([\widetilde{\sigma}_\mu]) = -\mu(p)$ at
any $p \in M^{S^1}$. -/
@[simp, grind =]
theorem cartanFixedPtEval_cartanSymplecticClass (hμ : IsCircleMomentMap I σ μ) (hσ : σ.IsClosed)
    (p : MulAction.fixedPoints Circle M) :
    cartanFixedPtEval I M p 1 (hμ.cartanSymplecticClass hσ) = -μ p.1 := by
  rw [cartanSymplecticClass_def]
  change cartanFixedPtEval I M p 1
      (cartanEquivCohomology.mk I M (2 * 1) (hμ.cartanSymplecticCocycle hσ)) = -μ p.1
  rw [cartanFixedPtEval_mk]
  change (-SmoothForm.ofFunction hμ.contMDiffMap).1 p.1 0 = -μ p.1
  rw [SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
    SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply, contMDiffMap_apply]

/-- Fixed-point polynomial restriction
$r_p([\widetilde{\sigma}_\mu]) = -\mu(p)\, u \in \mathbb{R}[X]$ at any $p \in M^{S^1}$ (monomial
form). -/
@[simp, grind =]
theorem cartanFixedPtRestrict_cartanSymplecticEven (hμ : IsCircleMomentMap I σ μ)
    (hσ : σ.IsClosed) (p : MulAction.fixedPoints Circle M) :
    cartanFixedPtRestrict I M p (hμ.cartanSymplecticEven hσ) =
      Polynomial.monomial 1 (-μ p.1) := by
  rw [cartanSymplecticEven_def, cartanFixedPtRestrict_cartanEvenOf,
    hμ.cartanFixedPtEval_cartanSymplecticClass hσ p]

/-- Fixed-point polynomial restriction $r_p([\widetilde{\sigma}_\mu]) = (-\mu(p)) \cdot X$ in
$\mathbb{R}[X]$. -/
theorem cartanFixedPtRestrict_cartanSymplecticEven_eq_smul_X (hμ : IsCircleMomentMap I σ μ)
    (hσ : σ.IsClosed) (p : MulAction.fixedPoints Circle M) :
    cartanFixedPtRestrict I M p (hμ.cartanSymplecticEven hσ) = (-μ p.1) • Polynomial.X := by
  rw [hμ.cartanFixedPtRestrict_cartanSymplecticEven hσ p, ← Polynomial.C_mul_X_pow_eq_monomial,
    pow_one, Polynomial.smul_eq_C_mul]

/-- Equivariant pullback naturality of `cartanSymplecticClass` along any `Circle`-equivariant
smooth map `f : N → M`. -/
@[simp, grind =]
theorem cartanMap_cartanSymplecticClass
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    [MulAction Circle N] [ContMDiffSMul (𝓡 1) I' ∞ Circle N]
    (hμ : IsCircleMomentMap I σ μ) (hσ : σ.IsClosed) {f : N → M} (hf : ContMDiff I' I ∞ f)
    (heq : ∀ (g : Circle) (x : N), f (g • x) = g • f x) :
    cartanMapCartanCohomology f hf heq 2 (hμ.cartanSymplecticClass hσ) =
      (hμ.mpullback hf heq).cartanSymplecticClass (hσ.mpullback f hf) := by
  rw [cartanSymplecticClass_def, cartanSymplecticClass_def, cartanMap_mk]
  congr 1; apply Subtype.ext; apply Subtype.ext; funext q
  rw [coe_cartanCochainMap_apply]
  change SmoothForm.mpullback f hf (hμ.cartanSymplecticRaw q) =
    (hμ.mpullback hf heq).cartanSymplecticRaw q
  match q with
  | 0 =>
    rw [cartanSymplecticRaw_zero, cartanSymplecticRaw_zero, map_neg]
    congr 1; apply Subtype.ext; funext x; ext v
    rw [SmoothForm.coe_mpullback, SmoothForm.coe_ofFunction, SmoothForm.coe_ofFunction,
      mpullback_apply, RoughForm.ofFunction_apply, RoughForm.ofFunction_apply]
    rfl
  | 1 => exact map_zero (SmoothForm.mpullback f hf)
  | 2 => rfl
  | _ + 3 => exact map_zero (SmoothForm.mpullback f hf)

/-- Equivariant pullback naturality of `cartanSymplecticEven` along any `Circle`-equivariant smooth
map `f : N → M`. -/
@[simp, grind =]
theorem cartanEvenMap_cartanSymplecticEven
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    [MulAction Circle N] [ContMDiffSMul (𝓡 1) I' ∞ Circle N]
    (hμ : IsCircleMomentMap I σ μ) (hσ : σ.IsClosed) {f : N → M} (hf : ContMDiff I' I ∞ f)
    (heq : ∀ (g : Circle) (x : N), f (g • x) = g • f x) :
    cartanEvenMap f hf heq (hμ.cartanSymplecticEven hσ) =
      (hμ.mpullback hf heq).cartanSymplecticEven (hσ.mpullback f hf) := by
  rw [cartanSymplecticEven_def, cartanSymplecticEven_def, cartanEvenOf_apply, cartanEvenOf_apply,
    cartanEvenMap_of]
  congr 1; apply Subtype.ext
  rw [cartanEvenPieceEquiv_symm_coe, cartanEvenPieceEquiv_symm_coe,
    hμ.cartanMap_cartanSymplecticClass hσ hf heq]

/-- **Fixed-submanifold pullback formula (form-degree `2` summand).** For any smooth manifold `F`
with trivial `Circle`-action and smooth map `i : F → M` with $i(F) \subseteq M^{S^1}$, the
`j = 0` (`H^2_dR(F)`) component of $i^*([\widetilde{\sigma}_\mu])$ under `cartanTrivialEquiv` is
$[i^* \sigma]_{\mathrm{dR}}$. -/
@[grind =]
theorem cartanTrivialEquiv_cartanMap_cartanSymplecticClass_zero
    {E' H' F : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold I' ∞ F]
    [MulAction Circle F] [ContMDiffSMul (𝓡 1) I' ∞ Circle F]
    (htriv : ∀ (g : Circle) (y : F), g • y = y)
    (hμ : IsCircleMomentMap I σ μ) (hσ : σ.IsClosed) {i : F → M} (hi : ContMDiff I' I ∞ i)
    (hi_fix : ∀ y : F, i y ∈ MulAction.fixedPoints Circle M) :
    cartanTrivialEquiv I' F htriv 2
        (cartanMapCartanCohomology i hi
          (equivariant_of_trivial_of_mapsTo_fixedPoints htriv hi_fix)
          2 (hμ.cartanSymplecticClass hσ))
        ⟨0, Nat.zero_lt_succ _⟩ =
      deRhamCohomology.mk I' 2
        ⟨SmoothForm.mpullback i hi σ,
          SmoothForm.IsClosed.mem_closedForms I' (hσ.mpullback i hi)⟩ := by
  rw [hμ.cartanMap_cartanSymplecticClass hσ hi, cartanSymplecticClass_def, cartanTrivialEquiv_mk]
  rfl

/-- **Fixed-submanifold pullback formula (form-degree `0` / $u^1$ summand).** For any smooth
manifold `F` with trivial `Circle`-action and smooth map `i : F → M` with
$i(F) \subseteq M^{S^1}$, the `j = 1` (`H^0_dR(F)`) component of $i^*([\widetilde{\sigma}_\mu])$
under `cartanTrivialEquiv` is $-[\mu \circ i]_{\mathrm{dR}}$. -/
@[grind =]
theorem cartanTrivialEquiv_cartanMap_cartanSymplecticClass_one
    {E' H' F : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold I' ∞ F]
    [MulAction Circle F] [ContMDiffSMul (𝓡 1) I' ∞ Circle F]
    (htriv : ∀ (g : Circle) (y : F), g • y = y)
    (hμ : IsCircleMomentMap I σ μ) (hσ : σ.IsClosed) {i : F → M} (hi : ContMDiff I' I ∞ i)
    (hi_fix : ∀ y : F, i y ∈ MulAction.fixedPoints Circle M) :
    cartanTrivialEquiv I' F htriv 2
        (cartanMapCartanCohomology i hi
          (equivariant_of_trivial_of_mapsTo_fixedPoints htriv hi_fix)
          2 (hμ.cartanSymplecticClass hσ))
        ⟨1, by omega⟩ =
      -deRhamCohomology.mk I' 0
        ⟨SmoothForm.ofFunction (hμ.contMDiffMap.comp ⟨i, hi⟩),
          hμ.ofFunction_comp_mem_closedForms_of_mapsTo_fixedPoints hi hi_fix⟩ := by
  rw [hμ.cartanMap_cartanSymplecticClass hσ hi, cartanSymplecticClass_def, cartanTrivialEquiv_mk,
    ← map_neg]
  rfl

/-- **Full fixed-submanifold pullback decomposition**
$i^*([\widetilde{\sigma}_\mu]) = [i^* \sigma]_{\mathrm{dR}} \otimes 1
  - [\mu \circ i]_{\mathrm{dR}} \otimes u$
expressed via `(cartanTrivialEquiv I' F htriv 2).symm`. -/
theorem cartanMap_cartanSymplecticClass_eq_trivialEquiv_symm
    {E' H' F : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold I' ∞ F]
    [MulAction Circle F] [ContMDiffSMul (𝓡 1) I' ∞ Circle F]
    (htriv : ∀ (g : Circle) (y : F), g • y = y)
    (hμ : IsCircleMomentMap I σ μ) (hσ : σ.IsClosed) {i : F → M} (hi : ContMDiff I' I ∞ i)
    (hi_fix : ∀ y : F, i y ∈ MulAction.fixedPoints Circle M) :
    cartanMapCartanCohomology i hi (equivariant_of_trivial_of_mapsTo_fixedPoints htriv hi_fix) 2
        (hμ.cartanSymplecticClass hσ) =
      (cartanTrivialEquiv I' F htriv 2).symm
        (Fin.cases
          (deRhamCohomology.mk I' 2
            ⟨SmoothForm.mpullback i hi σ,
              SmoothForm.IsClosed.mem_closedForms I' (hσ.mpullback i hi)⟩)
          (Fin.cases
            (-deRhamCohomology.mk I' 0
              ⟨SmoothForm.ofFunction (hμ.contMDiffMap.comp ⟨i, hi⟩),
                hμ.ofFunction_comp_mem_closedForms_of_mapsTo_fixedPoints hi hi_fix⟩)
            (fun k : Fin 0 ↦ k.elim0))) := by
  apply (cartanTrivialEquiv I' F htriv 2).injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  fin_cases j
  · exact hμ.cartanTrivialEquiv_cartanMap_cartanSymplecticClass_zero htriv hσ hi hi_fix
  · exact hμ.cartanTrivialEquiv_cartanMap_cartanSymplecticClass_one htriv hσ hi hi_fix

/-- **Constant-shift law in `H^2_{S^1, dR}(M)`**:
$[\widetilde{\sigma}_{\mu + c}] = [\widetilde{\sigma}_\mu] - c \cdot L_u(1_M)$. -/
theorem cartanSymplecticClass_add_const (hμ : IsCircleMomentMap I σ μ) (hσ : σ.IsClosed)
    (c : ℝ) :
    (hμ.add_const c).cartanSymplecticClass hσ =
      hμ.cartanSymplecticClass hσ - c • cartanMulU I M 0 (cartanConst I M 1) := by
  rw [cartanSymplecticClass_def, cartanSymplecticClass_def, cartanConst_def, cartanMulU_mk,
    ← map_smul, ← map_sub]
  congr 1; apply Subtype.ext; apply Subtype.ext; funext q
  change (hμ.add_const c).cartanSymplecticRaw q =
    hμ.cartanSymplecticRaw q - c • cartanConstRaw I M 1 q
  match q with
  | 0 =>
    apply Subtype.ext; funext x; ext v
    have hv : v = 0 := Subsingleton.elim _ _
    subst hv
    change (-(SmoothForm.ofFunction (hμ.add_const c).contMDiffMap)).1 x 0 =
      (-(SmoothForm.ofFunction hμ.contMDiffMap) - c • ((1 : ℝ) • cartanOneForm0 I M)).1 x 0
    rw [Submodule.coe_sub, Submodule.coe_neg, Submodule.coe_neg, Submodule.coe_smul,
      Submodule.coe_smul, Pi.sub_apply, Pi.neg_apply, Pi.neg_apply, Pi.smul_apply, Pi.smul_apply,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.neg_apply,
      ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply, SmoothForm.coe_ofFunction, SmoothForm.coe_ofFunction,
      RoughForm.ofFunction_apply, RoughForm.ofFunction_apply, cartanOneForm0_eval,
      contMDiffMap_apply, contMDiffMap_apply, smul_eq_mul, smul_eq_mul]
    ring
  | 1 => simp
  | 2 => simp
  | _ + 3 => simp

/-- **Constant-shift law in `CartanEvenEquivAlgebra I M`**:
$[\widetilde{\sigma}_{\mu + c}] = [\widetilde{\sigma}_\mu] - c\, u$. -/
theorem cartanSymplecticEven_add_const (hμ : IsCircleMomentMap I σ μ) (hσ : σ.IsClosed)
    (c : ℝ) :
    (hμ.add_const c).cartanSymplecticEven hσ =
      hμ.cartanSymplecticEven hσ - c • cartanAlgebraU I M := by
  rw [cartanSymplecticEven_def, cartanSymplecticEven_def, hμ.cartanSymplecticClass_add_const hσ c,
    map_sub, map_smul]
  rfl

/-- Scalar rescaling homogeneity of `cartanSymplecticClass`:
$[\widetilde{(c\,\sigma)}_{c\,\mu}] = c\, [\widetilde{\sigma}_\mu]$. -/
@[simp, grind =]
theorem cartanSymplecticClass_smul (hμ : IsCircleMomentMap I σ μ) (hσ : σ.IsClosed) (c : ℝ) :
    (hμ.smul c).cartanSymplecticClass (hσ.smul c) = c • hμ.cartanSymplecticClass hσ := by
  rw [cartanSymplecticClass_def, cartanSymplecticClass_def, ← map_smul]
  congr 1; apply Subtype.ext; apply Subtype.ext; funext q
  change (hμ.smul c).cartanSymplecticRaw q = c • hμ.cartanSymplecticRaw q
  match q with
  | 0 =>
    apply Subtype.ext; funext x; ext v
    have hv : v = 0 := Subsingleton.elim _ _
    subst hv
    simp [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
  | 1 => simp
  | 2 => rfl
  | _ + 3 => simp

/-- Scalar rescaling homogeneity of `cartanSymplecticEven`. -/
@[simp, grind =]
theorem cartanSymplecticEven_smul (hμ : IsCircleMomentMap I σ μ) (hσ : σ.IsClosed) (c : ℝ) :
    (hμ.smul c).cartanSymplecticEven (hσ.smul c) = c • hμ.cartanSymplecticEven hσ := by
  rw [cartanSymplecticEven_def, cartanSymplecticEven_def, hμ.cartanSymplecticClass_smul hσ c,
    map_smul]

end IsCircleMomentMap

end EquivariantSymplecticClass

/-! ### 4. Nonzero Constant Equivariant Classes and the Non-Compact Cylinder Witness `Circle × ℝ` -/

section CylinderSharpnessWitness

/-- On any nonempty smooth `Circle`-manifold `M`, a nonzero scalar `r ≠ 0` defines a nonzero
degree-zero Cartan equivariant cohomology class `cartanConst I M r ≠ 0` (even when
$M^{S^1} = \emptyset$). -/
theorem cartanConst_ne_zero {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M]
    [Nonempty M] {r : ℝ} (hr : r ≠ 0) :
    cartanConst I M r ≠ 0 := by
  intro h0
  have hfib : cartanFiberRestrict I M 0 (cartanConst I M r) = 0 := by rw [h0, map_zero]
  rw [cartanConst_def, cartanFiberRestrict_mk, deRhamCohomology.mk_eq_zero_iff, exactForms_zero,
    Submodule.mem_bot] at hfib
  change ((cartanConstCocycle I M r).1.1 0) = 0 at hfib
  have hraw : ((cartanConstCocycle I M r).1.1 0) = r • cartanOneForm0 I M := rfl
  rw [hraw] at hfib
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have heval := congrArg (fun φ : SmoothForm I M ℝ 0 ↦ φ.1 x₀ 0) hfib
  rw [Submodule.coe_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    cartanOneForm0_eval, smul_eq_mul, mul_one, Submodule.coe_zero, Pi.zero_apply] at heval
  exact hr heval

/-- On any nonempty smooth `Circle`-manifold `M`, `cartanConst I M 1 ≠ 0`. -/
theorem cartanConst_one_ne_zero {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M]
    [Nonempty M] :
    cartanConst I M 1 ≠ 0 :=
  cartanConst_ne_zero I M one_ne_zero

/-- Free left `Circle`-translation on the first factor of the cylinder `Circle × ℝ`:
`g • (z, p) = (g * z, p)`. -/
instance instMulActionCircleCylinder : MulAction Circle (Circle × ℝ) where
  smul g x := (g * x.1, x.2)
  one_smul x := Prod.ext (one_mul x.1) rfl
  mul_smul g h x := Prod.ext (mul_assoc g h x.1) rfl

@[simp, grind =]
theorem cylinder_smul_def (g : Circle) (x : Circle × ℝ) :
    g • x = (g * x.1, x.2) := rfl

@[simp, grind =]
theorem cylinder_smul_fst (g : Circle) (x : Circle × ℝ) :
    (g • x).1 = g * x.1 := rfl

@[simp, grind =]
theorem cylinder_smul_snd (g : Circle) (x : Circle × ℝ) :
    (g • x).2 = x.2 := rfl

/-- Joint smoothness ($C^\infty$) of the free `Circle`-translation on `Circle × ℝ`. -/
instance instContMDiffSMulCircleCylinder :
    ContMDiffSMul (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ Circle (Circle × ℝ) where
  contMDiff_smul :=
    (contMDiff_fst.mul (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)

/-- Pullback $\mathrm{pr}_1^*(d\theta) \in \Omega^1(S^1 \times \mathbb{R})$ of the angular
one-form `circleAngularClosedForm` along the first projection. -/
def cylinderAngularOneForm : SmoothForm ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ) ℝ 1 :=
  SmoothForm.mpullback Prod.fst contMDiff_fst circleAngularClosedForm.1

/-- Axial differential $dp = \mathrm{pr}_2^*(dt) \in \Omega^1(S^1 \times \mathbb{R})$ of the height
coordinate on the cylinder. -/
def cylinderHeightOneForm : SmoothForm ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ) ℝ 1 :=
  SmoothForm.mpullback Prod.snd contMDiff_snd SmoothForm.realLineCoordForm

/-- Canonical symplectic two-form $\omega_{\mathrm{cyl}} = d\theta \wedge dp$ on the cylinder
`Circle × ℝ`. -/
def cylinderSymplecticForm : SmoothTwoForm ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ) :=
  SmoothForm.wedge cylinderAngularOneForm cylinderHeightOneForm

theorem cylinderSymplecticForm_def :
    cylinderSymplecticForm = SmoothForm.wedge cylinderAngularOneForm cylinderHeightOneForm := rfl

/-- Hamiltonian circle moment map $H_{\mathrm{cyl}}(z, p) = -2\pi p$ on `(Circle × ℝ, dθ ∧ dp)`
in the integral-generator normalization. -/
def cylinderMomentMap (x : Circle × ℝ) : ℝ :=
  -2 * Real.pi * x.2

@[simp, grind =]
theorem cylinderMomentMap_apply (x : Circle × ℝ) :
    cylinderMomentMap x = -2 * Real.pi * x.2 := rfl

/-- The cylinder `Circle × ℝ` is non-compact. -/
theorem not_compactSpace_cylinder : ¬ CompactSpace (Circle × ℝ) := by
  intro hcomp
  have hR : CompactSpace ℝ := ⟨by
    have himg : Prod.snd '' (Set.univ : Set (Circle × ℝ)) = Set.univ :=
      Set.ext fun r ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨(1, r), trivial, rfl⟩⟩
    rw [← himg]
    exact isCompact_univ.image continuous_snd⟩
  exact not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ) hR

/-- Evaluation of `circleAngularForm` on the radian fundamental vector field of `Circle` is
identically `1`. -/
private theorem circleAngularForm_apply_circleUnitVectorField (z : Circle) :
    circleAngularForm z ![circleUnitVectorField (𝓡 1) Circle z] = 1 := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  have hshift : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ s + t) 0
      (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (0 : ℝ)).add_const t).hasMFDerivAt
  have hexp_vel : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (0 + t)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Manifold.curveVelocity (𝓡 1) Circle.exp (0 + t))) :=
    Manifold.hasMFDerivAt_curveVelocity
      ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero)
  have hclm : ((1 : ℝ →L[ℝ] ℝ).smulRight (Manifold.curveVelocity (𝓡 1) Circle.exp (0 + t))).comp
      (ContinuousLinearMap.id ℝ ℝ) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (Manifold.curveVelocity (𝓡 1) Circle.exp (0 + t)) :=
    ContinuousLinearMap.ext fun r ↦ rfl
  have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ ↦ Circle.exp (s + t)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Manifold.curveVelocity (𝓡 1) Circle.exp (0 + t))) :=
    (hexp_vel.comp (0 : ℝ) hshift).congr_mfderiv hclm
  have hunit (s : ℝ) :
      mulInvariantExp (I := 𝓡 1) (G := Circle) (s • circleUnitGenerator) = Circle.exp s := by
    have h := lieExp_circleExpGenerator s
    rw [lieExp_eq_mulInvariantExp, map_smul] at h
    exact h
  have hfun : (fun s : ℝ ↦ Circle.exp (s + t)) =
      fun s : ℝ ↦ mulInvariantExp (I := 𝓡 1) (s • circleUnitGenerator) • Circle.exp t := by
    funext s
    change Circle.exp (s + t) =
      mulInvariantExp (I := 𝓡 1) (s • circleUnitGenerator) * Circle.exp t
    rw [hunit, Circle.exp_add]
  have hint := isMIntegralCurve_mulInvariantExp_smul_smul (I := 𝓡 1) (I' := 𝓡 1)
    circleUnitGenerator (Circle.exp t) 0
  have hv1 : (Manifold.curveVelocityWithin (𝓡 1) (fun s : ℝ ↦ Circle.exp (s + t))
      Set.univ 0 : EuclideanSpace ℝ (Fin 1)) =
      Manifold.curveVelocity (𝓡 1) Circle.exp (0 + t) :=
    Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt hcomp.hasMFDerivWithinAt
      uniqueDiffWithinAt_univ
  have hv2 : (Manifold.curveVelocityWithin (𝓡 1)
      (fun s : ℝ ↦ mulInvariantExp (I := 𝓡 1) (s • circleUnitGenerator) • Circle.exp t)
      Set.univ 0 : EuclideanSpace ℝ (Fin 1)) =
      fundamentalVectorField (𝓡 1) circleUnitGenerator
        (mulInvariantExp (I := 𝓡 1) ((0 : ℝ) • circleUnitGenerator) • Circle.exp t) :=
    Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt hint.hasMFDerivWithinAt
      uniqueDiffWithinAt_univ
  have hv_lhs : (Manifold.curveVelocityWithin (𝓡 1) (fun s : ℝ ↦ Circle.exp (s + t))
      Set.univ 0 : EuclideanSpace ℝ (Fin 1)) =
      Manifold.curveVelocityWithin (𝓡 1)
        (fun s : ℝ ↦ mulInvariantExp (I := 𝓡 1) (s • circleUnitGenerator) • Circle.exp t)
        Set.univ 0 :=
    congrArg (fun γ : ℝ → Circle ↦
      (Manifold.curveVelocityWithin (𝓡 1) γ Set.univ 0 : EuclideanSpace ℝ (Fin 1))) hfun
  have hb1 : (fundamentalVectorField (𝓡 1) circleUnitGenerator
      (mulInvariantExp (I := 𝓡 1) ((0 : ℝ) • circleUnitGenerator) • Circle.exp t) :
        EuclideanSpace ℝ (Fin 1)) =
      circleUnitVectorField (𝓡 1) Circle (Circle.exp t) :=
    congrArg (fun w : Circle ↦ (fundamentalVectorField (𝓡 1) circleUnitGenerator w :
      EuclideanSpace ℝ (Fin 1))) (by simp)
  have hb2 : (Manifold.curveVelocity (𝓡 1) Circle.exp (0 + t) : EuclideanSpace ℝ (Fin 1)) =
      Manifold.curveVelocity (𝓡 1) Circle.exp t :=
    congrArg (fun u : ℝ ↦ (Manifold.curveVelocity (𝓡 1) Circle.exp u :
      EuclideanSpace ℝ (Fin 1))) (zero_add t)
  have heq_v : (circleUnitVectorField (𝓡 1) Circle (Circle.exp t) :
      TangentSpace (𝓡 1) (Circle.exp t)) =
      Manifold.curveVelocity (𝓡 1) Circle.exp t :=
    hb1.symm.trans (hv2.symm.trans (hv_lhs.symm.trans (hv1.trans hb2)))
  have htuple : (![circleUnitVectorField (𝓡 1) Circle (Circle.exp t)] :
      Fin 1 → TangentSpace (𝓡 1) (Circle.exp t)) =
      fun _ ↦ Manifold.curveVelocity (𝓡 1) Circle.exp t := by
    ext i; fin_cases i; exact heq_v
  rw [htuple, circleAngularForm_apply_curveVelocity_circleExp]

/-- Projection of a tangent vector on `Circle × ℝ` to the second (`ℝ`) factor as a real number. -/
private abbrev cylinderTangentSnd (x : Circle × ℝ)
    (u : TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℝ)) x) : ℝ :=
  NormedSpace.fromTangentSpace x.2
    (Manifold.tangentSpaceProdEquiv (I := 𝓡 1) (J := 𝓘(ℝ, ℝ)) x u).2

/-- Pointwise evaluation formula for `cylinderSymplecticForm` in product tangent coordinates. -/
private theorem cylinderSymplecticForm_eval₂ (x : Circle × ℝ)
    (v w : TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℝ)) x) :
    (SmoothBundleForm.eval₂ cylinderSymplecticForm x v w : ℝ) =
      circleAngularForm x.1 ![(Manifold.tangentSpaceProdEquiv x v).1] * cylinderTangentSnd x w -
      circleAngularForm x.1 ![(Manifold.tangentSpaceProdEquiv x w).1] * cylinderTangentSnd x v := by
  rw [SmoothBundleForm.eval₂_apply, cylinderSymplecticForm_def, SmoothForm.coe_wedge,
    RoughForm.wedge_apply_one_one]
  have hα : ∀ u : TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℝ)) x,
      cylinderAngularOneForm.1 x ![u] =
        circleAngularForm x.1 ![(Manifold.tangentSpaceProdEquiv x u).1] := fun u ↦ by
    simp only [cylinderAngularOneForm, SmoothForm.coe_mpullback, coe_circleAngularClosedForm,
      mpullback_apply, mfderiv_fst, Matrix.vec_single_eq_const,
      Manifold.tangentSpaceProdEquiv_apply]
    rfl
  have hβ : ∀ u : TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℝ)) x,
      cylinderHeightOneForm.1 x ![u] = cylinderTangentSnd x u := fun u ↦ by
    simp only [cylinderHeightOneForm, cylinderTangentSnd, SmoothForm.coe_mpullback,
      mpullback_apply, mfderiv_snd, SmoothForm.realLineCoordForm_apply,
      Matrix.vec_single_eq_const, Manifold.tangentSpaceProdEquiv_apply,
      NormedSpace.fromTangentSpace_apply]
    rfl
  rw [hα v, hα w, hβ v, hβ w]

/-- `cylinderSymplecticForm` ($d\theta \wedge dp$) is a smooth symplectic two-form on
`Circle × ℝ`. -/
theorem isSymplectic_cylinderSymplecticForm : cylinderSymplecticForm.IsSymplectic where
  isClosed := by
    rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, cylinderSymplecticForm_def]
    have hw := SmoothForm.mextDerivₗ_castDegree_wedge ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ)
      (rfl : 1 + 1 = 2) cylinderAngularOneForm cylinderHeightOneForm
    rw [SmoothForm.castDegree_self] at hw
    rw [hw]
    have hα_closed : mextDerivₗ ((𝓡 1).prod 𝓘(ℝ, ℝ)) 1 cylinderAngularOneForm = 0 := by
      have hc : circleAngularClosedForm.1.IsClosed :=
        (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mpr
          ((mem_closedForms_iff_mextDerivₗ_eq_zero (𝓡 1) circleAngularClosedForm.1).mp
            circleAngularClosedForm.2)
      exact (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp
        (hc.mpullback Prod.fst contMDiff_fst)
    have hβ_closed : mextDerivₗ ((𝓡 1).prod 𝓘(ℝ, ℝ)) 1 cylinderHeightOneForm = 0 :=
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp
        (SmoothForm.isClosed_realLineCoordForm.mpullback Prod.snd contMDiff_snd)
    rw [hα_closed, hβ_closed, map_zero, LinearMap.zero_apply, map_zero, map_zero, map_zero,
      smul_zero, add_zero]
  isNondegenerate := by
    rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]
    intro x v hv
    let e := Manifold.tangentSpaceProdEquiv (I := 𝓡 1) (J := 𝓘(ℝ, ℝ)) x
    have hv1_eval : circleAngularForm x.1 ![(e v).1] = 0 := by
      let w01 : TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℝ)) x :=
        e.symm (0, (NormedSpace.fromTangentSpace x.2).symm 1)
      have h1 : (SmoothBundleForm.eval₂ cylinderSymplecticForm x v w01 : ℝ) = 0 := hv w01
      have hw1 : (Manifold.tangentSpaceProdEquiv x w01).1 = 0 :=
        congrArg Prod.fst (e.apply_symm_apply _)
      have hw2 : cylinderTangentSnd x w01 = 1 := by
        dsimp only [cylinderTangentSnd, w01, e]
        rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      rw [cylinderSymplecticForm_eval₂, hw1, hw2] at h1
      have h0 : circleAngularForm x.1 ![0] = 0 :=
        (circleAngularForm x.1).map_coord_zero (0 : Fin 1) rfl
      rw [h0] at h1
      change circleAngularForm x.1 ![(e v).1] * 1 - 0 * cylinderTangentSnd x v = 0 at h1
      linarith
    have hv1 : (e v).1 = 0 := by
      let w₁ : EuclideanSpace ℝ (Fin 1) := (e v).1
      change w₁ = 0
      by_contra hne
      have hc0 : w₁ 0 ≠ 0 := fun h0 ↦ hne (by ext j; fin_cases j; exact h0)
      refine circleAngularForm_ne_zero x.1 (ContinuousAlternatingMap.ext fun u ↦ ?_)
      let u₀ : EuclideanSpace ℝ (Fin 1) := u 0
      have hu : u = fun i ↦ ((u₀ 0) / (w₁ 0)) • ![(e v).1] i := by
        funext i
        fin_cases i
        change u₀ = ((u₀ 0) / (w₁ 0)) • w₁
        ext j; fin_cases j
        simp [div_mul_cancel₀ _ hc0]
      have hsmul := (circleAngularForm x.1).map_smul_univ
        (fun _ : Fin 1 ↦ (u₀ 0) / (w₁ 0)) ![(e v).1]
      rw [hv1_eval, smul_zero] at hsmul
      change circleAngularForm x.1 u = 0
      rw [hu]
      exact hsmul
    have hv2 : (e v).2 = 0 := by
      let u₁ := circleUnitVectorField (𝓡 1) Circle x.1
      let wu0 : TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℝ)) x := e.symm (u₁, 0)
      have h2 : (SmoothBundleForm.eval₂ cylinderSymplecticForm x v wu0 : ℝ) = 0 := hv wu0
      have hwu1 : (Manifold.tangentSpaceProdEquiv x wu0).1 = u₁ :=
        congrArg Prod.fst (e.apply_symm_apply (u₁, 0))
      have hwu2 : cylinderTangentSnd x wu0 = 0 := by
        dsimp only [cylinderTangentSnd, wu0, e]
        rw [ContinuousLinearEquiv.apply_symm_apply, map_zero]
      rw [cylinderSymplecticForm_eval₂, hwu1, hwu2,
        circleAngularForm_apply_circleUnitVectorField] at h2
      have hv2' : cylinderTangentSnd x v = 0 := by linarith
      exact (NormedSpace.fromTangentSpace x.2).injective (hv2'.trans (map_zero _).symm)
    exact e.injective (by rw [map_zero]; exact Prod.ext hv1 hv2)

/-- `cylinderMomentMap` ($H_{\mathrm{cyl}}(z, p) = -2\pi p$) is a Hamiltonian circle moment map for
`cylinderSymplecticForm` on `Circle × ℝ`. -/
theorem isCircleMomentMap_cylinderMomentMap :
    IsCircleMomentMap ((𝓡 1).prod 𝓘(ℝ, ℝ)) cylinderSymplecticForm cylinderMomentMap where
  contMDiff := contMDiff_const.mul contMDiff_snd
  isHamiltonianVectorField_neg := SmoothTwoForm.isHamiltonianVectorField_iff.mpr fun x v ↦ by
    have : ContMDiffSMul (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) 1 Circle (Circle × ℝ) :=
      ContMDiffSMul.of_le (M := Circle × ℝ) ENat.LEInfty.out
    have hfst : (Manifold.tangentSpaceProdEquiv x
        (circleIntegralVectorField ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ) x)).1 =
        (2 * Real.pi) • circleUnitVectorField (𝓡 1) Circle x.1 := by
      have heq_fst : (Manifold.tangentSpaceProdEquiv x
          (circleIntegralVectorField ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ) x)).1 =
          mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) Prod.fst x
            (fundamentalVectorField ((𝓡 1).prod 𝓘(ℝ, ℝ)) circleIntegralGenerator x) := by
        simp only [mfderiv_fst, Manifold.tangentSpaceProdEquiv_apply]
        rfl
      rw [heq_fst, mfderiv_fundamentalVectorField_of_map_smul (I := 𝓡 1)
        ((contMDiff_fst (n := ∞)).mdifferentiableAt (by simp))
        (ContMDiffSMul.mdifferentiableAt_smul_const (I := 𝓡 1) x 1)
        (fun g ↦ rfl) circleIntegralGenerator,
        circleIntegralGenerator_def, fundamentalVectorField_smul]
      rfl
    have hsnd : cylinderTangentSnd x
        (circleIntegralVectorField ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ) x) = 0 := by
      have heq_snd : cylinderTangentSnd x
          (circleIntegralVectorField ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ) x) =
          NormedSpace.fromTangentSpace x.2
            (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) Prod.snd x
              (fundamentalVectorField ((𝓡 1).prod 𝓘(ℝ, ℝ)) circleIntegralGenerator x)) := by
        simp only [cylinderTangentSnd, mfderiv_snd, Manifold.tangentSpaceProdEquiv_apply]
        rfl
      have hcomp := (mfderiv_comp_apply_of_eq (1 : Circle)
        ((contMDiff_snd (I := 𝓡 1) (J := 𝓘(ℝ, ℝ)) (n := ∞)).mdifferentiableAt (by simp))
        (ContMDiffSMul.mdifferentiableAt_smul_const (I := 𝓡 1) x 1)
        (one_smul Circle x) circleIntegralGenerator).symm
      have hconst : (Prod.snd ∘ fun g : Circle ↦ g • x) = fun _ : Circle ↦ x.2 := rfl
      have hmc : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun _ : Circle ↦ x.2) 1 = 0 := mfderiv_const
      rw [heq_snd, fundamentalVectorField_apply, hcomp, hconst, hmc, zero_apply, map_zero]
    have hsmul_ang : circleAngularForm x.1
        ![(2 * Real.pi) • circleUnitVectorField (𝓡 1) Circle x.1] = 2 * Real.pi := by
      have h := (circleAngularForm x.1).map_smul_univ (fun _ : Fin 1 ↦ 2 * Real.pi)
        ![circleUnitVectorField (𝓡 1) Circle x.1]
      rw [circleAngularForm_apply_circleUnitVectorField, Finset.prod_const, Finset.card_fin,
        pow_one, smul_eq_mul, mul_one] at h
      have hvec : (fun i : Fin 1 ↦ (2 * Real.pi) •
          (![circleUnitVectorField (𝓡 1) Circle x.1] : Fin 1 → _) i) =
          ![(2 * Real.pi) • circleUnitVectorField (𝓡 1) Circle x.1] := by
        ext i; fin_cases i; rfl
      rwa [hvec] at h
    change (SmoothBundleForm.eval₂ cylinderSymplecticForm x
      (circleIntegralVectorField ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ) x) v : ℝ) =
      mvfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (-cylinderMomentMap) x v
    rw [cylinderSymplecticForm_eval₂, hfst, hsnd, mul_zero, sub_zero, hsmul_ang]
    have hneg : -cylinderMomentMap = fun y : Circle × ℝ ↦ (2 * Real.pi) • y.2 :=
      funext fun y ↦ by
        simp only [Pi.neg_apply, cylinderMomentMap_apply, smul_eq_mul]
        ring
    rw [hneg, mvfderiv_const_smul ((contMDiff_snd (n := ∞)).mdifferentiableAt (by simp))
      (2 * Real.pi), smul_apply, smul_eq_mul, mvfderiv_apply_eq_mfderiv_apply]
    simp only [cylinderTangentSnd, mfderiv_snd, Manifold.tangentSpaceProdEquiv_apply,
      NormedSpace.fromTangentSpace_apply]
    rfl

/-- Free `Circle`-translation on `Circle × ℝ` has empty fixed-point set. -/
@[simp, grind =]
theorem fixedPoints_circle_cylinder_eq_empty :
    MulAction.fixedPoints Circle (Circle × ℝ) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hneg1 : (-1 : Circle) • x = x := hx (-1 : Circle)
  have hfst : (-1 : Circle) * x.1 = x.1 := congrArg Prod.fst hneg1
  have hone : (-1 : Circle) = 1 := by
    calc (-1 : Circle) = (-1 * x.1) * x.1⁻¹ := by group
      _ = x.1 * x.1⁻¹ := by rw [hfst]
      _ = 1 := mul_inv_cancel x.1
  have hval : (-1 : ℂ) = 1 := congrArg Subtype.val hone
  norm_num at hval

/-- `cylinderMomentMap` has no critical points on `Circle × ℝ`. -/
@[simp, grind =]
theorem criticalPoints_cylinderMomentMap_eq_empty :
    criticalPoints ((𝓡 1).prod 𝓘(ℝ, ℝ)) cylinderMomentMap = ∅ := by
  rw [isCircleMomentMap_cylinderMomentMap.criticalPoints_eq_fixedPoints
    isSymplectic_cylinderSymplecticForm.isNondegenerate, fixedPoints_circle_cylinder_eq_empty]

/-- **Non-compact sharpness witness for Kirwan injectivity**: on the non-compact Hamiltonian
`Circle`-manifold `Circle × ℝ`, $M^{S^1} = \emptyset$ while the unit class
`cartanConst _ (Circle × ℝ) 1` in $H^0_{S^1,\mathrm{dR}}(S^1 \times \mathbb{R})$ is nonzero. -/
theorem cartanConst_one_cylinder_ne_zero :
    cartanConst ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ) 1 ≠ 0 :=
  cartanConst_one_ne_zero ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ)

end CylinderSharpnessWitness

end PaperLib.Geometry.Symplectic.HamiltonianCircle
