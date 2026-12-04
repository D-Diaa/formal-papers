module

public import PaperLib.Geometry.Contact.Sasakian
public import PaperLib.Geometry.Contact.VolumeDivergence
public import TauCeti.Geometry.Contact.Standard
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-!
# Compatible Contact Endomorphisms and the Smooth Webster Metric

Smooth contact-Riemannian infrastructure associated with a contact form `α : SmoothForm I M ℝ 1`
and a compatible `(1, 1)`-tensor field `φ`:

1. **Topological and boundaryless inheritance for `TauCeti.WithMetric`**: `T2Space` and
   `BoundarylessManifold` instances on `WithMetric g`.
2. **Compatible contact endomorphisms**: bundle-level compatibility
   `ContactGeometry.IsCompatibleContactEndo`, the bridge from fiberwise `dα|_{ker α}`-compatible
   almost complex structures (`ContactGeometry.isCompatibleContactEndo_of_kerAlmostComplex`),
   and pointwise `AlmostContactStructure` packaging.
3. **Smooth Webster metric and `WebsterManifold`**: smooth assembly of
   `ContactGeometry.websterMetric` (`g(v, w) = dα(v, φ w) + α(v) α(w)`), metric duality with
   `R_α`, orthogonal splitting `TM = ker α ⊕ ℝ R_α`, and the lifted structure on
   `ContactGeometry.WebsterManifold`.

## Main declarations

- `TauCeti.WithMetric.instWebsterWithMetricT2Space`,
  `TauCeti.WithMetric.instWebsterWithMetricBoundaryless`.
- `TauCeti.SmoothForm.IsContactForm.kerProj`,
  `ContactGeometry.IsCompatibleContactEndo`,
  `ContactGeometry.isCompatibleContactEndo_def`,
  `ContactGeometry.isCompatibleContactEndo_iff`,
  `ContactGeometry.IsCompatibleContactEndo.toAlmostContactStructure`,
  `ContactGeometry.IsCompatibleContactEndo.compatible_toAlmostContactStructure`,
  `ContactGeometry.IsCompatibleContactEndo.apply_φ`,
  `ContactGeometry.IsCompatibleContactEndo.mextDeriv_φ_comm`,
  `ContactGeometry.isCompatibleContactEndo_of_kerAlmostComplex`.
- `ContactGeometry.websterMetric`, `ContactGeometry.websterMetric_def`,
  `ContactGeometry.websterMetric_inner`, `ContactGeometry.websterMetric_reeb_left`,
  `ContactGeometry.websterMetric_reeb_right`, `ContactGeometry.websterMetric_reeb_self`,
  `ContactGeometry.websterMetric_reeb_orth_kerDistribution`,
  `ContactGeometry.websterMetric_φ_φ`, `ContactGeometry.websterMetric_φ_right`.
- `ContactGeometry.WebsterManifold`, `ContactGeometry.websterAlpha`,
  `ContactGeometry.mextDeriv_websterAlpha_apply`,
  `ContactGeometry.isContactForm_websterAlpha`, `ContactGeometry.websterReeb`,
  `ContactGeometry.mfderiv_ofWithMetric_websterReeb`,
  `ContactGeometry.contMDiff_websterReeb`,
  `ContactGeometry.isCompl_kerDistribution_span_websterReeb`,
  `ContactGeometry.inner_websterReeb_left`, `ContactGeometry.inner_websterReeb_right`,
  `ContactGeometry.inner_websterReeb_of_mem_kerDistribution`,
  `ContactGeometry.norm_websterReeb`, `ContactGeometry.websterEndo`,
  `ContactGeometry.mfderiv_ofWithMetric_websterEndo`.
-/

public section

noncomputable section

open Bundle Module Set
open scoped ContDiff Manifold Topology

/-! ### Topological and Boundaryless Inheritance for `TauCeti.WithMetric` -/

namespace TauCeti.WithMetric

section Instances

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}

/-- A `WithMetric` copy of a Hausdorff manifold is Hausdorff. -/
scoped instance instWebsterWithMetricT2Space [T2Space M] : T2Space (WithMetric g) :=
  (homeomorph g).symm.t2Space

/-- A `WithMetric` copy of a boundaryless manifold is boundaryless. -/
scoped instance instWebsterWithMetricBoundaryless [BoundarylessManifold I M] :
    BoundarylessManifold I (WithMetric g) where
  isInteriorPoint' x := by
    have h := ModelWithCorners.isInteriorPoint_iff.mp
      (BoundarylessManifold.isInteriorPoint (I := I) (x := x.ofWithMetric))
    have htgt : (extChartAt I x).target = (extChartAt I x.ofWithMetric).target := by
      simp [extChartAt]
    rwa [ModelWithCorners.isInteriorPoint_iff, extChartAt_apply, htgt]

end Instances

end TauCeti.WithMetric

/-! ### Contact-Distribution Horizontal Projection -/

namespace TauCeti.SmoothForm

section KerProj

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {α : SmoothForm I M ℝ 1}

/-- Horizontal projection `v ↦ v - α_x(v) • R_α(x)` onto `α.kerDistribution x`. -/
def IsContactForm.kerProj (hα : α.IsContactForm) (x : M) :
    TangentSpace I x →ₗ[ℝ] α.kerDistribution x :=
  (LinearEquiv.ofEq _ _ (α.kerDistribution_def x).symm).toLinearMap.comp
    (AlmostContactStructure.kerProj (η := (degreeOneEquiv α x).toLinearMap)
      (ξ := α.reebVectorField x) (by simp [hα.apply_reebVectorField]))

/-- Definitional unfolding of `IsContactForm.kerProj`. -/
theorem IsContactForm.kerProj_def (hα : α.IsContactForm) (x : M) :
    hα.kerProj x = (LinearEquiv.ofEq _ _ (α.kerDistribution_def x).symm).toLinearMap.comp
      (AlmostContactStructure.kerProj (η := (degreeOneEquiv α x).toLinearMap)
        (ξ := α.reebVectorField x) (by simp [hα.apply_reebVectorField])) := by rw [kerProj]

@[simp, grind =]
theorem IsContactForm.coe_kerProj_apply (hα : α.IsContactForm) (x : M) (v : TangentSpace I x) :
    (hα.kerProj x v : TangentSpace I x) = v - α.1 x ![v] • α.reebVectorField x := by
  simp [kerProj_def]

end KerProj

end TauCeti.SmoothForm

/-! ### Compatible Contact Endomorphisms and the Smooth Webster Metric -/

namespace ContactGeometry

open TauCeti TauCeti.SmoothForm

section CompatibleEndo

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth tangent-bundle endomorphism section `φ` is a *compatible contact endomorphism* for `α`
if it annihilates `R_α`, satisfies `φ² v = -v + α(v) • R_α`, preserves `dα`, and is tamed by `dα`
on nonzero vectors of `ker α`. -/
structure IsCompatibleContactEndo (α : SmoothForm I M ℝ 1)
    (φ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)) : Prop where
  /-- Annihilation `φ_x(R_α(x)) = 0` along the Reeb vector field. -/
  φ_reeb : ∀ x, φ x (α.reebVectorField x) = 0
  /-- Almost contact endomorphism identity `φ_x(φ_x v) = -v + α_x(v) • R_α(x)`. -/
  φ_apply_φ : ∀ x v, φ x (φ x v) = -v + α.1 x ![v] • α.reebVectorField x
  /-- Symplectic invariance `dα_x(φ_x u, φ_x v) = dα_x(u, v)`. -/
  mextDeriv_φ_φ : ∀ x u v, mextDeriv α.1 x ![φ x u, φ x v] = mextDeriv α.1 x ![u, v]
  /-- Taming positivity `0 < dα_x(v, φ_x v)` for every nonzero `v ∈ ker α_x`. -/
  pos_mextDeriv_φ : ∀ x v, v ∈ α.kerDistribution x → v ≠ 0 → 0 < mextDeriv α.1 x ![v, φ x v]

/-- Definitional unfolding of `IsCompatibleContactEndo`. -/
theorem isCompatibleContactEndo_def {α : SmoothForm I M ℝ 1}
    {φ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)} :
    IsCompatibleContactEndo α φ ↔
      (∀ x, φ x (α.reebVectorField x) = 0) ∧
        (∀ x v, φ x (φ x v) = -v + α.1 x ![v] • α.reebVectorField x) ∧
        (∀ x u v, mextDeriv α.1 x ![φ x u, φ x v] = mextDeriv α.1 x ![u, v]) ∧
        (∀ x v, v ∈ α.kerDistribution x → v ≠ 0 → 0 < mextDeriv α.1 x ![v, φ x v]) :=
  ⟨fun h ↦ ⟨h.φ_reeb, h.φ_apply_φ, h.mextDeriv_φ_φ, h.pos_mextDeriv_φ⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

@[grind =]
theorem isCompatibleContactEndo_iff {α : SmoothForm I M ℝ 1}
    {φ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)} :
    IsCompatibleContactEndo α φ ↔
      (∀ x, φ x (α.reebVectorField x) = 0) ∧
        (∀ x v, φ x (φ x v) = -v + α.1 x ![v] • α.reebVectorField x) ∧
        (∀ x u v, mextDeriv α.1 x ![φ x u, φ x v] = mextDeriv α.1 x ![u, v]) ∧
        (∀ x v, v ∈ α.kerDistribution x → v ≠ 0 → 0 < mextDeriv α.1 x ![v, φ x v]) :=
  isCompatibleContactEndo_def

section FiniteDim

variable [FiniteDimensional ℝ E]
  {α : SmoothForm I M ℝ 1}
  {φ : ContMDiffSection I (E →L[ℝ] E) ∞
    (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)}

/-- Pointwise `AlmostContactStructure` on `TangentSpace I x` induced by `(α, φ)`. -/
def IsCompatibleContactEndo.toAlmostContactStructure (hα : α.IsContactForm)
    (hφ : IsCompatibleContactEndo α φ) (x : M) :
    TauCeti.AlmostContactStructure (TangentSpace I x) where
  φ := (φ x).toLinearMap
  ξ := α.reebVectorField x
  η := (degreeOneEquiv α x).toLinearMap
  η_ξ := by simp [hα.apply_reebVectorField]
  φ_apply_φ v := by simpa using hφ.φ_apply_φ x v

/-- Definitional unfolding of `IsCompatibleContactEndo.toAlmostContactStructure`. -/
theorem IsCompatibleContactEndo.toAlmostContactStructure_def (hα : α.IsContactForm)
    (hφ : IsCompatibleContactEndo α φ) (x : M) :
    hφ.toAlmostContactStructure hα x =
      { φ := (φ x).toLinearMap, ξ := α.reebVectorField x, η := (degreeOneEquiv α x).toLinearMap
        η_ξ := by simp [hα.apply_reebVectorField]
        φ_apply_φ := fun v ↦ by simpa using hφ.φ_apply_φ x v } := by
  rw [toAlmostContactStructure]

@[simp, grind =]
theorem IsCompatibleContactEndo.toAlmostContactStructure_φ_apply (hα : α.IsContactForm)
    (hφ : IsCompatibleContactEndo α φ) (x : M) (v : TangentSpace I x) :
    (hφ.toAlmostContactStructure hα x).φ v = φ x v := by rw [toAlmostContactStructure_def]; rfl

@[simp, grind =]
theorem IsCompatibleContactEndo.toAlmostContactStructure_ξ (hα : α.IsContactForm)
    (hφ : IsCompatibleContactEndo α φ) (x : M) :
    (hφ.toAlmostContactStructure hα x).ξ = α.reebVectorField x := by
  rw [toAlmostContactStructure_def]

@[simp, grind =]
theorem IsCompatibleContactEndo.toAlmostContactStructure_η_apply (hα : α.IsContactForm)
    (hφ : IsCompatibleContactEndo α φ) (x : M) (v : TangentSpace I x) :
    (hφ.toAlmostContactStructure hα x).η v = α.1 x ![v] := by
  rw [toAlmostContactStructure_def]; exact degreeOneEquiv_coe_apply α x v

/-- Pointwise compatibility of `hφ.toAlmostContactStructure hα x` with `dα_x`. -/
theorem IsCompatibleContactEndo.compatible_toAlmostContactStructure (hα : α.IsContactForm)
    (hφ : IsCompatibleContactEndo α φ) (x : M) :
    (hφ.toAlmostContactStructure hα x).Compatible ((mextDerivₗ I 1 α).bilinFormAt x) := by
  refine ⟨fun v ↦ ?_, fun u v ↦ ?_, fun v hv hne ↦ ?_⟩
  · simpa [← mextDeriv_eq_bilinFormAt] using hα.mextDeriv_reebVectorField_left x v
  · simpa [← mextDeriv_eq_bilinFormAt] using hφ.mextDeriv_φ_φ x u v
  · have hker : v ∈ α.kerDistribution x := by
      rw [kerDistribution_def]; simpa [toAlmostContactStructure_def] using hv
    simpa [← mextDeriv_eq_bilinFormAt] using hφ.pos_mextDeriv_φ x v hker hne

/-- A compatible contact endomorphism maps every tangent vector into `ker α`: `α_x(φ_x v) = 0`. -/
@[simp, grind =]
theorem IsCompatibleContactEndo.apply_φ (hα : α.IsContactForm)
    (hφ : IsCompatibleContactEndo α φ) (x : M) (v : TangentSpace I x) :
    α.1 x ![φ x v] = 0 := by simpa using (hφ.toAlmostContactStructure hα x).η_φ v

/-- Symmetry of `dα_x(·, φ_x ·)` for a compatible contact endomorphism. -/
theorem IsCompatibleContactEndo.mextDeriv_φ_comm (hα : α.IsContactForm)
    (hφ : IsCompatibleContactEndo α φ) (x : M) (u v : TangentSpace I x) :
    mextDeriv α.1 x ![u, φ x v] = mextDeriv α.1 x ![v, φ x u] := by
  simpa [← mextDeriv_eq_bilinFormAt] using
    (hφ.compatible_toAlmostContactStructure hα x).apply_φ_comm (isAlt_bilinFormAt _ x) u v

/-- Extending a fiberwise `dα|_{ker α}`-compatible almost complex structure `J` on
`α.kerDistribution` along the Reeb line yields a compatible contact endomorphism whenever the
extended endomorphism section `φ` is smooth. -/
theorem isCompatibleContactEndo_of_kerAlmostComplex (hα : α.IsContactForm)
    (J : ∀ x : M, TauCeti.AlmostComplexStructure (α.kerDistribution x))
    (hJ : ∀ x : M, (hα.kerSymplecticFormAt x).Compatible (J x))
    (hφ : ∀ x v, φ x v = (J x (hα.kerProj x v) : TangentSpace I x)) :
    IsCompatibleContactEndo α φ := by
  let S (x : M) := AlmostContactStructure.ofKerAlmostComplex
    (η := (degreeOneEquiv α x).toLinearMap) (ξ := α.reebVectorField x)
    (by simp [hα.apply_reebVectorField])
    ((J x).transport (LinearEquiv.ofEq _ _ (α.kerDistribution_def x)))
  have hS : ∀ x : M, (S x).Compatible ((mextDerivₗ I 1 α).bilinFormAt x) := fun x ↦ by
    let e := LinearEquiv.ofEq _ _ (α.kerDistribution_def x)
    refine AlmostContactStructure.compatible_ofKerAlmostComplex
      (by simp [hα.apply_reebVectorField]) (isAlt_bilinFormAt _ x)
      (fun v ↦ by simpa [← mextDeriv_eq_bilinFormAt] using hα.mextDeriv_reebVectorField_left x v)
      (isContactForm_def.1 hα x).nondegenerate_restrict ?_
    refine SymplecticForm.Compatible.of_tames ?_ ?_
    · rw [SymplecticForm.invariant_iff]
      intro u w
      simpa [e, ← mextDeriv_eq_bilinFormAt] using (hJ x).invariant_apply (e.symm u) (e.symm w)
    · intro u hu
      simpa [e, ← mextDeriv_eq_bilinFormAt] using (hJ x).tames (e.symm u) (by simpa using hu)
  have hφ_eq : ∀ x v, φ x v = (S x).φ v := fun x v ↦ by
    rw [hφ x v]
    simp [S, IsContactForm.kerProj_def]
  refine ⟨fun x ↦ ?_, fun x v ↦ ?_, fun x u v ↦ ?_, fun x v hv hne ↦ ?_⟩
  · rw [hφ_eq]; exact (S x).φ_ξ
  · rw [hφ_eq x (φ x v), hφ_eq x v]
    have hsq := (S x).φ_apply_φ v
    simpa [S] using hsq
  · rw [hφ_eq, hφ_eq]
    simpa [← mextDeriv_eq_bilinFormAt] using (hS x).apply_φ_φ u v
  · rw [hφ_eq]
    have hv' : v ∈ LinearMap.ker (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ) := by
      rwa [← kerDistribution_def]
    simpa [← mextDeriv_eq_bilinFormAt] using (hS x).pos_of_mem_ker hv' hne

/-! ### Construction of the Smooth Webster Riemannian Metric -/

private theorem isVonNBounded_websterSublevel (hα : α.IsContactForm)
    (hφ : IsCompatibleContactEndo α φ) (x : M) :
    Bornology.IsVonNBounded ℝ {v : TangentSpace I x |
      ((hφ.toAlmostContactStructure hα x).associatedMetric
        ((mextDerivₗ I 1 α).bilinFormAt x)).toContinuousBilinearMap v v < 1} := by
  set g := ((hφ.toAlmostContactStructure hα x).associatedMetric
    ((mextDerivₗ I 1 α).bilinFormAt x)).toContinuousBilinearMap
  have hg_pos : ∀ v : TangentSpace I x, v ≠ 0 → 0 < g v v := fun v hv ↦
    (hφ.compatible_toAlmostContactStructure hα x).associatedMetric_self_pos hv
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  let L : TangentSpace I x ≃L[ℝ] E := e.continuousLinearEquivAt ℝ x hx
  rcases subsingleton_or_nontrivial E with _ | _
  · have : Subsingleton (TangentSpace I x) := L.injective.subsingleton
    exact (Set.toFinite _).isCompact.isVonNBounded ℝ
  · let b := Module.finBasis ℝ E
    let q : E → ℝ := fun u ↦ g (L.symm u) (L.symm u)
    have hq_eq : ∀ u : E, q u = ∑ i, ∑ j,
        (b.coord i).toContinuousLinearMap u *
          ((b.coord j).toContinuousLinearMap u * g (L.symm (b j)) (L.symm (b i))) := fun u ↦ by
      change g (L.symm u) (L.symm u) = _
      conv_lhs => rw [← b.sum_repr u]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum,
        LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
    have hq_cont : Continuous q := by rw [funext hq_eq]; fun_prop
    have hsph_ne : (Metric.sphere (0 : E) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
      (isCompact_sphere (0 : E) 1).exists_isMinOn hsph_ne hq_cont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa using hu₀_mem
    have hu₀_ne : u₀ ≠ 0 := fun h ↦ by simp [h] at hu₀_norm
    have hm_pos : 0 < q u₀ :=
      hg_pos (L.symm u₀) fun h ↦ hu₀_ne (by simpa using congrArg L h)
    have hq_ge : ∀ u : E, q u₀ * ‖u‖ ^ 2 ≤ q u := fun u ↦ by
      by_cases hu : u = 0
      · simp [hu, q]
      · have hunit : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : E) 1 := by
          simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
        have hmin : q u₀ ≤ q (‖u‖⁻¹ • u) := hu₀_min hunit
        have hscale : q (‖u‖⁻¹ • u) = (‖u‖⁻¹) ^ 2 * q u := by
          simp only [q, map_smul, smul_apply, smul_eq_mul]; ring
        rw [hscale] at hmin
        have hnorm2 : 0 < ‖u‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu)
        calc
          q u₀ * ‖u‖ ^ 2 ≤ ((‖u‖⁻¹) ^ 2 * q u) * ‖u‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hmin hnorm2.le
          _ = q u := by field_simp [norm_ne_zero_iff.mpr hu]
    let r : ℝ := 1 / Real.sqrt (q u₀)
    refine ((NormedSpace.isVonNBounded_ball ℝ E r).image
      (L.symm : E →L[ℝ] TangentSpace I x)).subset ?_
    intro v hv
    rw [Set.mem_image]
    refine ⟨L v, ?_, L.symm_apply_apply v⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hlt : q u₀ * ‖L v‖ ^ 2 < 1 := (hq_ge (L v)).trans_lt (by simpa [q] using hv)
    have hsq : ‖L v‖ ^ 2 < r ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hm_pos.le]
      exact (lt_div_iff₀' hm_pos).mpr hlt
    nlinarith [norm_nonneg (L v), show 0 < r from one_div_pos.mpr (Real.sqrt_pos.mpr hm_pos)]

private theorem contMDiff_websterBilin (hα : α.IsContactForm)
    (hφ : IsCompatibleContactEndo α φ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        (((hφ.toAlmostContactStructure hα x).associatedMetric
          ((mextDerivₗ I 1 α).bilinFormAt x)).toContinuousBilinearMap)) := by
  intro x₀
  rw [contMDiffAt_hom_bundle]
  let e := trivializationAt E (TangentSpace I) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀
  refine ⟨contMDiffAt_id, ?_⟩
  suffices hon : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun y ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
        (fun z ↦ TangentSpace I z →L[ℝ] ℝ) x₀ y x₀ y
        (((hφ.toAlmostContactStructure hα y).associatedMetric
          ((mextDerivₗ I 1 α).bilinFormAt y)).toContinuousBilinearMap)) e.baseSet from
    (hon x₀ hx₀).contMDiffAt (e.open_baseSet.mem_nhds hx₀)
  intro y hy
  refine contMDiffWithinAt_clm_apply.mpr fun u ↦ contMDiffWithinAt_clm_apply.mpr fun w ↦ ?_
  have hu : ContMDiffOn I I.tangent ∞ (fun z ↦ (⟨z, e.symm z u⟩ : TangentBundle I M)) e.baseSet :=
    Manifold.contMDiffOn_symm_baseSet u
  have hw : ContMDiffOn I I.tangent ∞ (fun z ↦ (⟨z, e.symm z w⟩ : TangentBundle I M)) e.baseSet :=
    Manifold.contMDiffOn_symm_baseSet w
  have hφw : ContMDiffOn I I.tangent ∞
      (fun z ↦ (⟨z, φ z (e.symm z w)⟩ : TangentBundle I M)) e.baseSet :=
    φ.contMDiff.contMDiffOn.clm_bundle_apply hw
  have hterm1 := (mextDerivₗ I 1 α).contMDiff.contMDiffOn.continuousAlternatingMap_bundle_apply
    (b := id) (v := ![fun z ↦ e.symm z u, fun z ↦ φ z (e.symm z w)]) fun i ↦ by
      fin_cases i
      exacts [hu, hφw]
  have hαon := α.contMDiff.contMDiffOn (s := e.baseSet)
  have hαu := hαon.continuousAlternatingMap_bundle_apply (b := id)
    (v := ![fun z ↦ e.symm z u]) fun i ↦ by fin_cases i; exact hu
  have hαw := hαon.continuousAlternatingMap_bundle_apply (b := id)
    (v := ![fun z ↦ e.symm z w]) fun i ↦ by fin_cases i; exact hw
  have h1 := (contMDiffWithinAt_totalSpace_iff.mp (hterm1 y hy)).2
  have h2 := (contMDiffWithinAt_totalSpace_iff.mp (hαu y hy)).2
  have h3 := (contMDiffWithinAt_totalSpace_iff.mp (hαw y hy)).2
  have htuple2 (z : M) :
      (fun i ↦ ![fun q ↦ e.symm q u, fun q ↦ φ q (e.symm q w)] i z) =
        ![e.symm z u, φ z (e.symm z w)] := by funext i; fin_cases i <;> rfl
  have htuple1u (z : M) : (fun i ↦ ![fun q ↦ e.symm q u] i z) = ![e.symm z u] := by
    funext i; fin_cases i; rfl
  have htuple1w (z : M) : (fun i ↦ ![fun q ↦ e.symm q w] i z) = ![e.symm z w] := by
    funext i; fin_cases i; rfl
  simp only [htuple2, mextDerivₗ_apply] at h1
  simp only [htuple1u] at h2
  simp only [htuple1w] at h3
  have hsum : ContMDiffWithinAt I 𝓘(ℝ, ℝ) ∞
      (fun z ↦ mextDeriv α.1 z ![e.symm z u, φ z (e.symm z w)] +
        α.1 z ![e.symm z u] * α.1 z ![e.symm z w]) e.baseSet y :=
    (by simpa using h1 : ContMDiffWithinAt I 𝓘(ℝ, ℝ) ∞ _ _ _).add
      ((by simpa using h2 : ContMDiffWithinAt I 𝓘(ℝ, ℝ) ∞ _ _ _).mul
        (by simpa using h3 : ContMDiffWithinAt I 𝓘(ℝ, ℝ) ∞ _ _ _))
  have heq (z : M) (hz : z ∈ e.baseSet) :
      ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
          (fun q ↦ TangentSpace I q →L[ℝ] ℝ) x₀ z x₀ z
          (((hφ.toAlmostContactStructure hα z).associatedMetric
            ((mextDerivₗ I 1 α).bilinFormAt z)).toContinuousBilinearMap) u w =
        mextDeriv α.1 z ![e.symm z u, φ z (e.symm z w)] +
          α.1 z ![e.symm z u] * α.1 z ![e.symm z w] := by
    rw [inCoordinates_apply_eq₂ (E₃ := Trivial M ℝ) hz hz (Set.mem_univ _)]
    simp [Trivial.eq_trivialization M ℝ, SmoothBundleForm.eval₂_apply, e]
  exact hsum.congr heq (heq y hy)

/-- The smooth **Webster Riemannian metric**
`g_{α, φ}(v, w) = dα(v, φ w) + α(v) α(w)` associated to a contact form `α` and a compatible
contact endomorphism `φ`. -/
def websterMetric (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ) :
    ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) where
  inner x := ((hφ.toAlmostContactStructure hα x).associatedMetric
    ((mextDerivₗ I 1 α).bilinFormAt x)).toContinuousBilinearMap
  symm x v w :=
    ((hφ.compatible_toAlmostContactStructure hα x).isSymm_associatedMetric
      (isAlt_bilinFormAt _ x)).eq v w
  pos x u hu :=
    (hφ.compatible_toAlmostContactStructure hα x).associatedMetric_self_pos (v := u) hu
  isVonNBounded := isVonNBounded_websterSublevel hα hφ
  contMDiff := contMDiff_websterBilin hα hφ

/-- Definitional characterization of `websterMetric` via `AlmostContactStructure.associatedMetric`.
-/
theorem websterMetric_def (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ) (x : M) :
    (websterMetric hα hφ).inner x =
      ((hφ.toAlmostContactStructure hα x).associatedMetric
        ((mextDerivₗ I 1 α).bilinFormAt x)).toContinuousBilinearMap := by
  rw [websterMetric]

@[simp, grind =]
theorem websterMetric_inner (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ)
    (x : M) (v w : TangentSpace I x) :
    (websterMetric hα hφ).inner x v w =
      mextDeriv α.1 x ![v, φ x w] + α.1 x ![v] * α.1 x ![w] := by
  simp [websterMetric_def, SmoothBundleForm.eval₂_apply]

@[grind =]
theorem websterMetric_reeb_left (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ)
    (x : M) (v : TangentSpace I x) :
    (websterMetric hα hφ).inner x (α.reebVectorField x) v = α.1 x ![v] := by
  simp [hα.mextDeriv_reebVectorField_left, hα.apply_reebVectorField]

@[grind =]
theorem websterMetric_reeb_right (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ)
    (x : M) (v : TangentSpace I x) :
    (websterMetric hα hφ).inner x v (α.reebVectorField x) = α.1 x ![v] := by
  rw [websterMetric_inner, hφ.φ_reeb, (mextDeriv α.1 x).map_coord_zero 1 (by simp), zero_add,
    hα.apply_reebVectorField, mul_one]

@[grind =]
theorem websterMetric_reeb_self (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ)
    (x : M) :
    (websterMetric hα hφ).inner x (α.reebVectorField x) (α.reebVectorField x) = 1 := by
  rw [websterMetric_reeb_left, hα.apply_reebVectorField]

/-- Orthogonality of the Reeb vector field and `ker α` under the Webster metric. -/
theorem websterMetric_reeb_orth_kerDistribution (hα : α.IsContactForm)
    (hφ : IsCompatibleContactEndo α φ) (x : M) {v : TangentSpace I x}
    (hv : v ∈ α.kerDistribution x) :
    (websterMetric hα hφ).inner x (α.reebVectorField x) v = 0 := by
  rw [websterMetric_reeb_left, mem_kerDistribution.mp hv]

/-- Compatibility identity `g(φ u, φ v) = g(u, v) - α(u) α(v)` for the Webster metric. -/
theorem websterMetric_φ_φ (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ)
    (x : M) (u v : TangentSpace I x) :
    (websterMetric hα hφ).inner x (φ x u) (φ x v) =
      (websterMetric hα hφ).inner x u v - α.1 x ![u] * α.1 x ![v] := by
  simpa [websterMetric_def] using
    (hφ.compatible_toAlmostContactStructure hα x).associatedMetric_φ_φ u v

/-- Fundamental two-form identity `g(u, φ v) = -dα(u, v)` for the Webster metric. -/
theorem websterMetric_φ_right (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ)
    (x : M) (u v : TangentSpace I x) :
    (websterMetric hα hφ).inner x u (φ x v) = -mextDeriv α.1 x ![u, v] := by
  simpa [websterMetric_def, ← mextDeriv_eq_bilinFormAt] using
    (hφ.compatible_toAlmostContactStructure hα x).associatedMetric_φ_right
      (isAlt_bilinFormAt _ x) u v

/-! ### The Webster Manifold `WithMetric (websterMetric hα hφ)` -/

/-- The smooth manifold `M` equipped with the Riemannian bundle instance of `websterMetric hα hφ`.
-/
abbrev WebsterManifold (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ) : Type _ :=
  TauCeti.WithMetric (websterMetric hα hφ)

/-- The contact one-form `α` lifted to `WebsterManifold hα hφ` along `WithMetric.ofWithMetric`. -/
def websterAlpha (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ) :
    SmoothForm I (WebsterManifold hα hφ) ℝ 1 :=
  SmoothForm.mpullback WithMetric.ofWithMetric WithMetric.contMDiff_ofWithMetric α

/-- Definitional unfolding of `websterAlpha`. -/
theorem websterAlpha_def (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ) :
    websterAlpha hα hφ =
      SmoothForm.mpullback WithMetric.ofWithMetric WithMetric.contMDiff_ofWithMetric α := by
  rw [websterAlpha]

@[simp, grind =]
theorem websterAlpha_apply (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ)
    (x : WebsterManifold hα hφ) (v : TangentSpace I x) :
    (websterAlpha hα hφ).1 x ![v] =
      α.1 x.ofWithMetric ![mfderiv I I WithMetric.ofWithMetric x v] := by
  rw [websterAlpha_def, SmoothForm.mpullback_apply]
  congr 1; ext i; fin_cases i; rfl

/-- Pointwise evaluation of `d(websterAlpha)` via `WithMetric.ofWithMetric`. -/
theorem mextDeriv_websterAlpha_apply (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ)
    (x : WebsterManifold hα hφ) (u v : TangentSpace I x) :
    mextDeriv (websterAlpha hα hφ).1 x ![u, v] =
      mextDeriv α.1 x.ofWithMetric
        ![mfderiv I I WithMetric.ofWithMetric x u, mfderiv I I WithMetric.ofWithMetric x v] := by
  have hd := eval₂_mpullback WithMetric.ofWithMetric WithMetric.contMDiff_ofWithMetric
    (mextDerivₗ I 1 α) x u v
  rw [← mextDerivₗ_mpullback, ← websterAlpha_def] at hd
  simpa [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply] using hd

/-- The lifted one-form `websterAlpha hα hφ` is a contact form on `WebsterManifold hα hφ`. -/
theorem isContactForm_websterAlpha (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ) :
    (websterAlpha hα hφ).IsContactForm := by
  rw [websterAlpha_def]
  exact hα.mpullback WithMetric.ofWithMetric WithMetric.contMDiff_ofWithMetric fun x ↦ by
    rw [WithMetric.mfderiv_ofWithMetric]; exact Function.bijective_id

/-- The Reeb vector field of `websterAlpha hα hφ` on `WebsterManifold hα hφ`. -/
def websterReeb (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ) :
    Π x : WebsterManifold hα hφ, TangentSpace I x :=
  (websterAlpha hα hφ).reebVectorField

/-- Definitional unfolding of `websterReeb`. -/
theorem websterReeb_def (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ) :
    websterReeb hα hφ = (websterAlpha hα hφ).reebVectorField := by
  rw [websterReeb]

@[simp, grind =]
theorem reebVectorField_websterAlpha (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ) :
    (websterAlpha hα hφ).reebVectorField = websterReeb hα hφ :=
  (websterReeb_def hα hφ).symm

@[simp, grind =]
theorem mfderiv_ofWithMetric_websterReeb (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ)
    (x : WebsterManifold hα hφ) :
    mfderiv I I WithMetric.ofWithMetric x (websterReeb hα hφ x) =
      α.reebVectorField x.ofWithMetric := by
  rw [websterReeb_def, websterAlpha_def]
  exact hα.mfderiv_reebVectorField_mpullback WithMetric.ofWithMetric
    WithMetric.contMDiff_ofWithMetric
    (fun y ↦ by rw [WithMetric.mfderiv_ofWithMetric]; exact Function.bijective_id) x

/-- Smoothness of the lifted Reeb vector field `websterReeb hα hφ`. -/
theorem contMDiff_websterReeb (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ) :
    ContMDiff I I.tangent ∞ (T% (websterReeb hα hφ)) := by
  rw [websterReeb_def]
  exact (isContactForm_websterAlpha hα hφ).contMDiff_reebVectorField

/-- Complementary splitting `T_x M = ker(websterAlpha_x) ⊕ ℝ • websterReeb(x)`. -/
theorem isCompl_kerDistribution_span_websterReeb (hα : α.IsContactForm)
    (hφ : IsCompatibleContactEndo α φ) (x : WebsterManifold hα hφ) :
    IsCompl ((websterAlpha hα hφ).kerDistribution x) (ℝ ∙ websterReeb hα hφ x) := by
  rw [websterReeb_def]
  exact (isContactForm_websterAlpha hα hφ).isCompl_kerDistribution_span_reebVectorField x

@[simp, grind =]
theorem inner_websterReeb_left (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ)
    (x : WebsterManifold hα hφ) (v : TangentSpace I x) :
    inner ℝ (websterReeb hα hφ x) v = (websterAlpha hα hφ).1 x ![v] := by
  rw [WithMetric.inner_def, mfderiv_ofWithMetric_websterReeb, websterMetric_reeb_left,
    websterAlpha_apply]

@[simp, grind =]
theorem inner_websterReeb_right (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ)
    (x : WebsterManifold hα hφ) (v : TangentSpace I x) :
    inner ℝ v (websterReeb hα hφ x) = (websterAlpha hα hφ).1 x ![v] := by
  rw [real_inner_comm, inner_websterReeb_left]

/-- Orthogonal splitting: `websterReeb` is orthogonal to `(websterAlpha hα hφ).kerDistribution`. -/
theorem inner_websterReeb_of_mem_kerDistribution (hα : α.IsContactForm)
    (hφ : IsCompatibleContactEndo α φ) {x : WebsterManifold hα hφ} {v : TangentSpace I x}
    (hv : v ∈ (websterAlpha hα hφ).kerDistribution x) :
    inner ℝ (websterReeb hα hφ x) v = 0 := by
  rw [inner_websterReeb_left, mem_kerDistribution.mp hv]

/-- The lifted Reeb vector field `websterReeb` has unit Riemannian norm everywhere. -/
@[simp, grind =]
theorem norm_websterReeb (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ)
    (x : WebsterManifold hα hφ) :
    ‖websterReeb hα hφ x‖ = 1 := by
  have hsq : ‖websterReeb hα hφ x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_websterReeb_left, ← reebVectorField_websterAlpha,
      (isContactForm_websterAlpha hα hφ).apply_reebVectorField]
  nlinarith [norm_nonneg (websterReeb hα hφ x)]

/-- The lifted compatible endomorphism on `WebsterManifold hα hφ`. -/
def websterEndo (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ)
    (x : WebsterManifold hα hφ) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  (mfderiv I I (WithMetric.toWithMetric (websterMetric hα hφ)) x.ofWithMetric).comp
    ((φ x.ofWithMetric).comp (mfderiv I I WithMetric.ofWithMetric x))

/-- Definitional unfolding of `websterEndo`. -/
theorem websterEndo_def (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ)
    (x : WebsterManifold hα hφ) :
    websterEndo hα hφ x =
      (mfderiv I I (WithMetric.toWithMetric (websterMetric hα hφ)) x.ofWithMetric).comp
        ((φ x.ofWithMetric).comp (mfderiv I I WithMetric.ofWithMetric x)) := by
  rw [websterEndo]

@[simp, grind =]
theorem mfderiv_ofWithMetric_websterEndo (hα : α.IsContactForm) (hφ : IsCompatibleContactEndo α φ)
    (x : WebsterManifold hα hφ) (v : TangentSpace I x) :
    mfderiv I I WithMetric.ofWithMetric x (websterEndo hα hφ x v) =
      φ x.ofWithMetric (mfderiv I I WithMetric.ofWithMetric x v) := by
  rw [websterEndo_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]

end FiniteDim

end CompatibleEndo

end ContactGeometry
