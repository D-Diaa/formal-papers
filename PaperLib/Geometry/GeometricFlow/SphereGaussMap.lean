module

public import PaperLib.Geometry.SpaceForm.Quermassintegral.Defs
public import PaperLib.Geometry.SpaceForm.Quermassintegral.SphereGnomonicDuality
public import TauCeti.Analysis.InnerProductSpace.NormDet

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity
import PaperLib.Geometry.GeometricFlow.SphereChartArea
import TauCeti.Geometry.Sphere.Connected

/-!
# Spherical Gauss Map, Pushforward Hausdorff Measure, and Integral Change of Variables

Global differential-geometric and geometric-measure-theoretic infrastructure (under standard Lean
axioms) for the outward unit normal Gauss map of smooth strictly convex domains in
$\mathbb{S}^{n+1} \subset \mathbb{R}^{n+2}$:

* The spherical Gauss map `PaperLib.SpaceForm.sphereGaussMap`, tubular frontier neighborhoods
  (`PaperLib.SpaceForm.exists_sphereChart_tubular_frontier`), continuity on `frontier K`
  (`PaperLib.SpaceForm.continuousOn_sphereGaussMap_of_smooth`), and bijectivity onto
  `frontier (sphereDual K)` (`PaperLib.SpaceForm.bijOn_sphereGaussMap_of_dual`).
* Pushforward of the $n$-dimensional Hausdorff measure on `frontier K` weighted by the
  Gauss--Kronecker curvature density `∏ i, κ_i(p)` to `frontier (sphereDual K)`
  (`PaperLib.SpaceForm.map_withDensity_sphereFrontier_eq_dual`) and the global Bochner integral
  change of variables (`PaperLib.SpaceForm.setIntegral_frontier_sphereDual_eq`).
* Strict supporting-hyperplane negativity on `frontier K`
  (`PaperLib.SpaceForm.exists_frontier_inner_lt_zero`) and interior/complement setwise continuity
  of the polar dual family (`PaperLib.SpaceForm.sphereDual_nhdsWithin_mem_and_notMem`).

## Main definitions

* `PaperLib.SpaceForm.sphereGaussMap`: outward unit normal Gauss map on `SphereAmbient n`.

## Main results

* `PaperLib.SpaceForm.exists_sphereChart_tubular_frontier`: tubular frontier coordinates around a
  smooth spherical boundary chart.
* `PaperLib.SpaceForm.continuousOn_sphereGaussMap_of_smooth`: continuity of `sphereGaussMap K` on
  `frontier K`.
* `PaperLib.SpaceForm.bijOn_sphereGaussMap_of_dual`: bijectivity of `sphereGaussMap K` from
  `frontier K` onto `frontier (sphereDual K)`.
* `PaperLib.SpaceForm.map_withDensity_sphereFrontier_eq_dual`: pushforward measure identity with
  Gauss--Kronecker Jacobian density.
* `PaperLib.SpaceForm.setIntegral_frontier_sphereDual_eq`: global Bochner integral change of
  variables between `frontier (sphereDual K)` and `frontier K`.
* `PaperLib.SpaceForm.exists_frontier_inner_lt_zero`: existence of a boundary point strictly on
  the negative side of a supporting tangent hyperplane.
* `PaperLib.SpaceForm.sphereDual_nhdsWithin_mem_and_notMem`: interior and complement setwise
  continuity of the spherical polar dual family.
* `PaperLib.SpaceForm.exists_contDiffAt_sign_extension`: smooth extension of a locally constant
  sign function on a subset of $\mathbb{R}$.

## References

* C. Gerhardt, *Curvature Problems*, International Press, Somerville, MA, 2006, Ch. 9.
* H. Federer, *Geometric Measure Theory*, Springer-Verlag, Berlin, 1996, §3.2.
* R. Schneider, *Convex Bodies: The Brunn--Minkowski Theory*, 2nd ed., Cambridge, 2014.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Module Set SpaceForm TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.SpaceForm

/-! ### 0. Private Curve, Measurability, Frame, and Symmetric-Function Helpers -/

private lemma norm_cos_sin_unit {n : ℕ} {a b : EuclideanSpace ℝ (Fin (n + 2))}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) (t : ℝ) :
    ‖Real.cos t • a + Real.sin t • b‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [one_pow, @norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      hab, mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul,
      ha, hb, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq t)

private lemma continuous_sphereArc {n : ℕ} {a b : EuclideanSpace ℝ (Fin (n + 2))}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) :
    Continuous (fun s : ℝ ↦
      (⟨⟨Real.cos s • a + Real.sin s • b,
        mem_sphere_zero_iff_norm.mpr (norm_cos_sin_unit ha hb hab s)⟩⟩ : SphereAmbient n)) := by
  have hv : Continuous (fun s : ℝ ↦ Real.cos s • a + Real.sin s • b) := by fun_prop
  refine ((SphereSpace.toSphereHomeomorph (n + 1) 1).symm.continuous.comp
    (hv.subtype_mk fun s ↦ mem_sphere_zero_iff_norm.mpr (norm_cos_sin_unit ha hb hab s))).congr
    fun _ ↦ by simp [SphereSpace.toSphereHomeomorph_symm_apply]

private lemma measurable_of_continuousOn_closed {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {S : Set X} (hS : IsClosed S) {f : X → Y} {c : Y} (hf : ContinuousOn f S)
    (hoff : ∀ x ∉ S, f x = c) : Measurable f := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  rw [show f ⁻¹' U = (S ∩ f ⁻¹' U) ∪ (Sᶜ ∩ f ⁻¹' U) by
    ext x; by_cases hx : x ∈ S <;> simp [hx]]
  refine MeasurableSet.union ?_ ?_
  · have hopen := (continuousOn_iff_continuous_domRestrict.mp hf).isOpen_preimage U hU
    rw [show S ∩ f ⁻¹' U = ((↑) : S → X) '' (S.domRestrict f ⁻¹' U) by
      ext x; exact ⟨fun ⟨hxS, hxf⟩ ↦ ⟨⟨x, hxS⟩, hxf, rfl⟩,
        fun ⟨⟨a, haS⟩, haf, hax⟩ ↦ hax ▸ ⟨haS, haf⟩⟩]
    exact (MeasurableEmbedding.subtype_coe hS.measurableSet).measurableSet_image.mpr
      hopen.measurableSet
  · rw [show Sᶜ ∩ f ⁻¹' U = if c ∈ U then Sᶜ else ∅ by
      ext x; split_ifs with hc
      · exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, by change f x ∈ U; rw [hoff x hx]; exact hc⟩⟩
      · exact ⟨fun ⟨hx, hxf⟩ ↦ by change f x ∈ U at hxf; rw [hoff x hx] at hxf; exact hc hxf,
          False.elim⟩]
    split_ifs; exacts [hS.measurableSet.compl, MeasurableSet.empty]


/-- Orthonormal frame decomposition in `ℝ^{n+2}` along a pair of orthogonal unit vectors `a, b`
and an orthogonal linear isometry `F : ℝ^n →L[ℝ] ℝ^{n+2}`. -/
theorem sphereFrame_decomp {n : ℕ} {a b : EuclideanSpace ℝ (Fin (n + 2))}
    {F : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2))}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0)
    (hFa : ∀ v, ⟪F v, a⟫ = 0) (hFb : ∀ v, ⟪F v, b⟫ = 0)
    (hIso : ∀ v w, ⟪F v, F w⟫ = ⟪v, w⟫) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    x = ⟪a, x⟫ • a + ⟪b, x⟫ • b +
      ∑ j : Fin n, ⟪F (EuclideanSpace.single j 1), x⟫ • F (EuclideanSpace.single j 1) := by
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ EuclideanSpace.single j 1
  let vec : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 2)) :=
    Fin.cases a (Fin.cases b (fun j : Fin n ↦ F (e j)))
  have horth : Orthonormal ℝ vec := by
    rw [orthonormal_iff_ite]; intro i k
    refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun j ↦ ?_) i') i <;>
      refine Fin.cases ?_ (fun k' ↦ Fin.cases ?_ (fun l ↦ ?_) k') k <;>
      simp only [vec, Fin.cases_zero, Fin.cases_succ, ↓reduceIte]
    · rw [real_inner_self_eq_norm_sq, ha, one_pow]
    · rw [hab]; simp
    · rw [real_inner_comm, hFa]; simp [Fin.ext_iff]
    · rw [real_inner_comm, hab]; simp
    · rw [real_inner_self_eq_norm_sq, hb, one_pow]
    · rw [real_inner_comm, hFb]; simp [Fin.ext_iff]
    · rw [hFa]; simp [Fin.ext_iff]
    · rw [hFb]; simp [Fin.ext_iff]
    · rw [hIso]; simp [e, EuclideanSpace.inner_single_right, PiLp.single_apply, Fin.ext_iff,
      eq_comm]
  let bas := basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent (by simp)
  let obE := bas.toOrthonormalBasis (by
    convert horth; exact coe_basisOfLinearIndependentOfCardEqFinrank _ _)
  have hob : ∀ m, (obE m : EuclideanSpace ℝ (Fin (n + 2))) = vec m := fun m ↦ by
    simp [obE, bas, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hexp := obE.sum_repr x; rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hexp
  simp only [obE.repr_apply_apply, hob] at hexp
  change ⟪a, x⟫ • a + (⟪b, x⟫ • b + ∑ j : Fin n, ⟪F (e j), x⟫ • F (e j)) = x at hexp
  rw [← add_assoc] at hexp; exact hexp.symm

/-- Continuity of the Gram-determinant volume factor `normDet` on continuous linear maps
`ℝ^n →L[ℝ] ℝ^{n+2}`. -/
theorem continuous_linearMap_normDet {n : ℕ} :
    Continuous (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) ↦
      (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 2))).normDet) := by
  let V := EuclideanSpace ℝ (Fin n); let E := EuclideanSpace ℝ (Fin (n + 2))
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hsq_eq : ∀ L : V →L[ℝ] E, ((L : V →ₗ[ℝ] E).normDet) =
      Real.sqrt (Matrix.det (Matrix.of fun i j : Fin n ↦ ⟪L (b j), L (b i)⟫)) := fun L ↦ by
    have h1 := LinearMap.normDet_sq (L : V →ₗ[ℝ] E); rw [RCLike.ofReal_real_eq_id, id_eq] at h1
    rw [← LinearMap.det_toMatrix b.toBasis, show LinearMap.toMatrix b.toBasis b.toBasis
        (LinearMap.adjoint (L : V →ₗ[ℝ] E) ∘ₗ (L : V →ₗ[ℝ] E)) =
        Matrix.of (fun i j : Fin n ↦ ⟪L (b j), L (b i)⟫) from Matrix.ext fun i j ↦ by
      rw [LinearMap.toMatrix_apply, Matrix.of_apply, show b.toBasis.repr
          ((LinearMap.adjoint (L : V →ₗ[ℝ] E) ∘ₗ (L : V →ₗ[ℝ] E)) (b.toBasis j)) i =
          ⟪b i, (LinearMap.adjoint (L : V →ₗ[ℝ] E)) (L (b j))⟫ by
        simpa [LinearMap.comp_apply] using
          b.repr_apply_apply ((LinearMap.adjoint (L : V →ₗ[ℝ] E)) (L (b j))) i,
        LinearMap.adjoint_inner_right, real_inner_comm]; rfl] at h1
    rw [← h1, Real.sqrt_sq (LinearMap.normDet_nonneg _)]
  simp_rw [hsq_eq]
  exact Real.continuous_sqrt.comp (Continuous.matrix_det (continuous_pi fun _ ↦
    continuous_pi fun _ ↦ (Continuous.clm_apply continuous_id continuous_const).inner
      (Continuous.clm_apply continuous_id continuous_const)))

/-- A continuous linear map `L : ℝ^n →L[ℝ] ℝ^{n+2}` with strictly positive `normDet` is
injective. -/
theorem injective_of_normDet_pos {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2))}
    (hpos : 0 < (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 2))).normDet) :
    Injective L := by
  let V := EuclideanSpace ℝ (Fin n); let E := EuclideanSpace ℝ (Fin (n + 2))
  have hdet : LinearMap.det (LinearMap.adjoint (L : V →ₗ[ℝ] E) ∘ₗ (L : V →ₗ[ℝ] E)) ≠ 0 := by
    have hsq := LinearMap.normDet_sq (L : V →ₗ[ℝ] E)
    rw [RCLike.ofReal_real_eq_id, id_eq] at hsq
    rw [← hsq]; exact pow_ne_zero 2 hpos.ne'
  have hinj_comp : Injective (LinearMap.adjoint (L : V →ₗ[ℝ] E) ∘ₗ (L : V →ₗ[ℝ] E)) :=
    ((Module.End.isUnit_iff _).mp ((LinearMap.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hdet))).1
  exact fun u v huv ↦ hinj_comp (by simp [LinearMap.comp_apply, huv])

/-- A linear isometry `L : ℝ^n →L[ℝ] ℝ^{n+2}` has unit volume factor `normDet L = 1`. -/
theorem normDet_of_isometry_eq_one {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2))}
    (hIso : ∀ v w, ⟪L v, L w⟫ = ⟪v, w⟫) :
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 2))).normDet = 1 := by
  let V := EuclideanSpace ℝ (Fin n); let E := EuclideanSpace ℝ (Fin (n + 2))
  have hadj : LinearMap.adjoint (L : V →ₗ[ℝ] E) ∘ₗ (L : V →ₗ[ℝ] E) = LinearMap.id :=
    LinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.id_apply]; exact hIso v w
  refine (sq_eq_sq₀ (LinearMap.normDet_nonneg _) zero_le_one).mp ?_
  have hsq := LinearMap.normDet_sq (L : V →ₗ[ℝ] E)
  rw [RCLike.ofReal_real_eq_id, id_eq, hadj, LinearMap.det_id] at hsq
  simpa using hsq

private lemma not_exists_sphereChart_of_notMem_frontier {n : ℕ} {K : Set (SphereAmbient n)}
    {p : SphereAmbient n} (hp : p ∉ frontier K) :
    ¬ ∃ φ ν, IsSphereBoundaryChart K p φ ν := by
  rintro ⟨φ, ν, r, hr, δ, hδ, _, _, _, hφ0, _, _, hprop, _, _, hmem⟩
  have hpr0 := hprop 0 (Metric.mem_ball_self hr)
  have hpK : p ∈ K := (hmem 0 (Metric.mem_ball_self hr) 0 ⟨neg_lt_zero.mpr hδ, hδ⟩ p
    (by simp [hφ0])).2.mpr le_rfl
  refine hp ⟨subset_closure hpK, fun hp_int ↦ ?_⟩
  let γ : ℝ → SphereAmbient n := fun s ↦ ⟨⟨Real.cos s • φ 0 + Real.sin s • ν 0,
    mem_sphere_zero_iff_norm.mpr (norm_cos_sin_unit hpr0.1 hpr0.2.1 hpr0.2.2.1 s)⟩⟩
  have hγ0 : γ 0 = p := SphereSpace.ext (Subtype.ext (by simp [γ, hφ0]))
  have hγ_cont : Continuous γ := continuous_sphereArc hpr0.1 hpr0.2.1 hpr0.2.2.1
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ K := nhdsWithin_le_nhds
    (hγ_cont.continuousAt.eventually (hγ0.symm ▸ mem_interior_iff_mem_nhds.mp hp_int))
  obtain ⟨s, ⟨hγK, hs_lt⟩, hs_pos⟩ :=
    ((h1.and (Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) fun _ h ↦ h.2)).and
      self_mem_nhdsWithin).exists
  exact not_le_of_gt hs_pos ((hmem 0 (Metric.mem_ball_self hr) s
    ⟨by linarith, hs_lt⟩ (γ s) rfl).2.mp hγK)

/-- Points in the open ball of a spherical boundary chart lie on `frontier K`. -/
theorem sphereChart_frontier_of_mem {n : ℕ} {K : Set (SphereAmbient n)}
    {φ ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))}
    {r δ : ℝ} (hδ : 0 < δ)
    (hprop : ∀ y ∈ Metric.ball 0 r, ‖φ y‖ = 1 ∧ ‖ν y‖ = 1 ∧ ⟪φ y, ν y⟫ = 0 ∧
      ∀ v, ⟪fderiv ℝ φ y v, ν y⟫ = 0)
    (hmem : ∀ y ∈ Metric.ball 0 r, ∀ s ∈ Ioo (-δ) δ, ∀ x : SphereAmbient n,
      (x.val : EuclideanSpace ℝ (Fin (n + 2))) = Real.cos s • φ y + Real.sin s • ν y →
        (x ∈ K ↔ s ≤ 0))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r)
    (q : SphereAmbient n) (hq : (q.val : EuclideanSpace ℝ (Fin (n + 2))) = φ y) :
    q ∈ frontier K := by
  have hpry := hprop y hy
  have hqK : q ∈ K := (hmem y hy 0 ⟨neg_lt_zero.mpr hδ, hδ⟩ q (by simp [hq])).mpr le_rfl
  refine ⟨subset_closure hqK, fun hq_int ↦ ?_⟩
  let γ : ℝ → SphereAmbient n := fun s ↦ ⟨⟨Real.cos s • φ y + Real.sin s • ν y,
    mem_sphere_zero_iff_norm.mpr (norm_cos_sin_unit hpry.1 hpry.2.1 hpry.2.2.1 s)⟩⟩
  have hγ_cont : Continuous γ := continuous_sphereArc hpry.1 hpry.2.1 hpry.2.2.1
  have hγ0 : γ 0 = q := SphereSpace.ext (Subtype.ext (by simp [γ, hq]))
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ K := nhdsWithin_le_nhds
    (hγ_cont.continuousAt.eventually (hγ0.symm ▸ mem_interior_iff_mem_nhds.mp hq_int))
  obtain ⟨s, ⟨hγK, hs_lt⟩, hs_pos⟩ :=
    ((h1.and (Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) fun _ h ↦ h.2)).and
      self_mem_nhdsWithin).exists
  exact not_le_of_gt hs_pos ((hmem y hy s ⟨by linarith, hs_lt⟩ (γ s) rfl).mp hγK)

/-- The Fréchet derivative of a locally unit-norm map `f : ℝ^n → ℝ^{n+2}` at `y` is orthogonal to
`f y`. -/
theorem inner_self_fderiv_eq_zero_of_const_norm_nhds {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))} {y : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f y) (hnorm : ∀ᶠ z in 𝓝 y, ‖f z‖ = 1)
    (v : EuclideanSpace ℝ (Fin n)) : ⟪fderiv ℝ f y v, f y⟫ = 0 := by
  have h0 : fderiv ℝ (fun z ↦ ‖f z‖ ^ 2) y = 0 := by
    have hev : (fun z ↦ ‖f z‖ ^ 2) =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
      hnorm.mono fun z hz ↦ by dsimp only; rw [hz, one_pow]
    rw [hev.fderiv_eq]; simp
  have hv := congrArg (fun F : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ F v)
    (h0.symm.trans hf.hasFDerivAt.norm_sq.fderiv)
  simp only [zero_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat] at hv; rw [real_inner_comm] at hv; linarith


/-! ### 2. Spherical Gauss Map, Pushforward Measure, and Bochner Change of Variables -/

/-- Outward unit normal Gauss map `sphereGaussMap K : SphereAmbient n → SphereAmbient n`,
returning the unit vector `sphereUnitNormal K p` when it has unit norm and `SphereSpace.northPole`
otherwise. -/
def sphereGaussMap {n : ℕ} (K : Set (SphereAmbient n)) (p : SphereAmbient n) : SphereAmbient n :=
  if h : ‖sphereUnitNormal K p‖ = 1 then
    ⟨⟨sphereUnitNormal K p, mem_sphere_zero_iff_norm.mpr h⟩⟩
  else SphereSpace.northPole

/-- On any point admitting a smooth spherical boundary chart, `sphereGaussMap K p` agrees with
`sphereUnitNormal K p`. -/
theorem coe_sphereGaussMap_of_chart {n : ℕ} {K : Set (SphereAmbient n)} {p : SphereAmbient n}
    (hc : ∃ φ ν, IsSphereBoundaryChart K p φ ν) :
    ((sphereGaussMap K p).val : EuclideanSpace ℝ (Fin (n + 2))) = sphereUnitNormal K p := by
  rcases hc with ⟨φ, ν, hc'⟩
  have hnorm : ‖sphereUnitNormal K p‖ = 1 := by
    rw [sphereUnitNormal_eq_of_isSphereBoundaryChart hc']
    rcases hc' with ⟨r, hr, _, _, _, _, _, _, _, _, hprop, _, _, _⟩
    exact (hprop 0 (Metric.mem_ball_self hr)).2.1
  simp [sphereGaussMap, hnorm]

private lemma sphereGaussMap_eq_northPole_of_notMem {n : ℕ} {K : Set (SphereAmbient n)}
    {p : SphereAmbient n} (hp : p ∉ frontier K) :
    sphereGaussMap K p = SphereSpace.northPole := by
  classical
  have hν0 : sphereUnitNormal K p = 0 := by
    change (if h : ∃ φ ν, IsSphereBoundaryChart K p φ ν then h.choose_spec.choose 0 else 0) = 0
    exact dite_eq_right (not_exists_sphereChart_of_notMem_frontier hp)
  simp [sphereGaussMap, hν0]

/-- Tubular neighborhood coordinates around a smooth spherical boundary chart, characterizing
`frontier K` locally by vanishing signed normal distance. -/
theorem exists_sphereChart_tubular_frontier {n : ℕ} {K : Set (SphereAmbient n)}
    {p : SphereAmbient n} {φ ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))}
    (hc : IsSphereBoundaryChart K p φ ν) :
    ∃ (r δ : ℝ) (Ψ : EuclideanSpace ℝ (Fin (n + 2)) →
        (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ),
      0 < r ∧ 0 < δ ∧ φ 0 = (p.val : EuclideanSpace ℝ (Fin (n + 2))) ∧
      ContDiffOn ℝ ⊤ φ (Metric.ball 0 r) ∧ ContDiffOn ℝ ⊤ ν (Metric.ball 0 r) ∧
      (∀ v w, ⟪fderiv ℝ φ 0 v, fderiv ℝ φ 0 w⟫ = ⟪v, w⟫) ∧
      (∀ y ∈ Metric.ball 0 r, ‖φ y‖ = 1 ∧ ‖ν y‖ = 1 ∧ ⟪φ y, ν y⟫ = 0 ∧
        ∀ v, ⟪fderiv ℝ φ y v, ν y⟫ = 0) ∧
      (∀ y ∈ Metric.ball 0 r, ∀ s ∈ Ioo (-δ) δ, ∀ x : SphereAmbient n,
        (x.val : EuclideanSpace ℝ (Fin (n + 2))) = Real.cos s • φ y + Real.sin s • ν y →
          (x ∈ K ↔ s ≤ 0)) ∧
      InjOn φ (Metric.ball 0 r) ∧
      ContDiffAt ℝ ⊤ Ψ (p.val : EuclideanSpace ℝ (Fin (n + 2))) ∧
      Ψ (p.val : EuclideanSpace ℝ (Fin (n + 2))) = ((0, 0), 1) ∧
      ∀ᶠ x in 𝓝 p, x ∈ frontier K →
        (Ψ x.val).1.1 ∈ Metric.ball 0 r ∧ (Ψ x.val).1.2 = 0 ∧
          (x.val : EuclideanSpace ℝ (Fin (n + 2))) = φ (Ψ x.val).1.1 := by
  let V := EuclideanSpace ℝ (Fin n); let E := EuclideanSpace ℝ (Fin (n + 2))
  obtain ⟨Ψ, hΨ_cd, hΨ0, hΨ_right, _, _⟩ := exists_localInverse_sphereChart hc
  rcases hc with ⟨r, hr, δ, hδ, U, _, _, hφ0, hφd, hνd, hprop, hIso, huniq, hmem⟩
  have hφ_inj : InjOn φ (Metric.ball 0 r) := fun y₁ hy₁ y₂ hy₂ h ↦ by
    set q₁ : SphereAmbient n := ⟨⟨φ y₁, mem_sphere_zero_iff_norm.mpr (hprop y₁ hy₁).1⟩⟩
    have hq₁U := (hmem y₁ hy₁ 0 ⟨neg_lt_zero.mpr hδ, hδ⟩ q₁ (by simp [q₁])).1
    obtain ⟨_, _, hqu⟩ := huniq q₁ hq₁U
    exact congrArg Prod.fst <|
      (hqu (y₁, 0) ⟨⟨hy₁, neg_lt_zero.mpr hδ, hδ⟩, by simp [q₁]⟩).trans
        (hqu (y₂, 0) ⟨⟨hy₂, neg_lt_zero.mpr hδ, hδ⟩, by simp [q₁, h]⟩).symm
  have hΨ_cd' : ContDiffAt ℝ ⊤ Ψ (p.val : E) := hφ0 ▸ hΨ_cd
  have hΨ0' : Ψ (p.val : E) = ((0, 0), 1) := hφ0 ▸ hΨ0
  have hΨ_in : ∀ᶠ x in 𝓝 p,
      (Ψ x.val).1.1 ∈ Metric.ball (0 : V) r ∧ (Ψ x.val).1.2 ∈ Ioo (-δ) δ ∧ 0 < (Ψ x.val).2 := by
    have ha0 : Ψ (p.val : E) ∈ (Metric.ball (0 : V) r ×ˢ Ioo (-δ) δ) ×ˢ Ioi (0 : ℝ) := by
      rw [hΨ0']; exact ⟨⟨Metric.mem_ball_self hr, neg_lt_zero.mpr hδ, hδ⟩, zero_lt_one⟩
    have hpre : ∀ᶠ x in 𝓝 p,
        Ψ x.val ∈ (Metric.ball (0 : V) r ×ˢ Ioo (-δ) δ) ×ˢ Ioi (0 : ℝ) :=
      (ContinuousAt.comp (g := Ψ) (f := fun x : SphereAmbient n ↦ (x.val : E))
        hΨ_cd'.continuousAt (continuous_sphereSpace_val (n + 1) 1).continuousAt).preimage_mem_nhds
        (((isOpen_ball.prod isOpen_Ioo).prod isOpen_Ioi).mem_nhds ha0)
    exact hpre.mono fun _ h ↦ ⟨h.1.1, h.1.2, h.2⟩
  have hright_x : ∀ᶠ x in 𝓝 p,
      (Ψ x.val).2 • (Real.cos (Ψ x.val).1.2 • φ (Ψ x.val).1.1 +
        Real.sin (Ψ x.val).1.2 • ν (Ψ x.val).1.1) = (x.val : E) :=
    (continuous_sphereSpace_val (n + 1) 1).continuousAt.eventually (hφ0 ▸ hΨ_right)
  have hΨ_cd_ev : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ⊤ Ψ (x.val : E) :=
    (continuous_sphereSpace_val (n + 1) 1).continuousAt.eventually (hΨ_cd'.eventually (by simp))
  obtain ⟨O, hO_sub, hO_open, hpO⟩ :=
    _root_.eventually_nhds_iff.mp (hΨ_in.and (hright_x.and hΨ_cd_ev))
  have hO_mem : ∀ w ∈ O, w ∈ K ↔ (Ψ w.val).1.2 ≤ 0 := fun w hw ↦ by
    obtain ⟨⟨hy, hs, hτ⟩, hΦΨ, _⟩ := hO_sub w hw
    have hpry := hprop (Ψ w.val).1.1 hy
    have hτ1 : (Ψ w.val).2 = 1 := by
      have h := congrArg norm hΦΨ
      rw [w.norm_val, norm_smul, Real.norm_of_nonneg hτ.le,
        norm_cos_sin_unit hpry.1 hpry.2.1 hpry.2.2.1 (Ψ w.val).1.2, mul_one] at h; exact h
    have hw_eq : (w.val : E) = Real.cos (Ψ w.val).1.2 • φ (Ψ w.val).1.1 +
        Real.sin (Ψ w.val).1.2 • ν (Ψ w.val).1.1 := by rw [hτ1, one_smul] at hΦΨ; exact hΦΨ.symm
    exact (hmem _ hy _ hs w hw_eq).2
  refine ⟨r, δ, Ψ, hr, hδ, hφ0, hφd, hνd, hIso, hprop, fun y hy s hs x hx ↦ (hmem y hy s hs x hx).2,
    hφ_inj, hΨ_cd', hΨ0', Filter.eventually_of_mem (hO_open.mem_nhds hpO) fun x hxO hxfr ↦ ?_⟩
  obtain ⟨⟨hy, _, hτ⟩, hΦΨ, hcd⟩ := hO_sub x hxO
  have hs_cont : ContinuousAt (fun w : SphereAmbient n ↦ (Ψ w.val).1.2) x :=
    (continuousAt_snd.comp continuousAt_fst).comp
      (ContinuousAt.comp (g := Ψ) (f := fun w : SphereAmbient n ↦ (w.val : E))
        hcd.continuousAt (continuous_sphereSpace_val (n + 1) 1).continuousAt)
  have hs_le : (Ψ x.val).1.2 ≤ 0 := by
    by_contra hpos; push Not at hpos
    have hev : ∀ᶠ w in 𝓝 x, w ∉ K := by
      filter_upwards [hO_open.mem_nhds hxO, hs_cont.eventually (Ioi_mem_nhds hpos)] with w hwO hwpos
      exact fun hwK ↦ not_le_of_gt hwpos ((hO_mem w hwO).mp hwK)
    exact (mem_closure_iff_frequently.mp hxfr.1) hev
  have hs_ge : 0 ≤ (Ψ x.val).1.2 := by
    by_contra hneg; push Not at hneg
    have hev : ∀ᶠ w in 𝓝 x, w ∈ K := by
      filter_upwards [hO_open.mem_nhds hxO, hs_cont.eventually (Iio_mem_nhds hneg)] with w hwO hwneg
      exact (hO_mem w hwO).mpr hwneg.le
    exact hxfr.2 (mem_interior_iff_mem_nhds.mpr hev)
  have hs0 : (Ψ x.val).1.2 = 0 := le_antisymm hs_le hs_ge
  have hpry := hprop (Ψ x.val).1.1 hy
  have hτ1 : (Ψ x.val).2 = 1 := by
    have h := congrArg norm hΦΨ
    rw [x.norm_val, norm_smul, Real.norm_of_nonneg hτ.le,
      norm_cos_sin_unit hpry.1 hpry.2.1 hpry.2.2.1 (Ψ x.val).1.2, mul_one] at h; exact h
  rw [hτ1, one_smul, hs0, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] at hΦΨ
  exact ⟨hy, hs0, hΦΨ.symm⟩

/-- Continuity of the spherical Gauss map `sphereGaussMap K` on `frontier K` for any smooth
bounded spherical domain `K ⊂ 𝕊^{n+1}`. -/
theorem continuousOn_sphereGaussMap_of_smooth {n : ℕ} {K : Set (SphereAmbient n)}
    (hK : IsSmoothSphereDomain K) : ContinuousOn (sphereGaussMap K) (frontier K) := by
  let V := EuclideanSpace ℝ (Fin n); let E := EuclideanSpace ℝ (Fin (n + 2))
  intro p hp; obtain ⟨φ, ν, hc⟩ := hK.2.2 p hp
  obtain ⟨r, δ, Ψ, hr, hδ, _, hφd, hνd, hIso, hprop, hmem, _, hΨ_cd, hΨ_p, hΨ_fr⟩ :=
    exists_sphereChart_tubular_frontier hc
  let yx : SphereAmbient n → V := fun x ↦ (Ψ x.val).1.1
  have hyx_cont : ContinuousAt yx p := (continuousAt_fst.comp continuousAt_fst).comp
    (ContinuousAt.comp (g := Ψ) (f := fun x : SphereAmbient n ↦ (x.val : E))
      hΨ_cd.continuousAt (continuous_sphereSpace_val (n + 1) 1).continuousAt)
  have hyx_p : yx p = 0 := by simp [yx, hΨ_p]
  have hnd_ev : ∀ᶠ z in 𝓝 (0 : V), 0 < ((fderiv ℝ φ z : V →ₗ[ℝ] E).normDet) :=
    (continuous_linearMap_normDet.continuousAt.comp
      (((hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).fderiv_right
        (by simp : (1 : WithTop ℕ∞) + 1 ≤ ⊤)).continuousAt)).eventually
      (by dsimp only [Function.comp_apply]; rw [normDet_of_isometry_eq_one hIso]
          exact Ioi_mem_nhds zero_lt_one)
  have hloc : (fun x ↦ ((sphereGaussMap K x).val : E)) =ᶠ[𝓝[frontier K] p] fun x ↦ ν (yx x) := by
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards [hΨ_fr, hyx_cont.eventually (by rw [hyx_p]; exact hnd_ev),
      hyx_cont.eventually (by rw [hyx_p]; exact Metric.ball_mem_nhds 0 hr)] with
      x hx_fr hnd_x hyx_ball hx_mem
    obtain ⟨_, _, hxeq⟩ := hx_fr hx_mem
    obtain ⟨_, _, hnorm_eq, _⟩ := isSphereBoundaryChart_shift hδ hφd hνd hprop hmem hyx_ball hxeq
      (injective_of_normDet_pos hnd_x)
    rw [coe_sphereGaussMap_of_chart (hK.2.2 x hx_mem), hnorm_eq]
  have hcont_rhs : ContinuousAt (fun x ↦ ν (yx x)) p :=
    (show ContinuousAt ν (yx p) by
      rw [hyx_p]; exact (hνd.contDiffAt (Metric.ball_mem_nhds 0 hr)).continuousAt).comp hyx_cont
  have hind : Topology.IsInducing (fun x : SphereAmbient n ↦ (x.val : E)) := by
    have heq : (fun x : SphereAmbient n ↦ (x.val : E)) =
        Subtype.val ∘ SphereSpace.toSphereHomeomorph (n + 1) 1 := by
      ext x; simp [SphereSpace.toSphereHomeomorph_apply]
    rw [heq]; exact Topology.IsInducing.subtypeVal.comp
      (SphereSpace.toSphereHomeomorph (n + 1) 1).isInducing
  exact hind.continuousWithinAt_iff.mpr
    (hcont_rhs.continuousWithinAt.congr_of_eventuallyEq hloc (hloc.self_of_nhdsWithin hp))

/-- Bijectivity of `sphereGaussMap K` from `frontier K` onto `frontier (sphereDual K)`. -/
theorem bijOn_sphereGaussMap_of_dual {n : ℕ} {K : Set (SphereAmbient n)} {z : SphereAmbient n}
    (hK : IsSphereStrictConvex K) (hK_conv : IsSphereConvex K)
    (hK_hemi : K ⊆ sphereOpenHemisphere z)
    (hdual_fwd : ∀ p ∈ frontier K, ∃ pStar ∈ frontier (sphereDual K),
      (pStar.val : EuclideanSpace ℝ (Fin (n + 2))) = sphereUnitNormal K p)
    (hdual_bwd : ∀ pStar ∈ frontier (sphereDual K), ∃ p ∈ frontier K,
      (p.val : EuclideanSpace ℝ (Fin (n + 2))) = sphereUnitNormal (sphereDual K) pStar) :
    BijOn (sphereGaussMap K) (frontier K) (frontier (sphereDual K)) := by
  refine ⟨fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ heq ↦ ?_, fun pStar hpStar ↦ ?_⟩
  · obtain ⟨pStar, hpStar, hpeq⟩ := hdual_fwd p hp
    have hEq : sphereGaussMap K p = pStar :=
      SphereSpace.ext (Subtype.ext ((coe_sphereGaussMap_of_chart (hK.1.2.2 p hp)).trans hpeq.symm))
    rwa [hEq]
  · refine injOn_sphereUnitNormal_of_strictConvex hK hK_conv hK_hemi hp₁ hp₂ ?_
    dsimp only; rw [← coe_sphereGaussMap_of_chart (hK.1.2.2 p₁ hp₁),
      ← coe_sphereGaussMap_of_chart (hK.1.2.2 p₂ hp₂), heq]
  · obtain ⟨p, hp, hpeq⟩ := hdual_bwd pStar hpStar
    have hqeq := sphereUnitNormal_dual_eq_of_mem hK hp hpStar hpeq
    exact ⟨p, hp, SphereSpace.ext (Subtype.ext
      ((coe_sphereGaussMap_of_chart (hK.1.2.2 p hp)).trans hqeq.symm))⟩

private lemma measurable_sphereGaussMap_of_smooth {n : ℕ} {K : Set (SphereAmbient n)}
    (hK : IsSmoothSphereDomain K) : Measurable (sphereGaussMap K) :=
  measurable_of_continuousOn_closed isClosed_frontier
    (continuousOn_sphereGaussMap_of_smooth hK) fun _ hp ↦
      sphereGaussMap_eq_northPole_of_notMem hp

private lemma sphereFrontier_local_chart_jac {n : ℕ} {K : Set (SphereAmbient n)}
    {z : SphereAmbient n} (hK : IsSphereStrictConvex K) (hK_conv : IsSphereConvex K)
    (hK_hemi : K ⊆ sphereOpenHemisphere z)
    (hdual_fwd : ∀ p ∈ frontier K, ∃ pStar ∈ frontier (sphereDual K),
      (pStar.val : EuclideanSpace ℝ (Fin (n + 2))) = sphereUnitNormal K p)
    (hdual_bwd : ∀ pStar ∈ frontier (sphereDual K), ∃ p ∈ frontier K,
      (p.val : EuclideanSpace ℝ (Fin (n + 2))) = sphereUnitNormal (sphereDual K) pStar)
    {p : SphereAmbient n} (hp : p ∈ frontier K) :
    let V := EuclideanSpace ℝ (Fin n); let E := EuclideanSpace ℝ (Fin (n + 2))
    let J : SphereAmbient n → ℝ := fun q ↦ ∏ i : Fin n, spherePrincipalCurvatures K q i
    ∃ (r : ℝ) (W : Set (SphereAmbient n)) (φ ν : V → E)
      (φS νS : V → SphereAmbient n) (f_loc : SphereAmbient n → ℝ),
      0 < r ∧ IsOpen W ∧ p ∈ W ∧ W ∩ frontier K ⊆ φS '' Metric.closedBall 0 r ∧
      φS '' Metric.closedBall 0 r ⊆ frontier K ∧ ContinuousOn φS (Metric.closedBall 0 r) ∧
      ContDiffOn ℝ ⊤ φ (Metric.ball 0 (2 * r)) ∧ InjOn φ (Metric.ball 0 (2 * r)) ∧
      (∀ y ∈ Metric.ball 0 (2 * r), ‖φ y‖ = 1 ∧ (φS y).val.val = φ y) ∧
      ContDiffOn ℝ ⊤ ν (Metric.ball 0 (2 * r)) ∧ InjOn ν (Metric.ball 0 (2 * r)) ∧
      (∀ y ∈ Metric.ball 0 (2 * r),
        ‖ν y‖ = 1 ∧ (νS y).val.val = ν y ∧ νS y = sphereGaussMap K (φS y)) ∧
      (∀ y ∈ Metric.ball 0 (2 * r),
        0 < ((fderiv ℝ φ y : V →ₗ[ℝ] E).normDet) ∧
        ((fderiv ℝ ν y : V →ₗ[ℝ] E).normDet) =
          J (φS y) * ((fderiv ℝ φ y : V →ₗ[ℝ] E).normDet)) ∧
      Measurable f_loc ∧ ∀ q ∈ φS '' Metric.closedBall 0 r, f_loc q = J q := by
  classical
  intro V E J; obtain ⟨φ, ν, hc⟩ := hK.1.2.2 p hp
  obtain ⟨r₁, δ₁, Ψ, hr₁, hδ₁, _, hφd₁, hνd₁, hIso₁, hprop₁, hmem₁, hφ_inj₁, hΨ_cd, hΨ_p,
    hΨ_fr⟩ := exists_sphereChart_tubular_frontier hc
  have hnd_pos_ev : ∀ᶠ y in 𝓝 (0 : V), 0 < ((fderiv ℝ φ y : V →ₗ[ℝ] E).normDet) :=
    (continuous_linearMap_normDet.continuousAt.comp
      (((hφd₁.contDiffAt (Metric.ball_mem_nhds 0 hr₁)).fderiv_right
        (by simp : (1 : WithTop ℕ∞) + 1 ≤ ⊤)).continuousAt)).eventually
      (by dsimp only [Function.comp_apply]; rw [normDet_of_isometry_eq_one hIso₁]
          exact Ioi_mem_nhds zero_lt_one)
  obtain ⟨ε, hε, hε_nd⟩ := Metric.eventually_nhds_iff.mp hnd_pos_ev
  let r : ℝ := min (r₁ / 3) (ε / 3)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have h2r_r₁ : 2 * r ≤ r₁ := by have := min_le_left (r₁ / 3) (ε / 3); linarith
  have h2r_ε : 2 * r < ε := by have := min_le_right (r₁ / 3) (ε / 3); linarith
  have hsub₁ : Metric.ball (0 : V) (2 * r) ⊆ Metric.ball 0 r₁ := Metric.ball_subset_ball h2r_r₁
  let φS : V → SphereAmbient n := fun y ↦
    if hy : y ∈ Metric.ball 0 r₁ then ⟨⟨φ y, mem_sphere_zero_iff_norm.mpr (hprop₁ y hy).1⟩⟩
    else SphereSpace.northPole
  have hφS_val : ∀ y ∈ Metric.ball 0 r₁, (φS y).val.val = φ y := fun y hy ↦ by
    dsimp only [φS]; rw [dite_eq_left hy]
  have hφS_fr : ∀ y ∈ Metric.ball 0 r₁, φS y ∈ frontier K := fun y hy ↦
    sphereChart_frontier_of_mem hδ₁ hprop₁ hmem₁ hy (φS y) (hφS_val y hy)
  have hnd_pos : ∀ y ∈ Metric.ball 0 (2 * r), 0 < ((fderiv ℝ φ y : V →ₗ[ℝ] E).normDet) :=
    fun y hy ↦ hε_nd (by rw [dist_zero_right]; exact (mem_ball_zero_iff.mp hy).trans h2r_ε)
  let νS : V → SphereAmbient n := fun y ↦ sphereGaussMap K (φS y)
  have hshift : ∀ y ∈ Metric.ball 0 (2 * r),
      sphereUnitNormal K (φS y) = ν y ∧
      ((fderiv ℝ ν y : V →ₗ[ℝ] E).normDet) =
        J (φS y) * ((fderiv ℝ φ y : V →ₗ[ℝ] E).normDet) := fun y hy ↦ by
    obtain ⟨_, _, hnorm, hjac⟩ := isSphereBoundaryChart_shift hδ₁ hφd₁ hνd₁ hprop₁ hmem₁
      (hsub₁ hy) (hφS_val y (hsub₁ hy)) (injective_of_normDet_pos (hnd_pos y hy))
    exact ⟨hnorm, (hjac (hK.2 (φS y) (hφS_fr y (hsub₁ hy)))).2⟩
  have hνS_val : ∀ y ∈ Metric.ball 0 (2 * r), (νS y).val.val = ν y := fun y hy ↦ by
    dsimp only [νS]
    rw [coe_sphereGaussMap_of_chart (hK.1.2.2 (φS y) (hφS_fr y (hsub₁ hy))), (hshift y hy).1]
  have hbij := bijOn_sphereGaussMap_of_dual hK hK_conv hK_hemi hdual_fwd hdual_bwd
  have hν_inj : InjOn ν (Metric.ball 0 (2 * r)) := fun y₁ hy₁ y₂ hy₂ h ↦ by
    have hp_eq := hbij.injOn (hφS_fr y₁ (hsub₁ hy₁)) (hφS_fr y₂ (hsub₁ hy₂))
      (SphereSpace.ext (Subtype.ext (by
        change (νS y₁).val.val = (νS y₂).val.val; rw [hνS_val y₁ hy₁, hνS_val y₂ hy₂, h])))
    exact hφ_inj₁ (hsub₁ hy₁) (hsub₁ hy₂)
      (by rw [← hφS_val y₁ (hsub₁ hy₁), ← hφS_val y₂ (hsub₁ hy₂), hp_eq])
  have hW_ev : ∀ᶠ x in 𝓝 p, x ∈ frontier K → x ∈ φS '' Metric.closedBall 0 r := by
    have hball_r : ∀ᶠ x in 𝓝 p, (Ψ x.val).1.1 ∈ Metric.ball (0 : V) r :=
      ((continuousAt_fst.comp continuousAt_fst).comp
        (ContinuousAt.comp (g := Ψ) (f := fun x : SphereAmbient n ↦ (x.val : E))
          hΨ_cd.continuousAt (continuous_sphereSpace_val (n + 1) 1).continuousAt)).eventually
        (by dsimp only [Function.comp_apply]; rw [hΨ_p]; exact Metric.ball_mem_nhds 0 hr)
    filter_upwards [hΨ_fr, hball_r] with x hx_fr hx_ball hx_mem
    refine ⟨(Ψ x.val).1.1, Metric.ball_subset_closedBall hx_ball, SphereSpace.ext (Subtype.ext ?_)⟩
    exact (hφS_val _ (hsub₁ (Metric.ball_subset_ball (by linarith) hx_ball))).trans
      (hx_fr hx_mem).2.2.symm
  obtain ⟨B, hB_nhds, hB_sub⟩ := eventually_iff_exists_mem.mp hW_ev
  obtain ⟨W, hW_sub, hW_open, hpW⟩ := _root_.mem_nhds_iff.mp hB_nhds
  have hcb_sub : Metric.closedBall (0 : V) r ⊆ Metric.ball 0 (2 * r) :=
    Metric.closedBall_subset_ball (by linarith)
  have hφS_cont : ContinuousOn φS (Metric.closedBall 0 r) := fun y hy ↦ by
    have hcb_r₁ := hcb_sub.trans hsub₁
    exact ((SphereSpace.toSphereHomeomorph (n + 1) 1).symm.continuous.continuousAt
      |>.comp_continuousWithinAt (tendsto_subtype_rng.mpr
        ((hφd₁.continuousOn.mono hcb_r₁ y hy).congr
          (fun z hz ↦ hφS_val z (hcb_r₁ hz)) (hφS_val y (hcb_r₁ hy))).tendsto)).congr
      (fun _ _ ↦ by simp [SphereSpace.toSphereHomeomorph_symm_apply])
      (by simp [SphereSpace.toSphereHomeomorph_symm_apply])
  have hφS_inj_cb : InjOn φS (Metric.closedBall 0 r) := fun y₁ hy₁ y₂ hy₂ h ↦
    hφ_inj₁ (hsub₁ (hcb_sub hy₁)) (hsub₁ (hcb_sub hy₂))
      (by rw [← hφS_val y₁ (hsub₁ (hcb_sub hy₁)), ← hφS_val y₂ (hsub₁ (hcb_sub hy₂)), h])
  have : CompactSpace (Metric.closedBall (0 : V) r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 r)
  let hHomeo : Metric.closedBall (0 : V) r ≃ₜ (φS '' Metric.closedBall 0 r) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn φS _ hφS_inj_cb)
      ((continuousOn_iff_continuous_domRestrict.mp hφS_cont).codRestrict
        fun y ↦ mem_image_of_mem φS y.2)
  let g_y : V → ℝ := fun y ↦
    ((fderiv ℝ ν y : V →ₗ[ℝ] E).normDet) / ((fderiv ℝ φ y : V →ₗ[ℝ] E).normDet)
  have hg_meas : Measurable g_y :=
    (continuous_linearMap_normDet.measurable.comp (measurable_fderiv ℝ ν)).div
      (continuous_linearMap_normDet.measurable.comp (measurable_fderiv ℝ φ))
  classical
  let invS : SphereAmbient n → V := fun q ↦
    if hq : q ∈ φS '' Metric.closedBall 0 r then (hHomeo.symm ⟨q, hq⟩).1 else 0
  have hinv_meas : Measurable invS :=
    measurable_of_continuousOn_closed
      ((isCompact_closedBall 0 r).image_of_continuousOn hφS_cont).isClosed
      (continuousOn_iff_continuous_domRestrict.mpr
        ((continuous_subtype_val.comp hHomeo.symm.continuous).congr fun q ↦ by
          change (hHomeo.symm q).1 = invS q.1; dsimp only [invS]; rw [dite_eq_left q.2]))
      (fun q hq ↦ dite_eq_right hq)
  refine ⟨r, W, φ, ν, φS, νS, g_y ∘ invS, hr, hW_open, hpW,
    fun x ⟨hxW, hxfr⟩ ↦ hB_sub x (hW_sub hxW) hxfr,
    fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ hφS_fr y (hsub₁ (hcb_sub hy)), hφS_cont,
    hφd₁.mono hsub₁, hφ_inj₁.mono hsub₁,
    fun y hy ↦ ⟨(hprop₁ y (hsub₁ hy)).1, hφS_val y (hsub₁ hy)⟩,
    hνd₁.mono hsub₁, hν_inj,
    fun y hy ↦ ⟨(hprop₁ y (hsub₁ hy)).2.1, hνS_val y hy, rfl⟩,
    fun y hy ↦ ⟨hnd_pos y hy, (hshift y hy).2⟩, hg_meas.comp hinv_meas, fun q hq ↦ ?_⟩
  rcases hq with ⟨y, hy, rfl⟩
  have hinv_eq : invS (φS y) = y := by
    simp only [invS, mem_image_of_mem φS hy, ↓reduceDIte]
    exact congrArg Subtype.val (hHomeo.symm_apply_apply ⟨y, hy⟩)
  change g_y (invS (φS y)) = J (φS y)
  rw [hinv_eq]; dsimp only [g_y]
  rw [(hshift y (hcb_sub hy)).2, mul_div_cancel_right₀ _ (hnd_pos y (hcb_sub hy)).ne']

private lemma map_withDensity_and_measurable_jac_sphere {n : ℕ} {K : Set (SphereAmbient n)}
    {z : SphereAmbient n} (hK : IsSphereStrictConvex K) (hK_conv : IsSphereConvex K)
    (hK_hemi : K ⊆ sphereOpenHemisphere z)
    (hdual_fwd : ∀ p ∈ frontier K, ∃ pStar ∈ frontier (sphereDual K),
      (pStar.val : EuclideanSpace ℝ (Fin (n + 2))) = sphereUnitNormal K p)
    (hdual_bwd : ∀ pStar ∈ frontier (sphereDual K), ∃ p ∈ frontier K,
      (p.val : EuclideanSpace ℝ (Fin (n + 2))) = sphereUnitNormal (sphereDual K) pStar) :
    let J : SphereAmbient n → ℝ := fun p ↦ ∏ i : Fin n, spherePrincipalCurvatures K p i
    Measurable J ∧
      (((μHE[n] : Measure (SphereAmbient n)).restrict (frontier K)).withDensity
        (fun p ↦ ENNReal.ofReal (J p))).map (sphereGaussMap K) =
        (μHE[n] : Measure (SphereAmbient n)).restrict (frontier (sphereDual K)) := by
  classical
  intro J
  have hloc := fun (p : frontier K) ↦
    sphereFrontier_local_chart_jac hK hK_conv hK_hemi hdual_fwd hdual_bwd p.2
  choose r W φ ν φS νS f_loc hr hW_open hpW hW_sub hC_sub hφS_cont hφd hφ_inj hφ_prop hνd hν_inj
    hν_prop hjac hf_meas hf_eq using hloc
  have hfr_cpt : IsCompact (frontier K) := isClosed_frontier.isCompact
  obtain ⟨F, hF_cov⟩ := hfr_cpt.elim_finite_subcover (fun p : frontier K ↦ W p) hW_open
    (fun p hp ↦ mem_iUnion.mpr ⟨⟨p, hp⟩, hpW ⟨p, hp⟩⟩)
  let eF : Fin F.card ≃ F := F.equivFin.symm
  let idx (i : Fin F.card) : frontier K := (eF i).1
  let C (i : Fin F.card) : Set (SphereAmbient n) := φS (idx i) '' Metric.closedBall 0 (r (idx i))
  let E (i : Fin F.card) : Set (SphereAmbient n) := C i \ ⋃ (k : Fin F.card) (_ : k < i), C k
  have hC_meas : ∀ i, MeasurableSet (C i) := fun i ↦
    ((isCompact_closedBall 0 (r (idx i))).image_of_continuousOn
      (hφS_cont (idx i))).isClosed.measurableSet
  have hE_meas : ∀ i, MeasurableSet (E i) := fun i ↦
    (hC_meas i).diff (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hC_meas k)
  have hE_disj : Pairwise (Disjoint on E) := fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hxj.2 (mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)
    · exact hxi.2 (mem_iUnion₂.mpr ⟨j, hgt, hxj.1⟩)
  have hE_union : (⋃ i : Fin F.card, E i) = frontier K := by
    ext x; refine ⟨fun ⟨_, ⟨i, rfl⟩, hx⟩ ↦ hC_sub (idx i) hx.1, fun hx ↦ ?_⟩
    obtain ⟨p, hpF, hxWp⟩ := mem_iUnion₂.mp (hF_cov hx)
    let Sx : Finset (Fin F.card) := Finset.univ.filter fun i ↦ x ∈ C i
    have hSx_ne : Sx.Nonempty := ⟨eF.symm ⟨p, hpF⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa [idx, C] using hW_sub p ⟨hxWp, hx⟩⟩⟩
    refine mem_iUnion.mpr ⟨Sx.min' hSx_ne, (Finset.mem_filter.mp (Finset.min'_mem Sx hSx_ne)).2,
      fun hmem ↦ ?_⟩
    rcases mem_iUnion₂.mp hmem with ⟨k, hlt, hxk⟩
    exact not_le_of_gt hlt (Finset.min'_le Sx k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxk⟩))
  have hJ_meas : Measurable J := by
    let c₀ : ℝ := ∏ _i : Fin n, (0 : ℝ)
    have hJ_eq : J = fun q ↦ if q ∈ frontier K then
        ∑ i : Fin F.card, (E i).indicator (f_loc (idx i)) q else c₀ := by
      ext q; split_ifs with hq
      · rw [← hE_union] at hq; obtain ⟨i, hi⟩ := mem_iUnion.mp hq
        rw [Finset.sum_eq_single i (fun j _ hji ↦ indicator_of_notMem
          (fun hj ↦ Set.disjoint_left.mp (hE_disj hji) hj hi) _)
          (fun hi' ↦ absurd (Finset.mem_univ i) hi'), indicator_of_mem hi, hf_eq (idx i) q hi.1]
      · have hκ0 : spherePrincipalCurvatures K q = 0 :=
          dite_eq_right (not_exists_sphereChart_of_notMem_frontier hq)
        simp only [J, c₀, hκ0, Pi.zero_apply]
    rw [hJ_eq]
    exact Measurable.ite isClosed_frontier.measurableSet
      (Finset.measurable_sum _ fun i _ ↦ (hf_meas (idx i)).indicator (hE_meas i)) measurable_const
  refine ⟨hJ_meas, Measure.ext fun S hS ↦ ?_⟩
  have hg_meas := measurable_sphereGaussMap_of_smooth hK.1
  have hbij := bijOn_sphereGaussMap_of_dual hK hK_conv hK_hemi hdual_fwd hdual_bwd
  rw [Measure.map_apply hg_meas hS, withDensity_apply _ (hS.preimage hg_meas),
    Measure.restrict_restrict (hS.preimage hg_meas), ← hE_union, inter_iUnion,
    lintegral_iUnion (fun i ↦ (hS.preimage hg_meas).inter (hE_meas i))
      (fun i j hij ↦ (hE_disj hij).mono inter_subset_right inter_subset_right),
    Measure.restrict_apply hS]
  have hpiece : ∀ i : Fin F.card,
      ∫⁻ p in sphereGaussMap K ⁻¹' S ∩ E i, ENNReal.ofReal (J p)
          ∂(μHE[n] : Measure (SphereAmbient n)) =
        (μHE[n] : Measure (SphereAmbient n)) (S ∩ sphereGaussMap K '' E i) := by
    intro i; let p := idx i
    let φS_ext : EuclideanSpace ℝ (Fin n) → SphereAmbient n :=
      fun y ↦ if y ∈ Metric.closedBall 0 (r p) then φS p y else p.1
    have hφS_ext_eq : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (r p),
        φS_ext y = φS p y := fun y hy ↦ ite_eq_left_iff.mpr fun h ↦ absurd hy h
    have hφS_meas : Measurable φS_ext :=
      measurable_of_continuousOn_closed isClosed_closedBall
        ((hφS_cont p).congr fun y hy ↦ hφS_ext_eq y hy)
        (fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hy)
    let A : Set (EuclideanSpace ℝ (Fin n)) :=
      Metric.closedBall 0 (r p) ∩ φS_ext ⁻¹' (sphereGaussMap K ⁻¹' S ∩ E i)
    have hA_meas : MeasurableSet A := isClosed_closedBall.measurableSet.inter
      (((hS.preimage hg_meas).inter (hE_meas i)).preimage hφS_meas)
    have hφS_A : φS p '' A = sphereGaussMap K ⁻¹' S ∩ E i := by
      ext q; constructor
      · rintro ⟨y, ⟨hy_cb, hy_in⟩, rfl⟩
        rw [mem_preimage, hφS_ext_eq y hy_cb] at hy_in; exact hy_in
      · intro hq; obtain ⟨y, hy_cb, rfl⟩ := hq.2.1
        refine ⟨y, ⟨hy_cb, ?_⟩, rfl⟩
        rw [mem_preimage, hφS_ext_eq y hy_cb]; exact hq
    have hνS_A : νS p '' A = S ∩ sphereGaussMap K '' E i := by
      ext u; constructor
      · rintro ⟨y, ⟨hy_cb, hy_in⟩, rfl⟩
        rw [mem_preimage, hφS_ext_eq y hy_cb] at hy_in
        rw [(hν_prop p y (Metric.closedBall_subset_ball (by linarith [hr p]) hy_cb)).2.2]
        exact ⟨hy_in.1, φS p y, hy_in.2, rfl⟩
      · rintro ⟨huS, q, hqE, rfl⟩; obtain ⟨y, hy_cb, rfl⟩ := hqE.1
        refine ⟨y, ⟨hy_cb, ?_⟩,
          (hν_prop p y (Metric.closedBall_subset_ball (by linarith [hr p]) hy_cb)).2.2⟩
        rw [mem_preimage, hφS_ext_eq y hy_cb]; exact ⟨huS, hqE⟩
    rw [← hφS_A, lintegral_image_sphereChart (hr p) (by linarith [hr p]) (hφd p) (hφ_inj p)
      (fun y hy ↦ (hφ_prop p y hy).1) hA_meas inter_subset_left (φS p)
      (fun y hy ↦ (hφ_prop p y hy).2) hJ_meas.ennreal_ofReal]
    have hsp := lintegral_image_sphereChart (hr p) (by linarith [hr p]) (hνd p) (hν_inj p)
      (fun y hy ↦ (hν_prop p y hy).1) hA_meas inter_subset_left (νS p)
      (fun y hy ↦ (hν_prop p y hy).2.1) (f := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
    rw [hνS_A, setLIntegral_one] at hsp
    rw [hsp]; refine setLIntegral_congr_fun hA_meas fun y hy ↦ ?_
    obtain ⟨_, hjac_y⟩ := hjac p y (Metric.closedBall_subset_ball (by linarith [hr p]) hy.1)
    have hJ_nn : 0 ≤ J (φS p y) := Finset.prod_nonneg fun j _ ↦
      (hK.2 (φS p y) (hC_sub p (mem_image_of_mem _ hy.1)) j).le
    rw [one_mul, ← ENNReal.ofReal_mul hJ_nn, ← hjac_y]
  simp_rw [hpiece]
  have hS_union :
      (⋃ i : Fin F.card, S ∩ sphereGaussMap K '' E i) = S ∩ frontier (sphereDual K) := by
    rw [← inter_iUnion, ← image_iUnion, hE_union, hbij.image_eq]
  have hS_disj : Pairwise (Disjoint on fun i : Fin F.card ↦ S ∩ sphereGaussMap K '' E i) :=
    fun i j hij ↦ Set.disjoint_left.mpr fun u ⟨_, p₁, hp₁, h1⟩ ⟨_, p₂, hp₂, h2⟩ ↦
      Set.disjoint_left.mp (hE_disj hij) hp₁
        (by rwa [hbij.injOn (hC_sub (idx i) hp₁.1) (hC_sub (idx j) hp₂.1) (h1.trans h2.symm)])
  have hS_meas : ∀ i : Fin F.card, MeasurableSet (S ∩ sphereGaussMap K '' E i) := fun i ↦ by
    have : CompactSpace (frontier K) := isCompact_iff_compactSpace.mp hfr_cpt
    let hhe : frontier K ≃ₜ frontier (sphereDual K) :=
      Continuous.homeoOfEquivCompactToT2 (f := hbij.equiv)
        ((continuousOn_iff_continuous_domRestrict.mp
          (continuousOn_sphereGaussMap_of_smooth hK.1)).codRestrict fun p ↦ hbij.mapsTo p.2)
    refine hS.inter ?_
    rw [show sphereGaussMap K '' E i =
        ((↑) : frontier (sphereDual K) → SphereAmbient n) ''
          (hhe '' (((↑) : frontier K → SphereAmbient n) ⁻¹' E i)) by
      ext u; constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨hhe ⟨p, hC_sub (idx i) hp.1⟩, ⟨⟨p, hC_sub (idx i) hp.1⟩, hp, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨p, _⟩, hpE, rfl⟩, rfl⟩; exact ⟨p, hpE, rfl⟩]
    exact (MeasurableEmbedding.subtype_coe isClosed_frontier.measurableSet).measurableSet_image.mpr
      (hhe.toMeasurableEquiv.measurableSet_image.mpr ((hE_meas i).preimage measurable_subtype_coe))
  rw [← measure_iUnion hS_disj hS_meas, hS_union]

/-- **Global spherical Gauss-map pushforward measure identity**: pushing forward the $n$-dimensional
Hausdorff measure on `frontier K` weighted by the Gauss–Kronecker curvature density
`∏ i, spherePrincipalCurvatures K p i` along `sphereGaussMap K` yields the $n$-dimensional
Hausdorff measure restricted to `frontier (sphereDual K)`. -/
theorem map_withDensity_sphereFrontier_eq_dual {n : ℕ} {K : Set (SphereAmbient n)}
    {z : SphereAmbient n} (hK : IsSphereStrictConvex K) (hK_conv : IsSphereConvex K)
    (hK_hemi : K ⊆ sphereOpenHemisphere z)
    (hdual_fwd : ∀ p ∈ frontier K, ∃ pStar ∈ frontier (sphereDual K),
      (pStar.val : EuclideanSpace ℝ (Fin (n + 2))) = sphereUnitNormal K p)
    (hdual_bwd : ∀ pStar ∈ frontier (sphereDual K), ∃ p ∈ frontier K,
      (p.val : EuclideanSpace ℝ (Fin (n + 2))) = sphereUnitNormal (sphereDual K) pStar) :
    (((μHE[n] : Measure (SphereAmbient n)).restrict (frontier K)).withDensity
      (fun p ↦ ENNReal.ofReal (∏ i : Fin n, spherePrincipalCurvatures K p i))).map
        (sphereGaussMap K) =
      (μHE[n] : Measure (SphereAmbient n)).restrict (frontier (sphereDual K)) :=
  (map_withDensity_and_measurable_jac_sphere hK hK_conv hK_hemi hdual_fwd hdual_bwd).2

private lemma integral_withDensity_ofReal_eq_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {w g : α → ℝ} (hw_meas : Measurable w) (hg_meas : Measurable g)
    (hw_nn : ∀ᵐ x ∂μ, 0 ≤ w x) :
    ∫ x, g x ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (w x))) = ∫ x, w x * g x ∂μ := by
  have hofReal : ∀ h : α → ℝ, Measurable h →
      ∫⁻ x, ENNReal.ofReal (h x) ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (w x))) =
        ∫⁻ x, ENNReal.ofReal (w x * h x) ∂μ := fun h hh ↦ by
    rw [lintegral_withDensity_eq_lintegral_mul _ hw_meas.ennreal_ofReal hh.ennreal_ofReal]
    exact lintegral_congr_ae (hw_nn.mono fun x hx ↦ (ENNReal.ofReal_mul hx).symm)
  have hfin_iff : HasFiniteIntegral g (μ.withDensity (fun x ↦ ENNReal.ofReal (w x))) ↔
      HasFiniteIntegral (fun x ↦ w x * g x) μ := by
    simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs]
    rw [hofReal (fun x ↦ |g x|) (continuous_abs.measurable.comp hg_meas)]
    exact Eq.to_iff (congrArg (· < ⊤) (lintegral_congr_ae (hw_nn.mono fun x hx ↦ by
      dsimp only; rw [abs_mul, abs_of_nonneg hx])))
  have hint_iff : Integrable g (μ.withDensity (fun x ↦ ENNReal.ofReal (w x))) ↔
      Integrable (fun x ↦ w x * g x) μ :=
    ⟨fun h ↦ ⟨(hw_meas.mul hg_meas).aestronglyMeasurable, hfin_iff.mp h.2⟩,
      fun h ↦ ⟨hg_meas.aestronglyMeasurable, hfin_iff.mpr h.2⟩⟩
  by_cases hint : Integrable g (μ.withDensity (fun x ↦ ENNReal.ofReal (w x)))
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hint_iff.mp hint),
      hofReal g hg_meas, hofReal (fun x ↦ -g x) hg_meas.neg]; simp only [mul_neg]
  · rw [integral_undef hint, integral_undef (fun h ↦ hint (hint_iff.mpr h))]

/-- **Global spherical Gauss-map Bochner integral change of variables**: for any function
`f : SphereAmbient n → ℝ` (with no continuity or measurability assumption), integrating `f` over
`frontier (sphereDual K)` equals integrating `(∏ i, κ_i(p)) * f (sphereGaussMap K p)` over
`frontier K`. -/
theorem setIntegral_frontier_sphereDual_eq {n : ℕ} {K : Set (SphereAmbient n)}
    {z : SphereAmbient n} (hK : IsSphereStrictConvex K) (hK_conv : IsSphereConvex K)
    (hK_hemi : K ⊆ sphereOpenHemisphere z)
    (hdual_fwd : ∀ p ∈ frontier K, ∃ pStar ∈ frontier (sphereDual K),
      (pStar.val : EuclideanSpace ℝ (Fin (n + 2))) = sphereUnitNormal K p)
    (hdual_bwd : ∀ pStar ∈ frontier (sphereDual K), ∃ p ∈ frontier K,
      (p.val : EuclideanSpace ℝ (Fin (n + 2))) = sphereUnitNormal (sphereDual K) pStar)
    (f : SphereAmbient n → ℝ) :
    ∫ pStar in frontier (sphereDual K), f pStar ∂(μHE[n] : Measure (SphereAmbient n)) =
      ∫ p in frontier K, (∏ i : Fin n, spherePrincipalCurvatures K p i) *
        f (sphereGaussMap K p) ∂(μHE[n] : Measure (SphereAmbient n)) := by
  let J : SphereAmbient n → ℝ := fun p ↦ ∏ i : Fin n, spherePrincipalCurvatures K p i
  obtain ⟨hJ_meas, hmap_eq⟩ :=
    map_withDensity_and_measurable_jac_sphere hK hK_conv hK_hemi hdual_fwd hdual_bwd
  let μ_bd : Measure (SphereAmbient n) :=
    (μHE[n] : Measure (SphereAmbient n)).restrict (frontier K)
  let μ_dual : Measure (SphereAmbient n) :=
    (μHE[n] : Measure (SphereAmbient n)).restrict (frontier (sphereDual K))
  let μ_w : Measure (SphereAmbient n) := μ_bd.withDensity (fun p ↦ ENNReal.ofReal (J p))
  have hg_meas := measurable_sphereGaussMap_of_smooth hK.1
  have hJ_pos_ae : ∀ᵐ p ∂μ_bd, 0 < J p :=
    (ae_restrict_mem isClosed_frontier.measurableSet).mono fun p hp ↦
      Finset.prod_pos fun i _ ↦ hK.2 p hp i
  by_cases hfm : AEStronglyMeasurable f μ_dual
  · have hfm_w : AEStronglyMeasurable f (μ_w.map (sphereGaussMap K)) := hmap_eq ▸ hfm
    obtain ⟨f₀, hf₀_sm, hf₀_ae⟩ := hfm
    have hf_ae_w : (fun p ↦ f (sphereGaussMap K p)) =ᵐ[μ_w] fun p ↦ f₀ (sphereGaussMap K p) :=
      ae_of_ae_map hg_meas.aemeasurable
        (show ∀ᵐ q ∂(μ_w.map (sphereGaussMap K)), f q = f₀ q by rw [hmap_eq]; exact hf₀_ae)
    have hf_ae_bd : (fun p ↦ f (sphereGaussMap K p)) =ᵐ[μ_bd] fun p ↦ f₀ (sphereGaussMap K p) := by
      have hne_ae : ∀ᵐ p ∂μ_bd, ENNReal.ofReal (J p) ≠ 0 :=
        hJ_pos_ae.mono fun p hp ↦ (ENNReal.ofReal_pos.mpr hp).ne'
      obtain ⟨A, hA_sub, hA_meas, hA_zero⟩ := exists_measurable_superset_of_null hf_ae_w
      have hzero_ae := (setLIntegral_eq_zero_iff hA_meas hJ_meas.ennreal_ofReal).mp
        ((withDensity_apply _ hA_meas).symm.trans hA_zero)
      have hA_bd : μ_bd A = 0 := by
        rw [show A = {p | ¬ p ∉ A} by ext p; simp]
        exact ae_iff.mp (by filter_upwards [hne_ae, hzero_ae] with p hp_ne hpA hp_in
                            exact hp_ne (hpA hp_in))
      exact measure_mono_null hA_sub hA_bd
    change ∫ pStar, f pStar ∂μ_dual = ∫ p, J p * f (sphereGaussMap K p) ∂μ_bd
    dsimp only [μ_dual]
    rw [← hmap_eq, integral_map hg_meas.aemeasurable hfm_w, integral_congr_ae hf_ae_w]
    have hmul := integral_withDensity_ofReal_eq_mul hJ_meas (hf₀_sm.measurable.comp hg_meas)
      (hJ_pos_ae.mono fun _ h ↦ h.le)
    rw [show ∫ p, f₀ (sphereGaussMap K p) ∂μ_w = ∫ p, J p * f₀ (sphereGaussMap K p) ∂μ_bd from
      hmul]
    exact integral_congr_ae (hf_ae_bd.mono fun p hp ↦ by simp only [hp, J])
  · change ∫ pStar, f pStar ∂μ_dual = ∫ p, J p * f (sphereGaussMap K p) ∂μ_bd
    rw [integral_non_aestronglyMeasurable hfm]
    refine (integral_non_aestronglyMeasurable fun hJg_sm ↦ hfm ?_).symm
    have hg_sm : AEStronglyMeasurable (fun p ↦ f (sphereGaussMap K p)) μ_bd := by
      refine (hJ_meas.inv.aestronglyMeasurable.mul hJg_sm).congr (hJ_pos_ae.mono fun p hp ↦ ?_)
      change (J p)⁻¹ * (J p * f (sphereGaussMap K p)) = f (sphereGaussMap K p)
      exact inv_mul_cancel_left₀ hp.ne' _
    obtain ⟨g₀, hg₀_sm, hg₀_ae⟩ := hg_sm
    have hg₀_ae_w : (fun p ↦ f (sphereGaussMap K p)) =ᵐ[μ_w] g₀ :=
      (withDensity_absolutelyContinuous μ_bd _) hg₀_ae
    have : CompactSpace (frontier K) := isCompact_iff_compactSpace.mp isClosed_frontier.isCompact
    have hbij := bijOn_sphereGaussMap_of_dual hK hK_conv hK_hemi hdual_fwd hdual_bwd
    let hhe : frontier K ≃ₜ frontier (sphereDual K) :=
      Continuous.homeoOfEquivCompactToT2 (f := hbij.equiv)
        ((continuousOn_iff_continuous_domRestrict.mp
          (continuousOn_sphereGaussMap_of_smooth hK.1)).codRestrict fun p ↦ hbij.mapsTo p.2)
    classical
    let invD : SphereAmbient n → SphereAmbient n := fun q ↦
      if hq : q ∈ frontier (sphereDual K) then (hhe.symm ⟨q, hq⟩).1 else SphereSpace.northPole
    have hinvD_meas : Measurable invD :=
      measurable_of_continuousOn_closed isClosed_frontier
        (continuousOn_iff_continuous_domRestrict.mpr
          ((continuous_subtype_val.comp hhe.symm.continuous).congr fun q ↦ by
            change (hhe.symm q).1 = invD q.1; dsimp only [invD]; rw [dite_eq_left q.2]))
        (fun q hq ↦ dite_eq_right hq)
    let f₀ : SphereAmbient n → ℝ := (frontier (sphereDual K)).indicator (g₀ ∘ invD)
    have hf₀_meas : Measurable f₀ :=
      (hg₀_sm.measurable.comp hinvD_meas).indicator isClosed_frontier.measurableSet
    refine ⟨f₀, hf₀_meas.stronglyMeasurable, ?_⟩
    dsimp only [μ_dual]; rw [← hmap_eq]
    obtain ⟨A, hA_sub, hA_meas, hA_zero⟩ := exists_measurable_superset_of_null hg₀_ae_w
    let B : Set (SphereAmbient n) :=
      ((↑) : frontier (sphereDual K) → SphereAmbient n) ''
        (hhe '' (((↑) : frontier K → SphereAmbient n) ⁻¹' A))
    have hB_meas : MeasurableSet B :=
      (MeasurableEmbedding.subtype_coe isClosed_frontier.measurableSet).measurableSet_image.mpr
        (hhe.toMeasurableEquiv.measurableSet_image.mpr (hA_meas.preimage measurable_subtype_coe))
    have hnull_B : (μ_w.map (sphereGaussMap K)) B = 0 := by
      rw [Measure.map_apply hg_meas hB_meas, withDensity_apply _ (hB_meas.preimage hg_meas),
        Measure.restrict_restrict (hB_meas.preimage hg_meas)]
      have hsub : sphereGaussMap K ⁻¹' B ∩ frontier K ⊆ A ∩ frontier K := by
        rintro p ⟨⟨_, ⟨q, hqA, rfl⟩, hqEq⟩, hp_fr⟩
        exact ⟨by rwa [← hbij.injOn q.2 hp_fr hqEq], hp_fr⟩
      exact le_antisymm ((lintegral_mono_set hsub).trans (by
        rw [← Measure.restrict_restrict hA_meas, ← withDensity_apply _ hA_meas]
        exact hA_zero.le)) bot_le
    have hae_fr : ∀ᵐ q ∂(μ_w.map (sphereGaussMap K)), q ∈ frontier (sphereDual K) := by
      rw [hmap_eq]; exact ae_restrict_mem isClosed_frontier.measurableSet
    have hae_nB : ∀ᵐ q ∂(μ_w.map (sphereGaussMap K)), q ∉ B := ae_iff.mpr (by simpa using hnull_B)
    filter_upwards [hae_fr, hae_nB] with q hq_fr hq_nB
    by_contra hne
    refine hq_nB ⟨⟨q, hq_fr⟩, ⟨hhe.symm ⟨q, hq_fr⟩, hA_sub ?_, hhe.apply_symm_apply _⟩, rfl⟩
    change f (sphereGaussMap K (hhe.symm ⟨q, hq_fr⟩).1) ≠ g₀ (hhe.symm ⟨q, hq_fr⟩).1
    have hgs_eq : sphereGaussMap K (hhe.symm ⟨q, hq_fr⟩).1 = q :=
      congrArg Subtype.val (hhe.apply_symm_apply ⟨q, hq_fr⟩)
    rw [hgs_eq]; simpa [f₀, invD, hq_fr] using hne


private lemma inner_lt_zero_of_ne_frontier {n : ℕ} {K : Set (SphereAmbient n)}
    {z : SphereAmbient n} (hK : IsSphereStrictConvex K) (hK_conv : IsSphereConvex K)
    (hK_hemi : K ⊆ sphereOpenHemisphere z)
    {p q qStar : SphereAmbient n} (hp : p ∈ frontier K) (hq : q ∈ frontier K) (hne : q ≠ p)
    (hqStar_mem : qStar ∈ sphereDual K)
    (hqStar_eq : (qStar.val : EuclideanSpace ℝ (Fin (n + 2))) = sphereUnitNormal K p) :
    ⟪(q.val : EuclideanSpace ℝ (Fin (n + 2))),
      (qStar.val : EuclideanSpace ℝ (Fin (n + 2)))⟫ < 0 := by
  let V := EuclideanSpace ℝ (Fin n); let E := EuclideanSpace ℝ (Fin (n + 2))
  have hqK : q ∈ K := hK.1.1.isClosed.closure_eq ▸ hq.1
  refine lt_of_le_of_ne (hqStar_mem q hqK) fun h0 ↦ hne ?_
  obtain ⟨φ, ν, hc⟩ := hK.1.2.2 q hq
  have hν_eq := sphereUnitNormal_eq_of_isSphereBoundaryChart hc
  rcases hc with ⟨r, hr, δ, hδ, _, _, _, hφ0, hφd, _, hprop, hIso, _, hmem⟩
  have hpr0 := hprop 0 (Metric.mem_ball_self hr)
  have hq_tang : ∀ v : V, ⟪fderiv ℝ φ 0 v, (qStar.val : E)⟫ = 0 := fun v ↦ by
    have hg_max : IsLocalMax (fun t : ℝ ↦ ⟪(qStar.val : E), φ (t • v)⟫) 0 := by
      have hball : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t • v ∈ Metric.ball (0 : V) r :=
        (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
          (by simpa using Metric.ball_mem_nhds (0 : V) hr)
      filter_upwards [hball] with t ht
      set xt : SphereAmbient n := ⟨⟨φ (t • v), mem_sphere_zero_iff_norm.mpr (hprop (t • v) ht).1⟩⟩
      change ⟪(qStar.val : E), φ (t • v)⟫ ≤ ⟪(qStar.val : E), φ ((0 : ℝ) • v)⟫
      rw [zero_smul, hφ0, real_inner_comm (q.val : E) (qStar.val : E), h0,
        real_inner_comm (φ (t • v)) (qStar.val : E)]
      exact hqStar_mem xt
        ((hmem (t • v) ht 0 ⟨neg_lt_zero.mpr hδ, hδ⟩ xt (by simp [xt])).2.mpr le_rfl)
    have hφ_d : HasFDerivAt φ (fderiv ℝ φ 0) ((0 : ℝ) • v) := by
      rw [zero_smul]
      exact ((hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).differentiableAt (by simp)).hasFDerivAt
    rw [real_inner_comm (qStar.val : E) (fderiv ℝ φ 0 v)]
    exact hg_max.hasDerivAt_eq_zero ((innerSL ℝ (qStar.val : E)).hasFDerivAt.comp_hasDerivAt 0
      (hφ_d.comp_hasDerivAt 0 (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v)))
  have hφ0_orth := inner_self_fderiv_eq_zero_of_const_norm_nhds
    ((hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).differentiableAt (by simp))
    (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) fun z hz ↦ (hprop z hz).1)
  have hspan : (qStar.val : E) = ⟪ν 0, (qStar.val : E)⟫ • ν 0 := by
    have hdec :=
      sphereFrame_decomp hpr0.1 hpr0.2.1 hpr0.2.2.1 hφ0_orth hpr0.2.2.2 hIso (qStar.val : E)
    rw [hφ0, h0, zero_smul, zero_add, Finset.sum_eq_zero fun j _ ↦ by
      rw [hq_tang (EuclideanSpace.single j 1), zero_smul], add_zero] at hdec; exact hdec
  have hc_sq : ⟪ν 0, (qStar.val : E)⟫ ^ 2 = 1 := by
    have hn := qStar.norm_val; rw [hspan, norm_smul, Real.norm_eq_abs, hpr0.2.1, mul_one] at hn
    nlinarith [sq_abs ⟪ν 0, (qStar.val : E)⟫]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hc_sq.trans (one_pow 2).symm) with h1 | h1
  · refine injOn_sphereUnitNormal_of_strictConvex hK hK_conv hK_hemi hq hp ?_
    dsimp only; rw [hν_eq, ← hqStar_eq, hspan, h1, one_smul]
  · exfalso; let s : ℝ := min (δ / 2) (Real.pi / 4)
    have hs_pos := lt_min (half_pos hδ) (by positivity : 0 < Real.pi / 4)
    have hs_lt_δ : s < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hs_lt_pi : s < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
    set xs : SphereAmbient n := ⟨⟨Real.cos (-s) • φ 0 + Real.sin (-s) • ν 0,
      mem_sphere_zero_iff_norm.mpr (norm_cos_sin_unit hpr0.1 hpr0.2.1 hpr0.2.2.1 (-s))⟩⟩
    have hle := hqStar_mem xs ((hmem 0 (Metric.mem_ball_self hr) (-s)
      ⟨by linarith, by linarith⟩ xs rfl).2.mpr (by linarith))
    rw [show ⟪(xs.val : E), (qStar.val : E)⟫ = Real.sin s by
      change ⟪Real.cos (-s) • φ 0 + Real.sin (-s) • ν 0, (qStar.val : E)⟫ = Real.sin s
      rw [hspan, h1, neg_one_smul, inner_neg_right, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, hpr0.2.2.1, real_inner_self_eq_norm_sq, hpr0.2.1, one_pow, mul_zero,
        zero_add, mul_one, Real.sin_neg, neg_neg]] at hle
    exact not_lt_of_ge hle (Real.sin_pos_of_pos_of_lt_pi hs_pos hs_lt_pi)

/-- For a smooth strictly convex spherical domain `K` in an open hemisphere ($n \ge 1$), every
boundary point `p ∈ frontier K` admits another boundary point `q ∈ frontier K` with
`⟪q.val, sphereUnitNormal K p⟫ < 0`. -/
theorem exists_frontier_inner_lt_zero {n : ℕ} (hn : 1 ≤ n) {K : Set (SphereAmbient n)}
    {z : SphereAmbient n} (hK : IsSphereStrictConvex K) (hK_conv : IsSphereConvex K)
    (hK_hemi : K ⊆ sphereOpenHemisphere z)
    (hdual_fwd : ∀ p ∈ frontier K, ∃ pStar ∈ frontier (sphereDual K),
      (pStar.val : EuclideanSpace ℝ (Fin (n + 2))) = sphereUnitNormal K p)
    {p : SphereAmbient n} (hp : p ∈ frontier K) :
    ∃ q ∈ frontier K,
      ⟪(q.val : EuclideanSpace ℝ (Fin (n + 2))), sphereUnitNormal K p⟫ < 0 := by
  let V := EuclideanSpace ℝ (Fin n); let E := EuclideanSpace ℝ (Fin (n + 2))
  obtain ⟨φ, ν, hc⟩ := hK.1.2.2 p hp
  obtain ⟨r, δ, _, hr, hδ, hφ0, _, _, _, hprop, hmem, hφ_inj, _, _, _⟩ :=
    exists_sphereChart_tubular_frontier hc
  let y : V := (r / 2) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have hy_ball : y ∈ Metric.ball (0 : V) r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ r / 2),
      PiLp.norm_single, norm_one, mul_one]; linarith
  have hy_ne : y ≠ 0 := fun h0 ↦ by
    have := congrArg norm h0
    rw [norm_zero, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ r / 2),
      PiLp.norm_single, norm_one, mul_one] at this; linarith
  let q : SphereAmbient n := ⟨⟨φ y, mem_sphere_zero_iff_norm.mpr (hprop y hy_ball).1⟩⟩
  have hq_fr : q ∈ frontier K := sphereChart_frontier_of_mem hδ hprop hmem hy_ball q rfl
  have hq_ne : q ≠ p := fun hqp ↦ hy_ne (hφ_inj hy_ball (Metric.mem_ball_self hr)
    (by change (q.val : E) = φ 0; rw [hqp, hφ0]))
  obtain ⟨pStar, hpStar_fr, hpStar_eq⟩ := hdual_fwd p hp
  have hdual_cl : IsClosed (sphereDual K) := by
    rw [show sphereDual K = ⋂ x ∈ K, {w : SphereAmbient n | ⟪(x.val : E), (w.val : E)⟫ ≤ 0} by
      ext w; simp [mem_sphereDual_iff]]
    exact isClosed_biInter fun _ _ ↦
      isClosed_le (continuous_const.inner (continuous_sphereSpace_val (n + 1) 1)) continuous_const
  have hlt := inner_lt_zero_of_ne_frontier hK hK_conv hK_hemi hp hq_fr hq_ne
    (hdual_cl.closure_eq ▸ hpStar_fr.1) hpStar_eq
  exact ⟨q, hq_fr, hpStar_eq ▸ hlt⟩

private lemma exists_unit_orth_sphere {n : ℕ} (y : SphereAmbient n) :
    ∃ v : EuclideanSpace ℝ (Fin (n + 2)),
      ‖v‖ = 1 ∧ ⟪(y.val : EuclideanSpace ℝ (Fin (n + 2))), v⟫ = 0 := by
  let E := EuclideanSpace ℝ (Fin (n + 2))
  have hdim : Module.finrank ℝ (ℝ ∙ (y.val : E))ᗮ = n + 1 := by
    have h := (ℝ ∙ (y.val : E)).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (SphereSpace.val_ne_zero y), finrank_euclideanSpace_fin] at h; omega
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega : (ℝ ∙ (y.val : E))ᗮ ≠ ⊥)
  exact ⟨‖v₀‖⁻¹ • v₀, by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)], by rw [real_inner_smul_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv₀_mem, mul_zero]⟩

private lemma mem_closure_interior_of_smoothSphereDomain {n : ℕ} {K : Set (SphereAmbient n)}
    (hK : IsSmoothSphereDomain K) {x : SphereAmbient n} (hx : x ∈ K) :
    x ∈ closure (interior K) := by
  let V := EuclideanSpace ℝ (Fin n); let E := EuclideanSpace ℝ (Fin (n + 2))
  by_cases hx_int : x ∈ interior K
  · exact subset_closure hx_int
  · obtain ⟨φ, ν, hc⟩ := hK.2.2 x ⟨hK.1.isClosed.closure_eq.symm ▸ hx, hx_int⟩
    obtain ⟨Ψ, hΨ_cd, hΨ0, hΨ_right, hΨ_left, _⟩ := exists_localInverse_sphereChart hc
    rcases hc with ⟨r, hr, δ, hδ, _, _, _, hφ0, _, _, hprop, _, _, hmem⟩
    have hpr0 := hprop 0 (Metric.mem_ball_self hr)
    have hΨ_in : ∀ᶠ m in 𝓝 (x.val : E),
        (Ψ m).1.1 ∈ Metric.ball (0 : V) r ∧ (Ψ m).1.2 ∈ Ioo (-δ) δ ∧ 0 < (Ψ m).2 := by
      have ha0 : Ψ (x.val : E) ∈ (Metric.ball (0 : V) r ×ˢ Ioo (-δ) δ) ×ˢ Ioi (0 : ℝ) := by
        rw [← hφ0, hΨ0]; exact ⟨⟨Metric.mem_ball_self hr, neg_lt_zero.mpr hδ, hδ⟩, zero_lt_one⟩
      have hpre : ∀ᶠ m in 𝓝 (x.val : E),
          Ψ m ∈ (Metric.ball (0 : V) r ×ˢ Ioo (-δ) δ) ×ˢ Ioi (0 : ℝ) :=
        (hφ0 ▸ hΨ_cd).continuousAt.preimage_mem_nhds
          (((isOpen_ball.prod isOpen_Ioo).prod isOpen_Ioi).mem_nhds ha0)
      exact hpre.mono fun _ h ↦ ⟨h.1.1, h.1.2, h.2⟩
    obtain ⟨εW, hεW, hεW_prop⟩ := Metric.eventually_nhds_iff.mp
      ((hφ0 ▸ hΨ_right).and (((hφ0 ▸ hΨ_cd).eventually (by simp)).and hΨ_in))
    let γ : ℝ → SphereAmbient n := fun s ↦ ⟨⟨Real.cos (-s) • φ 0 + Real.sin (-s) • ν 0,
      mem_sphere_zero_iff_norm.mpr (norm_cos_sin_unit hpr0.1 hpr0.2.1 hpr0.2.2.1 (-s))⟩⟩
    have hγ_cont : Continuous γ :=
      (continuous_sphereArc hpr0.1 hpr0.2.1 hpr0.2.2.1).comp continuous_neg
    have hγ0 : γ 0 = x := SphereSpace.ext (Subtype.ext (by simp [γ, hφ0]))
    refine mem_closure_iff.mpr fun O hO hxO ↦ ?_
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ O :=
      nhdsWithin_le_nhds (hγ_cont.continuousAt.eventually (hγ0.symm ▸ hO.mem_nhds hxO))
    have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), dist ((γ s).val : E) (x.val : E) < εW :=
      nhdsWithin_le_nhds ((((continuous_sphereSpace_val (n + 1) 1).comp hγ_cont).dist
        continuous_const).continuousAt.eventually (Iio_mem_nhds (by simp [hγ0, hεW])))
    have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), Ψ ((γ s).val : E) = ((0, -s), 1) := by
      have hΨ_left' : ∀ᶠ q in 𝓝 (((0 : V), -(0 : ℝ)), (1 : ℝ)),
          Ψ (q.2 • (Real.cos q.1.2 • φ q.1.1 + Real.sin q.1.2 • ν q.1.1)) = q := by
        simpa [neg_zero] using hΨ_left
      exact nhdsWithin_le_nhds (((by fun_prop : ContinuousAt
        (fun s : ℝ ↦ (((0 : V), -s), (1 : ℝ))) 0).eventually hΨ_left').mono
          fun s hs ↦ by simpa [γ] using hs)
    obtain ⟨s, ⟨⟨hsO, hs_dist⟩, hs_Ψ⟩, _⟩ := (((h1.and h2).and h3).and self_mem_nhdsWithin).exists
    refine ⟨γ s, hsO, ?_⟩
    let W_in : Set (SphereAmbient n) := {z | dist (z.val : E) (x.val : E) < εW ∧ (Ψ z.val).1.2 < 0}
    have hW_open : IsOpen W_in := isOpen_iff_mem_nhds.mpr fun z hz ↦ by
      have ha : ∀ᶠ w in 𝓝 z, dist (w.val : E) (x.val : E) < εW :=
        ((continuous_sphereSpace_val (n + 1) 1).dist continuous_const).continuousAt
          |>.preimage_mem_nhds (isOpen_Iio.mem_nhds hz.1)
      have hb : ∀ᶠ w in 𝓝 z, (Ψ w.val).1.2 < 0 :=
        ((continuous_snd.comp continuous_fst).continuousAt.comp
          (ContinuousAt.comp (g := Ψ) (f := fun w : SphereAmbient n ↦ (w.val : E))
            (hεW_prop hz.1).2.1.continuousAt
            (continuous_sphereSpace_val (n + 1) 1).continuousAt)).preimage_mem_nhds
          (isOpen_Iio.mem_nhds hz.2)
      filter_upwards [ha, hb] with w hw1 hw2; exact ⟨hw1, hw2⟩
    have hW_sub : W_in ⊆ K := fun z hz ↦ by
      obtain ⟨hΦΨz, _, hyz, hsz, hτz⟩ := hεW_prop hz.1
      dsimp only at hΦΨz; have hpr := hprop (Ψ z.val).1.1 hyz
      have hn1 : (Ψ z.val).2 = 1 := by
        have h := congrArg norm hΦΨz; rw [z.norm_val, norm_smul, Real.norm_of_nonneg hτz.le,
          norm_cos_sin_unit hpr.1 hpr.2.1 hpr.2.2.1 (Ψ z.val).1.2, mul_one] at h; exact h
      have hz_eq : (z.val : E) = Real.cos (Ψ z.val).1.2 • φ (Ψ z.val).1.1 +
          Real.sin (Ψ z.val).1.2 • ν (Ψ z.val).1.1 := by
        rw [hn1, one_smul] at hΦΨz; exact hΦΨz.symm
      exact (hmem (Ψ z.val).1.1 hyz (Ψ z.val).1.2 hsz z hz_eq).2.mpr hz.2.le
    exact interior_maximal hW_sub hW_open ⟨hs_dist, by rw [hs_Ψ]; linarith⟩

private lemma isMaxOn_inner_eq_self_of_mem_interior {n : ℕ} {K : Set (SphereAmbient n)}
    {w₀ y : SphereAmbient n} (hw₀_int : w₀ ∈ interior K)
    (hw₀_max : IsMaxOn (fun w : SphereAmbient n ↦
      ⟪(w.val : EuclideanSpace ℝ (Fin (n + 2))), (y.val : _)⟫) K w₀)
    (hw₀_pos : 0 < ⟪(w₀.val : EuclideanSpace ℝ (Fin (n + 2))), (y.val : _)⟫) :
    w₀ = y := by
  let E := EuclideanSpace ℝ (Fin (n + 2)); by_contra hne
  let u : E := (y.val : E) - ⟪(w₀.val : E), (y.val : E)⟫ • (w₀.val : E)
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have hy_eq : (y.val : E) = ⟪(w₀.val : E), (y.val : E)⟫ • (w₀.val : E) := sub_eq_zero.mp h0
    have hn := y.norm_val; rw [hy_eq, norm_smul, Real.norm_of_nonneg hw₀_pos.le, w₀.norm_val,
      mul_one] at hn; rw [hn, one_smul] at hy_eq
    exact hne (SphereSpace.ext (Subtype.ext hy_eq.symm))
  have hu_orth : ⟪(w₀.val : E), u⟫ = 0 := by
    dsimp only [u]; rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      w₀.norm_val, one_pow, mul_one, sub_self]
  let e_u : E := ‖u‖⁻¹ • u
  have he_norm : ‖e_u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
  have he_orth : ⟪(w₀.val : E), e_u⟫ = 0 := by rw [real_inner_smul_right, hu_orth, mul_zero]
  have he_y : 0 < ⟪e_u, (y.val : E)⟫ := by
    rw [real_inner_smul_left]; refine mul_pos (inv_pos.mpr (norm_pos_iff.mpr hu_ne)) ?_
    have h1 : ⟪u, (y.val : E)⟫ = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]; conv_rhs => dsimp only [u]
      rw [inner_sub_right, real_inner_smul_right, real_inner_comm (w₀.val : E) u, hu_orth,
        mul_zero, sub_zero]
    rw [h1]; exact sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
  let γ : ℝ → SphereAmbient n := fun s ↦ ⟨⟨Real.cos s • (w₀.val : E) + Real.sin s • e_u,
    mem_sphere_zero_iff_norm.mpr (norm_cos_sin_unit w₀.norm_val he_norm he_orth s)⟩⟩
  have hγ0 : γ 0 = w₀ := SphereSpace.ext (Subtype.ext (by simp [γ]))
  have hg_max : IsLocalMax (fun s ↦ ⟪((γ s).val : E), (y.val : E)⟫) 0 := by
    filter_upwards [(continuous_sphereArc w₀.norm_val he_norm he_orth).continuousAt.eventually
      (hγ0.symm ▸ mem_interior_iff_mem_nhds.mp hw₀_int)] with s hs; simpa [hγ0] using hw₀_max hs
  have hg_d : HasDerivAt (fun s ↦ ⟪((γ s).val : E), (y.val : E)⟫) ⟪e_u, (y.val : E)⟫ 0 := by
    rw [show (fun s ↦ ⟪((γ s).val : E), (y.val : E)⟫) =
        (fun s ↦ Real.cos s * ⟪(w₀.val : E), (y.val : E)⟫) +
          (fun s ↦ Real.sin s * ⟪e_u, (y.val : E)⟫) from funext fun s ↦ by
      change ⟪Real.cos s • (w₀.val : E) + Real.sin s • e_u, (y.val : E)⟫ = _
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; rfl]
    simpa [Real.sin_zero, Real.cos_zero] using
      ((Real.hasDerivAt_cos (0 : ℝ)).mul_const _).add ((Real.hasDerivAt_sin (0 : ℝ)).mul_const _)
  exact he_y.ne' (hg_max.hasDerivAt_eq_zero hg_d)

/-- **Interior and complement setwise continuity of the polar dual family**: for a smooth
1-parameter spherical family `(I, t₀, K, X)` whose base body `K t₀` satisfies interior /
complement continuity at `t₀` and `K t₀ ⊆ sphereOpenHemisphere z₀`, and such that every `K t`
(`t ∈ I`) lies in some open hemisphere `sphereOpenHemisphere z_t`, the polar dual family
`t ↦ sphereDual (K t)` likewise satisfies interior and complement setwise continuity at `t₀` along
`𝓝[I] t₀`. -/
theorem sphereDual_nhdsWithin_mem_and_notMem {n : ℕ} {I : Set ℝ} {t₀ : ℝ}
    {K : ℝ → Set (SphereAmbient n)}
    {X : ℝ → EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2))}
    {z₀ : SphereAmbient n} (hfam : IsSmoothSphereFamily I t₀ K X)
    (hcont : (∀ x ∈ interior (K t₀), ∀ᶠ t in 𝓝[I] t₀, x ∈ K t) ∧
      (∀ x ∈ (K t₀)ᶜ, ∀ᶠ t in 𝓝[I] t₀, x ∉ K t))
    (hK₀_hemi : K t₀ ⊆ sphereOpenHemisphere z₀)
    (hK_hemi : ∀ t ∈ I, ∃ z_t : SphereAmbient n, K t ⊆ sphereOpenHemisphere z_t) :
    (∀ y ∈ interior (sphereDual (K t₀)), ∀ᶠ t in 𝓝[I] t₀, y ∈ sphereDual (K t)) ∧
    (∀ y ∈ (sphereDual (K t₀))ᶜ, ∀ᶠ t in 𝓝[I] t₀, y ∉ sphereDual (K t)) := by
  classical
  let E := EuclideanSpace ℝ (Fin (n + 2))
  rcases hfam with ⟨ht₀_I, hK_smooth, hXt₀, hbij, hX_cd, _⟩
  have hK₀_sm := hK_smooth t₀ ht₀_I; have hK₀_cl := hK₀_sm.1.isClosed
  refine ⟨fun y hy_int ↦ ?_, fun y hy_compl ↦ ?_⟩
  · have hy_strict : ∀ x ∈ K t₀, ⟪(x.val : E), (y.val : E)⟫ < 0 := fun x hx ↦
      lt_of_le_of_ne (interior_subset hy_int x hx) fun h0 ↦ by
        have hxy : ⟪(y.val : E), (x.val : E)⟫ = 0 := by rw [real_inner_comm]; exact h0
        let γ : ℝ → SphereAmbient n := fun s ↦
          ⟨⟨Real.cos s • (y.val : E) + Real.sin s • (x.val : E),
          mem_sphere_zero_iff_norm.mpr (norm_cos_sin_unit y.norm_val x.norm_val hxy s)⟩⟩
        have hγ_cont : Continuous γ := continuous_sphereArc y.norm_val x.norm_val hxy
        have hγ0 : γ 0 = y := SphereSpace.ext (Subtype.ext (by simp [γ]))
        have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ sphereDual (K t₀) := nhdsWithin_le_nhds
          (hγ_cont.continuousAt.eventually (hγ0.symm ▸ mem_interior_iff_mem_nhds.mp hy_int))
        obtain ⟨s, ⟨hγs_in, hs_pi⟩, hs_pos⟩ := ((h1.and (Filter.mem_of_superset
          (Ioo_mem_nhdsGT Real.pi_pos) fun _ h ↦ h.2)).and self_mem_nhdsWithin).exists
        have hle_s := hγs_in x hx
        have hval_s : ⟪(x.val : E), ((γ s).val : E)⟫ = Real.sin s := by
          change ⟪(x.val : E), Real.cos s • (y.val : E) + Real.sin s • (x.val : E)⟫ = Real.sin s
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h0, mul_zero,
            zero_add, real_inner_self_eq_norm_sq, x.norm_val, one_pow, mul_one]
        rw [hval_s] at hle_s; exact not_lt_of_ge hle_s (Real.sin_pos_of_pos_of_lt_pi hs_pos hs_pi)
    obtain ⟨x₀, hx₀_int⟩ := hK₀_sm.2.1
    have hfr₀_ne : (frontier (K t₀)).Nonempty := by
      have hnot : (-z₀ : SphereAmbient n) ∉ K t₀ := fun hmem ↦ by
        have hpos : 0 < ⟪((-z₀ : SphereAmbient n).val : E), (z₀.val : E)⟫ := hK₀_hemi hmem
        rw [SphereSpace.coe_val_neg, inner_neg_left, real_inner_self_eq_norm_sq, z₀.norm_val,
          one_pow] at hpos; linarith
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hcl_eq : interior (K t₀) = K t₀ := Subset.antisymm interior_subset fun x hx ↦
        by_contra fun hx_ni ↦ Set.notMem_empty x (hempty ▸ ⟨hK₀_cl.closure_eq.symm ▸ hx, hx_ni⟩)
      have _ : ConnectedSpace (Metric.sphere (0 : E) 1) :=
        TauCeti.connectedSpace_euclideanSphere (by omega)
      have _ : ConnectedSpace (SphereAmbient n) :=
        (SphereSpace.toSphereHomeomorph (n + 1) 1).symm.surjective.connectedSpace
          (SphereSpace.toSphereHomeomorph (n + 1) 1).symm.continuous
      rcases isClopen_iff.mp ⟨hK₀_cl, hcl_eq ▸ isOpen_interior⟩ with h0 | huniv
      · exact Set.notMem_empty x₀ (h0 ▸ interior_subset hx₀_int)
      · exact hnot (huniv ▸ mem_univ _)
    have hfr_sub_neg : ∀ᶠ t in 𝓝[I] t₀, ∀ q ∈ frontier (K t), ⟪(q.val : E), (y.val : E)⟫ < 0 := by
      have hloc_p : ∀ p ∈ frontier (K t₀), ∃ (εp : ℝ) (Vp : Set (SphereAmbient n)),
          0 < εp ∧ IsOpen Vp ∧ p ∈ Vp ∧
          ∀ t, dist t t₀ < εp → ∀ p' ∈ Vp, ⟪X t p'.val, (y.val : E)⟫ < 0 := fun p hp ↦ by
        have hp_neg : ⟪X t₀ p.val, (y.val : E)⟫ < 0 := by
          rw [hXt₀ p hp]; exact hy_strict p (hK₀_cl.closure_eq ▸ hp.1)
        obtain ⟨δp, hδp, hδp_prop⟩ := Metric.eventually_nhds_iff.mp
          (((hX_cd t₀ ht₀_I p hp).continuousAt.inner continuousAt_const).eventually
            (Iio_mem_nhds hp_neg))
        exact ⟨δp, {p' : SphereAmbient n | dist (p'.val : E) (p.val : E) < δp}, hδp,
          isOpen_lt ((continuous_sphereSpace_val (n + 1) 1).dist continuous_const) continuous_const,
          by simp [hδp], fun t ht p' hp' ↦ hδp_prop
            (show dist (t, (p'.val : E)) (t₀, (p.val : E)) < δp by
              rw [Prod.dist_eq]; exact max_lt ht hp')⟩
      choose εp Vp hεp hVp_open hp_Vp hVp_neg using fun p (hp : p ∈ frontier (K t₀)) ↦ hloc_p p hp
      obtain ⟨F, hF_sub⟩ := isClosed_frontier.isCompact.elim_finite_subcover
        (fun p : frontier (K t₀) ↦ Vp p.1 p.2) (fun p ↦ hVp_open p.1 p.2)
        (fun p hp ↦ Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hp_Vp p hp⟩)
      have hε_pos : 0 < F.inf' (by
          by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
          obtain ⟨p₀, hp₀⟩ := hfr₀_ne; have := hF_sub hp₀; simp [hne] at this)
          (fun p ↦ εp p.1 p.2) :=
        (Finset.lt_inf'_iff _).mpr fun (p : frontier (K t₀)) _ ↦ hεp p.1 p.2
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hε_pos),
        self_mem_nhdsWithin] with t ht_ball ht_I q hq_fr
      obtain ⟨_, ⟨p', hp'_fr, rfl⟩, hXp'⟩ := (hbij t ht_I).2.2 ⟨q, hq_fr, rfl⟩
      obtain ⟨p, hpF, hp'_Vp⟩ := Set.mem_iUnion₂.mp (hF_sub hp'_fr)
      dsimp only at hXp'; rw [← hXp']
      exact hVp_neg p.1 p.2 t ((mem_ball.mp ht_ball).trans_le (Finset.inf'_le _ hpF)) p' hp'_Vp
    filter_upwards [hfr_sub_neg, self_mem_nhdsWithin] with t hfr_neg ht_I
    obtain ⟨z_t, hKt_hemi⟩ := hK_hemi t ht_I; have hKt_cpt : IsCompact (K t) := (hK_smooth t ht_I).1
    intro x hx; by_contra hpos; push Not at hpos
    obtain ⟨w₀, hw₀_K, hw₀_max⟩ := hKt_cpt.exists_isMaxOn ⟨x, hx⟩
      (f := fun w : SphereAmbient n ↦ ⟪(w.val : E), (y.val : E)⟫)
      ((continuous_sphereSpace_val (n + 1) 1).inner (𝕜 := ℝ) continuous_const).continuousOn
    have hw₀_pos : 0 < ⟪(w₀.val : E), (y.val : E)⟫ := hpos.trans_le (hw₀_max hx)
    have hw₀_int : w₀ ∈ interior (K t) := by_contra fun hni ↦
      not_lt_of_gt hw₀_pos (hfr_neg w₀ ⟨hKt_cpt.isClosed.closure_eq.symm ▸ hw₀_K, hni⟩)
    have hw₀_eq_y := isMaxOn_inner_eq_self_of_mem_interior hw₀_int hw₀_max hw₀_pos
    obtain ⟨v, hv_norm, hv_y⟩ := exists_unit_orth_sphere y
    let α : ℝ → SphereAmbient n := fun s ↦ ⟨⟨Real.cos s • (y.val : E) + Real.sin s • v,
      mem_sphere_zero_iff_norm.mpr (norm_cos_sin_unit y.norm_val hv_norm hv_y s)⟩⟩
    have hα_cont := continuous_sphereArc y.norm_val hv_norm hv_y
    have hdisj_Icc : Icc (-(Real.pi / 2)) (Real.pi / 2) ∩
        ((α ⁻¹' K t) ∩ (α ⁻¹' (interior (K t))ᶜ)) = ∅ := by
      ext s; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hs, hsK, hs_ni⟩
      have hneg := hfr_neg (α s) ⟨hKt_cpt.isClosed.closure_eq.symm ▸ hsK, hs_ni⟩
      have hval : ⟪((α s).val : E), (y.val : E)⟫ = Real.cos s := by
        change ⟪Real.cos s • (y.val : E) + Real.sin s • v, (y.val : E)⟫ = Real.cos s
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, y.norm_val, one_pow, mul_one,
          real_inner_comm (y.val : E) v, hv_y, mul_zero, add_zero]
      rw [hval] at hneg; exact not_le_of_gt hneg (Real.cos_nonneg_of_mem_Icc hs)
    have hpre_sub : Icc (-(Real.pi / 2)) (Real.pi / 2) ⊆ α ⁻¹' K t := by
      rcases (isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Icc)
          (α ⁻¹' K t) (α ⁻¹' (interior (K t))ᶜ) (hKt_cpt.isClosed.preimage hα_cont)
          (isOpen_interior.isClosed_compl.preimage hα_cont)
          (fun s _ ↦ if h : α s ∈ K t then Or.inl h else Or.inr fun hi ↦ h (interior_subset hi))
          hdisj_Icc with hL | hR
      · exact hL
      · exfalso; have hα0 : α 0 = y := SphereSpace.ext (Subtype.ext (by simp [α]))
        exact (hR ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ :
          α 0 ∈ (interior (K t))ᶜ) (by rw [hα0, ← hw₀_eq_y]; exact hw₀_int)
    have hp_pos := hKt_hemi (hpre_sub ⟨by linarith [Real.pi_pos], le_rfl⟩)
    have hm_pos := hKt_hemi (hpre_sub ⟨le_rfl, by linarith [Real.pi_pos]⟩)
    change 0 < ⟪((α (Real.pi / 2)).val : E), (z_t.val : E)⟫ at hp_pos
    change 0 < ⟪((α (-(Real.pi / 2))).val : E), (z_t.val : E)⟫ at hm_pos
    rw [show ((α (Real.pi / 2)).val : E) = v by
      change Real.cos (Real.pi / 2) • (y.val : E) + Real.sin (Real.pi / 2) • v = v
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two]] at hp_pos
    rw [show ((α (-(Real.pi / 2))).val : E) = -v by
      change Real.cos (-(Real.pi / 2)) • (y.val : E) + Real.sin (-(Real.pi / 2)) • v = -v
      simp [Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two],
      inner_neg_left] at hm_pos; linarith
  · rw [mem_compl_iff, mem_sphereDual_iff] at hy_compl; push Not at hy_compl
    obtain ⟨x, hx_K, hxy_pos⟩ := hy_compl
    obtain ⟨x', hx'_pos, hx'_int⟩ := mem_closure_iff.mp
      (mem_closure_interior_of_smoothSphereDomain hK₀_sm hx_K) _
      (isOpen_lt continuous_const ((continuous_sphereSpace_val (n + 1) 1).inner continuous_const))
      hxy_pos
    filter_upwards [hcont.1 x' hx'_int] with t hx'_Kt hy_dual
    exact not_le_of_gt hx'_pos (hy_dual x' hx'_Kt)

/-- **Smooth extension of a locally constant $\pm 1$-valued function on a subset `I ⊆ ℝ`**: if
`ε : ℝ → ℝ` takes values in `{1, -1}` and is locally constant on `I`, then there exists
`εExt : ℝ → ℝ` locally constant around every `t ∈ I` with value `ε t` (hence `ContDiffAt ℝ ⊤`). -/
theorem exists_contDiffAt_sign_extension {I : Set ℝ} {ε : ℝ → ℝ}
    (hval : ∀ t ∈ I, ε t = 1 ∨ ε t = -1) (hloc : ∀ t ∈ I, ∀ᶠ s in 𝓝[I] t, ε s = ε t) :
    ∃ εExt : ℝ → ℝ, ∀ t ∈ I,
      εExt t = ε t ∧ ContDiffAt ℝ ⊤ εExt t ∧ εExt =ᶠ[𝓝 t] fun _ ↦ ε t := by
  classical
  have hrad : ∀ t ∈ I, ∃ r > 0, ∀ s ∈ I, dist s t < r → ε s = ε t := fun t ht ↦ by
    obtain ⟨r, hr, hball⟩ :=
      Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hloc t ht))
    exact ⟨r, hr, fun s hs hdist ↦ hball hdist hs⟩
  choose r hr_pos hr_const using fun t (ht : t ∈ I) ↦ hrad t ht
  let Upos := ⋃ (t : I) (_ : ε t.1 = 1), Metric.ball t.1 (r t.1 t.2 / 2)
  let Uneg := ⋃ (t : I) (_ : ε t.1 = -1), Metric.ball t.1 (r t.1 t.2 / 2)
  have hUpos_open : IsOpen Upos := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_ball
  have hUneg_open : IsOpen Uneg := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_ball
  have hdisj : Disjoint Upos Uneg := Set.disjoint_left.mpr fun x hxpos hxneg ↦ by
    rcases mem_iUnion₂.mp hxpos with ⟨⟨t₁, ht₁⟩, hε₁, hx₁⟩
    rcases mem_iUnion₂.mp hxneg with ⟨⟨t₂, ht₂⟩, hε₂, hx₂⟩
    have hd :=
      (dist_triangle_left t₁ t₂ x).trans_lt (add_lt_add (mem_ball.mp hx₁) (mem_ball.mp hx₂))
    by_cases hle : r t₁ ht₁ ≤ r t₂ ht₂
    · have := hr_const t₂ ht₂ t₁ ht₁ (by linarith); linarith
    · have := hr_const t₁ ht₁ t₂ ht₂ (by rw [dist_comm]; linarith); linarith
  let εExt : ℝ → ℝ := fun x ↦ if x ∈ Upos then 1 else -1; refine ⟨εExt, fun t ht ↦ ?_⟩
  rcases hval t ht with h1 | hneg1
  · have ht_in : t ∈ Upos :=
      mem_iUnion₂.mpr ⟨⟨t, ht⟩, h1, Metric.mem_ball_self (half_pos (hr_pos t ht))⟩
    have hev : εExt =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (hUpos_open.mem_nhds ht_in) fun x hx ↦ by simp [εExt, hx]
    exact ⟨by simp [εExt, ht_in, h1], contDiffAt_const.congr_of_eventuallyEq hev,
      by simpa [h1] using hev⟩
  · have ht_in : t ∈ Uneg :=
      mem_iUnion₂.mpr ⟨⟨t, ht⟩, hneg1, Metric.mem_ball_self (half_pos (hr_pos t ht))⟩
    have hnot_t : t ∉ Upos := Set.disjoint_right.mp hdisj ht_in
    have hev : εExt =ᶠ[𝓝 t] fun _ ↦ (-1 : ℝ) := Filter.eventually_of_mem
      (hUneg_open.mem_nhds ht_in) fun x hx ↦ by simp [εExt, Set.disjoint_right.mp hdisj hx]
    exact ⟨by simp [εExt, hnot_t, hneg1], contDiffAt_const.congr_of_eventuallyEq hev,
      by simpa [hneg1] using hev⟩

end PaperLib.SpaceForm
