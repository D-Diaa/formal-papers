module

public import PaperLib.Geometry.SpaceForm.Quermassintegral.Defs
public import PaperLib.Geometry.SpaceForm.Quermassintegral.SphereGnomonicDuality
public import TauCeti.Analysis.InnerProductSpace.NormDet

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import PaperLib.Geometry.SpaceForm.Quermassintegral.BallCurvatures
import PaperLib.Geometry.SpaceForm.Quermassintegral.SphereContractionFamily
import PaperLib.Geometry.SpaceForm.Quermassintegral.VariationalAlgebra
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz

/-!
# Spherical Boundary Charts, Weingarten Jacobians, Hausdorff Area Formula, and Gauss Map Duality

Differential-geometric and geometric-measure-theoretic infrastructure (under standard Lean axioms)
for smooth spherical hypersurface charts in $\mathbb{S}^{n+1} \subset \mathbb{R}^{n+2}$.

## Main definitions

* `PaperLib.SpaceForm.wedgeNormal`: Euclidean $(n+1)$-fold exterior cross-product normal in
  $\mathbb{R}^{n+2}$.

## Main results

* `PaperLib.SpaceForm.fderiv_sphereNormal_of_chart` and
  `PaperLib.SpaceForm.isSphereBoundaryChart_shift`: spherical Weingarten differential and shifted
  boundary charts.
* `PaperLib.SpaceForm.lintegral_image_sphereChart`,
  `PaperLib.SpaceForm.integrableOn_image_sphereChart_of_continuousOn`, and
  `PaperLib.SpaceForm.setIntegral_image_sphereChart`: spherical chart Hausdorff area and Bochner
  integral change-of-variables formulas.
* `PaperLib.SpaceForm.injOn_sphereUnitNormal_of_strictConvex` and
  `PaperLib.SpaceForm.sphereUnitNormal_dual_eq_of_mem`: global Gauss-map injectivity and polar-dual
  normal reciprocity.
* `PaperLib.SpaceForm.exists_localInverse_sphereNormal` and
  `PaperLib.SpaceForm.exists_localInverse_sphereChart`: tubular local inverses for normal and chart
  parametrizations.

## References

* H. Federer, *Geometric Measure Theory*, Springer, 1969, Sec. 3.2.
* C. Gerhardt, *Curvature Problems*, International Press, 2006, Ch. 10.
* R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Cambridge, 2014.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Module Set SpaceForm TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.SpaceForm

/-! ### 0. Shared Private Frame, Curve, Measure, and Tubular-Inverse Helpers -/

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

private lemma sphereArc_unit_tangent_mem_geodesic {n : ℕ} {p₁ p₂ : SphereAmbient n}
    (hlt1 : ⟪(p₁.val : EuclideanSpace ℝ (Fin (n + 2))), (p₂.val : _)⟫ < 1)
    (hgt1 : -1 < ⟪(p₁.val : EuclideanSpace ℝ (Fin (n + 2))), (p₂.val : _)⟫) :
    let E := EuclideanSpace ℝ (Fin (n + 2)); let θ : ℝ := Real.arccos ⟪(p₁.val : E), (p₂.val : E)⟫
    ∃ u : E, 0 < θ ∧ θ < Real.pi ∧ ⟪(p₁.val : E), u⟫ = 0 ∧ ‖u‖ = 1 ∧
      (∀ w : E, ⟪(p₁.val : E), w⟫ = 0 → ⟪(p₂.val : E), w⟫ = 0 → ⟪u, w⟫ = 0) ∧
      ∀ t ∈ Ioo 0 θ, ∀ h : ‖Real.cos t • (p₁.val : E) + Real.sin t • u‖ = 1,
        (⟨⟨Real.cos t • (p₁.val : E) + Real.sin t • u,
          mem_sphere_zero_iff_norm.mpr h⟩⟩ : SphereAmbient n) ∈ sphereGeodesicSegment p₁ p₂ := by
  let E := EuclideanSpace ℝ (Fin (n + 2)); let θ : ℝ := Real.arccos ⟪(p₁.val : E), (p₂.val : E)⟫
  have hθ0 := Real.arccos_pos.mpr hlt1; have hθpi := Real.arccos_lt_pi.mpr hgt1
  have hsinθ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hcosθ : Real.cos θ = ⟪(p₁.val : E), (p₂.val : E)⟫ := Real.cos_arccos hgt1.le hlt1.le
  let u : E := (Real.sin θ)⁻¹ • ((p₂.val : E) - Real.cos θ • (p₁.val : E))
  have hu_p₁ : ⟪(p₁.val : E), u⟫ = 0 := by
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, p₁.norm_val, one_pow, mul_one, hcosθ, sub_self, mul_zero]
  have hnum : ‖(p₂.val : E) - Real.cos θ • (p₁.val : E)‖ ^ 2 = Real.sin θ ^ 2 := by
    rw [@norm_sub_sq_real, p₂.norm_val, norm_smul, p₁.norm_val, Real.norm_eq_abs, mul_one,
      inner_smul_right, real_inner_comm (p₁.val : E) (p₂.val : E), ← hcosθ, sq_abs]
    linarith [Real.sin_sq_add_cos_sq θ]
  have hu_norm : ‖u‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [one_pow, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsinθ.le), mul_pow, inv_pow,
      hnum, inv_mul_cancel₀ (pow_ne_zero 2 hsinθ.ne')])
  refine ⟨u, hθ0, hθpi, hu_p₁, hu_norm, fun w hw1 hw2 ↦ by
    dsimp only [u]; rw [real_inner_smul_left, inner_sub_left, hw2, real_inner_smul_left, hw1,
      mul_zero, sub_self, mul_zero], fun t ht _ ↦ ?_⟩
  rw [mem_sphereGeodesicSegment]
  refine ⟨Real.sin (θ - t) / Real.sin θ, Real.sin t / Real.sin θ,
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2])
      (by linarith [ht.1, hθpi])) hsinθ.le,
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le
      (by linarith [ht.2, hθpi])) hsinθ.le, ?_⟩
  change Real.cos t • (p₁.val : E) + Real.sin t • u = _
  dsimp only [u]; rw [smul_smul, smul_sub, smul_smul, Real.sin_sub, sub_div, sub_smul]
  have h1 : Real.sin θ * Real.cos t / Real.sin θ = Real.cos t := mul_div_cancel_left₀ _ hsinθ.ne'
  have h2 : Real.cos θ * Real.sin t / Real.sin θ = Real.sin t * (Real.sin θ)⁻¹ * Real.cos θ := by
    ring
  rw [h1, h2, ← div_eq_mul_inv (Real.sin t)]; abel

private lemma measurableSet_image_of_injOn_compact {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [BorelSpace Y] {f : X → Y} {K B : Set X} (hK : IsCompact K) (hf_cont : ContinuousOn f K)
    (hf_inj : InjOn f K) (hB_meas : MeasurableSet B) (hBK : B ⊆ K) :
    MeasurableSet (f '' B) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let hhe : K ≃ₜ f '' K := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn f K hf_inj)
    (hf_cont.domRestrict.codRestrict fun x ↦ mem_image_of_mem f x.2)
  rw [show f '' B = ((↑) : f '' K → Y) '' (hhe '' (((↑) : K → X) ⁻¹' B)) by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨hhe ⟨x, hBK hx⟩, mem_image_of_mem _ hx, rfl⟩
    · rintro ⟨_, ⟨⟨x, _⟩, hxB, rfl⟩, rfl⟩; exact ⟨x, hxB, rfl⟩]
  exact (MeasurableEmbedding.subtype_coe
    (hK.image_of_continuousOn hf_cont).isClosed.measurableSet).measurableSet_image.mpr
    (hhe.toMeasurableEquiv.measurableSet_image.mpr (hB_meas.preimage measurable_subtype_coe))

private lemma inner_self_fderiv_eq_zero_of_const_norm {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))} {r : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r)
    (hf : ContDiffOn ℝ ⊤ f (Metric.ball 0 r))
    (hnorm : ∀ z ∈ Metric.ball 0 r, ‖f z‖ = 1) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪fderiv ℝ f y v, f y⟫ = 0 := by
  have hd := (hf.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
  have h0 : fderiv ℝ (fun z ↦ ‖f z‖ ^ 2) y = 0 := by
    have hev : (fun z ↦ ‖f z‖ ^ 2) =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz ↦ by
        dsimp only; rw [hnorm z hz, one_pow]
    rw [hev.fderiv_eq]; simp
  have hv := congrArg (fun F : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ F v)
    (h0.symm.trans hd.hasFDerivAt.norm_sq.fderiv)
  simp only [zero_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat] at hv; rw [real_inner_comm] at hv; linarith

private lemma inner_fderiv_pair_zero_of_orth {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))} {r : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r)
    (hf : ContDiffOn ℝ ⊤ f (Metric.ball 0 r)) (hg : ContDiffOn ℝ ⊤ g (Metric.ball 0 r))
    (horth : ∀ z ∈ Metric.ball 0 r, ⟪f z, g z⟫ = 0) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪fderiv ℝ f y v, g y⟫ + ⟪f y, fderiv ℝ g y v⟫ = 0 := by
  have hdf := ((hf.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hdg := ((hg.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have h0 : fderiv ℝ (fun z ↦ ⟪f z, g z⟫) y = 0 := by
    have hev : (fun z ↦ ⟪f z, g z⟫) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz ↦ horth z hz
    rw [hev.fderiv_eq]; simp
  have hv := congrArg (fun F : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ F v)
    (h0.symm.trans (hdf.inner ℝ hdg).fderiv)
  simp only [zero_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply] at hv; linarith

private lemma sphereFrame_decomp {n : ℕ} {a b : EuclideanSpace ℝ (Fin (n + 2))}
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

private lemma sphereTube_hasFDerivAt {n : ℕ}
    {a b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))}
    (ha_cd : ContDiffAt ℝ ⊤ a 0) (hb_cd : ContDiffAt ℝ ⊤ b 0) :
    let V := EuclideanSpace ℝ (Fin n); let Dom := (V × ℝ) × ℝ
    let π11 : Dom →L[ℝ] V :=
      (ContinuousLinearMap.fst ℝ V ℝ).comp (ContinuousLinearMap.fst ℝ (V × ℝ) ℝ)
    let π12 : Dom →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ V ℝ).comp (ContinuousLinearMap.fst ℝ (V × ℝ) ℝ)
    let π2 : Dom →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (V × ℝ) ℝ
    HasFDerivAt (fun q : Dom ↦ q.2 • (Real.cos q.1.2 • a q.1.1 + Real.sin q.1.2 • b q.1.1))
      ((fderiv ℝ a 0).comp π11 + π12.smulRight (b 0) + π2.smulRight (a 0)) ((0, 0), 1) := by
  let V := EuclideanSpace ℝ (Fin n); let Dom := (V × ℝ) × ℝ; let a₀ : Dom := ((0, 0), 1)
  let π11 : Dom →L[ℝ] V := (ContinuousLinearMap.fst ℝ V ℝ).comp
    (ContinuousLinearMap.fst ℝ (V × ℝ) ℝ)
  let π12 : Dom →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ V ℝ).comp
    (ContinuousLinearMap.fst ℝ (V × ℝ) ℝ)
  let π2 : Dom →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (V × ℝ) ℝ
  have hcos : HasFDerivAt (fun q : Dom ↦ Real.cos q.1.2) (0 : Dom →L[ℝ] ℝ) a₀ := by
    have h := (Real.hasDerivAt_cos (0 : ℝ)).comp_hasFDerivAt a₀ π12.hasFDerivAt
    rw [Real.sin_zero, neg_zero, zero_smul] at h; exact h
  have hsin : HasFDerivAt (fun q : Dom ↦ Real.sin q.1.2) π12 a₀ := by
    have h := (Real.hasDerivAt_sin (0 : ℝ)).comp_hasFDerivAt a₀ π12.hasFDerivAt
    rw [Real.cos_zero, one_smul] at h; exact h
  have ha_d := HasFDerivAt.comp (g := a) (f := fun q : Dom ↦ q.1.1) a₀
    (ha_cd.differentiableAt (by simp)).hasFDerivAt π11.hasFDerivAt
  have hb_d := HasFDerivAt.comp (g := b) (f := fun q : Dom ↦ q.1.1) a₀
    (hb_cd.differentiableAt (by simp)).hasFDerivAt π11.hasFDerivAt
  refine (π2.hasFDerivAt.smul ((hcos.smul ha_d).add (hsin.smul hb_d))).congr_fderiv
    (ContinuousLinearMap.ext fun dq ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, zero_apply]
  change (1 : ℝ) • ((Real.cos 0 • fderiv ℝ a 0 dq.1.1 + (0 : ℝ) • a 0) + (Real.sin 0 •
    fderiv ℝ b 0 dq.1.1 + dq.1.2 • b 0)) + dq.2 • (Real.cos 0 • a 0 + Real.sin 0 • b 0) =
    fderiv ℝ a 0 dq.1.1 + dq.1.2 • b 0 + dq.2 • a 0
  simp [Real.cos_zero, Real.sin_zero]

private lemma sphereTube_localInverse {n : ℕ}
    {a b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))}
    (ha_cd : ContDiffAt ℝ ⊤ a 0) (hb_cd : ContDiffAt ℝ ⊤ b 0)
    (ha0 : ‖a 0‖ = 1) (hb0 : ‖b 0‖ = 1) (hab0 : ⟪a 0, b 0⟫ = 0)
    (hda_a : ∀ v, ⟪fderiv ℝ a 0 v, a 0⟫ = 0) (hda_b : ∀ v, ⟪fderiv ℝ a 0 v, b 0⟫ = 0)
    (hinj : Injective (fderiv ℝ a 0)) :
    let G : ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) → EuclideanSpace ℝ (Fin (n + 2)) :=
      fun q ↦ q.2 • (Real.cos q.1.2 • a q.1.1 + Real.sin q.1.2 • b q.1.1)
    ∃ Ψ : EuclideanSpace ℝ (Fin (n + 2)) → ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ),
      ContDiffAt ℝ ⊤ Ψ (a 0) ∧ Ψ (a 0) = ((0, 0), 1) ∧ (∀ᶠ m in 𝓝 (a 0), G (Ψ m) = m) ∧
      (∀ᶠ q in 𝓝 (((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)), (1 : ℝ)), Ψ (G q) = q) ∧
      (∀ᶠ u in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), Ψ (a u) = ((u, 0), 1)) := by
  let V := EuclideanSpace ℝ (Fin n); let E := EuclideanSpace ℝ (Fin (n + 2))
  let Dom := (V × ℝ) × ℝ; let a₀ : Dom := ((0, 0), 1)
  let G : Dom → E := fun q ↦ q.2 • (Real.cos q.1.2 • a q.1.1 + Real.sin q.1.2 • b q.1.1)
  have hG_cd : ContDiffAt ℝ ⊤ G a₀ :=
    contDiffAt_snd.smul (((Real.contDiff_cos.contDiffAt.comp a₀ (contDiffAt_snd.comp a₀
      contDiffAt_fst)).smul (ha_cd.comp a₀ (contDiffAt_fst.comp a₀ contDiffAt_fst))).add
      ((Real.contDiff_sin.contDiffAt.comp a₀ (contDiffAt_snd.comp a₀ contDiffAt_fst)).smul
        (hb_cd.comp a₀ (contDiffAt_fst.comp a₀ contDiffAt_fst))))
  let π11 : Dom →L[ℝ] V := (ContinuousLinearMap.fst ℝ V ℝ).comp
    (ContinuousLinearMap.fst ℝ (V × ℝ) ℝ)
  let π12 : Dom →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ V ℝ).comp
    (ContinuousLinearMap.fst ℝ (V × ℝ) ℝ)
  let π2 : Dom →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (V × ℝ) ℝ
  let DG_lin : Dom →L[ℝ] E := (fderiv ℝ a 0).comp π11 + π12.smulRight (b 0) + π2.smulRight (a 0)
  have hG_deriv : HasFDerivAt G DG_lin a₀ := sphereTube_hasFDerivAt ha_cd hb_cd
  have hDG_inj : Injective DG_lin := fun q₁ q₂ hq ↦ by
    have hsub : DG_lin (q₁ - q₂) = 0 := by rw [map_sub, hq, sub_self]
    set dq := q₁ - q₂; have hdq_eq : fderiv ℝ a 0 dq.1.1 + dq.1.2 • b 0 + dq.2 • a 0 = 0 := hsub
    have h1 : dq.2 = 0 := by
      have h := congrArg (fun w ↦ ⟪w, a 0⟫) hdq_eq
      simp only [inner_add_left, inner_smul_left, inner_zero_left, hda_a,
        real_inner_self_eq_norm_sq, ha0, one_pow, starRingEnd_apply, star_trivial,
        mul_one, zero_add] at h
      rw [real_inner_comm (a 0) (b 0), hab0, mul_zero, zero_add] at h; exact h
    have h2 : dq.1.2 = 0 := by
      have h := congrArg (fun w ↦ ⟪w, b 0⟫) hdq_eq
      simp only [inner_add_left, inner_smul_left, inner_zero_left, hda_b, hab0,
        real_inner_self_eq_norm_sq, hb0, one_pow, starRingEnd_apply, star_trivial,
        mul_zero, mul_one, zero_add, add_zero] at h; exact h
    have h3 : dq.1.1 = 0 := hinj <| by
      rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero] at hdq_eq
      exact hdq_eq.trans (map_zero _).symm
    exact sub_eq_zero.mp (Prod.ext (Prod.ext h3 h2) h1)
  let DG_equiv : Dom ≃L[ℝ] E := (LinearEquiv.ofInjectiveOfFinrankEq DG_lin.toLinearMap hDG_inj
    (by simp [Dom, V, E])).toContinuousLinearEquiv
  have hG_deriv' : HasFDerivAt G (DG_equiv : Dom →L[ℝ] E) a₀ := hG_deriv
  let Ψ : E → Dom := ContDiffAt.localInverse hG_cd hG_deriv' (by simp)
  have hGa0 : G a₀ = a 0 := by simp [G, a₀, Real.cos_zero, Real.sin_zero]
  have hΨ_left := (hG_cd.hasStrictFDerivAt hG_deriv' (by simp)).eventually_left_inverse
  have hΨ_u : ∀ᶠ u in 𝓝 (0 : V), Ψ (a u) = ((u, 0), 1) := by
    filter_upwards [(by fun_prop : ContinuousAt (fun u : V ↦ ((u, (0 : ℝ)), (1 : ℝ))) 0).eventually
      hΨ_left] with u hu
    change Ψ (G ((u, 0), 1)) = ((u, 0), 1) at hu
    rwa [show G ((u, 0), 1) = a u by simp [G, Real.cos_zero, Real.sin_zero]] at hu
  exact ⟨Ψ, hGa0 ▸ ContDiffAt.to_localInverse hG_cd hG_deriv' (by simp),
    hGa0 ▸ hΨ_left.self_of_nhds,
    hGa0 ▸ (hG_cd.hasStrictFDerivAt hG_deriv' (by simp)).eventually_right_inverse, hΨ_left, hΨ_u⟩

/-! ### 1. Ambient Cofactor Normal in $\mathbb{R}^{n+2}$ -/

/-- The ambient cofactor normal (generalized cross product) of $n + 1$ vectors
`w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 2))` in $\mathbb{R}^{n+2}$. -/
def wedgeNormal {n : ℕ} (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 2))) :
    EuclideanSpace ℝ (Fin (n + 2)) :=
  WithLp.toLp 2 (fun i : Fin (n + 2) ↦
    Matrix.det (Matrix.of (Fin.cons (Pi.single i (1 : ℝ)) (fun a j ↦ w a j))))

theorem wedgeNormal_apply {n : ℕ}
    (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 2))) (i : Fin (n + 2)) :
    wedgeNormal w i =
      Matrix.det (Matrix.of (Fin.cons (Pi.single i (1 : ℝ)) (fun a j ↦ w a j))) := by rfl

private lemma inner_wedgeNormal_eq_det {n : ℕ}
    (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 2))) (v : EuclideanSpace ℝ (Fin (n + 2))) :
    ⟪wedgeNormal w, v⟫ = Matrix.det (Matrix.of (Fin.cons (fun j ↦ v j) (fun a j ↦ w a j))) := by
  let M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
    Matrix.of (Fin.cons (fun j ↦ v j) (fun a j ↦ w a j))
  have hdet_sum : ∀ (S : Finset (Fin (n + 2))) (u : Fin (n + 2) → Fin (n + 2) → ℝ),
      (M.updateRow 0 (∑ i ∈ S, u i)).det = ∑ i ∈ S, (M.updateRow 0 (u i)).det := fun S u ↦ by
    classical
    induction S using Finset.induction with
    | empty => simp only [Finset.sum_empty]
               exact Matrix.det_eq_zero_of_row_eq_zero 0 (fun j ↦ by simp [Matrix.updateRow_self])
    | @insert k s hks ih =>
      rw [Finset.sum_insert hks, Matrix.det_updateRow_add, ih, Finset.sum_insert hks]
  have hM0 : M = M.updateRow 0 (∑ i : Fin (n + 2), v i • Pi.single i (1 : ℝ)) := by
    rw [show (∑ i : Fin (n + 2), v i • Pi.single i (1 : ℝ)) = fun j ↦ v j by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]; exact (Matrix.updateRow_eq_self M 0).symm
  have hupd : ∀ i : Fin (n + 2), M.updateRow 0 (Pi.single i (1 : ℝ)) =
      Matrix.of (Fin.cons (Pi.single i (1 : ℝ)) (fun a j ↦ w a j)) := fun i ↦ by
    ext r j; refine Fin.cases ?_ (fun a ↦ ?_) r <;> simp [M, Matrix.updateRow_apply]
  rw [show Matrix.det (Matrix.of (Fin.cons (fun j ↦ v j) (fun a j ↦ w a j))) = M.det from rfl,
    hM0, hdet_sum, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.det_updateRow_smul, hupd i, wedgeNormal_apply]; simp

/-- Smoothness (`ContDiff ℝ ⊤`) of the ambient cofactor normal `wedgeNormal`. -/
theorem contDiff_wedgeNormal {n : ℕ} : ContDiff ℝ ⊤ (wedgeNormal (n := n)) := by
  refine (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  let entry (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 2))) :
      Fin (n + 2) → Fin (n + 2) → ℝ :=
    Fin.cons (α := fun _ ↦ Fin (n + 2) → ℝ) (Pi.single i (1 : ℝ)) (fun a k ↦ w a k)
  rw [show (fun w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 2)) ↦
      Matrix.det (Matrix.of (Fin.cons (Pi.single i (1 : ℝ)) (fun a j ↦ w a j)))) =
      fun w ↦ ∑ σ : Equiv.Perm (Fin (n + 2)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin (n + 2), entry w (σ j) j by
    ext w; rw [Matrix.det_apply']; rfl]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul ?_
  have hprod : ∀ S : Finset (Fin (n + 2)),
      ContDiff ℝ ⊤ (fun w ↦ ∏ j ∈ S, entry w (σ j) j) := fun S ↦ by
    classical
    induction S using Finset.induction with
    | empty => simp only [Finset.prod_empty]; exact contDiff_const
    | @insert k s hks ih =>
      simp only [Finset.prod_insert hks]; refine ContDiff.mul ?_ ih
      cases hσ : σ k using Fin.cases with
      | zero => simp only [entry, Fin.cons_zero]; exact contDiff_const
      | succ a => simp only [entry, Fin.cons_succ]
                  exact (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp
                    (contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ EuclideanSpace ℝ (Fin (n + 2))) a)
  exact hprod Finset.univ

/-- The ambient cofactor normal `wedgeNormal w` is orthogonal to every input vector `w a`. -/
theorem inner_wedgeNormal_eq_zero {n : ℕ}
    (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 2))) (a : Fin (n + 1)) :
    ⟪wedgeNormal w, w a⟫ = 0 := by
  rw [inner_wedgeNormal_eq_det]
  exact Matrix.det_zero_of_row_eq (i := (0 : Fin (n + 2))) (j := a.succ)
    (Fin.succ_ne_zero a).symm (by ext j; simp)

/-- If the $n + 1$ vectors `w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 2))` are linearly
independent, then `wedgeNormal w ≠ 0`. -/
theorem wedgeNormal_ne_zero_of_linearIndependent {n : ℕ}
    {w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 2))} (hw : LinearIndependent ℝ w) :
    wedgeNormal w ≠ 0 := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 2))) := Submodule.span ℝ (Set.range w)
  have hdimW_orth : Module.finrank ℝ Wᗮ = 1 := by
    have h := W.finrank_add_finrank_orthogonal
    rw [finrank_span_eq_card hw, Fintype.card_fin, finrank_euclideanSpace_fin] at h; omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hbot ↦ by rw [hbot, finrank_bot] at hdimW_orth; omega : Wᗮ ≠ ⊥)
  have hv_orth : ∀ a : Fin (n + 1), ⟪w a, v⟫ = 0 := fun a ↦
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self a)) hv_mem
  let M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
    Matrix.of (Fin.cons (fun j ↦ v j) (fun a j ↦ w a j))
  have hrows_li : LinearIndependent ℝ M.row := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hvec : c 0 • v + ∑ a : Fin (n + 1), c a.succ • w a = 0 := by
      ext j; have hj := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      rw [Fin.sum_univ_succ] at hj; simpa [M, Finset.sum_apply] using hj
    have hc0 : c 0 = 0 := by
      have h := congrArg (fun x ↦ ⟪x, v⟫) hvec
      simp only [inner_add_left, real_inner_smul_left, sum_inner, inner_zero_left] at h
      rw [Finset.sum_eq_zero fun a _ ↦ by rw [hv_orth a, mul_zero], add_zero,
        real_inner_self_eq_norm_sq] at h
      exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne))
    refine Fin.cases hc0 (fun a ↦ ?_) i; rw [hc0, zero_smul, zero_add] at hvec
    exact Fintype.linearIndependent_iff.mp hw (fun k ↦ c k.succ) hvec a
  exact fun h0 ↦ ((Matrix.isUnit_iff_isUnit_det M).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hrows_li)).ne_zero
      (by rw [← inner_wedgeNormal_eq_det w v, h0, inner_zero_left])

/-! ### 2. Weingarten Derivative of `ν` and Shifted Charts on $\mathbb{S}^{n+1}$ -/

private lemma det_adjoint_eq {n : ℕ} (T : Module.End ℝ (EuclideanSpace ℝ (Fin n))) :
    LinearMap.det (LinearMap.adjoint T) = LinearMap.det T := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis,
    LinearMap.toMatrix_adjoint b b T, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.det_transpose]

private lemma linearMap_normDet_comp_of_isometry {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 2))}
    (hIso : ∀ v w, ⟪F v, F w⟫ = ⟪v, w⟫) (T : Module.End ℝ (EuclideanSpace ℝ (Fin n))) :
    (F ∘ₗ T).normDet = |LinearMap.det T| := by
  have hadjF : LinearMap.adjoint F ∘ₗ F = LinearMap.id := LinearMap.ext fun v ↦
    ext_inner_right ℝ fun w ↦ by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, hIso, LinearMap.id_apply]
  refine (sq_eq_sq₀ (LinearMap.normDet_nonneg _) (abs_nonneg _)).mp ?_
  have h1 := LinearMap.normDet_sq (F ∘ₗ T); rw [RCLike.ofReal_real_eq_id, id_eq] at h1
  rw [h1, show LinearMap.adjoint (F ∘ₗ T) ∘ₗ (F ∘ₗ T) = LinearMap.adjoint T ∘ₗ T from
    LinearMap.ext fun v ↦ by
      simp only [LinearMap.adjoint_comp, LinearMap.comp_apply]
      rw [show LinearMap.adjoint F (F (T v)) = T v by
        simpa [LinearMap.comp_apply] using congrArg (fun L ↦ L (T v)) hadjF],
    LinearMap.det_comp, det_adjoint_eq, sq_abs, sq]

private lemma linearMap_normDet_comp_endo {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    (T : Module.End ℝ (EuclideanSpace ℝ (Fin n))) :
    (F ∘ₗ T).normDet = F.normDet * |LinearMap.det T| := by
  refine (sq_eq_sq₀ (LinearMap.normDet_nonneg _)
    (mul_nonneg (LinearMap.normDet_nonneg _) (abs_nonneg _))).mp ?_
  have h1 := LinearMap.normDet_sq (F ∘ₗ T); have h2 := LinearMap.normDet_sq F
  rw [RCLike.ofReal_real_eq_id, id_eq] at h1 h2
  rw [h1, show LinearMap.adjoint (F ∘ₗ T) ∘ₗ (F ∘ₗ T) =
      LinearMap.adjoint T ∘ₗ ((LinearMap.adjoint F ∘ₗ F) ∘ₗ T) from
    LinearMap.ext fun v ↦ by simp [LinearMap.adjoint_comp, LinearMap.comp_apply],
    LinearMap.det_comp, LinearMap.det_comp, mul_pow, h2, det_adjoint_eq, sq_abs]; ring

/-- **Weingarten derivative formula** for a spherical boundary chart
`IsSphereBoundaryChart K p φ ν`:
`fderiv ℝ ν 0 = (fderiv ℝ φ 0).comp (LinearMap.toContinuousLinearMap (shapeOperator φ 0 (-ν 0)))`.
If all principal curvatures at `p` are positive, then `fderiv ℝ ν 0` is injective with
`normDet = ∏ i, spherePrincipalCurvatures K p i`. -/
theorem fderiv_sphereNormal_of_chart {n : ℕ} {K : Set (SphereAmbient n)} {p : SphereAmbient n}
    {φ ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))}
    (hc : IsSphereBoundaryChart K p φ ν) :
    fderiv ℝ ν 0 =
        (fderiv ℝ φ 0).comp
          (LinearMap.toContinuousLinearMap (TauCeti.shapeOperator φ 0 (-ν 0))) ∧
      ((∀ i, 0 < spherePrincipalCurvatures K p i) →
        Injective (fderiv ℝ ν 0) ∧
          ((fderiv ℝ ν 0 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin (n + 2))).normDet) =
            ∏ i : Fin n, spherePrincipalCurvatures K p i) := by
  let V := EuclideanSpace ℝ (Fin n); let E := EuclideanSpace ℝ (Fin (n + 2))
  rcases hc with ⟨r, hr, δ, hδ, U, hU_open, hpU, hφ0, hφd, hνd, hprop, hIso, huniq, hmem⟩
  have hpr0 := hprop 0 (Metric.mem_ball_self hr)
  have hφ_cd2 : ContDiffAt ℝ 2 φ 0 := (hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).of_le (by simp)
  have hφ0_orth := inner_self_fderiv_eq_zero_of_const_norm (Metric.mem_ball_self hr) hφd
    (fun z hz ↦ (hprop z hz).1)
  have hν0_orth := inner_self_fderiv_eq_zero_of_const_norm (Metric.mem_ball_self hr) hνd
    (fun z hz ↦ (hprop z hz).2.1)
  have hφν_orth : ∀ v, ⟪fderiv ℝ ν 0 v, φ 0⟫ = 0 := fun v ↦ by
    have hsum := inner_fderiv_pair_zero_of_orth (Metric.mem_ball_self hr) hφd hνd
      (fun z hz ↦ (hprop z hz).2.2.1) v
    rw [hpr0.2.2.2 v, zero_add, real_inner_comm] at hsum; exact hsum
  have hinj_φ := inj_of_isometry_fderiv hIso
  have hν_tang_orth : -ν 0 ∈ (fderiv ℝ φ 0).rangeᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨u, rfl⟩
    rw [inner_neg_right, neg_eq_zero]; exact hpr0.2.2.2 u
  have hweingarten_inner : ∀ v w : V, ⟪fderiv ℝ ν 0 v, fderiv ℝ φ 0 w⟫ =
      ⟪fderiv ℝ φ 0 (TauCeti.shapeOperator φ 0 (-ν 0) v), fderiv ℝ φ 0 w⟫ := fun v w ↦ by
    have h0 : fderiv ℝ (fun y ↦ ⟪fderiv ℝ φ y w, ν y⟫) 0 = 0 := by
      have hconst : (fun y ↦ ⟪fderiv ℝ φ y w, ν y⟫) =ᶠ[𝓝 (0 : V)] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) fun y hy ↦ (hprop y hy).2.2.2 w
      rw [hconst.fderiv_eq]; simp
    have hd_fderiv : HasFDerivAt (fun y ↦ fderiv ℝ φ y w)
        ((ContinuousLinearMap.apply ℝ E w).comp (fderiv ℝ (fderiv ℝ φ) 0)) 0 :=
      (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp 0
        ((hφ_cd2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
          (by simp)).hasFDerivAt
    have hd_ν :=
      ((hνd.contDiffAt (Metric.ball_mem_nhds 0 hr)).differentiableAt (by simp)).hasFDerivAt
    have hv := congrArg (fun F : V →L[ℝ] ℝ ↦ F v) (h0.symm.trans (hd_fderiv.inner ℝ hd_ν).fderiv)
    simp only [zero_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.apply_apply] at hv
    rw [TauCeti.inner_fderiv_shapeOperator_apply hinj_φ,
      TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal hν_tang_orth, inner_neg_left,
      real_inner_comm (fderiv ℝ φ 0 w) (fderiv ℝ ν 0 v),
      real_inner_comm (fderiv ℝ (fderiv ℝ φ) 0 v w) (ν 0)]
    linarith
  have hfderiv_eq : fderiv ℝ ν 0 = (fderiv ℝ φ 0).comp
      (LinearMap.toContinuousLinearMap (TauCeti.shapeOperator φ 0 (-ν 0))) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    set d : E := fderiv ℝ ν 0 v - fderiv ℝ φ 0 (TauCeti.shapeOperator φ 0 (-ν 0) v)
    suffices hd0 : d = 0 by exact sub_eq_zero.mp hd0
    have hdec := sphereFrame_decomp hpr0.1 hpr0.2.1 hpr0.2.2.1 hφ0_orth hpr0.2.2.2 hIso d
    have h1 : ⟪φ 0, d⟫ = 0 := by
      dsimp only [d]; rw [inner_sub_right, real_inner_comm (fderiv ℝ ν 0 v) (φ 0), hφν_orth v,
        real_inner_comm (fderiv ℝ φ 0 _) (φ 0), hφ0_orth, sub_self]
    have h2 : ⟪ν 0, d⟫ = 0 := by
      dsimp only [d]; rw [inner_sub_right, real_inner_comm (fderiv ℝ ν 0 v) (ν 0), hν0_orth v,
        real_inner_comm (fderiv ℝ φ 0 _) (ν 0), hpr0.2.2.2, sub_self]
    have h3 : ∀ j : Fin n, ⟪fderiv ℝ φ 0 (EuclideanSpace.single j 1), d⟫ = 0 := fun j ↦ by
      dsimp only [d]; rw [inner_sub_right, real_inner_comm (fderiv ℝ ν 0 v) _,
        real_inner_comm (fderiv ℝ φ 0 (TauCeti.shapeOperator φ 0 (-ν 0) v)) _,
        hweingarten_inner v (EuclideanSpace.single j 1), sub_self]
    rw [hdec, h1, h2, zero_smul, zero_smul, add_zero, zero_add]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [h3 j, zero_smul]
  refine ⟨hfderiv_eq, fun hpos ↦ ?_⟩
  have hSymm := isSymmetric_shapeOperator_of_orthonormal hφ_cd2 hIso (ν 0)
  have hdet_eq : LinearMap.det (TauCeti.shapeOperator φ 0 (-ν 0)) =
      ∏ i : Fin n, spherePrincipalCurvatures K p i := by
    rw [spherePrincipalCurvatures_eq_of_isSphereBoundaryChart
      ⟨r, hr, δ, hδ, U, hU_open, hpU, hφ0, hφd, hνd, hprop, hIso, huniq, hmem⟩ hSymm]
    simpa using hSymm.det_eq_prod_eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  refine ⟨by rw [hfderiv_eq]; exact hinj_φ.comp (((Module.End.isUnit_iff _).mp
    ((LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (hdet_eq ▸ Finset.prod_pos fun i _ ↦ hpos i).ne'))).1), ?_⟩
  rw [show (fderiv ℝ ν 0 : V →ₗ[ℝ] E) = (fderiv ℝ φ 0 : V →ₗ[ℝ] E) ∘ₗ
      (TauCeti.shapeOperator φ 0 (-ν 0)) by ext v; rw [hfderiv_eq]; rfl,
    linearMap_normDet_comp_of_isometry hIso, hdet_eq,
    abs_of_pos (Finset.prod_pos fun i _ ↦ hpos i)]

/-- **Shifted boundary chart on $\mathbb{S}^{n+1}$**: re-centering smooth chart data `(φ, ν)` at
`y₀ ∈ Metric.ball 0 r₀` where `fderiv ℝ φ y₀` is injective yields a continuous linear equivalence
`M` forming an `IsSphereBoundaryChart` at `q` (`(q.val : _) = φ y₀`), with
`sphereUnitNormal K q = ν y₀` and, when all principal curvatures at `q` are positive, injective
`fderiv ℝ ν y₀` with
`(fderiv ℝ ν y₀).normDet = (∏ i, spherePrincipalCurvatures K q i) * (fderiv ℝ φ y₀).normDet`. -/
theorem isSphereBoundaryChart_shift {n : ℕ} {K : Set (SphereAmbient n)} {q : SphereAmbient n}
    {φ ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))} {r₀ δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hφd : ContDiffOn ℝ ⊤ φ (Metric.ball 0 r₀)) (hνd : ContDiffOn ℝ ⊤ ν (Metric.ball 0 r₀))
    (hprop : ∀ y ∈ Metric.ball 0 r₀, ‖φ y‖ = 1 ∧ ‖ν y‖ = 1 ∧ ⟪φ y, ν y⟫ = 0 ∧
      ∀ v, ⟪fderiv ℝ φ y v, ν y⟫ = 0)
    (hmem : ∀ y ∈ Metric.ball 0 r₀, ∀ s ∈ Ioo (-δ₀) δ₀, ∀ x : SphereAmbient n,
      (x.val : EuclideanSpace ℝ (Fin (n + 2))) = Real.cos s • φ y + Real.sin s • ν y →
        (x ∈ K ↔ s ≤ 0))
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ Metric.ball 0 r₀)
    (hq : (q.val : EuclideanSpace ℝ (Fin (n + 2))) = φ y₀) (hinj : Injective (fderiv ℝ φ y₀)) :
    ∃ M : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      IsSphereBoundaryChart K q (fun z ↦ φ (y₀ + M z)) (fun z ↦ ν (y₀ + M z)) ∧
      sphereUnitNormal K q = ν y₀ ∧
      ((∀ i, 0 < spherePrincipalCurvatures K q i) →
        Injective (fderiv ℝ ν y₀) ∧
          ((fderiv ℝ ν y₀ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin (n + 2))).normDet) =
            (∏ i : Fin n, spherePrincipalCurvatures K q i) *
              ((fderiv ℝ φ y₀ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
                EuclideanSpace ℝ (Fin (n + 2))).normDet)) := by
  let V := EuclideanSpace ℝ (Fin n); let E := EuclideanSpace ℝ (Fin (n + 2))
  let r_sh : ℝ := r₀ - ‖y₀‖; have hr_sh : 0 < r_sh := sub_pos.mpr (mem_ball_zero_iff.mp hy₀)
  have hsh_sub : ∀ z ∈ Metric.ball (0 : V) r_sh, y₀ + z ∈ Metric.ball 0 r₀ := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    exact (norm_add_le _ _).trans_lt ((add_lt_add_right hz ‖y₀‖).trans_eq (add_sub_cancel _ _))
  let ψ : V → E := fun z ↦ φ (y₀ + z); let N : V → E := fun z ↦ ν (y₀ + z)
  have hadd_cd : ContDiff ℝ ⊤ (fun z : V ↦ y₀ + z) := contDiff_const.add contDiff_id
  have hψd : ContDiffOn ℝ ⊤ ψ (Metric.ball 0 r_sh) := hφd.comp hadd_cd.contDiffOn hsh_sub
  have hNd : ContDiffOn ℝ ⊤ N (Metric.ball 0 r_sh) := hνd.comp hadd_cd.contDiffOn hsh_sub
  have hfderiv_ψ : ∀ z ∈ Metric.ball (0 : V) r_sh, fderiv ℝ ψ z = fderiv ℝ φ (y₀ + z) :=
    fun z hz ↦ by
      have hd := (hφd.contDiffAt (isOpen_ball.mem_nhds (hsh_sub z hz))).differentiableAt (by simp)
      have hsh : HasFDerivAt (fun w : V ↦ y₀ + w) (ContinuousLinearMap.id ℝ V) z :=
        ((hasFDerivAt_const y₀ z).add (hasFDerivAt_id z)).congr_fderiv
          (ContinuousLinearMap.ext fun v ↦ by simp)
      exact (hd.hasFDerivAt.comp z hsh).fderiv.trans (by simp)
  have hunit : ∀ z ∈ Metric.ball (0 : V) r_sh,
      ‖ψ z‖ = 1 ∧ ‖N z‖ = 1 ∧ ⟪ψ z, N z⟫ = 0 ∧ ∀ v, ⟪fderiv ℝ ψ z v, N z⟫ = 0 := fun z hz ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hprop (y₀ + z) (hsh_sub z hz)
    exact ⟨h1, h2, h3, fun v ↦ by rw [hfderiv_ψ z hz]; exact h4 v⟩
  obtain ⟨M, hM, hchart⟩ := isSphereBoundaryChart_of_immersion_exists_linearEquiv hr_sh hδ₀
    (by simp [ψ, hq] : ψ 0 = (q.val : E)) hψd hNd hunit
    (by rw [hfderiv_ψ 0 (Metric.mem_ball_self hr_sh), add_zero]; exact hinj)
    (fun z hz s hs x hx ↦ hmem (y₀ + z) (hsh_sub z hz) s hs x hx)
  refine ⟨M, hchart, by simpa [N] using sphereUnitNormal_eq_of_isSphereBoundaryChart hchart,
    fun hpos ↦ ?_⟩
  obtain ⟨hinj_NM, hnormDet_NM⟩ := (fderiv_sphereNormal_of_chart hchart).2 hpos
  have hlin_shift : HasFDerivAt (fun z : V ↦ y₀ + M z) M.toContinuousLinearMap 0 :=
    ((hasFDerivAt_const y₀ 0).add M.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  have hfd_NM : fderiv ℝ (N ∘ M) 0 = (fderiv ℝ ν y₀).comp M.toContinuousLinearMap :=
    ((by simpa [map_zero] using ((hνd.contDiffAt (isOpen_ball.mem_nhds hy₀)).differentiableAt
      (by simp)).hasFDerivAt : HasFDerivAt ν (fderiv ℝ ν y₀) (y₀ + M 0)).comp 0 hlin_shift).fderiv
  have hfd_ψM : fderiv ℝ (ψ ∘ M) 0 = (fderiv ℝ φ y₀).comp M.toContinuousLinearMap :=
    ((by simpa [map_zero] using ((hφd.contDiffAt (isOpen_ball.mem_nhds hy₀)).differentiableAt
      (by simp)).hasFDerivAt : HasFDerivAt φ (fderiv ℝ φ y₀) (y₀ + M 0)).comp 0 hlin_shift).fderiv
  have hdetM_ne : |LinearMap.det (M : V →ₗ[ℝ] V)| ≠ 0 := abs_ne_zero.mpr
    ((LinearMap.isUnit_iff_isUnit_det _).mp ((Module.End.isUnit_iff _).mpr M.bijective)).ne_zero
  have hnd_φM : ((fderiv ℝ φ y₀ : V →ₗ[ℝ] E).normDet) * |LinearMap.det (M : V →ₗ[ℝ] V)| = 1 := by
    have hIso_ψM : ∀ v w, ⟪(fderiv ℝ (ψ ∘ M) 0 : V →ₗ[ℝ] E) v,
        (fderiv ℝ (ψ ∘ M) 0 : V →ₗ[ℝ] E) w⟫ = ⟪v, w⟫ := fun v w ↦ by
      rw [hfd_ψM]; change ⟪fderiv ℝ φ y₀ (M v), fderiv ℝ φ y₀ (M w)⟫ = ⟪v, w⟫
      rw [← show fderiv ℝ ψ 0 = fderiv ℝ φ y₀ by
        simpa [add_zero] using hfderiv_ψ 0 (Metric.mem_ball_self hr_sh)]; exact hM v w
    rw [← linearMap_normDet_comp_endo, ← show (fderiv ℝ (ψ ∘ M) 0 : V →ₗ[ℝ] E) =
        (fderiv ℝ φ y₀ : V →ₗ[ℝ] E) ∘ₗ (M : V →ₗ[ℝ] V) by ext v; rw [hfd_ψM]; rfl]
    simpa using linearMap_normDet_comp_of_isometry hIso_ψM LinearMap.id
  have hnd_νM : ((fderiv ℝ ν y₀ : V →ₗ[ℝ] E).normDet) * |LinearMap.det (M : V →ₗ[ℝ] V)| =
      ∏ i : Fin n, spherePrincipalCurvatures K q i := by
    rw [← linearMap_normDet_comp_endo, ← show (fderiv ℝ (N ∘ M) 0 : V →ₗ[ℝ] E) =
        (fderiv ℝ ν y₀ : V →ₗ[ℝ] E) ∘ₗ (M : V →ₗ[ℝ] V) by ext v; rw [hfd_NM]; rfl, hnormDet_NM]
  refine ⟨fun u v huv ↦ M.symm.injective (hinj_NM <| by
    rw [hfd_NM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change fderiv ℝ ν y₀ (M (M.symm u)) = fderiv ℝ ν y₀ (M (M.symm v))
    rw [M.apply_symm_apply, M.apply_symm_apply, huv]), mul_right_cancel₀ hdetM_ne ?_⟩
  rw [mul_assoc, hnd_φM, mul_one, hnd_νM]

/-! ### 3. Hausdorff Area Formula on `SphereAmbient n` Charts -/

private lemma exists_lipschitz_compact_ext_chart {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))}
    {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (hr₂₁ : r₂ < r₁) (hψd : ContDiffOn ℝ ⊤ ψ (Metric.ball 0 r₁)) :
    ∃ (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))) (C : ℝ≥0),
      LipschitzWith C Ψ ∧ (∀ y ∈ Metric.closedBall 0 r₂, Ψ y = ψ y) ∧
      (∀ y ∈ Metric.closedBall 0 r₂, fderiv ℝ Ψ y = fderiv ℝ ψ y) := by
  let V := EuclideanSpace ℝ (Fin n); let E := EuclideanSpace ℝ (Fin (n + 2))
  let rMid : ℝ := (r₂ + r₁) / 2; let rIn' : ℝ := (r₂ + rMid) / 2
  have hr₂_lt_in' : r₂ < rIn' := by dsimp only [rIn', rMid]; linarith
  let χ : ContDiffBump (0 : V) :=
    ⟨rIn', rMid, hr₂.trans hr₂_lt_in', by dsimp only [rIn', rMid]; linarith⟩
  let Ψ : V → E := fun y ↦ χ y • ψ y
  have hΨ_zero_out : ∀ y : V, rMid < dist y 0 → Ψ =ᶠ[𝓝 y] fun _ ↦ (0 : E) := fun y hdist ↦ by
    filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
      hdist] with z hz
    dsimp only [Ψ]; rw [χ.zero_of_le_dist (by simpa using hz.le), zero_smul]
  have hΨ_cd : ContDiff ℝ (2 : ℕ∞) Ψ := contDiff_iff_contDiffAt.mpr fun y ↦ by
    by_cases hy : y ∈ Metric.ball (0 : V) r₁
    · exact (χ.contDiff (n := 2)).contDiffAt.smul
        ((hψd.contDiffAt (isOpen_ball.mem_nhds hy)).of_le (by simp))
    · exact contDiffAt_const.congr_of_eventuallyEq (hΨ_zero_out y (by
        rw [mem_ball] at hy; push Not at hy; dsimp only [rMid]; linarith))
  have hsupp_fd : HasCompactSupport (fderiv ℝ Ψ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) rMid) fun y hy ↦ by
      by_contra hy_out
      exact hy (by
        rw [(hΨ_zero_out y (not_le.mp (by simpa [mem_closedBall] using hy_out))).fderiv_eq]; simp)
  obtain ⟨C₀, hC₀⟩ := hsupp_fd.exists_bound_of_continuous (hΨ_cd.continuous_fderiv (by simp))
  have hEq_ball : ∀ y ∈ Metric.ball (0 : V) rIn', Ψ y = ψ y := fun y hy ↦ by
    simp [Ψ, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
  refine ⟨Ψ, ⟨max C₀ 0, le_max_right _ _⟩, lipschitzWith_of_nnNorm_fderiv_le
    (hΨ_cd.differentiable (by simp)) fun y ↦ (hC₀ y).trans (le_max_left _ _),
    fun y hy ↦ hEq_ball y (Metric.closedBall_subset_ball hr₂_lt_in' hy), fun y hy ↦ ?_⟩
  have hev : Ψ =ᶠ[𝓝 y] ψ := Filter.eventually_of_mem
    (isOpen_ball.mem_nhds (Metric.closedBall_subset_ball hr₂_lt_in' hy)) hEq_ball
  exact hev.fderiv_eq

/-- **Hausdorff area formula (`lintegral`) on a smooth spherical chart**: for a $C^\infty$ injective
chart `ψ : B_{r₁}(0) → ℝ^{n+2}` into the unit sphere, `0 < r₂ < r₁`, a measurable set
`B ⊆ closedBall 0 r₂`, and a measurable integrand `f : SphereAmbient n → ℝ≥0∞`,
`∫⁻ x in ψS '' B, f x ∂μHE[n] =
  ∫⁻ y in B, f (ψS y) * ENNReal.ofReal (fderiv ℝ ψ y).normDet ∂volume`. -/
theorem lintegral_image_sphereChart {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))}
    {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (hr₂₁ : r₂ < r₁) (hψd : ContDiffOn ℝ ⊤ ψ (Metric.ball 0 r₁))
    (hψ_inj : InjOn ψ (Metric.ball 0 r₁)) (hψ_unit : ∀ y ∈ Metric.ball 0 r₁, ‖ψ y‖ = 1)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB_meas : MeasurableSet B)
    (hB_sub : B ⊆ Metric.closedBall 0 r₂)
    (ψS : EuclideanSpace ℝ (Fin n) → SphereAmbient n)
    (hψS : ∀ y ∈ Metric.ball 0 r₁, (ψS y).val.val = ψ y)
    {f : SphereAmbient n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in ψS '' B, f x ∂(μHE[n] : Measure (SphereAmbient n)) =
      ∫⁻ y in B, f (ψS y) *
        ENNReal.ofReal ((fderiv ℝ ψ y : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (n + 2))).normDet) ∂volume := by
  classical
  let E := EuclideanSpace ℝ (Fin (n + 2))
  let S₁ := Metric.sphere (0 : E) (1 / Real.sqrt 1)
  let e : SphereAmbient n ≃ₜ S₁ := SphereSpace.toScaledSphere (n := n + 1) zero_lt_one
  let ι : SphereAmbient n → E := fun x ↦ (e x : E)
  have hι_eq : ∀ x : SphereAmbient n, ι x = (x.val : E) := fun x ↦ by
    change (SphereSpace.toScaledSphere (n := n + 1) zero_lt_one x : E) = (x.val : E)
    rw [SphereSpace.coe_toScaledSphere_apply]; simp
  have hι_meas : Measurable ι := continuous_subtype_val.measurable.comp e.continuous.measurable
  have hmap_ι : Measure.map ι (μHE[n] : Measure (SphereAmbient n)) =
      (μHE[n] : Measure E).restrict (Set.range ((↑) : S₁ → E)) := by
    have hmap_e : Measure.map e (μHE[n] : Measure (SphereAmbient n)) = (μHE[n] : Measure S₁) :=
      Measure.ext fun s hs ↦ by
        rw [Measure.map_apply e.continuous.measurable hs,
          ← euclideanHausdorffMeasure_sphereSpace_eq (n := n + 1) (c := 1) zero_lt_one n (e ⁻¹' s),
          e.surjective.image_preimage s]
    rw [show ι = ((↑) : S₁ → E) ∘ e from rfl,
      ← Measure.map_map continuous_subtype_val.measurable e.continuous.measurable,
      hmap_e, isometry_subtype_coe.map_euclideanHausdorffMeasure]
  let fE : E → ℝ≥0∞ := fun v ↦ if hv : v ∈ Metric.sphere (0 : E) 1 then
    f ((SphereSpace.toSphereHomeomorph (n + 1) 1).symm ⟨v, hv⟩) else 0
  have hfE_meas : Measurable fE := Measurable.dite
    (hf.comp (SphereSpace.toSphereHomeomorph (n + 1) 1).symm.continuous.measurable)
    measurable_const isClosed_sphere.measurableSet
  have hfE_ι : ∀ x : SphereAmbient n, fE (ι x) = f x := fun x ↦ by
    rw [hι_eq]; simp only [fE, x.val.2, ↓reduceDIte, SphereSpace.toSphereHomeomorph_symm_apply]
  have hB_r₁ := hB_sub.trans (Metric.closedBall_subset_ball hr₂₁)
  obtain ⟨Ψ, C, hLip, hΨ_eq, hΨ_fd⟩ := exists_lipschitz_compact_ext_chart hr₂ hr₂₁ hψd
  have hΨ_inj_cb : InjOn Ψ (Metric.closedBall 0 r₂) := fun x hx y hy hxy ↦ by
    rw [hΨ_eq x hx, hΨ_eq y hy] at hxy
    exact hψ_inj (Metric.closedBall_subset_ball hr₂₁ hx) (Metric.closedBall_subset_ball hr₂₁ hy) hxy
  have himg_eq : ι '' (ψS '' B) = Ψ '' B := by
    ext v; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by rw [hΨ_eq y (hB_sub hy), hι_eq,
      hψS y (hB_r₁ hy)]⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨ψS y, ⟨y, hy, rfl⟩, by rw [hΨ_eq y (hB_sub hy), hι_eq,
      hψS y (hB_r₁ hy)]⟩
  have hΨB_meas := measurableSet_image_of_injOn_compact
    (isCompact_closedBall 0 r₂) hLip.continuous.continuousOn hΨ_inj_cb hB_meas hB_sub
  have hι_inj : Injective ι := fun x y hxy ↦ by
    rw [hι_eq, hι_eq] at hxy; exact SphereSpace.ext (Subtype.ext hxy)
  have hpre : ι ⁻¹' (Ψ '' B) = ψS '' B := by rw [← himg_eq, hι_inj.preimage_image]
  have hΨB_range : Ψ '' B ⊆ Set.range ((↑) : S₁ → E) := by
    rintro _ ⟨y, hy, rfl⟩; rw [hΨ_eq y (hB_sub hy)]
    exact ⟨⟨ψ y, by simp [S₁, hψ_unit y (hB_r₁ hy)]⟩, rfl⟩
  have harea :=
    hLip.lintegral_image_eq_lintegral_normDet_fderiv_mul hB_meas (hΨ_inj_cb.mono hB_sub) fE
  rw [finrank_euclideanSpace_fin] at harea
  rw [show ∫⁻ x in ψS '' B, f x ∂(μHE[n] : Measure (SphereAmbient n)) =
      ∫⁻ x in ι ⁻¹' (Ψ '' B), fE (ι x) ∂(μHE[n] : Measure (SphereAmbient n)) by
    rw [hpre]
    exact setLIntegral_congr_fun (hpre ▸ hΨB_meas.preimage hι_meas) fun x _ ↦ (hfE_ι x).symm,
    ← setLIntegral_map hΨB_meas hfE_meas hι_meas, hmap_ι, Measure.restrict_restrict hΨB_meas,
    inter_eq_left.mpr hΨB_range, harea]
  refine setLIntegral_congr_fun hB_meas fun y hy ↦ ?_
  rw [hΨ_fd y (hB_sub hy), hΨ_eq y (hB_sub hy), ← hψS y (hB_r₁ hy), ← hι_eq (ψS y),
    hfE_ι (ψS y), mul_comm]

private lemma continuous_linearMap_normDet {n : ℕ} :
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

private lemma continuousOn_sphereChart_map {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))} {r₁ r₂ : ℝ} (hr₂₁ : r₂ < r₁)
    (hψd : ContDiffOn ℝ ⊤ ψ (Metric.ball 0 r₁)) (ψS : EuclideanSpace ℝ (Fin n) → SphereAmbient n)
    (hψS : ∀ y ∈ Metric.ball 0 r₁, (ψS y).val.val = ψ y) :
    ContinuousOn ψS (Metric.closedBall 0 r₂) := fun y hy ↦ by
  have hcb_r₁ := Metric.closedBall_subset_ball (x := (0 : EuclideanSpace ℝ (Fin n))) hr₂₁
  exact ((SphereSpace.toSphereHomeomorph (n + 1) 1).symm.continuous.continuousAt
    |>.comp_continuousWithinAt (tendsto_subtype_rng.mpr ((hψd.continuousOn.mono hcb_r₁ y hy).congr
      (fun z hz ↦ hψS z (hcb_r₁ hz)) (hψS y (hcb_r₁ hy))).tendsto)).congr
    (fun _ _ ↦ by simp [SphereSpace.toSphereHomeomorph_symm_apply])
    (by simp [SphereSpace.toSphereHomeomorph_symm_apply])

private lemma continuousOn_fderiv_normDet {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))} {r₁ r₂ : ℝ} (hr₂₁ : r₂ < r₁)
    (hψd : ContDiffOn ℝ ⊤ ψ (Metric.ball 0 r₁)) :
    ContinuousOn (fun y ↦ ((fderiv ℝ ψ y : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (n + 2))).normDet)) (Metric.closedBall 0 r₂) :=
  continuous_linearMap_normDet.comp_continuousOn fun y hy ↦
    (((hψd.contDiffAt (isOpen_ball.mem_nhds (Metric.closedBall_subset_ball hr₂₁ hy))).of_le
      (by simp : (2 : WithTop ℕ∞) ≤ ⊤)).fderiv_right (m := (0 : ℕ∞))
        (by norm_num)).continuousAt (n := 0) |>.continuousWithinAt

/-- Any function continuous on `ψS '' Metric.closedBall 0 r₂` is `IntegrableOn` `ψS '' B`
with respect to `μHE[n]` for every measurable `B ⊆ Metric.closedBall 0 r₂`. -/
theorem integrableOn_image_sphereChart_of_continuousOn {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))}
    {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (hr₂₁ : r₂ < r₁) (hψd : ContDiffOn ℝ ⊤ ψ (Metric.ball 0 r₁))
    (hψ_inj : InjOn ψ (Metric.ball 0 r₁)) (hψ_unit : ∀ y ∈ Metric.ball 0 r₁, ‖ψ y‖ = 1)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB_meas : MeasurableSet B)
    (hB_sub : B ⊆ Metric.closedBall 0 r₂) (ψS : EuclideanSpace ℝ (Fin n) → SphereAmbient n)
    (hψS : ∀ y ∈ Metric.ball 0 r₁, (ψS y).val.val = ψ y)
    {g : SphereAmbient n → ℝ} (hg_cont : ContinuousOn g (ψS '' Metric.closedBall 0 r₂)) :
    IntegrableOn g (ψS '' B) (μHE[n] : Measure (SphereAmbient n)) := by
  let V := EuclideanSpace ℝ (Fin n); let E := EuclideanSpace ℝ (Fin (n + 2))
  have hcb_r₁ := Metric.closedBall_subset_ball (x := (0 : V)) hr₂₁
  have hψS_cont := continuousOn_sphereChart_map hr₂₁ hψd ψS hψS
  have hcb_cpt : IsCompact (Metric.closedBall (0 : V) r₂) := isCompact_closedBall 0 r₂
  have hψS_inj : InjOn ψS (Metric.closedBall 0 r₂) := fun x hx y hy hxy ↦
    hψ_inj (hcb_r₁ hx) (hcb_r₁ hy) (by rw [← hψS x (hcb_r₁ hx), ← hψS y (hcb_r₁ hy), hxy])
  have hψS_meas := measurableSet_image_of_injOn_compact hcb_cpt hψS_cont hψS_inj hB_meas hB_sub
  have : IsFiniteMeasure ((μHE[n] : Measure (SphereAmbient n)).restrict (ψS '' B)) :=
    isFiniteMeasure_restrict.mpr (by
      have h1 := lintegral_image_sphereChart hr₂ hr₂₁ hψd hψ_inj hψ_unit hB_meas hB_sub ψS hψS
        (f := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
      simp only [setLIntegral_const, one_mul] at h1; rw [h1]
      obtain ⟨M_J, _, hM_J⟩ := (hcb_cpt.image_of_continuousOn
        (continuousOn_fderiv_normDet hr₂₁ hψd)).isBounded.exists_pos_norm_le
      have hle : ∫⁻ y in B, ENNReal.ofReal ((fderiv ℝ ψ y : V →ₗ[ℝ] E).normDet) ∂volume ≤
          ENNReal.ofReal M_J * volume B := by
        rw [← setLIntegral_const]
        refine setLIntegral_mono' hB_meas fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
        simpa [Real.norm_of_nonneg (LinearMap.normDet_nonneg _)] using hM_J _ ⟨y, hB_sub hy, rfl⟩
      exact (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((measure_mono hB_sub).trans_lt hcb_cpt.measure_lt_top))).ne)
  obtain ⟨C, _, hC⟩ := ((hcb_cpt.image_of_continuousOn hψS_cont).image_of_continuousOn
    hg_cont).isBounded.exists_pos_norm_le
  refine Integrable.of_bound ((hg_cont.mono (image_mono hB_sub)).aestronglyMeasurable hψS_meas) C ?_
  filter_upwards [ae_restrict_mem hψS_meas] with x hx; exact hC _ ⟨x, image_mono hB_sub hx, rfl⟩

/-- **Hausdorff area formula (Bochner `setIntegral`) on a smooth spherical chart**: under the same
chart hypotheses as `lintegral_image_sphereChart`, for any function `g : SphereAmbient n → ℝ`
that is `IntegrableOn` `ψS '' B` with respect to `μHE[n]`,
`∫ x in ψS '' B, g x ∂μHE[n] = ∫ y in B, g (ψS y) * (fderiv ℝ ψ y).normDet ∂volume`. -/
theorem setIntegral_image_sphereChart {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))}
    {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (hr₂₁ : r₂ < r₁) (hψd : ContDiffOn ℝ ⊤ ψ (Metric.ball 0 r₁))
    (hψ_inj : InjOn ψ (Metric.ball 0 r₁)) (hψ_unit : ∀ y ∈ Metric.ball 0 r₁, ‖ψ y‖ = 1)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB_meas : MeasurableSet B)
    (hB_sub : B ⊆ Metric.closedBall 0 r₂)
    (ψS : EuclideanSpace ℝ (Fin n) → SphereAmbient n)
    (hψS : ∀ y ∈ Metric.ball 0 r₁, (ψS y).val.val = ψ y)
    {g : SphereAmbient n → ℝ}
    (hg_int : IntegrableOn g (ψS '' B) (μHE[n] : Measure (SphereAmbient n))) :
    ∫ x in ψS '' B, g x ∂(μHE[n] : Measure (SphereAmbient n)) =
      ∫ y in B, g (ψS y) *
        ((fderiv ℝ ψ y : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (n + 2))).normDet) ∂volume := by
  let V := EuclideanSpace ℝ (Fin n); let E := EuclideanSpace ℝ (Fin (n + 2))
  let J : V → ℝ := fun y ↦ (fderiv ℝ ψ y : V →ₗ[ℝ] E).normDet
  have hcb_r₁ := Metric.closedBall_subset_ball (x := (0 : V)) hr₂₁
  have hψS_cont := continuousOn_sphereChart_map hr₂₁ hψd ψS hψS
  have hψS_inj : InjOn ψS (Metric.closedBall 0 r₂) := fun x hx y hy hxy ↦
    hψ_inj (hcb_r₁ hx) (hcb_r₁ hy) (by rw [← hψS x (hcb_r₁ hx), ← hψS y (hcb_r₁ hy), hxy])
  have hψS_meas_B := measurableSet_image_of_injOn_compact
    (isCompact_closedBall 0 r₂) hψS_cont hψS_inj hB_meas hB_sub
  have hJ_cont_cb := continuousOn_fderiv_normDet hr₂₁ hψd
  have hg_int' : Integrable g ((μHE[n] : Measure (SphereAmbient n)).restrict (ψS '' B)) := hg_int
  let g' : SphereAmbient n → ℝ := hg_int'.aestronglyMeasurable.mk g
  have hg'_meas := hg_int'.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_ae := hg_int'.aestronglyMeasurable.ae_eq_mk; have hg'_int := hg_int'.congr hg_ae
  have hnull_pull : (fun y ↦ g (ψS y) * J y) =ᵐ[volume.restrict B] fun y ↦ g' (ψS y) * J y := by
    have hnull_img : (μHE[n] : Measure (SphereAmbient n)) ({x | g x ≠ g' x} ∩ ψS '' B) = 0 := by
      have h0 : ((μHE[n] : Measure (SphereAmbient n)).restrict (ψS '' B)) {x | g x ≠ g' x} = 0 :=
        ae_iff.mp hg_ae
      rwa [Measure.restrict_apply' hψS_meas_B] at h0
    obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull_img
    have harea0 := lintegral_image_sphereChart hr₂ hr₂₁ hψd hψ_inj hψ_unit hB_meas hB_sub ψS hψS
      (f := N.indicator (fun _ ↦ (1 : ℝ≥0∞))) (measurable_const.indicator hN_meas)
    rw [show ∫⁻ x in ψS '' B, N.indicator (fun _ ↦ (1 : ℝ≥0∞)) x
        ∂(μHE[n] : Measure (SphereAmbient n)) = 0 by
      rw [lintegral_indicator hN_meas, setLIntegral_const, one_mul, Measure.restrict_apply hN_meas]
      exact le_antisymm ((measure_mono inter_subset_left).trans_eq hN_zero) bot_le] at harea0
    have hae_m : AEMeasurable
        (fun y : V ↦ N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ψS y) * ENNReal.ofReal (J y))
        (volume.restrict B) :=
      ((measurable_const.indicator hN_meas).comp_aemeasurable
        ((hψS_cont.mono hB_sub).aestronglyMeasurable hB_meas).aemeasurable).mul
        (ENNReal.measurable_ofReal.comp_aemeasurable
          ((hJ_cont_cb.mono hB_sub).aestronglyMeasurable hB_meas).aemeasurable)
    filter_upwards [(lintegral_eq_zero_iff' hae_m).mp harea0.symm, ae_restrict_mem hB_meas]
      with y hy0 hyB
    change N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ψS y) * ENNReal.ofReal (J y) = 0 at hy0
    by_cases hmemN : ψS y ∈ N
    · rw [Set.indicator_of_mem hmemN, one_mul] at hy0
      simp [le_antisymm (ENNReal.ofReal_eq_zero.mp hy0) (LinearMap.normDet_nonneg _)]
    · rw [show g (ψS y) = g' (ψS y) by
        by_contra hne; exact hmemN (hN_sub ⟨hne, mem_image_of_mem ψS hyB⟩)]
  have hnonneg_eq : ∀ h : SphereAmbient n → ℝ, Measurable h → (∀ x, 0 ≤ h x) →
      Integrable h ((μHE[n] : Measure (SphereAmbient n)).restrict (ψS '' B)) →
      IntegrableOn (fun y ↦ h (ψS y) * J y) B volume ∧
      ∫ x in ψS '' B, h x ∂(μHE[n] : Measure (SphereAmbient n)) =
        ∫ y in B, h (ψS y) * J y ∂volume := fun h hh_meas hh_nn hh_int ↦ by
    have hlin_eq : ∫⁻ x in ψS '' B, ENNReal.ofReal (h x) ∂(μHE[n] : Measure (SphereAmbient n)) =
        ∫⁻ y in B, ENNReal.ofReal (h (ψS y) * J y) ∂volume :=
      (lintegral_image_sphereChart hr₂ hr₂₁ hψd hψ_inj hψ_unit hB_meas hB_sub ψS hψS
        (f := fun x ↦ ENNReal.ofReal (h x)) (ENNReal.measurable_ofReal.comp hh_meas)).trans
        (setLIntegral_congr_fun hB_meas fun y _ ↦ (ENNReal.ofReal_mul (hh_nn _)).symm)
    have hprod_asm : AEStronglyMeasurable (fun y ↦ h (ψS y) * J y) (volume.restrict B) :=
      (hh_meas.comp_aemeasurable
        ((hψS_cont.mono hB_sub).aestronglyMeasurable hB_meas).aemeasurable).aestronglyMeasurable.mul
        ((hJ_cont_cb.mono hB_sub).aestronglyMeasurable hB_meas)
    have hprod_nn : 0 ≤ᵐ[volume.restrict B] fun y ↦ h (ψS y) * J y :=
      Eventually.of_forall fun y ↦ mul_nonneg (hh_nn (ψS y)) (LinearMap.normDet_nonneg _)
    refine ⟨⟨hprod_asm, (hasFiniteIntegral_iff_ofReal hprod_nn).mpr
      (hlin_eq ▸ hh_int.lintegral_lt_top)⟩, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hh_nn)
      hh_meas.aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae hprod_nn hprod_asm, hlin_eq]
  let gPos : SphereAmbient n → ℝ := fun x ↦ max (g' x) 0
  let gNeg : SphereAmbient n → ℝ := fun x ↦ max (-g' x) 0
  have hg'_split : ∀ x, g' x = gPos x - gNeg x := fun x ↦ by
    dsimp only [gPos, gNeg]; rcases le_total 0 (g' x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  obtain ⟨hpos_intB, hpos_eq⟩ := hnonneg_eq gPos (hg'_meas.max measurable_const)
    (fun _ ↦ le_max_right _ _) hg'_int.pos_part
  obtain ⟨hneg_intB, hneg_eq⟩ := hnonneg_eq gNeg (hg'_meas.neg.max measurable_const)
    (fun _ ↦ le_max_right _ _) hg'_int.neg_part
  have hLHS_g' : ∫ x in ψS '' B, g' x ∂(μHE[n] : Measure (SphereAmbient n)) =
      (∫ x in ψS '' B, gPos x ∂(μHE[n] : Measure (SphereAmbient n))) -
        (∫ x in ψS '' B, gNeg x ∂(μHE[n] : Measure (SphereAmbient n))) := by
    rw [show g' = fun x ↦ gPos x - gNeg x from funext hg'_split]
    exact integral_sub hg'_int.pos_part hg'_int.neg_part
  rw [integral_congr_ae hg_ae, integral_congr_ae hnull_pull, hLHS_g', hpos_eq, hneg_eq,
    ← integral_sub hpos_intB hneg_intB]
  exact setIntegral_congr_fun hB_meas fun y _ ↦ by rw [hg'_split (ψS y), sub_mul]

/-! ### 4. Spherical Gauss Map Injectivity and Polar-Dual Normal Reciprocity -/

private lemma inner_chart_neg_of_strictConvex {n : ℕ} {K : Set (SphereAmbient n)}
    {p : SphereAmbient n} {φ ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))}
    (hc : IsSphereBoundaryChart K p φ ν)
    (hpos : ∀ i : Fin n, 0 < spherePrincipalCurvatures K p i) :
    ∃ r' > 0, ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r', y ≠ 0 → ⟪φ y, ν 0⟫ < 0 := by
  let V := EuclideanSpace ℝ (Fin n); let E := EuclideanSpace ℝ (Fin (n + 2))
  rcases hc with ⟨r, hr, δ, hδ, U, hU_open, hpU, hφ0, hφd, hνd, hprop, hIso, huniq, hmem⟩
  by_cases hn : n = 0
  · subst hn; exact ⟨1, zero_lt_one, fun y _ hy ↦ absurd (by ext i; exact Fin.elim0 i) hy⟩
  have hpr0 := hprop 0 (Metric.mem_ball_self hr)
  have hφ_cd2 : ContDiffAt ℝ 2 φ 0 := (hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).of_le (by simp)
  have hinj_φ := inj_of_isometry_fderiv hIso
  have hSymm := isSymmetric_shapeOperator_of_orthonormal hφ_cd2 hIso (ν 0)
  have heig := spherePrincipalCurvatures_eq_of_isSphereBoundaryChart
    ⟨r, hr, δ, hδ, U, hU_open, hpU, hφ0, hφd, hνd, hprop, hIso, huniq, hmem⟩ hSymm
  have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
  let lam : ℝ := Finset.univ.inf' hne_fin (spherePrincipalCurvatures K p)
  have hlam_pos : 0 < lam := (Finset.lt_inf'_iff hne_fin).mpr fun i _ ↦ hpos i
  have hquad_ge : ∀ v : V, lam * ‖v‖ ^ 2 ≤ ⟪TauCeti.shapeOperator φ 0 (-ν 0) v, v⟫ := fun v ↦ by
    let hn_dim : Module.finrank ℝ V = n := finrank_euclideanSpace_fin
    let bS := hSymm.eigenvectorBasis hn_dim; let c : Fin n → ℝ := fun j ↦ ⟪bS j, v⟫
    have hv_sum : v = ∑ j : Fin n, c j • bS j := by
      conv_lhs => rw [← bS.sum_repr v]; simp [c, bS.repr_apply_apply]
    have hSv_sum : TauCeti.shapeOperator φ 0 (-ν 0) v =
        ∑ j : Fin n, (c j * hSymm.eigenvalues hn_dim j) • bS j := by
      conv_lhs => rw [hv_sum, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, hSymm.apply_eigenvectorBasis hn_dim j, RCLike.ofReal_real_eq_id, id_eq,
          smul_smul]
    have hinner_orth : ∀ (a : Fin n → ℝ),
        ⟪∑ j : Fin n, a j • bS j, ∑ j : Fin n, c j • bS j⟫ = ∑ j : Fin n, a j * c j := fun a ↦ by
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
        star_trivial]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · rw [real_inner_self_eq_norm_sq, bS.orthonormal.1 j, one_pow, mul_one, mul_comm]
      · intro k _ hkj; rw [bS.orthonormal.2 hkj, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [show ⟪TauCeti.shapeOperator φ 0 (-ν 0) v, v⟫ =
        ∑ j : Fin n, hSymm.eigenvalues hn_dim j * c j ^ 2 by
      conv_lhs => rw [hSv_sum, hv_sum]; rw [hinner_orth]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring, show ‖v‖ ^ 2 = ∑ j : Fin n, c j ^ 2 by
      rw [← real_inner_self_eq_norm_sq]; conv_lhs => rw [hv_sum]; rw [hinner_orth c]
      exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (by rw [← congrFun heig j]; exact Finset.inf'_le _ (Finset.mem_univ j)) (sq_nonneg _)
  let f : V → ℝ := fun y ↦ ⟪ν 0, φ y⟫
  have hf_cd := (innerSL ℝ (ν 0)).contDiff.contDiffOn.comp hφd (mapsTo_univ _ _)
  have hf_cd2 : ContDiffAt ℝ 2 f 0 := (hf_cd.contDiffAt (Metric.ball_mem_nhds 0 hr)).of_le (by simp)
  have hfd2_cont : ContinuousAt (fderiv ℝ (fderiv ℝ f)) 0 :=
    ((hf_cd2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).fderiv_right
      (m := (0 : ℕ∞)) (by simp)).continuousAt (n := 0)
  let e : Fin n → V := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hcoord_ev : ∀ i j : Fin n,
      ∀ᶠ x in 𝓝 (0 : V), |fderiv ℝ (fderiv ℝ f) x (e i) (e j) -
        fderiv ℝ (fderiv ℝ f) 0 (e i) (e j)| < lam / (2 * (n : ℝ) ^ 2) := fun i j ↦ by
    have hcont_ij : ContinuousAt (fun x ↦ fderiv ℝ (fderiv ℝ f) x (e i) (e j)) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ (e j)).continuous.continuousAt.comp
        ((ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) (e i)).continuous.continuousAt.comp hfd2_cont)
    have hpos_eps : 0 < lam / (2 * (n : ℝ) ^ 2) :=
      div_pos hlam_pos (mul_pos two_pos (sq_pos_of_pos
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))))
    exact ((hcont_ij.sub continuousAt_const).abs).eventually (gt_mem_nhds
      (show |fderiv ℝ (fderiv ℝ f) 0 (e i) (e j) - fderiv ℝ (fderiv ℝ f) 0 (e i) (e j)| <
        lam / (2 * (n : ℝ) ^ 2) by simpa using hpos_eps))
  obtain ⟨r₁, hr₁, hr₁_prop⟩ := Metric.eventually_nhds_iff.mp
    (Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr (hcoord_ev i))
  let r' := min r r₁
  have hν_tang_orth : -ν 0 ∈ (fderiv ℝ φ 0).rangeᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨u, rfl⟩
    rw [inner_neg_right, neg_eq_zero]; exact hpr0.2.2.2 u
  have hhess0 : ∀ v : V, fderiv ℝ (fderiv ℝ f) 0 v v = -⟪TauCeti.shapeOperator φ 0 (-ν 0) v, v⟫ :=
    fun v ↦ by
      have h1 : fderiv ℝ f =ᶠ[𝓝 (0 : V)] fun y ↦ (innerSL ℝ (ν 0)).comp (fderiv ℝ φ y) :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) fun y hy ↦
          ((innerSL ℝ (ν 0)).hasFDerivAt.comp y
            ((hφd.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
          ).fderiv
      have h2 := ((hφ_cd2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
        (by simp)).hasFDerivAt
      rw [h1.fderiv_eq, show (fun y ↦ (innerSL ℝ (ν 0)).comp (fderiv ℝ φ y)) =
          (ContinuousLinearMap.compL ℝ V E ℝ (innerSL ℝ (ν 0))) ∘ fderiv ℝ φ from rfl,
        ((ContinuousLinearMap.compL ℝ V E ℝ (innerSL ℝ (ν 0))).hasFDerivAt.comp 0 h2).fderiv]
      change ⟪ν 0, fderiv ℝ (fderiv ℝ φ) 0 v v⟫ = _
      rw [← hIso, TauCeti.inner_fderiv_shapeOperator_apply hinj_φ,
        TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal hν_tang_orth,
        inner_neg_left, neg_neg]
  refine ⟨r', lt_min hr hr₁, fun y hy hy_ne ↦ ?_⟩; rw [real_inner_comm (ν 0) (φ y)]
  let h : ℝ → ℝ := fun t ↦ f (t • y); let h' : ℝ → ℝ := fun t ↦ fderiv ℝ f (t • y) y
  have hsmul_in : ∀ t ∈ Icc (0 : ℝ) 1, t • y ∈ Metric.ball (0 : V) r' := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg y) ht.2).trans_lt (mem_ball_zero_iff.mp hy)
  have hh_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h (h' t) t := fun t ht ↦ by
    have hdf : HasFDerivAt f (fderiv ℝ f (t • y)) (t • y) :=
      ((hf_cd.contDiffAt (isOpen_ball.mem_nhds (Metric.ball_subset_ball (min_le_left _ _)
        (hsmul_in t ht)))).differentiableAt (by simp)).hasFDerivAt
    exact hdf.comp_hasDerivAt t (by simpa using (hasDerivAt_id t).smul_const y)
  have hh'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h' (fderiv ℝ (fderiv ℝ f) (t • y) y y) t :=
    fun t ht ↦ (ContinuousLinearMap.apply ℝ ℝ y).hasFDerivAt.comp_hasDerivAt t
      (((((hf_cd.contDiffAt (isOpen_ball.mem_nhds (Metric.ball_subset_ball (min_le_left _ _)
        (hsmul_in t ht)))).of_le (by simp : (2 : WithTop ℕ∞) ≤ ⊤)).fderiv_right
          (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
            (by simp)).hasFDerivAt.comp_hasDerivAt t
              (by simpa using (hasDerivAt_id t).smul_const y))
  have hh'0 : h' 0 = 0 := by
    have hdf : fderiv ℝ f 0 = (innerSL ℝ (ν 0)).comp (fderiv ℝ φ 0) :=
      ((innerSL ℝ (ν 0)).hasFDerivAt.comp 0
        ((hφ_cd2.differentiableAt (by simp)).hasFDerivAt)).fderiv
    simp [h', hdf, real_inner_comm (fderiv ℝ φ 0 y) (ν 0), hpr0.2.2.2 y]
  have hh''_neg : ∀ t ∈ Ioo (0 : ℝ) 1, fderiv ℝ (fderiv ℝ f) (t • y) y y < 0 := fun t ht ↦ by
    have hy_decomp : y = ∑ i : Fin n, y i • e i := by
      have := ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' y).symm
      simpa [e, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using this
    let B : V →L[ℝ] V →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ f) (t • y) - fderiv ℝ (fderiv ℝ f) 0
    have hdiff_eval : B y y =
        ∑ i : Fin n, ∑ j : Fin n, y i * y j *
          (fderiv ℝ (fderiv ℝ f) (t • y) (e i) (e j) -
            fderiv ℝ (fderiv ℝ f) 0 (e i) (e j)) := by
      conv_lhs => rw [hy_decomp]
      simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B, sub_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have htx_lt : ∀ i j : Fin n,
        |fderiv ℝ (fderiv ℝ f) (t • y) (e i) (e j) - fderiv ℝ (fderiv ℝ f) 0 (e i) (e j)| ≤
          lam / (2 * (n : ℝ) ^ 2) := fun i j ↦
      (hr₁_prop (mem_ball.mp
        (Metric.ball_subset_ball (min_le_right _ _) (hsmul_in t ⟨ht.1.le, ht.2.le⟩))) i j).le
    have hy_coord : ∀ i : Fin n, |y i| ≤ ‖y‖ := fun i ↦
      Real.norm_eq_abs (y i) ▸ PiLp.norm_apply_le y i
    have hpert : |B y y| ≤ (lam / 2) * ‖y‖ ^ 2 := by
      rw [hdiff_eval]
      calc |∑ i : Fin n, ∑ j : Fin n, y i * y j *
              (fderiv ℝ (fderiv ℝ f) (t • y) (e i) (e j) -
                fderiv ℝ (fderiv ℝ f) 0 (e i) (e j))|
          ≤ ∑ i : Fin n, ∑ j : Fin n,
              |y i * y j * (fderiv ℝ (fderiv ℝ f) (t • y) (e i) (e j) -
                fderiv ℝ (fderiv ℝ f) 0 (e i) (e j))| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ‖y‖ * ‖y‖ * (lam / (2 * (n : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul (hy_coord i) (hy_coord j) (abs_nonneg _) (norm_nonneg _))
              (htx_lt i j) (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (lam / 2) * ‖y‖ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
            field_simp
    have hlam_y := mul_pos (half_pos hlam_pos) (sq_pos_of_pos (norm_pos_iff.mpr hy_ne))
    rw [show fderiv ℝ (fderiv ℝ f) (t • y) y y = fderiv ℝ (fderiv ℝ f) 0 y y + B y y by simp [B],
      hhess0 y]
    linarith [hquad_ge y, (abs_le.mp hpert).2]
  have hh'_neg : ∀ t ∈ Ioo (0 : ℝ) 1, h' t < 0 := fun t ht ↦ by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h' (fun s ↦
      fderiv ℝ (fderiv ℝ f) (s • y) y y) ht.1 (fun s hs ↦
        (hh'_deriv s ⟨hs.1, hs.2.trans ht.2.le⟩).continuousAt.continuousWithinAt)
      (fun s hs ↦ hh'_deriv s ⟨hs.1.le, hs.2.le.trans ht.2.le⟩)
    rw [hh'0, sub_zero, sub_zero] at hslope
    exact (div_neg_iff.mp (hslope ▸ hh''_neg c ⟨hc.1, hc.2.trans ht.2⟩)).elim
      (fun h1 ↦ absurd h1.2 (not_lt.mpr ht.1.le)) And.left
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h h' zero_lt_one (fun s hs ↦
    (hh_deriv s hs).continuousAt.continuousWithinAt) (fun s hs ↦ hh_deriv s ⟨hs.1.le, hs.2.le⟩)
  rw [show h 0 = 0 by simp [h, f, real_inner_comm (φ 0) (ν 0), hpr0.2.2.1],
    sub_zero, sub_zero, div_one] at hslope
  rw [show ⟪ν 0, φ y⟫ = h 1 by simp [h, f], ← hslope]; exact hh'_neg c hc

/-- **Injectivity of the spherical Gauss map for strictly convex bodies**: if `K ⊂ 𝕊^{n+1}` is
smooth strictly convex, geodesically convex, and contained in an open hemisphere
`sphereOpenHemisphere z`, then the outward unit normal map `sphereUnitNormal K` is injective on
`frontier K`. -/
theorem injOn_sphereUnitNormal_of_strictConvex {n : ℕ} {K : Set (SphereAmbient n)}
    {z : SphereAmbient n} (hK : IsSphereStrictConvex K) (hK_conv : IsSphereConvex K)
    (hK_hemi : K ⊆ sphereOpenHemisphere z) :
    InjOn (fun p : SphereAmbient n ↦ sphereUnitNormal K p) (frontier K) := by
  let V := EuclideanSpace ℝ (Fin n); let E := EuclideanSpace ℝ (Fin (n + 2))
  intro p₁ hp₁ p₂ hp₂ hν_eq; by_contra hp_ne
  have hp₁K : p₁ ∈ K := hK.1.1.isClosed.closure_eq ▸ hp₁.1
  have hp₂K : p₂ ∈ K := hK.1.1.isClosed.closure_eq ▸ hp₂.1
  have hne_anti : (p₂.val : E) ≠ -(p₁.val : E) := fun hanti ↦ by
    have h1 := hK_hemi hp₁K; have h2 := hK_hemi hp₂K
    change 0 < ⟪(p₁.val : E), (z.val : E)⟫ at h1; change 0 < ⟪(p₂.val : E), (z.val : E)⟫ at h2
    rw [hanti, inner_neg_left] at h2; linarith
  have hc_bounds : -1 ≤ ⟪(p₁.val : E), (p₂.val : E)⟫ ∧ ⟪(p₁.val : E), (p₂.val : E)⟫ ≤ 1 :=
    abs_le.mp (by simpa [p₁.norm_val, p₂.norm_val] using
      abs_real_inner_le_norm (p₁.val : E) (p₂.val : E))
  have hc_lt1 : ⟪(p₁.val : E), (p₂.val : E)⟫ < 1 := lt_of_le_of_ne hc_bounds.2 fun h1 ↦
    hp_ne (SphereSpace.ext (Subtype.ext
      ((inner_eq_one_iff_of_norm_eq_one p₁.norm_val p₂.norm_val).mp h1)))
  have hc_gt_neg1 : -1 < ⟪(p₁.val : E), (p₂.val : E)⟫ := lt_of_le_of_ne hc_bounds.1 fun h1 ↦ by
    have hneg : ⟪(p₁.val : E), -(p₂.val : E)⟫ = 1 := by rw [inner_neg_right, ← h1]; ring
    exact hne_anti (neg_eq_iff_eq_neg.mp ((inner_eq_one_iff_of_norm_eq_one p₁.norm_val
      (by rw [norm_neg]; exact p₂.norm_val)).mp hneg).symm)
  obtain ⟨u, hθ0, hθpi, hu_p₁, hu_norm, hu_orth_fn, hgeo⟩ :=
    sphereArc_unit_tangent_mem_geodesic hc_lt1 hc_gt_neg1
  set θ := Real.arccos ⟪(p₁.val : E), (p₂.val : E)⟫; obtain ⟨φ₁, ν₁, hc₁⟩ := hK.1.2.2 p₁ hp₁
  have hν₁_eq := sphereUnitNormal_eq_of_isSphereBoundaryChart hc₁
  obtain ⟨r', hr', hneg_chart⟩ := inner_chart_neg_of_strictConvex hc₁ (hK.2 p₁ hp₁)
  rcases hc₁ with ⟨r, hr, δ, hδ, _, _, _, hφ0, hφd, hνd, hprop, hIso, _, hmem⟩
  have hpr0 := hprop 0 (Metric.mem_ball_self hr)
  have hp₁_ν₁ : ⟪(p₁.val : E), ν₁ 0⟫ = 0 := by rw [← hφ0]; exact hpr0.2.2.1
  have hp₂_ν₁ : ⟪(p₂.val : E), ν₁ 0⟫ = 0 := by
    obtain ⟨φ₂, ν₂, hc₂⟩ := hK.1.2.2 p₂ hp₂
    have h2eq := (sphereUnitNormal_eq_of_isSphereBoundaryChart hc₂).symm.trans
      (hν_eq.symm.trans hν₁_eq)
    rcases hc₂ with ⟨r₂, hr₂, _, _, _, _, _, hφ2, _, _, hprop2, _, _, _⟩
    rw [← hφ2, ← h2eq]; exact (hprop2 0 (Metric.mem_ball_self hr₂)).2.2.1
  have hu_ν₁ : ⟪u, ν₁ 0⟫ = 0 := hu_orth_fn (ν₁ 0) hp₁_ν₁ hp₂_ν₁
  have hφ_cd := hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)
  have hν_cd := hνd.contDiffAt (Metric.ball_mem_nhds 0 hr)
  have hφ0_orth := inner_self_fderiv_eq_zero_of_const_norm (Metric.mem_ball_self hr) hφd
    (fun z hz ↦ (hprop z hz).1)
  obtain ⟨Ψ, hΨ_cd, hΨ0, hΨ_right, _, _⟩ := sphereTube_localInverse hφ_cd hν_cd hpr0.1 hpr0.2.1
    hpr0.2.2.1 hφ0_orth hpr0.2.2.2 (inj_of_isometry_fderiv hIso)
  let γ : ℝ → E := fun t ↦ Real.cos t • (p₁.val : E) + Real.sin t • u
  have hγ_cont : Continuous γ := by fun_prop
  have hγ0 : γ 0 = φ₁ 0 := by simp [γ, hφ0]
  obtain ⟨r'', hr'', hr''_pos⟩ := Metric.eventually_nhds_iff.mp
    ((hν_cd.continuousAt.inner continuousAt_const).eventually (Ioi_mem_nhds (by
      rw [real_inner_self_eq_norm_sq, hpr0.2.1]; norm_num : 0 < ⟪ν₁ 0, ν₁ 0⟫)))
  let r₀ := min r (min r' r''); let δ₀ := min δ (Real.pi / 4)
  have hr₀ := lt_min hr (lt_min hr' hr''); have hδ₀ : 0 < δ₀ := lt_min hδ (by positivity)
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < θ :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hθ0) fun _ h ↦ h.2
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (Ψ (γ t)).2 • (Real.cos (Ψ (γ t)).1.2 • φ₁ (Ψ (γ t)).1.1 +
        Real.sin (Ψ (γ t)).1.2 • ν₁ (Ψ (γ t)).1.1) = γ t :=
    nhdsWithin_le_nhds (Filter.mem_of_superset
      (hγ_cont.continuousAt.eventually (hγ0.symm ▸ hΨ_right)) fun _ h ↦ h)
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (Ψ (γ t)).1.1 ∈ Metric.ball (0 : V) r₀ ∧
      (Ψ (γ t)).1.2 ∈ Ioo (-δ₀) δ₀ ∧ 0 < (Ψ (γ t)).2 := by
    have hmem0 : Ψ (γ 0) ∈ (Metric.ball (0 : V) r₀ ×ˢ Ioo (-δ₀) δ₀) ×ˢ Ioi (0 : ℝ) := by
      rw [hγ0, hΨ0]; exact ⟨⟨Metric.mem_ball_self hr₀, neg_lt_zero.mpr hδ₀, hδ₀⟩, zero_lt_one⟩
    have h3' : ∀ᶠ t in 𝓝 (0 : ℝ),
        Ψ (γ t) ∈ (Metric.ball (0 : V) r₀ ×ˢ Ioo (-δ₀) δ₀) ×ˢ Ioi (0 : ℝ) :=
      ((hγ0.symm ▸ hΨ_cd.continuousAt).comp hγ_cont.continuousAt).preimage_mem_nhds
        (((isOpen_ball.prod isOpen_Ioo).prod isOpen_Ioi).mem_nhds hmem0)
    exact nhdsWithin_le_nhds (h3'.mono fun _ h ↦ ⟨h.1.1, h.1.2, h.2⟩)
  obtain ⟨t, ⟨⟨ht_lt, hΦΨ⟩, ⟨hy_r₀, hs_δ₀, hτ_pos⟩⟩, ht_pos⟩ :=
    (((h1.and h2).and h3).and self_mem_nhdsWithin).exists
  set y := (Ψ (γ t)).1.1; set s := (Ψ (γ t)).1.2
  have hy_r := Metric.ball_subset_ball (min_le_left _ _) hy_r₀
  have hy_r' := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy_r₀
  have hy_r'' : dist y 0 < r'' :=
    mem_ball.mp (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hy_r₀)
  have hs_δ := Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _) hs_δ₀
  have hγt_norm := norm_cos_sin_unit p₁.norm_val hu_norm hu_p₁ t; have hpr_y := hprop y hy_r
  have hτ1 : (Ψ (γ t)).2 = 1 := by
    have h := congrArg norm hΦΨ; rw [hγt_norm, norm_smul, Real.norm_of_nonneg hτ_pos.le,
      norm_cos_sin_unit hpr_y.1 hpr_y.2.1 hpr_y.2.2.1 s, mul_one] at h; exact h
  have hγt_eq : γ t = Real.cos s • φ₁ y + Real.sin s • ν₁ y := by
    rw [hτ1, one_smul] at hΦΨ; exact hΦΨ.symm
  have hs_le : s ≤ 0 := (hmem y hy_r s hs_δ _ hγt_eq).2.mp
    ((isSphereConvex_iff.mp hK_conv) p₁ hp₁K p₂ hp₂K (hgeo t ⟨ht_pos, ht_lt⟩ hγt_norm))
  have hsum_zero : Real.cos s * ⟪φ₁ y, ν₁ 0⟫ + Real.sin s * ⟪ν₁ y, ν₁ 0⟫ = 0 := by
    have h0 : ⟪γ t, ν₁ 0⟫ = 0 := by
      simp only [γ, inner_add_left, real_inner_smul_left, hp₁_ν₁, hu_ν₁, mul_zero, add_zero]
    rw [hγt_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left] at h0; exact h0
  have hcos_s_pos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hs_δ₀.1, min_le_right δ (Real.pi / 4), Real.pi_pos],
      by linarith [hs_δ₀.2, min_le_right δ (Real.pi / 4), Real.pi_pos]⟩
  have hsin_s_nonpos : Real.sin s ≤ 0 := by
    have hneg : 0 ≤ Real.sin (-s) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [hs_δ₀.1, min_le_right δ (Real.pi / 4), Real.pi_pos])
    rw [Real.sin_neg] at hneg; linarith
  have hνy_pos := hr''_pos hy_r''; have hy_zero : y = 0 := by
    by_contra hy_ne; linarith [mul_neg_of_pos_of_neg hcos_s_pos (hneg_chart y hy_r' hy_ne),
      mul_nonpos_of_nonpos_of_nonneg hsin_s_nonpos hνy_pos.le]
  have hs_zero : s = 0 := by
    rw [hy_zero, hpr0.2.2.1, mul_zero, zero_add] at hsum_zero
    have hsin0 := (mul_eq_zero.mp hsum_zero).resolve_right (hy_zero ▸ hνy_pos).ne'
    by_contra hs_ne
    have hpos_sin := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr (lt_of_le_of_ne hs_le hs_ne))
      (by linarith [hs_δ₀.1, min_le_right δ (Real.pi / 4), Real.pi_pos])
    rw [Real.sin_neg, hsin0, neg_zero] at hpos_sin; exact lt_irrefl 0 hpos_sin
  rw [hy_zero, hs_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, hφ0] at hγt_eq
  have hcos_t : Real.cos t = 1 := by
    have h := congrArg (fun w ↦ ⟪(p₁.val : E), w⟫) hγt_eq
    simp only [γ, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      p₁.norm_val, one_pow, mul_one] at h; rw [hu_p₁, mul_zero, add_zero] at h; exact h
  have hcos_lt : Real.cos t < 1 := by
    simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨ht_pos.le, (ht_lt.trans hθpi).le⟩ ht_pos
  linarith

/-- **Polar-dual normal reciprocity**: if `K ⊂ 𝕊^{n+1}` is smooth strictly convex, `p ∈ frontier K`,
`q ∈ frontier (sphereDual K)`, and `(p.val : _) = sphereUnitNormal (sphereDual K) q`, then
`(q.val : _) = sphereUnitNormal K p`. -/
theorem sphereUnitNormal_dual_eq_of_mem {n : ℕ} {K : Set (SphereAmbient n)} {p q : SphereAmbient n}
    (hK : IsSphereStrictConvex K) (hp : p ∈ frontier K) (hq : q ∈ frontier (sphereDual K))
    (hp_eq : (p.val : EuclideanSpace ℝ (Fin (n + 2))) = sphereUnitNormal (sphereDual K) q) :
    (q.val : EuclideanSpace ℝ (Fin (n + 2))) = sphereUnitNormal K p := by
  let V := EuclideanSpace ℝ (Fin n); let E := EuclideanSpace ℝ (Fin (n + 2))
  have hdual_chart : ∃ φ' ν', IsSphereBoundaryChart (sphereDual K) q φ' ν' := by
    by_contra hno
    have h0 : sphereUnitNormal (sphereDual K) q = 0 := by
      classical
      change (if h : ∃ φ' ν', IsSphereBoundaryChart (sphereDual K) q φ' ν'
        then h.choose_spec.choose 0 else 0) = 0
      exact dite_eq_right hno
    rw [h0] at hp_eq; exact SphereSpace.val_ne_zero p hp_eq
  obtain ⟨φ, ν, hc⟩ := hK.1.2.2 p hp
  rw [sphereUnitNormal_eq_of_isSphereBoundaryChart hc]
  rcases hc with ⟨r, hr, δ, hδ, _, _, _, hφ0, hφd, _, hprop, hIso, _, hmem⟩
  have hpr0 := hprop 0 (Metric.mem_ball_self hr)
  have hdual_closed : IsClosed (sphereDual K) := by
    rw [show sphereDual K = ⋂ x ∈ K, {y : SphereAmbient n | ⟪(x.val : E), (y.val : E)⟫ ≤ 0} by
      ext y; simp [mem_sphereDual_iff]]
    exact isClosed_biInter fun _ _ ↦
      isClosed_le (continuous_const.inner (continuous_sphereSpace_val (n + 1) 1)) continuous_const
  have hq_mem : q ∈ sphereDual K := hdual_closed.closure_eq ▸ hq.1
  have hpq : ⟪(p.val : E), (q.val : E)⟫ = 0 := by
    obtain ⟨φ', ν', hc'⟩ := hdual_chart
    have hν' := sphereUnitNormal_eq_of_isSphereBoundaryChart hc'
    rcases hc' with ⟨r', hr', _, _, _, _, _, hφ'0, _, _, hprop', _, _, _⟩
    rw [hp_eq, hν', ← hφ'0, real_inner_comm]; exact (hprop' 0 (Metric.mem_ball_self hr')).2.2.1
  have hq_tang : ∀ v : V, ⟪fderiv ℝ φ 0 v, (q.val : E)⟫ = 0 := fun v ↦ by
    have hg_max : IsLocalMax (fun t : ℝ ↦ ⟪(q.val : E), φ (t • v)⟫) 0 := by
      have hball : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t • v ∈ Metric.ball (0 : V) r :=
        (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
          (by simpa using Metric.ball_mem_nhds (0 : V) hr)
      filter_upwards [hball] with t ht
      set xt : SphereAmbient n := ⟨⟨φ (t • v), mem_sphere_zero_iff_norm.mpr (hprop (t • v) ht).1⟩⟩
      change ⟪(q.val : E), φ (t • v)⟫ ≤ ⟪(q.val : E), φ ((0 : ℝ) • v)⟫
      rw [zero_smul, hφ0, real_inner_comm (p.val : E) (q.val : E), hpq,
        real_inner_comm (φ (t • v)) (q.val : E)]
      exact hq_mem xt ((hmem (t • v) ht 0 ⟨neg_lt_zero.mpr hδ, hδ⟩ xt (by simp [xt])).2.mpr le_rfl)
    have hφ_d : HasFDerivAt φ (fderiv ℝ φ 0) ((0 : ℝ) • v) := by
      rw [zero_smul]
      exact ((hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).differentiableAt (by simp)).hasFDerivAt
    rw [real_inner_comm (q.val : E) (fderiv ℝ φ 0 v)]
    exact hg_max.hasDerivAt_eq_zero ((innerSL ℝ (q.val : E)).hasFDerivAt.comp_hasDerivAt 0
      (hφ_d.comp_hasDerivAt 0 (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v)))
  have hφ0_orth := inner_self_fderiv_eq_zero_of_const_norm (Metric.mem_ball_self hr) hφd
    (fun z hz ↦ (hprop z hz).1)
  have hq_span : (q.val : E) = ⟪ν 0, (q.val : E)⟫ • ν 0 := by
    have hdec := sphereFrame_decomp hpr0.1 hpr0.2.1 hpr0.2.2.1 hφ0_orth hpr0.2.2.2 hIso (q.val : E)
    rw [hφ0, hpq, zero_smul, zero_add, Finset.sum_eq_zero fun j _ ↦ by
      rw [hq_tang (EuclideanSpace.single j 1), zero_smul], add_zero] at hdec; exact hdec
  have hc_sq : ⟪ν 0, (q.val : E)⟫ ^ 2 = 1 := by
    have hn := q.norm_val; rw [hq_span, norm_smul, Real.norm_eq_abs, hpr0.2.1, mul_one] at hn
    nlinarith [sq_abs ⟪ν 0, (q.val : E)⟫]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hc_sq.trans (one_pow 2).symm) with h1 | h1
  · rw [hq_span, h1, one_smul]
  · exfalso; let s : ℝ := min (δ / 2) (Real.pi / 4)
    have hs_pos := lt_min (half_pos hδ) (by positivity : 0 < Real.pi / 4)
    have hs_lt_δ : s < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hs_lt_pi : s < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
    set xs : SphereAmbient n := ⟨⟨Real.cos (-s) • φ 0 + Real.sin (-s) • ν 0,
      mem_sphere_zero_iff_norm.mpr (norm_cos_sin_unit hpr0.1 hpr0.2.1 hpr0.2.2.1 (-s))⟩⟩
    have hle := hq_mem xs ((hmem 0 (Metric.mem_ball_self hr) (-s)
      ⟨by linarith, by linarith⟩ xs rfl).2.mpr (by linarith))
    rw [show ⟪(xs.val : E), (q.val : E)⟫ = Real.sin s by
      change ⟪Real.cos (-s) • φ 0 + Real.sin (-s) • ν 0, (q.val : E)⟫ = Real.sin s
      rw [hq_span, h1, neg_one_smul, inner_neg_right, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, hpr0.2.2.1, real_inner_self_eq_norm_sq, hpr0.2.1, one_pow, mul_zero,
        zero_add, mul_one, Real.sin_neg, neg_neg]] at hle
    exact not_lt_of_ge hle (Real.sin_pos_of_pos_of_lt_pi hs_pos hs_lt_pi)

/-! ### 5. Tubular Local Inverses for Normal and Chart Parametrizations -/

/-- **Tubular-normal local inverse**: for a spherical boundary chart `IsSphereBoundaryChart K p φ ν`
whose principal curvatures at `p` are all strictly positive, the normal-tubular map
`G ((u, s), r) := r • (Real.cos s • ν u + Real.sin s • φ u)` has invertible differential at
`((0, 0), 1)`, yielding a `ContDiffAt ℝ ⊤` local inverse `Ψ` at `ν 0` with `Ψ (ν u) = ((u, 0), 1)`
for `u` in a neighborhood of `0`. -/
theorem exists_localInverse_sphereNormal {n : ℕ} {K : Set (SphereAmbient n)}
    {p : SphereAmbient n} {φ ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))}
    (hc : IsSphereBoundaryChart K p φ ν)
    (hpos : ∀ i : Fin n, 0 < spherePrincipalCurvatures K p i) :
    let G : ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) → EuclideanSpace ℝ (Fin (n + 2)) :=
      fun q ↦ q.2 • (Real.cos q.1.2 • ν q.1.1 + Real.sin q.1.2 • φ q.1.1)
    ∃ Ψ : EuclideanSpace ℝ (Fin (n + 2)) → ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ),
      ContDiffAt ℝ ⊤ Ψ (ν 0) ∧ Ψ (ν 0) = ((0, 0), 1) ∧
      (∀ᶠ m in 𝓝 (ν 0), G (Ψ m) = m) ∧
      (∀ᶠ q in 𝓝 (((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)), (1 : ℝ)), Ψ (G q) = q) ∧
      (∀ᶠ u in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), Ψ (ν u) = ((u, 0), 1)) := by
  obtain ⟨hinj_ν, _⟩ := (fderiv_sphereNormal_of_chart hc).2 hpos
  rcases hc with ⟨r, hr, _, _, _, _, _, _, hφd, hνd, hprop, _, _, _⟩
  have hpr0 := hprop 0 (Metric.mem_ball_self hr)
  have hν0_orth := inner_self_fderiv_eq_zero_of_const_norm (Metric.mem_ball_self hr) hνd
    (fun z hz ↦ (hprop z hz).2.1)
  have hφν_orth : ∀ v, ⟪fderiv ℝ ν 0 v, φ 0⟫ = 0 := fun v ↦ by
    have hsum := inner_fderiv_pair_zero_of_orth (Metric.mem_ball_self hr) hφd hνd
      (fun z hz ↦ (hprop z hz).2.2.1) v
    rw [hpr0.2.2.2 v, zero_add, real_inner_comm] at hsum; exact hsum
  exact sphereTube_localInverse (hνd.contDiffAt (Metric.ball_mem_nhds 0 hr))
    (hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)) hpr0.2.1 hpr0.1
    (by rw [real_inner_comm]; exact hpr0.2.2.1) hν0_orth hφν_orth hinj_ν

/-- **Tubular-chart local inverse**: for a spherical boundary chart `IsSphereBoundaryChart K p φ ν`,
the boundary-tubular map `G ((u, s), r) := r • (Real.cos s • φ u + Real.sin s • ν u)` has
invertible differential at `((0, 0), 1)`, yielding a `ContDiffAt ℝ ⊤` local inverse `Ψ` at `φ 0`
with `Ψ (φ u) = ((u, 0), 1)` for `u` in a neighborhood of `0`. -/
theorem exists_localInverse_sphereChart {n : ℕ} {K : Set (SphereAmbient n)}
    {p : SphereAmbient n} {φ ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))}
    (hc : IsSphereBoundaryChart K p φ ν) :
    let G : ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) → EuclideanSpace ℝ (Fin (n + 2)) :=
      fun q ↦ q.2 • (Real.cos q.1.2 • φ q.1.1 + Real.sin q.1.2 • ν q.1.1)
    ∃ Ψ : EuclideanSpace ℝ (Fin (n + 2)) → ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ),
      ContDiffAt ℝ ⊤ Ψ (φ 0) ∧ Ψ (φ 0) = ((0, 0), 1) ∧
      (∀ᶠ m in 𝓝 (φ 0), G (Ψ m) = m) ∧
      (∀ᶠ q in 𝓝 (((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)), (1 : ℝ)), Ψ (G q) = q) ∧
      (∀ᶠ u in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), Ψ (φ u) = ((u, 0), 1)) := by
  rcases hc with ⟨r, hr, _, _, _, _, _, _, hφd, hνd, hprop, hIso, _, _⟩
  have hpr0 := hprop 0 (Metric.mem_ball_self hr)
  have hφ0_orth := inner_self_fderiv_eq_zero_of_const_norm (Metric.mem_ball_self hr) hφd
    (fun z hz ↦ (hprop z hz).1)
  exact sphereTube_localInverse (hφd.contDiffAt (Metric.ball_mem_nhds 0 hr))
    (hνd.contDiffAt (Metric.ball_mem_nhds 0 hr)) hpr0.1 hpr0.2.1 hpr0.2.2.1 hφ0_orth
    hpr0.2.2.2 (inj_of_isometry_fderiv hIso)

end PaperLib.SpaceForm
