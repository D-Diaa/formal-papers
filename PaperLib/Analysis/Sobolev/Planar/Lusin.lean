module

public import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
public import TauCeti.Analysis.Sobolev.Local.Basic

import PaperLib.Analysis.CoronaCauchyBeltrami.QuasiconformalLusin
import PaperLib.Analysis.Sobolev.Planar.Acl
import PaperLib.Analysis.Sobolev.Planar.Stepanov
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.Isoperimetric
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Weak-Classical Differentials, Malý–Martio Lusin `(N)`, Planar Area Formula, and Isoperimetry

This module establishes the core topological, measure-theoretic, and geometric consequences of
Sobolev and ACL regularity for continuous injective planar maps `f : ℂ → ℂ` on open domains
`Ω ⊆ ℂ`:

1. **Invariance of domain homeomorphism**: every continuous injection `f` on an open set `Ω ⊆ ℂ`
   maps `Ω` onto an open set `f '' Ω` and restricts to a homeomorphism `Ω ≃ₜ (f '' Ω)`.
2. **Weak vs. classical Fréchet differential**: combining Cartesian ACL
   (`PaperLib.Complex.isACLOn_of_hasWeakFDerivOn`), slice derivative identification
   (`PaperLib.Complex.ae_cartesian_deriv_of_hasWeakFDerivOn`), and Gehring–Lehto
   (`PaperLib.Complex.ae_differentiableAt_of_isACLOn_injOn`), any continuous injection on `Ω` with
   a weak Fréchet derivative `D` is classically `ℝ`-differentiable almost everywhere on `Ω` with
   `D = fderiv ℝ f` almost everywhere on `Ω`. In particular, for `1 ≤ p` and
   `TauCeti.MemWkpLoc p Ω 1 f`, `fderiv ℝ f` lies in `TauCeti.MemLpLoc p Ω`, and for `2 ≤ p`,
   `‖fderiv ℝ f ·‖ ^ 2` is locally integrable on `Ω`.
3. **Malý–Martio Corollary B (Lusin's condition `(N)`)**: every continuous injective map in
   `TauCeti.MemWkpLoc 2 Ω 1 f` maps Lebesgue-null subsets of `Ω` to Lebesgue-null sets.
4. **Planar area formula and Jacobian integrability**: for a continuous injection on `Ω` that is
   `ℝ`-differentiable almost everywhere and satisfies Lusin's `(N)` condition on `Ω`, images of
   measurable subsets `E ⊆ Ω` are measurable with
   `∫⁻ z in E, ENNReal.ofReal |complexJacobian f z| = volume (f '' E)`, `complexJacobian f` is
   locally integrable on `Ω`, and when `0 ≤ complexJacobian f` a.e. on `Ω` the signed integral
   over any measurable `E` with compact closure in `Ω` equals `volume.real (f '' E)`.
5. **Jordan disk images, enclosure bounds, and circular isoperimetry**: for any closed disc
   `Metric.closedBall z₀ r ⊆ Ω` (`0 < r`), `f '' Metric.sphere z₀ r` is a Jordan curve whose
   inside `TauCeti.filledHull (f '' Metric.sphere z₀ r) \ (f '' Metric.sphere z₀ r)` equals
   `f '' Metric.ball z₀ r` (hence has positive finite area), obeying inner/outer disc enclosure
   bounds and the isoperimetric inequality `4π |f(B(z₀, r))| ≤ μHE[1](f(S(z₀, r)))²` together with
   its absolutely continuous arc-length form.
6. **Positive and negative witnesses**: verifies Lusin `(N)` and the exact area formula on
   `Complex.affineBeltramiMap c` (`‖c‖ < 1`), and shows failure of the area formula without
   injectivity (`z ↦ z^2`, `z ↦ (z.re : ℂ)`) and of the signed area formula without `0 ≤ J_f`
   (`conj`).

## Main declarations

- `PaperLib.Complex.isOpen_image_of_continuousOn_injOn`,
  `PaperLib.Complex.imageHomeomorph`,
  `PaperLib.Complex.imageHomeomorph_apply`,
  `PaperLib.Complex.imageHomeomorph_symm_mem`,
  `PaperLib.Complex.imageHomeomorph_apply_symm`: invariance of domain homeomorphism.
- `PaperLib.Complex.ae_differentiableAt_and_weakFDeriv_eq_fderiv_of_hasWeakFDerivOn`,
  `PaperLib.Complex.ae_differentiableAt_and_memLpLoc_fderiv_of_memWkpLoc`,
  `PaperLib.Complex.locallyIntegrableOn_norm_fderiv_sq_of_memWkpLoc`: weak-classical differential
  identification and local `L^p`/`L^2` integrability.
- `PaperLib.Complex.volume_image_eq_zero_of_memWkpLoc_two_continuousOn_injOn`: Malý–Martio
  Lusin `(N)` theorem in `W^{1,2}_{loc}`.
- `PaperLib.Complex.measurableSet_image_of_continuousOn_injOn`,
  `PaperLib.Complex.lintegral_abs_complexJacobian_eq_volume_image`,
  `PaperLib.Complex.integrableOn_complexJacobian_of_isCompact`,
  `PaperLib.Complex.locallyIntegrableOn_complexJacobian`,
  `PaperLib.Complex.lintegral_complexJacobian_eq_volume_image`,
  `PaperLib.Complex.integral_complexJacobian_eq_volume_real_image`: planar area formula and
  Jacobian integrability.
- `PaperLib.Complex.isJordanCurve_image_sphere`,
  `PaperLib.Complex.image_ball_eq_filledHull_sdiff`,
  `PaperLib.Complex.volume_image_ball_lt_top_of_continuousOn_injOn`,
  `PaperLib.Complex.volume_real_image_ball_pos`,
  `PaperLib.Complex.ball_subset_image_ball_of_continuousOn_injOn`,
  `PaperLib.Complex.pi_mul_sq_le_volume_real_image_ball`,
  `PaperLib.Complex.image_ball_subset_closedBall_of_continuousOn_injOn`,
  `PaperLib.Complex.volume_real_image_ball_le_pi_mul_sq`,
  `PaperLib.Complex.ofReal_four_pi_mul_volume_image_ball_le_hausdorff`,
  `PaperLib.Complex.four_pi_mul_volume_real_image_ball_le_integral_norm_deriv`: Jordan disk image,
  enclosure bounds, and isoperimetric inequalities.
- `PaperLib.Complex.volume_image_eq_zero_affineBeltramiMap`,
  `PaperLib.Complex.not_area_formula_sq_on_ball`,
  `PaperLib.Complex.not_signed_area_formula_conj_on_ball`,
  `PaperLib.Complex.not_volume_real_image_ball_pos_re`: positive and negative witnesses.

## References

- K. Astala, T. Iwaniec, and G. Martin, *Elliptic Partial Differential Equations and
  Quasiconformal Mappings in the Plane*, Princeton Mathematical Series 48, Princeton University
  Press, 2008, doi:10.1515/9781400830114.
- L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised
  Edition, Textbooks in Mathematics, CRC Press, 2015, doi:10.1201/b18333.
- J. Malý and O. Martio, *Lusin's condition (N) and mappings of the class $W^{1,n}$*, J. Reine
  Angew. Math. 458 (1995), 19–36, doi:10.1515/crll.1995.458.19.
- J. Malý, D. Swanson, and W. P. Ziemer, *The co-area formula for Sobolev mappings*, Trans. Amer.
  Math. Soc. 355 (2003), no. 2, 477–492, doi:10.1090/s0002-9947-02-03091-x.
-/

public section

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ENNReal NNReal Topology

namespace PaperLib.Complex

/-! ### Part 1: Invariance of domain homeomorphism -/

section InvarianceOfDomainHomeomorph

/-- **Invariance of domain in `ℂ`**: a continuous injective map on an open subset `Ω ⊆ ℂ` has
open image `f '' Ω`. -/
theorem isOpen_image_of_continuousOn_injOn {Ω : Set ℂ} {f : ℂ → ℂ} (hΩ : IsOpen Ω)
    (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω) : IsOpen (f '' Ω) :=
  hΩ.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) hf hinj rfl

/-- The homeomorphism `Ω ≃ₜ (f '' Ω)` induced by a continuous injection `f` on an open set
`Ω ⊆ ℂ`, obtained via Brouwer's invariance of domain. -/
noncomputable def imageHomeomorph {Ω : Set ℂ} {f : ℂ → ℂ}
    (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω) : Ω ≃ₜ (f '' Ω) where
  toEquiv := Equiv.Set.imageOfInjOn f Ω hinj
  continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp hf).subtype_mk _
  continuous_invFun := by
    rw [continuous_def]
    intro U hU
    change IsOpen ((Equiv.Set.imageOfInjOn f Ω hinj).symm ⁻¹' U)
    have heq : (Equiv.Set.imageOfInjOn f Ω hinj).symm ⁻¹' U =
        ((↑) : (f '' Ω) → ℂ) ⁻¹' (f '' (((↑) : Ω → ℂ) '' U)) := by
      rw [← Equiv.image_eq_preimage_symm]
      ext ⟨w, hw⟩
      simp only [mem_image, Subtype.exists, mem_preimage]
      constructor
      · rintro ⟨z, hzΩ, hzU, hz_eq⟩
        refine ⟨z, ⟨z, hzΩ, hzU, rfl⟩, ?_⟩
        exact congrArg Subtype.val hz_eq
      · rintro ⟨z, ⟨z', hz'Ω, hz'U, rfl⟩, hfz⟩
        refine ⟨z', hz'Ω, hz'U, ?_⟩
        exact Subtype.ext hfz
    rw [heq]
    have hU_open : IsOpen (((↑) : Ω → ℂ) '' U) := hΩ.isOpenMap_subtype_val U hU
    have hU_sub : ((↑) : Ω → ℂ) '' U ⊆ Ω := by
      rintro _ ⟨z, -, rfl⟩
      exact z.2
    exact (isOpen_image_of_continuousOn_injOn hU_open (hf.mono hU_sub)
      (hinj.mono hU_sub)).preimage continuous_subtype_val

/-- Forward evaluation of `PaperLib.Complex.imageHomeomorph`. -/
@[simp]
lemma imageHomeomorph_apply {Ω : Set ℂ} {f : ℂ → ℂ}
    (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω) (z : Ω) :
    (imageHomeomorph hΩ hf hinj z : ℂ) = f z.1 := by rfl

/-- Domain membership of the inverse of `PaperLib.Complex.imageHomeomorph`. -/
lemma imageHomeomorph_symm_mem {Ω : Set ℂ} {f : ℂ → ℂ}
    (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω) (w : f '' Ω) :
    ((imageHomeomorph hΩ hf hinj).symm w : ℂ) ∈ Ω :=
  ((imageHomeomorph hΩ hf hinj).symm w).2

/-- Inverse cancellation evaluation `f (e.symm w).1 = w.1` for
`PaperLib.Complex.imageHomeomorph`. -/
lemma imageHomeomorph_apply_symm {Ω : Set ℂ} {f : ℂ → ℂ}
    (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω) (w : f '' Ω) :
    f ((imageHomeomorph hΩ hf hinj).symm w).1 = w.1 := by
  have h := (imageHomeomorph hΩ hf hinj).apply_symm_apply w
  exact (imageHomeomorph_apply hΩ hf hinj _).symm.trans (congrArg Subtype.val h)

end InvarianceOfDomainHomeomorph

/-! ### Part 2: Weak vs. classical Fréchet differential -/

section WeakVsClassical

private lemma ae_weakFDeriv_eq_fderiv_on_closedComplexRect {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {f : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ} (hf : ContinuousOn f Ω)
    (hweak : TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ f D)
    (hdiff : ∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hrect : closedComplexRect a₁ b₁ a₂ b₂ ⊆ Ω) :
    D =ᵐ[volume.restrict (closedComplexRect a₁ b₁ a₂ b₂)] fderiv ℝ f := by
  set R : Set ℂ := closedComplexRect a₁ b₁ a₂ b₂
  have hR_eq : R = Icc a₁ b₁ ×ℂ Icc a₂ b₂ := by
    ext z
    simp only [R, mem_closedComplexRect_iff, _root_.Complex.mem_reProdIm]
  have hDR : IntegrableOn D R volume :=
    hweak.locallyIntegrableOn_deriv.integrableOn_compact_subset hrect
      (isCompact_closedComplexRect a₁ b₁ a₂ b₂)
  have hD_aesm : AEStronglyMeasurable D (volume.restrict R) := hDR.aestronglyMeasurable
  let D' : ℂ → ℂ →L[ℝ] ℂ := hD_aesm.mk D
  have hD'_meas : Measurable D' := hD_aesm.stronglyMeasurable_mk.measurable
  have hDD' : D =ᵐ[volume.restrict R] D' := hD_aesm.ae_eq_mk
  have hdiff_R : ∀ᵐ z : ℂ ∂volume.restrict R, DifferentiableAt ℝ f z :=
    ae_mono (Measure.restrict_mono hrect le_rfl) hdiff
  obtain ⟨hcart_x, hcart_y⟩ := ae_cartesian_deriv_of_hasWeakFDerivOn hΩ hf hweak ha₁ ha₂ hrect
  have hmp : MeasurePreserving _root_.Complex.measurableEquivRealProd (volume.restrict R)
      ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) := by
    rw [hR_eq]
    exact _root_.Complex.measurePreserving_measurableEquivRealProd_reProdIm
      measurableSet_Icc measurableSet_Icc
  have hmap_meas : Measurable (fun q : ℝ × ℝ ↦ (q.1 : ℂ) + (q.2 : ℂ) * I) :=
    ((continuous_ofReal.comp continuous_fst).add
      ((continuous_ofReal.comp continuous_snd).mul continuous_const)).measurable
  have h_one : ∀ᵐ z : ℂ ∂volume.restrict R, D z 1 = fderiv ℝ f z 1 := by
    have h_ae_ae : ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
        ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
          D' ((x : ℂ) + (y : ℂ) * I) 1 = fderiv ℝ f ((x : ℂ) + (y : ℂ) * I) 1 := by
      filter_upwards [hcart_x, ae_ae_horiz_of_ae_closedComplexRect hDD',
        ae_ae_horiz_of_ae_closedComplexRect hdiff_R] with y hy_c hy_D hy_d
      filter_upwards [hy_c, hy_D, hy_d] with x hx_c hx_D hx_d
      have hγ : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * I) 1 x := by
        simpa using (_root_.Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
      have hcomp := hx_d.hasFDerivAt.comp_hasDerivAt x hγ
      rw [← hx_D, ← hx_c]
      exact hcomp.deriv
    have hmeas_set : MeasurableSet {q : ℝ × ℝ |
        D' ((q.1 : ℂ) + (q.2 : ℂ) * I) 1 = fderiv ℝ f ((q.1 : ℂ) + (q.2 : ℂ) * I) 1} := by
      have hm1 : Measurable (fun q : ℝ × ℝ ↦ D' ((q.1 : ℂ) + (q.2 : ℂ) * I) 1) :=
        (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.measurable.comp
          (hD'_meas.comp hmap_meas)
      have hm2 : Measurable (fun q : ℝ × ℝ ↦ fderiv ℝ f ((q.1 : ℂ) + (q.2 : ℂ) * I) 1) :=
        (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.measurable.comp
          ((measurable_fderiv ℝ f).comp hmap_meas)
      exact measurableSet_eq_fun hm1 hm2
    have h_prod : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Icc a₁ b₁)).prod
        (volume.restrict (Icc a₂ b₂))),
        D' ((q.1 : ℂ) + (q.2 : ℂ) * I) 1 = fderiv ℝ f ((q.1 : ℂ) + (q.2 : ℂ) * I) 1 :=
      (Measure.ae_prod_iff_ae_ae hmeas_set).mpr
        ((Measure.ae_ae_comm hmeas_set).mpr h_ae_ae)
    have hD'_one : ∀ᵐ z : ℂ ∂volume.restrict R, D' z 1 = fderiv ℝ f z 1 := by
      filter_upwards [hmp.quasiMeasurePreserving.ae h_prod] with z hz
      simpa [_root_.Complex.re_add_im] using hz
    filter_upwards [hDD', hD'_one] with z hzD hz1
    rw [hzD, hz1]
  have h_I : ∀ᵐ z : ℂ ∂volume.restrict R, D z I = fderiv ℝ f z I := by
    have h_ae_ae : ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
        ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
          D' ((x : ℂ) + (y : ℂ) * I) I = fderiv ℝ f ((x : ℂ) + (y : ℂ) * I) I := by
      filter_upwards [hcart_y, ae_ae_vert_of_ae_closedComplexRect hDD',
        ae_ae_vert_of_ae_closedComplexRect hdiff_R] with x hx_c hx_D hx_d
      filter_upwards [hx_c, hx_D, hx_d] with y hy_c hy_D hy_d
      have hγ : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) I y := by
        simpa using ((_root_.Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
      have hcomp := hy_d.hasFDerivAt.comp_hasDerivAt y hγ
      rw [← hy_D, ← hy_c]
      exact hcomp.deriv
    have hmeas_set : MeasurableSet {q : ℝ × ℝ |
        D' ((q.1 : ℂ) + (q.2 : ℂ) * I) I = fderiv ℝ f ((q.1 : ℂ) + (q.2 : ℂ) * I) I} := by
      have hm1 : Measurable (fun q : ℝ × ℝ ↦ D' ((q.1 : ℂ) + (q.2 : ℂ) * I) I) :=
        (ContinuousLinearMap.apply ℝ ℂ I).continuous.measurable.comp (hD'_meas.comp hmap_meas)
      have hm2 : Measurable (fun q : ℝ × ℝ ↦ fderiv ℝ f ((q.1 : ℂ) + (q.2 : ℂ) * I) I) :=
        (ContinuousLinearMap.apply ℝ ℂ I).continuous.measurable.comp
          ((measurable_fderiv ℝ f).comp hmap_meas)
      exact measurableSet_eq_fun hm1 hm2
    have h_prod : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Icc a₁ b₁)).prod
        (volume.restrict (Icc a₂ b₂))),
        D' ((q.1 : ℂ) + (q.2 : ℂ) * I) I = fderiv ℝ f ((q.1 : ℂ) + (q.2 : ℂ) * I) I :=
      (Measure.ae_prod_iff_ae_ae hmeas_set).mpr h_ae_ae
    have hD'_I : ∀ᵐ z : ℂ ∂volume.restrict R, D' z I = fderiv ℝ f z I := by
      filter_upwards [hmp.quasiMeasurePreserving.ae h_prod] with z hz
      simpa [_root_.Complex.re_add_im] using hz
    filter_upwards [hDD', hD'_I] with z hzD hzI
    rw [hzD, hzI]
  filter_upwards [h_one, h_I] with z hz1 hzI
  apply ContinuousLinearMap.coe_injective
  apply _root_.Complex.basisOneI.ext
  intro i
  fin_cases i <;> simp [_root_.Complex.coe_basisOneI, hz1, hzI]

private lemma ae_differentiableAt_and_weakFDeriv_eq_fderiv_of_acl
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ}
    (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω) (hacl : IsACLOn Ω f)
    (hweak : TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ f D) :
    (∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z) ∧
      D =ᵐ[volume.restrict Ω] fderiv ℝ f := by
  have hdiff : ∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z :=
    ae_differentiableAt_of_isACLOn_injOn hΩ hf hinj hacl
      hweak.locallyIntegrableOn_deriv.norm
      (fun _ _ _ _ ha₁ ha₂ hrect ↦
        (ae_cartesian_deriv_of_hasWeakFDerivOn hΩ hf hweak ha₁ ha₂ hrect).1)
      (fun _ _ _ _ ha₁ ha₂ hrect ↦
        (ae_cartesian_deriv_of_hasWeakFDerivOn hΩ hf hweak ha₁ ha₂ hrect).2)
  refine ⟨hdiff, ?_⟩
  let T : Set (ℚ × ℚ × ℚ × ℚ) := {q | q.1 < q.2.1 ∧ q.2.2.1 < q.2.2.2 ∧
    closedComplexRect q.1 q.2.1 q.2.2.1 q.2.2.2 ⊆ Ω}
  have hcov : Ω ⊆ ⋃ q ∈ T, closedComplexRect q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    intro z hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ z hz
    have hε4 : 0 < ε / 4 := by positivity
    obtain ⟨q₁, hq₁_lt, hq₁_gt⟩ := exists_rat_btwn (sub_lt_self z.re hε4)
    obtain ⟨q₂, hq₂_lt, hq₂_gt⟩ := exists_rat_btwn (lt_add_of_pos_right z.re hε4)
    obtain ⟨q₃, hq₃_lt, hq₃_gt⟩ := exists_rat_btwn (sub_lt_self z.im hε4)
    obtain ⟨q₄, hq₄_lt, hq₄_gt⟩ := exists_rat_btwn (lt_add_of_pos_right z.im hε4)
    have hq₁₂ : q₁ < q₂ := by exact_mod_cast hq₁_gt.trans hq₂_lt
    have hq₃₄ : q₃ < q₄ := by exact_mod_cast hq₃_gt.trans hq₄_lt
    have hrect_sub : closedComplexRect q₁ q₂ q₃ q₄ ⊆ Ω := by
      intro w hw
      rw [mem_closedComplexRect_iff, mem_Icc, mem_Icc] at hw
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hre : |(w - z).re| < ε / 4 := by
        rw [sub_re, abs_lt]
        exact ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
      have him : |(w - z).im| < ε / 4 := by
        rw [sub_im, abs_lt]
        exact ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩
      have hnorm := _root_.Complex.norm_le_abs_re_add_abs_im (w - z)
      linarith
    refine mem_biUnion (x := (q₁, q₂, q₃, q₄)) ⟨hq₁₂, hq₃₄, hrect_sub⟩ ?_
    exact mem_closedComplexRect_iff.mpr ⟨⟨hq₁_gt.le, hq₂_lt.le⟩, ⟨hq₃_gt.le, hq₄_lt.le⟩⟩
  have hrect_null : ∀ q ∈ T,
      volume (closedComplexRect q.1 q.2.1 q.2.2.1 q.2.2.2 ∩
        {z : ℂ | D z ≠ fderiv ℝ f z}) = 0 := by
    intro q hq
    have hae : ∀ᵐ z : ℂ ∂volume.restrict (closedComplexRect q.1 q.2.1 q.2.2.1 q.2.2.2),
        D z = fderiv ℝ f z :=
      ae_weakFDeriv_eq_fderiv_on_closedComplexRect hΩ hf hweak hdiff
        (by exact_mod_cast hq.1.le) (by exact_mod_cast hq.2.1.le) hq.2.2
    have hae' : ∀ᵐ z : ℂ ∂volume,
        z ∈ closedComplexRect q.1 q.2.1 q.2.2.1 q.2.2.2 → D z = fderiv ℝ f z :=
      (ae_restrict_iff' (isClosed_closedComplexRect _ _ _ _).measurableSet).mp hae
    have hnull_q : volume {z : ℂ |
        ¬ (z ∈ closedComplexRect q.1 q.2.1 q.2.2.1 q.2.2.2 → D z = fderiv ℝ f z)} = 0 :=
      ae_iff.mp hae'
    refine measure_mono_null (fun z hz ↦ ?_) hnull_q
    exact not_imp.mpr ⟨hz.1, hz.2⟩
  have hnull : volume (Ω ∩ {z : ℂ | D z ≠ fderiv ℝ f z}) = 0 := by
    have hsub : Ω ∩ {z : ℂ | D z ≠ fderiv ℝ f z} ⊆
        ⋃ q ∈ T, (closedComplexRect q.1 q.2.1 q.2.2.1 q.2.2.2 ∩
          {z : ℂ | D z ≠ fderiv ℝ f z}) := by
      intro z ⟨hzΩ, hz_ne⟩
      obtain ⟨q, hqT, hzq⟩ := mem_iUnion₂.mp (hcov hzΩ)
      exact mem_biUnion hqT ⟨hzq, hz_ne⟩
    exact measure_mono_null hsub ((measure_biUnion_null_iff T.to_countable).mpr hrect_null)
  have hnull' : volume {z : ℂ | ¬ (z ∈ Ω → D z = fderiv ℝ f z)} = 0 :=
    measure_mono_null (fun z hz ↦ by push Not at hz; exact hz) hnull
  exact (ae_restrict_iff' hΩ.measurableSet).mpr (ae_iff.mpr hnull')

/-- **Agreement of weak and classical Fréchet differentials**: if `f : ℂ → ℂ` is continuous and
injective on an open set `Ω ⊆ ℂ` and admits a weak Fréchet derivative `D` on `Ω`, then `f` is
`ℝ`-differentiable almost everywhere on `Ω` and `D` agrees with `fderiv ℝ f` almost everywhere on
`Ω`. -/
theorem ae_differentiableAt_and_weakFDeriv_eq_fderiv_of_hasWeakFDerivOn
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ}
    (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω)
    (hweak : TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ f D) :
    (∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z) ∧
      D =ᵐ[volume.restrict Ω] fderiv ℝ f :=
  ae_differentiableAt_and_weakFDeriv_eq_fderiv_of_acl hΩ hf hinj
    (isACLOn_of_hasWeakFDerivOn hΩ hf hweak) hweak

/-- **Classical `L^p_{loc}` differential for continuous injective `W^{1,p}_{loc}` maps**: if
`1 ≤ p` and `f : ℂ → ℂ` is continuous, injective, and in `TauCeti.MemWkpLoc p Ω 1 f` on an open
set `Ω ⊆ ℂ`, then `f` is `ℝ`-differentiable almost everywhere on `Ω` and `fderiv ℝ f` belongs to
`TauCeti.MemLpLoc p Ω`. -/
theorem ae_differentiableAt_and_memLpLoc_fderiv_of_memWkpLoc {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℂ → ℂ} (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω)
    (hw : TauCeti.MemWkpLoc p Ω 1 f) :
    (∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z) ∧
      TauCeti.MemLpLoc p Ω (fderiv ℝ f) := by
  obtain ⟨D, hweak, hD⟩ := TauCeti.MemWkpLoc.exists_weakFDeriv_of_isOpen (Ω := ⟨Ω, hΩ⟩) hw
  obtain ⟨hdiff, hDeq⟩ := ae_differentiableAt_and_weakFDeriv_eq_fderiv_of_acl hΩ hf hinj
    (isACLOn_of_memWkpLoc hΩ hf (hw.mono_exponent hp)) hweak
  exact ⟨hdiff, (TauCeti.memWkpLoc_zero_iff.mp hD).congr_ae hDeq⟩

/-- **Local `L^2` gradient energy**: if `2 ≤ p` and `f : ℂ → ℂ` is continuous, injective, and in
`TauCeti.MemWkpLoc p Ω 1 f` on an open set `Ω ⊆ ℂ`, then `z ↦ ‖fderiv ℝ f z‖ ^ 2` is locally
integrable on `Ω`. -/
theorem locallyIntegrableOn_norm_fderiv_sq_of_memWkpLoc {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} (hp : 2 ≤ p) {f : ℂ → ℂ} (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω)
    (hw : TauCeti.MemWkpLoc p Ω 1 f) :
    LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) Ω volume := by
  have hmem2 : TauCeti.MemLpLoc 2 Ω (fderiv ℝ f) :=
    (ae_differentiableAt_and_memLpLoc_fderiv_of_memWkpLoc hΩ
      (one_le_two.trans hp) hf hinj hw).2.mono_exponent hp
  rw [locallyIntegrableOn_iff hΩ.isLocallyClosed]
  intro K hKΩ hK
  exact (TauCeti.memLpLoc_iff.mp hmem2 K hKΩ hK).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)

end WeakVsClassical

/-! ### Part 3: Malý–Martio Corollary B (Lusin's `(N)` condition) -/

section MalyMartioLusinN

/-- **Malý–Martio Corollary B (Lusin's condition `(N)` in `W^{1,2}_{loc}`)**: every continuous
injective map `f : ℂ → ℂ` belonging to `TauCeti.MemWkpLoc 2 Ω 1 f` on an open set `Ω ⊆ ℂ`
maps every Lebesgue-null set `N ⊆ Ω` to a Lebesgue-null set `f '' N`. -/
theorem volume_image_eq_zero_of_memWkpLoc_two_continuousOn_injOn {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {f : ℂ → ℂ} (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω)
    (hw : TauCeti.MemWkpLoc 2 Ω 1 f) {N : Set ℂ} (hNΩ : N ⊆ Ω) (hN : volume N = 0) :
    volume (f '' N) = 0 :=
  volume_image_eq_zero_of_acl hΩ (isOpen_image_of_continuousOn_injOn hΩ hf hinj)
    (imageHomeomorph hΩ hf hinj)
    (imageHomeomorph_apply hΩ hf hinj)
    (isACLOn_of_memWkpLoc hΩ hf (hw.mono_exponent one_le_two))
    (locallyIntegrableOn_norm_fderiv_sq_of_memWkpLoc hΩ le_rfl hf hinj hw)
    (ae_differentiableAt_and_memLpLoc_fderiv_of_memWkpLoc hΩ one_le_two hf hinj hw).1
    hNΩ hN

end MalyMartioLusinN

/-! ### Part 4: Planar area formula and Jacobian integrability -/

section PlanarAreaFormula

private lemma sdiff_ae_eq_of_null {E N : Set ℂ} (hN : volume N = 0) :
    (E \ N : Set ℂ) =ᵐ[volume] E := by
  apply ae_eq_set.mpr
  refine ⟨?_, ?_⟩
  · have hemp : (E \ N) \ E = ∅ := by ext z; simp
    simp [hemp]
  · refine measure_mono_null (fun z hz ↦ ?_) hN
    by_contra hnot
    exact hz.2 ⟨hz.1, hnot⟩

/-- **Borel measurability of images**: a continuous injection `f` on an open planar set `Ω ⊆ ℂ`
maps every measurable subset `E ⊆ Ω` to a measurable set `f '' E`. -/
theorem measurableSet_image_of_continuousOn_injOn {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ}
    (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω) {E : Set ℂ} (hE : MeasurableSet E)
    (hEΩ : E ⊆ Ω) : MeasurableSet (f '' E) := by
  let e := imageHomeomorph hΩ hf hinj
  have hΩ' : IsOpen (f '' Ω) := isOpen_image_of_continuousOn_injOn hΩ hf hinj
  let A : Set Ω := ((↑) : Ω → ℂ) ⁻¹' E
  have hA : MeasurableSet A := measurable_subtype_coe hE
  have heA : MeasurableSet (e '' A) := e.toMeasurableEquiv.measurableSet_image.mpr hA
  have hval : MeasurableSet (((↑) : (f '' Ω) → ℂ) '' (e '' A)) :=
    (MeasurableEmbedding.subtype_coe hΩ'.measurableSet).measurableSet_image.mpr heA
  have himg : ((↑) : (f '' Ω) → ℂ) '' (e '' A) = f '' E := by
    ext w
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z.1, hz, (imageHomeomorph_apply hΩ hf hinj z).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e ⟨z, hEΩ hz⟩, ⟨⟨z, hEΩ hz⟩, hz, rfl⟩,
        imageHomeomorph_apply hΩ hf hinj ⟨z, hEΩ hz⟩⟩
  rwa [← himg]

/-- **Planar unsigned area formula**: if `f : ℂ → ℂ` is continuous and injective on an open set
`Ω ⊆ ℂ`, `ℝ`-differentiable almost everywhere on `Ω`, and satisfies Lusin's `(N)` condition on
`Ω`, then `∫⁻ z in E, ENNReal.ofReal |complexJacobian f z| ∂volume = volume (f '' E)` for every
measurable subset `E ⊆ Ω`. -/
theorem lintegral_abs_complexJacobian_eq_volume_image {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ}
    (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω)
    (hdiff : ∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z)
    (hlusin : ∀ N ⊆ Ω, volume N = 0 → volume (f '' N) = 0)
    {E : Set ℂ} (hE : MeasurableSet E) (hEΩ : E ⊆ Ω) :
    ∫⁻ z in E, ENNReal.ofReal |complexJacobian f z| ∂volume = volume (f '' E) := by
  have hdiff_E : ∀ᵐ z : ℂ ∂volume.restrict E, DifferentiableAt ℝ f z :=
    ae_restrict_of_ae_restrict_of_subset hEΩ hdiff
  rw [ae_restrict_iff' hE] at hdiff_E
  obtain ⟨N, hNsub, hNmeas, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hdiff_E)
  let E' : Set ℂ := E \ N
  have hE'meas : MeasurableSet E' := hE.diff hNmeas
  have hE'sub : E' ⊆ E := sdiff_subset
  have hf' : ∀ z ∈ E', HasFDerivWithinAt f (fderiv ℝ f z) E' z := fun z hz ↦ by
    have hd : DifferentiableAt ℝ f z := by
      by_contra hnd
      exact hz.2 (hNsub fun h ↦ hnd (h hz.1))
    exact hd.hasFDerivAt.hasFDerivWithinAt
  have harea' := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image volume hE'meas hf'
    (hinj.mono (hE'sub.trans hEΩ))
  have hdet_eq : ∀ z ∈ E',
      ENNReal.ofReal |(fderiv ℝ f z).det| = ENNReal.ofReal |complexJacobian f z| := fun z _ ↦ by
    change ENNReal.ofReal |LinearMap.det (fderiv ℝ f z).toLinearMap| = _
    rw [det_fderiv_eq_complexJac]
  have hsplit : f '' E = f '' E' ∪ f '' (E ∩ N) := by
    rw [← image_union, sdiff_union_inter]
  have hdisj : Disjoint (f '' E') (f '' (E ∩ N)) :=
    Set.disjoint_left.mpr fun _ ⟨z₁, hz₁, hfz₁⟩ ⟨z₂, hz₂, hfz₂⟩ ↦
      hz₁.2 ((hinj (hEΩ hz₁.1) (hEΩ hz₂.1) (hfz₁.trans hfz₂.symm)) ▸ hz₂.2)
  have hmeas_EN : MeasurableSet (f '' (E ∩ N)) :=
    measurableSet_image_of_continuousOn_injOn hΩ hf hinj (hE.inter hNmeas)
      (inter_subset_left.trans hEΩ)
  have hvol_EN : volume (f '' (E ∩ N)) = 0 :=
    hlusin (E ∩ N) (inter_subset_left.trans hEΩ) (measure_mono_null inter_subset_right hNzero)
  have hvol_eq : volume (f '' E) = volume (f '' E') := by
    rw [hsplit, measure_union hdisj hmeas_EN, hvol_EN, add_zero]
  calc
    ∫⁻ z in E, ENNReal.ofReal |complexJacobian f z| ∂volume
      = ∫⁻ z in E', ENNReal.ofReal |complexJacobian f z| ∂volume :=
        setLIntegral_congr (sdiff_ae_eq_of_null hNzero).symm
    _ = ∫⁻ z in E', ENNReal.ofReal |(fderiv ℝ f z).det| ∂volume :=
        (setLIntegral_congr_fun hE'meas hdet_eq).symm
    _ = volume (f '' E') := harea'
    _ = volume (f '' E) := hvol_eq.symm

/-- **Compact Jacobian integrability**: under the hypotheses of
`PaperLib.Complex.lintegral_abs_complexJacobian_eq_volume_image`, `complexJacobian f` is integrable
on every compact subset `K ⊆ Ω`. -/
theorem integrableOn_complexJacobian_of_isCompact {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ}
    (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω)
    (hdiff : ∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z)
    (hlusin : ∀ N ⊆ Ω, volume N = 0 → volume (f '' N) = 0)
    {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    IntegrableOn (complexJacobian f) K volume := by
  refine ⟨(measurable_complexJacobian f).aestronglyMeasurable, ?_⟩
  have heq : (fun z : ℂ ↦ ‖complexJacobian f z‖ₑ) =
      fun z : ℂ ↦ ENNReal.ofReal |complexJacobian f z| := by
    ext z
    rw [Real.eNorm_eq_ofReal_abs]
  change ∫⁻ z in K, ‖complexJacobian f z‖ₑ ∂volume < ⊤
  rw [heq, lintegral_abs_complexJacobian_eq_volume_image hΩ hf hinj hdiff hlusin
    hK.measurableSet hKΩ]
  exact (hK.image_of_continuousOn (hf.mono hKΩ)).measure_lt_top

/-- **Local Jacobian integrability**: under the hypotheses of
`PaperLib.Complex.lintegral_abs_complexJacobian_eq_volume_image`, `complexJacobian f` is locally
integrable on `Ω`. -/
theorem locallyIntegrableOn_complexJacobian {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ}
    (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω)
    (hdiff : ∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z)
    (hlusin : ∀ N ⊆ Ω, volume N = 0 → volume (f '' N) = 0) :
    LocallyIntegrableOn (complexJacobian f) Ω volume := by
  rw [locallyIntegrableOn_iff hΩ.isLocallyClosed]
  exact fun K hKΩ hK ↦ integrableOn_complexJacobian_of_isCompact hΩ hf hinj hdiff hlusin hK hKΩ

/-- **Planar signed extended area formula**: if in addition `0 ≤ complexJacobian f z` for almost
every `z ∈ Ω`, then `∫⁻ z in E, ENNReal.ofReal (complexJacobian f z) ∂volume = volume (f '' E)`
for every measurable `E ⊆ Ω`. -/
theorem lintegral_complexJacobian_eq_volume_image {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ}
    (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω)
    (hdiff : ∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z)
    (hlusin : ∀ N ⊆ Ω, volume N = 0 → volume (f '' N) = 0)
    (hJ_nn : ∀ᵐ z : ℂ ∂volume.restrict Ω, 0 ≤ complexJacobian f z)
    {E : Set ℂ} (hE : MeasurableSet E) (hEΩ : E ⊆ Ω) :
    ∫⁻ z in E, ENNReal.ofReal (complexJacobian f z) ∂volume = volume (f '' E) := by
  have hJ_E : ∀ᵐ z : ℂ ∂volume.restrict E, 0 ≤ complexJacobian f z :=
    ae_restrict_of_ae_restrict_of_subset hEΩ hJ_nn
  calc
    ∫⁻ z in E, ENNReal.ofReal (complexJacobian f z) ∂volume
      = ∫⁻ z in E, ENNReal.ofReal |complexJacobian f z| ∂volume := by
        refine lintegral_congr_ae ?_
        filter_upwards [hJ_E] with z hz
        rw [abs_of_nonneg hz]
    _ = volume (f '' E) :=
        lintegral_abs_complexJacobian_eq_volume_image hΩ hf hinj hdiff hlusin hE hEΩ

/-- **Planar Bochner area formula**: if `E` is measurable with compact closure `closure E ⊆ Ω` and
`0 ≤ complexJacobian f z` almost everywhere on `Ω`, then
`∫ z in E, complexJacobian f z ∂volume = volume.real (f '' E)`. -/
theorem integral_complexJacobian_eq_volume_real_image {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ}
    (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω)
    (hdiff : ∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z)
    (hlusin : ∀ N ⊆ Ω, volume N = 0 → volume (f '' N) = 0)
    (hJ_nn : ∀ᵐ z : ℂ ∂volume.restrict Ω, 0 ≤ complexJacobian f z)
    {E : Set ℂ} (hE : MeasurableSet E) (hEc : IsCompact (closure E)) (hEΩ : closure E ⊆ Ω) :
    ∫ z in E, complexJacobian f z ∂volume = volume.real (f '' E) := by
  have hsub : E ⊆ Ω := subset_closure.trans hEΩ
  have hint : IntegrableOn (complexJacobian f) E volume :=
    (integrableOn_complexJacobian_of_isCompact hΩ hf hinj hdiff hlusin hEc hEΩ).mono_set
      subset_closure
  have hnn : 0 ≤ᵐ[volume.restrict E] complexJacobian f :=
    ae_restrict_of_ae_restrict_of_subset hsub hJ_nn
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint hnn
  rw [lintegral_complexJacobian_eq_volume_image hΩ hf hinj hdiff hlusin hJ_nn hE hsub] at hofReal
  have hnonneg : 0 ≤ ∫ z in E, complexJacobian f z ∂volume := integral_nonneg_of_ae hnn
  rw [Measure.real_def, ← hofReal, ENNReal.toReal_ofReal hnonneg]

end PlanarAreaFormula

/-! ### Part 5: Jordan disk images, enclosure bounds, and circular isoperimetry -/

section JordanIsoperimetric

/-- The image of a positive-radius circle `Metric.sphere z₀ r` (`0 < r`) under a continuous
injective map on the circle is a planar Jordan curve. -/
theorem isJordanCurve_image_sphere {f : ℂ → ℂ} {z₀ : ℂ} {r : ℝ}
    (hf : ContinuousOn f (Metric.sphere z₀ r)) (hinj : Set.InjOn f (Metric.sphere z₀ r))
    (hr : 0 < r) : TauCeti.IsJordanCurve (f '' Metric.sphere z₀ r) :=
  (TauCeti.isJordanCurve_sphere z₀ hr).image hf hinj

/-- **Jordan disk image identification**: for a continuous injection `f` on an open set `Ω ⊆ ℂ`
and a closed disc `Metric.closedBall z₀ r ⊆ Ω` (`0 < r`), the image of the open disc
`f '' Metric.ball z₀ r` equals the inside
`TauCeti.filledHull (f '' Metric.sphere z₀ r) \ (f '' Metric.sphere z₀ r)` of the Jordan curve
`f '' Metric.sphere z₀ r`. -/
theorem image_ball_eq_filledHull_sdiff {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ}
    (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω) {z₀ : ℂ} {r : ℝ}
    (hcb : Metric.closedBall z₀ r ⊆ Ω) (hr : 0 < r) :
    f '' Metric.ball z₀ r =
      TauCeti.filledHull (f '' Metric.sphere z₀ r) \ (f '' Metric.sphere z₀ r) := by
  let U : Set ℂ := f '' Metric.ball z₀ r
  let C : Set ℂ := f '' Metric.sphere z₀ r
  have hUo : IsOpen U := by
    let e := imageHomeomorph hΩ hf hinj
    have hΩ' : IsOpen (f '' Ω) := isOpen_image_of_continuousOn_injOn hΩ hf hinj
    have himg : U = ((↑) : (f '' Ω) → ℂ) ''
        (e '' (((↑) : Ω → ℂ) ⁻¹' Metric.ball z₀ r)) := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨e ⟨z, hcb (ball_subset_closedBall hz)⟩,
          ⟨⟨z, hcb (ball_subset_closedBall hz)⟩, hz, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨z, _⟩, hz, rfl⟩, rfl⟩
        exact ⟨z, hz, rfl⟩
    rw [himg]
    exact hΩ'.isOpenMap_subtype_val _
      (e.isOpenMap _ (isOpen_ball.preimage continuous_subtype_val))
  have hfc_cpt : IsCompact (f '' Metric.closedBall z₀ r) :=
    (isCompact_closedBall z₀ r).image_of_continuousOn (hf.mono hcb)
  have hUb : Bornology.IsBounded U := hfc_cpt.isBounded.subset (image_mono ball_subset_closedBall)
  have hcl : closure U = f '' Metric.closedBall z₀ r := by
    refine Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall) hfc_cpt.isClosed)
      ?_
    have hcont_cl : ContinuousOn f (closure (Metric.ball z₀ r)) := by
      rw [closure_ball z₀ hr.ne']
      exact hf.mono hcb
    have hsub := hcont_cl.image_closure
    rwa [closure_ball z₀ hr.ne'] at hsub
  have hfr : frontier U = C := by
    rw [frontier, hUo.interior_eq, hcl]
    ext w
    constructor
    · rintro ⟨⟨z, hz_cb, rfl⟩, hz_not⟩
      refine ⟨z, mem_sphere.mpr ?_, rfl⟩
      refine (mem_closedBall.mp hz_cb).antisymm (not_lt.mp fun hlt ↦ ?_)
      exact hz_not ⟨z, mem_ball.mpr hlt, rfl⟩
    · rintro ⟨z, hz_sph, rfl⟩
      refine ⟨⟨z, sphere_subset_closedBall hz_sph, rfl⟩, ?_⟩
      rintro ⟨y, hy_ball, hyz⟩
      have heq : y = z := hinj (hcb (ball_subset_closedBall hy_ball))
        (hcb (sphere_subset_closedBall hz_sph)) hyz
      rw [heq] at hy_ball
      have hlt : dist z z₀ < r := mem_ball.mp hy_ball
      have hdist : dist z z₀ = r := mem_sphere.mp hz_sph
      linarith
  have hJC : TauCeti.IsJordanCurve (frontier U) := by
    rw [hfr]
    exact isJordanCurve_image_sphere (hf.mono (sphere_subset_closedBall.trans hcb))
      (hinj.mono (sphere_subset_closedBall.trans hcb)) hr
  simpa [U, C, hfr] using hJC.eq_filledHull_sdiff_of_isOpen_of_isBounded hUo hUb

/-- Finite Lebesgue area of the image `f '' Metric.ball z₀ r` when
`Metric.closedBall z₀ r ⊆ Ω` (`0 < r`). -/
theorem volume_image_ball_lt_top_of_continuousOn_injOn {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ}
    (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω) {z₀ : ℂ} {r : ℝ}
    (hcb : Metric.closedBall z₀ r ⊆ Ω) (hr : 0 < r) :
    volume (f '' Metric.ball z₀ r) < ⊤ := by
  rw [image_ball_eq_filledHull_sdiff hΩ hf hinj hcb hr]
  exact (isJordanCurve_image_sphere (hf.mono (sphere_subset_closedBall.trans hcb))
    (hinj.mono (sphere_subset_closedBall.trans hcb)) hr).measure_filledHull_sdiff_lt_top

/-- Strict positivity of the real Lebesgue area `volume.real (f '' Metric.ball z₀ r)` when
`Metric.closedBall z₀ r ⊆ Ω` (`0 < r`). -/
theorem volume_real_image_ball_pos {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ}
    (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω) {z₀ : ℂ} {r : ℝ}
    (hcb : Metric.closedBall z₀ r ⊆ Ω) (hr : 0 < r) :
    0 < volume.real (f '' Metric.ball z₀ r) := by
  rw [image_ball_eq_filledHull_sdiff hΩ hf hinj hcb hr]
  exact (isJordanCurve_image_sphere (hf.mono (sphere_subset_closedBall.trans hcb))
    (hinj.mono (sphere_subset_closedBall.trans hcb)) hr).measureReal_filledHull_sdiff_pos

/-- **Inner disc enclosure**: if `0 < m` and `m ≤ ‖f z - f z₀‖` for every
`z ∈ Metric.sphere z₀ r`, then `Metric.ball (f z₀) m ⊆ f '' Metric.ball z₀ r`. -/
theorem ball_subset_image_ball_of_continuousOn_injOn {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ}
    (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω) {z₀ : ℂ} {r m : ℝ}
    (hcb : Metric.closedBall z₀ r ⊆ Ω) (hr : 0 < r) (hm : 0 < m)
    (hmin : ∀ z ∈ Metric.sphere z₀ r, m ≤ ‖f z - f z₀‖) :
    Metric.ball (f z₀) m ⊆ f '' Metric.ball z₀ r := by
  let C : Set ℂ := f '' Metric.sphere z₀ r
  have hJC : TauCeti.IsJordanCurve C :=
    isJordanCurve_image_sphere (hf.mono (sphere_subset_closedBall.trans hcb))
      (hinj.mono (sphere_subset_closedBall.trans hcb)) hr
  have himg : f '' Metric.ball z₀ r = TauCeti.filledHull C \ C :=
    image_ball_eq_filledHull_sdiff hΩ hf hinj hcb hr
  have hfz₀ : f z₀ ∈ TauCeti.filledHull C \ C := by
    rw [← himg]
    exact ⟨z₀, mem_ball_self hr, rfl⟩
  rw [himg, hJC.filledHull_sdiff_eq_connectedComponentIn hfz₀]
  refine (convex_ball (f z₀) m).isPreconnected.subset_connectedComponentIn (mem_ball_self hm) ?_
  intro w hw ⟨z, hz, hfz⟩
  have hlt : ‖w - f z₀‖ < m := by simpa [mem_ball, dist_eq_norm] using hw
  have hge : m ≤ ‖w - f z₀‖ := hfz ▸ hmin z hz
  linarith

/-- **Inner enclosure area lower bound**: under `0 < m` and
`∀ z ∈ Metric.sphere z₀ r, m ≤ ‖f z - f z₀‖`,
`Real.pi * m ^ 2 ≤ volume.real (f '' Metric.ball z₀ r)`. -/
theorem pi_mul_sq_le_volume_real_image_ball {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ}
    (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω) {z₀ : ℂ} {r m : ℝ}
    (hcb : Metric.closedBall z₀ r ⊆ Ω) (hr : 0 < r) (hm : 0 < m)
    (hmin : ∀ z ∈ Metric.sphere z₀ r, m ≤ ‖f z - f z₀‖) :
    Real.pi * m ^ 2 ≤ volume.real (f '' Metric.ball z₀ r) := by
  have hsub := ball_subset_image_ball_of_continuousOn_injOn hΩ hf hinj hcb hr hm hmin
  have hmono := measureReal_mono hsub
    (volume_image_ball_lt_top_of_continuousOn_injOn hΩ hf hinj hcb hr).ne
  have hvol : volume.real (Metric.ball (f z₀) m) = Real.pi * m ^ 2 := by
    rw [Measure.real_def, _root_.Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hm.le, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]
  linarith

/-- **Outer disc enclosure**: if `0 ≤ M` and `‖f z - f z₀‖ ≤ M` for every
`z ∈ Metric.sphere z₀ r`, then `f '' Metric.ball z₀ r ⊆ Metric.closedBall (f z₀) M`. -/
theorem image_ball_subset_closedBall_of_continuousOn_injOn {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {f : ℂ → ℂ} (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω) {z₀ : ℂ} {r M : ℝ}
    (hcb : Metric.closedBall z₀ r ⊆ Ω) (hr : 0 < r) (hM : 0 ≤ M)
    (hmax : ∀ z ∈ Metric.sphere z₀ r, ‖f z - f z₀‖ ≤ M) :
    f '' Metric.ball z₀ r ⊆ Metric.closedBall (f z₀) M := by
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [_root_.Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  have hpath : IsPathConnected (Metric.closedBall (f z₀) M)ᶜ := by
    have hIoi : IsPathConnected (Ioi M) := (convex_Ioi M).isPathConnected nonempty_Ioi
    convert ((isPathConnected_sphere hrank (0 : ℂ) zero_le_one).prod hIoi).image
      (f := fun p : ℂ × ℝ ↦ f z₀ + p.2 • p.1) (by fun_prop)
    ext w
    simp only [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le, mem_image, mem_prod,
      mem_sphere_zero_iff_norm, mem_Ioi, Prod.exists]
    refine ⟨fun hw ↦ ?_, ?_⟩
    · have hw' : w - f z₀ ≠ 0 := norm_pos_iff.mp (hM.trans_lt hw)
      exact ⟨‖w - f z₀‖⁻¹ • (w - f z₀), ‖w - f z₀‖, ⟨by simp [hw'], hw⟩, by simp [hw']⟩
    · rintro ⟨u, t, ⟨hu, ht⟩, rfl⟩
      simpa [norm_smul, hu, abs_of_nonneg (hM.trans ht.le)] using ht
  have hpre : IsPreconnected (Metric.closedBall (f z₀) M)ᶜ := hpath.isConnected.isPreconnected
  have hunb : ¬ Bornology.IsBounded (Metric.closedBall (f z₀) M)ᶜ := fun hb ↦
    NormedSpace.unbounded_univ ℝ ℂ
      (((isBounded_closedBall (x := f z₀) (r := M)).union hb).subset (by simp))
  have hfilled : TauCeti.filledHull (Metric.closedBall (f z₀) M) = Metric.closedBall (f z₀) M :=
    TauCeti.filledHull_eq_self hpre hunb
  have hC_sub : f '' Metric.sphere z₀ r ⊆ Metric.closedBall (f z₀) M := by
    rintro _ ⟨z, hz, rfl⟩
    simpa [mem_closedBall, dist_eq_norm] using hmax z hz
  rw [image_ball_eq_filledHull_sdiff hΩ hf hinj hcb hr]
  exact sdiff_subset.trans ((TauCeti.filledHull_mono hC_sub).trans hfilled.subset)

/-- **Outer enclosure area upper bound**: under `0 ≤ M` and
`∀ z ∈ Metric.sphere z₀ r, ‖f z - f z₀‖ ≤ M`,
`volume.real (f '' Metric.ball z₀ r) ≤ Real.pi * M ^ 2`. -/
theorem volume_real_image_ball_le_pi_mul_sq {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ}
    (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω) {z₀ : ℂ} {r M : ℝ}
    (hcb : Metric.closedBall z₀ r ⊆ Ω) (hr : 0 < r) (hM : 0 ≤ M)
    (hmax : ∀ z ∈ Metric.sphere z₀ r, ‖f z - f z₀‖ ≤ M) :
    volume.real (f '' Metric.ball z₀ r) ≤ Real.pi * M ^ 2 := by
  have hsub := image_ball_subset_closedBall_of_continuousOn_injOn hΩ hf hinj hcb hr hM hmax
  have hfin : volume (Metric.closedBall (f z₀) M) ≠ ⊤ :=
    (isCompact_closedBall (f z₀) M).measure_lt_top.ne
  have hmono := measureReal_mono hsub hfin
  have hvol : volume.real (Metric.closedBall (f z₀) M) = Real.pi * M ^ 2 := by
    rw [Measure.real_def, _root_.Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hM, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]
  linarith

/-- **Jordan isoperimetric inequality for planar disc images (extended-real form)**: for any
continuous injection `f` on `Ω` and `Metric.closedBall z₀ r ⊆ Ω` (`0 < r`),
`ENNReal.ofReal (4 * Real.pi) * volume (f '' Metric.ball z₀ r) ≤
μHE[1] (f '' Metric.sphere z₀ r) ^ 2`. -/
theorem ofReal_four_pi_mul_volume_image_ball_le_hausdorff {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {f : ℂ → ℂ} (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω) {z₀ : ℂ} {r : ℝ}
    (hcb : Metric.closedBall z₀ r ⊆ Ω) (hr : 0 < r) :
    ENNReal.ofReal (4 * Real.pi) * volume (f '' Metric.ball z₀ r) ≤
      μHE[1] (f '' Metric.sphere z₀ r) ^ 2 := by
  rw [image_ball_eq_filledHull_sdiff hΩ hf hinj hcb hr]
  have hJC := isJordanCurve_image_sphere (hf.mono (sphere_subset_closedBall.trans hcb))
    (hinj.mono (sphere_subset_closedBall.trans hcb)) hr
  exact hJC.ofReal_four_pi_mul_volume_filledHull_sdiff_le

/-- **Circular arc-length isoperimetric inequality**: if `θ ↦ f (circleMap z₀ r θ)` is absolutely
continuous on `[0, 2π]` (`Metric.closedBall z₀ r ⊆ Ω`, `0 < r`), then
`4 * Real.pi * volume.real (f '' Metric.ball z₀ r) ≤ (∫ θ in (0 : ℝ)..(2 * Real.pi), ...) ^ 2`. -/
theorem four_pi_mul_volume_real_image_ball_le_integral_norm_deriv {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {f : ℂ → ℂ} (hf : ContinuousOn f Ω) (hinj : Set.InjOn f Ω) {z₀ : ℂ} {r : ℝ}
    (hcb : Metric.closedBall z₀ r ⊆ Ω) (hr : 0 < r)
    (hac : AbsolutelyContinuousOnInterval (fun θ : ℝ ↦ f (circleMap z₀ r θ)) 0 (2 * Real.pi)) :
    4 * Real.pi * volume.real (f '' Metric.ball z₀ r) ≤
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv (fun t : ℝ ↦ f (circleMap z₀ r t)) θ‖) ^ 2 := by
  let γ : ℝ → ℂ := fun θ ↦ f (circleMap z₀ r θ)
  have hIcc_sphere : circleMap z₀ r '' Icc 0 (2 * Real.pi) = Metric.sphere z₀ r := by
    have hIoc := image_circleMap_Ioc z₀ r
    rw [abs_of_pos hr] at hIoc
    refine Subset.antisymm ?_ (hIoc ▸ image_mono Ioc_subset_Icc_self)
    rintro _ ⟨θ, -, rfl⟩
    exact circleMap_mem_sphere z₀ hr.le θ
  have himg_eq : γ '' Icc 0 (2 * Real.pi) = f '' Metric.sphere z₀ r := by
    dsimp only [γ]
    rw [← image_image (f := circleMap z₀ r), hIcc_sphere]
  have hlen_le : μHE[1] (f '' Metric.sphere z₀ r) ≤ eVariationOn γ (Icc 0 (2 * Real.pi)) := by
    rw [← himg_eq]
    exact eVariationOn.euclideanHausdorffMeasure_image_le γ (Icc 0 (2 * Real.pi))
  have hvar_lt : eVariationOn γ (Icc 0 (2 * Real.pi)) < ⊤ := by
    have hbv : eVariationOn γ (uIcc 0 (2 * Real.pi)) ≠ ⊤ := hac.boundedVariationOn'
    rw [uIcc_of_le Real.two_pi_pos.le] at hbv
    exact lt_top_iff_ne_top.mpr hbv
  have hiso := (ofReal_four_pi_mul_volume_image_ball_le_hausdorff hΩ hf hinj hcb hr).trans
    (pow_le_pow_left' hlen_le 2)
  have hlhs_fin : ENNReal.ofReal (4 * Real.pi) * volume (f '' Metric.ball z₀ r) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (volume_image_ball_lt_top_of_continuousOn_injOn hΩ hf hinj hcb hr).ne
  have hrhs_fin : eVariationOn γ (Icc 0 (2 * Real.pi)) ^ 2 ≠ ⊤ :=
    ENNReal.pow_ne_top hvar_lt.ne
  have htoReal := (ENNReal.toReal_le_toReal hlhs_fin hrhs_fin).mpr hiso
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← Measure.real_def,
    ENNReal.toReal_pow] at htoReal
  have hint_eq := hac.integral_norm_deriv_eq_eVariationOn_toReal Real.two_pi_pos.le
  rw [uIcc_of_le Real.two_pi_pos.le] at hint_eq
  simpa [γ, hint_eq] using htoReal

end JordanIsoperimetric

/-! ### Part 6: Positive and negative witnesses -/

section Witnesses

/-- **Positive affine Beltrami witness**: for `‖c‖ < 1`, `Complex.affineBeltramiMap c` satisfies
Lusin's `(N)` condition on `ℂ` and maps every disc `Metric.ball 0 r` (`0 ≤ r`) to a set of exact
area `((1 - ‖c‖ ^ 2) / ‖1 + c‖ ^ 2) * (Real.pi * r ^ 2)`. -/
theorem volume_image_eq_zero_affineBeltramiMap {c : ℂ} (hc : ‖c‖ < 1) :
    (∀ N : Set ℂ, volume N = 0 → volume (affineBeltramiMap c '' N) = 0) ∧
      ∀ r : ℝ, 0 ≤ r →
        volume.real (affineBeltramiMap c '' Metric.ball 0 r) =
          ((1 - ‖c‖ ^ 2) / ‖1 + c‖ ^ 2) * (Real.pi * r ^ 2) := by
  have hw : TauCeti.MemWkpLoc 2 Set.univ 1 (affineBeltramiMap c) :=
    (contDiff_affineBeltramiMap c).contDiffOn.memWkpLoc (Ω := ⊤) (subset_univ _)
  have hf : ContinuousOn (affineBeltramiMap c) Set.univ :=
    (contDiff_affineBeltramiMap c).continuous.continuousOn
  have hinj : Set.InjOn (affineBeltramiMap c) Set.univ := fun x _ y _ hxy ↦
    (affineBeltramiHomeomorph c hc).injective (by
      simpa only [affineBeltramiHomeomorph_apply] using hxy)
  have hlusin : ∀ N : Set ℂ, volume N = 0 → volume (affineBeltramiMap c '' N) = 0 := fun N hN ↦
    volume_image_eq_zero_of_memWkpLoc_two_continuousOn_injOn isOpen_univ hf hinj hw
      (subset_univ N) hN
  refine ⟨hlusin, fun r hr ↦ ?_⟩
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp
  have harea := integral_complexJacobian_eq_volume_real_image isOpen_univ hf hinj
    (Eventually.of_forall fun z ↦ differentiable_affineBeltramiMap c z)
    (fun N _ hN ↦ hlusin N hN)
    (Eventually.of_forall fun z ↦ (complexJacobian_affineBeltramiMap_pos hc z).le)
    measurableSet_ball
    (by rw [closure_ball 0 hr_pos.ne']; exact isCompact_closedBall 0 r)
    (subset_univ _)
  rw [← harea]
  have hconst : (fun z : ℂ ↦ complexJacobian (affineBeltramiMap c) z) =
      fun _ ↦ (1 - ‖c‖ ^ 2) / ‖1 + c‖ ^ 2 :=
    funext (complexJacobian_affineBeltramiMap c)
  rw [hconst, setIntegral_const, smul_eq_mul, Measure.real_def, _root_.Complex.volume_ball,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr_pos.le,
    ENNReal.coe_toReal, NNReal.coe_real_pi]
  ring

/-- **Negative witness (failure of injectivity)**: `z ↦ z ^ 2` fails `Set.InjOn` on
`Metric.ball 0 1` and fails the area formula there:
`∫ z in Metric.ball 0 1, complexJacobian (fun w ↦ w ^ 2) z ≠ volume.real (...)`. -/
theorem not_area_formula_sq_on_ball :
    ¬ Set.InjOn (fun z : ℂ ↦ z ^ 2) (Metric.ball 0 1) ∧
      ∫ z in Metric.ball 0 1, complexJacobian (fun w : ℂ ↦ w ^ 2) z ∂volume ≠
        volume.real ((fun z : ℂ ↦ z ^ 2) '' Metric.ball 0 1) := by
  constructor
  · intro hinj
    have h1 : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, norm_div, norm_one, _root_.Complex.norm_ofNat]
      norm_num
    have h2 : -(1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, norm_neg, norm_div, norm_one, _root_.Complex.norm_ofNat]
      norm_num
    have heq := hinj h1 h2 (by norm_num)
    norm_num at heq
  · have hint_eq : ∫ z in Metric.ball (0 : ℂ) 1,
        complexJacobian (fun w : ℂ ↦ w ^ 2) z ∂volume = 2 * Real.pi := by
      have hJ : (fun z : ℂ ↦ complexJacobian (fun w : ℂ ↦ w ^ 2) z) =
          fun z : ℂ ↦ 4 * ‖z‖ ^ 2 := by
        ext z
        have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ 2) z := differentiableAt_fun_id.pow 2
        rw [complexJacobian_of_differentiableAt hd2]
        have hd : deriv (fun w : ℂ ↦ w ^ 2) z = 2 * z := by
          simp
        rw [hd, norm_mul, _root_.Complex.norm_ofNat, mul_pow]
        norm_num
      rw [hJ]
      have hint_on : IntegrableOn (fun z : ℂ ↦ 4 * ‖z‖ ^ 2) (Metric.ball (0 : ℂ) 1) volume :=
        ((continuous_const.mul (continuous_norm.pow 2)).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
      rw [TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere (0 : ℂ) 1 hint_on]
      simp only [_root_.Complex.finrank_real_complex, Nat.reduceSub]
      have hcongr : ∫ r in Ioo (0 : ℝ) 1,
            ∫ z in Metric.sphere (0 : ℂ) r, (4 * ‖z‖ ^ 2) ∂μHE[1] =
          ∫ r in Ioo (0 : ℝ) 1, (8 * Real.pi * r ^ 3) ∂volume := by
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        rw [setIntegral_sphere_eq_integral_circleMap (0 : ℂ) hr.1]
        have hcirc : (fun θ : ℝ ↦ r • (4 * ‖circleMap 0 r θ‖ ^ 2)) =
            fun _ : ℝ ↦ 4 * r ^ 3 := by
          ext θ
          rw [smul_eq_mul, norm_circleMap_zero, abs_of_pos hr.1]
          ring
        rw [hcirc, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        ring
      rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
        integral_pow]
      norm_num
      ring
    have hvol_le : volume.real ((fun z : ℂ ↦ z ^ 2) '' Metric.ball (0 : ℂ) 1) ≤ Real.pi := by
      have hsub : (fun z : ℂ ↦ z ^ 2) '' Metric.ball (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) 1 := by
        rintro _ ⟨z, hz, rfl⟩
        rw [mem_ball, dist_zero_right] at hz
        rw [mem_ball, dist_zero_right]
        dsimp only
        rw [norm_pow]
        nlinarith [norm_nonneg z]
      have hfin : volume (Metric.ball (0 : ℂ) 1) ≠ ⊤ :=
        ((measure_mono ball_subset_closedBall).trans_lt
          (isCompact_closedBall (0 : ℂ) 1).measure_lt_top).ne
      have hmono := measureReal_mono hsub hfin
      have hvol_ball : volume.real (Metric.ball (0 : ℂ) 1) = Real.pi := by
        rw [Measure.real_def, _root_.Complex.volume_ball]
        simp
      linarith
    rw [hint_eq]
    intro heq
    linarith [Real.pi_pos]

/-- **Negative witness (failure of `0 ≤ J_f`)**: complex conjugation `conj` satisfies
`∫ z in Metric.ball (0 : ℂ) 1, complexJacobian conj z = -Real.pi ≠ Real.pi = volume.real ...`. -/
theorem not_signed_area_formula_conj_on_ball :
    ∫ z in Metric.ball (0 : ℂ) 1, complexJacobian conj z ∂volume = -Real.pi ∧
      volume.real (conj '' Metric.ball (0 : ℂ) 1) = Real.pi ∧
      ∫ z in Metric.ball (0 : ℂ) 1, complexJacobian conj z ∂volume ≠
        volume.real (conj '' Metric.ball (0 : ℂ) 1) := by
  have hint : ∫ z in Metric.ball (0 : ℂ) 1, complexJacobian conj z ∂volume = -Real.pi := by
    have hconst : complexJacobian conj = fun _ ↦ (-1 : ℝ) := funext complexJacobian_conj
    rw [hconst, setIntegral_const, smul_eq_mul, Measure.real_def, _root_.Complex.volume_ball]
    simp
  have himg : conj '' Metric.ball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [mem_ball, dist_zero_right] using hw
    · intro hz
      refine ⟨conj z, ?_, conj_conj z⟩
      simpa [mem_ball, dist_zero_right] using hz
  have hvol : volume.real (conj '' Metric.ball (0 : ℂ) 1) = Real.pi := by
    rw [himg, Measure.real_def, _root_.Complex.volume_ball]
    simp
  refine ⟨hint, hvol, ?_⟩
  rw [hint, hvol]
  linarith [Real.pi_pos]

/-- **Negative witness (degenerate projection)**: `z ↦ (z.re : ℂ)` collapses `Metric.ball 0 1`
into the real line `{w : ℂ | w.im = 0}` of measure zero, violating strict positivity of the
image area. -/
theorem not_volume_real_image_ball_pos_re :
    volume ((fun z : ℂ ↦ (z.re : ℂ)) '' Metric.ball 0 1) = 0 ∧
      ¬ 0 < volume.real ((fun z : ℂ ↦ (z.re : ℂ)) '' Metric.ball 0 1) := by
  have hsub : (fun z : ℂ ↦ (z.re : ℂ)) '' Metric.ball (0 : ℂ) 1 ⊆ {w : ℂ | w.im = 0} := by
    rintro _ ⟨z, -, rfl⟩
    simp
  have hzero : volume ((fun z : ℂ ↦ (z.re : ℂ)) '' Metric.ball (0 : ℂ) 1) = 0 :=
    measure_mono_null hsub (_root_.Complex.volume_setOf_im_eq 0)
  refine ⟨hzero, ?_⟩
  rw [Measure.real_def, hzero]
  simp

end Witnesses

end PaperLib.Complex
