module

public import PaperLib.Dynamics.Teichmuller.Cylinder.Decomposition
public import PaperLib.Dynamics.Teichmuller.ParabolicAveraging
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SiegelReduction
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.MeasureTheory.Group.FundamentalDomain
import TauCeti.MeasureTheory.Group.ProperlyDiscontinuous
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Concrete Torus Witnesses for Flat Cylinders, Parabolic Directions, and Veech Groups

standard Lean axioms `[Nontrivial]` positive and negative witnesses on the Gaussian complex
torus
`Dynamics.GaussianTorus` ($\mathbb{C} / \mathbb{Z}[i]$) and the genus-$1$ torus stratum
`Dynamics.TorusStratum` for the flat-cylinder and Veech-group API in
`PaperLib.Dynamics.Teichmuller.Cylinder`:

1. **Concrete flat cylinder and flat area on `gaussianTorusTranslationStructure`**:
   explicit horizontal unit cylinder `Dynamics.gaussianTorusHorizontalCylinder` ($c = 1$, $h = 1$,
   $\theta = 0$, area $1$, modulus $1$), exact area identity
   `Dynamics.flatArea_gaussianTorusTranslationStructure`, and positive witnesses
   `Dynamics.hasCylinderInDirection_gaussianTorus_zero`,
   `Dynamics.isPeriodicDirection_gaussianTorus_zero`, and
   `Dynamics.isParabolicDirection_gaussianTorus_zero`.
2. **Relative period group and irrational-direction negative witness**:
   exact identification `Dynamics.relPeriodGroup_gaussianTorusTranslationStructure`
   ($\Lambda_{\mathrm{rel}} = \mathbb{Z}[i]$), yielding the negative witness
   `Dynamics.not_hasCylinderInDirection_gaussianTorus_arctan_sqrt_two` via
   `Dynamics.FlatCylinder.corePeriod_mem_relPeriodGroup` and irrationality of $\sqrt{2}$.
3. **Veech group and Veech-surface positive and negative witnesses**:
   exact identification `Dynamics.translationVeechGroup_gaussianTorusTranslationStructure`
   ($\mathrm{SL}(\alpha) = \mathrm{SL}_2(\mathbb{Z})$), positive witnesses
   `Dynamics.isVeechTranslation_gaussianTorusTranslationStructure` and
   `Dynamics.isVeechSurface_torusStratum` via Siegel reduction and finite cone volume
   (`Dynamics.exists_slInt_mul_mem_siegelLeftSet`,
   `Dynamics.volume_annulus_siegelLeftSet_lt_top`), and negative witness
   `Dynamics.not_isVeechSurface_coset_upperParabolicSubgroup` on the `[Nontrivial]` carrier
   `SL(2, ℝ) ⧸ upperParabolicSubgroup`.

## Main declarations

- `Dynamics.stdTorusConePt`, `Dynamics.torusPeriodMatrix_stdTorusConePt`,
  `Dynamics.gaussianTorusTranslationStructure_complexCovector`,
  `Dynamics.gaussianTorusTranslationStructure_realCovector`.
- `Dynamics.gaussianTorusHorizontalCylinder`,
  `Dynamics.flatArea_gaussianTorusTranslationStructure`,
  `Dynamics.hasCylinderInDirection_gaussianTorus_zero`,
  `Dynamics.isPeriodicDirection_gaussianTorus_zero`,
  `Dynamics.isParabolicDirection_gaussianTorus_zero`.
- `Dynamics.relPeriodGroup_gaussianTorusTranslationStructure`,
  `Dynamics.not_hasCylinderInDirection_gaussianTorus_of_irrational_tan`,
  `Dynamics.not_hasCylinderInDirection_gaussianTorus_arctan_sqrt_two`.
- `Dynamics.translationVeechGroup_gaussianTorusTranslationStructure`,
  `Dynamics.isVeechTranslation_gaussianTorusTranslationStructure`,
  `Dynamics.isVeechSurface_torusStratum`,
  `Dynamics.not_isVeechSurface_coset_upperParabolicSubgroup`.
-/

@[expose] public section

noncomputable section

open Filter IsManifold MeasureTheory Set Topology
open scoped ContDiff Dynamics ENNReal Manifold Matrix MatrixGroups Pointwise

namespace Dynamics

section GaussianTorusWitnesses

/-- The standard square-torus point `((1, 0), (0, 1))` in `Dynamics.TorusPeriodCone`. -/
def stdTorusConePt : TorusPeriodCone :=
  ⟨(![1, 0], ![0, 1]), by change 0 < (1 : ℝ) * 1 - 0 * 0; norm_num⟩

/-- The period matrix of `Dynamics.stdTorusConePt` is the identity matrix. -/
lemma torusPeriodMatrix_stdTorusConePt :
    torusPeriodMatrix stdTorusConePt = 1 := by
  ext i j
  change (if i = 0 then stdTorusConePt.1.1 j else stdTorusConePt.1.2 j) = (1 : Matrix _ _ ℝ) i j
  fin_cases i <;> fin_cases j <;> simp [stdTorusConePt]

private lemma mvfderiv_chartAt_gaussianTorus (x : GaussianTorus) (v : TangentSpace 𝓘(ℂ) x) :
    mvfderiv 𝓘(ℂ) (chartAt ℂ x) x v = tangentSpaceCastModel 𝓘(ℂ) x v := by
  have hev : ((chartAt ℂ x : GaussianTorus → ℂ) ∘ (chartAt ℂ x).symm) =ᶠ[𝓝 (chartAt ℂ x x)] id := by
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds
      ((chartAt ℂ x).map_source (mem_chart_source ℂ x))] with u hu
    exact (chartAt ℂ x).right_inv hu
  have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ x) x :=
    (contMDiffAt_of_mem_maximalAtlas (n := (1 : WithTop ℕ∞)) (chart_mem_maximalAtlas x)
      (mem_chart_source ℂ x)).mdifferentiableAt one_ne_zero
  simp [mvfderiv, mfderiv, hmd, hev.deriv_eq, NormedSpace.fromTangentSpace]

/-- On `Dynamics.gaussianTorusTranslationStructure`, the complex covector equals the model
tangent-space cast `tangentSpaceCastModel 𝓘(ℝ, ℂ) x v`. -/
lemma gaussianTorusTranslationStructure_complexCovector (x : GaussianTorus)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    gaussianTorusTranslationStructure.complexCovector x v =
      tangentSpaceCastModel 𝓘(ℝ, ℂ) x v := by
  change mvfderiv 𝓘(ℂ) (chartAt ℂ x) x ((tangentSpaceCastModel 𝓘(ℂ) x).symm
    (tangentSpaceCastModel 𝓘(ℝ, ℂ) x (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id x v))) =
    tangentSpaceCastModel 𝓘(ℝ, ℂ) x v
  rw [mvfderiv_chartAt_gaussianTorus, ContinuousLinearEquiv.apply_symm_apply, mfderiv_id]
  rfl

/-- On `Dynamics.gaussianTorusTranslationStructure`, the real covector extracts the real and
imaginary parts of `tangentSpaceCastModel 𝓘(ℝ, ℂ) x v`. -/
lemma gaussianTorusTranslationStructure_realCovector (x : GaussianTorus)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    gaussianTorusTranslationStructure.realCovector x v =
      ![(tangentSpaceCastModel 𝓘(ℝ, ℂ) x v).re, (tangentSpaceCastModel 𝓘(ℝ, ℂ) x v).im] := by
  ext i; fin_cases i <;> simp [gaussianTorusTranslationStructure_complexCovector]

private lemma gaussianTorusTranslationStructure_isMarkedDiffeoEquiv_std :
    gaussianTorusTranslationStructure.IsMarkedDiffeoEquiv
      (torusTranslationStructure stdTorusConePt) :=
  ⟨Diffeomorph.refl 𝓘(ℝ, ℂ) GaussianTorus 1, fun _ ↦ rfl, fun x v ↦ by
    change (torusTranslationStructure stdTorusConePt).realCovector x
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id x v) = gaussianTorusTranslationStructure.realCovector x v
    rw [mfderiv_id, ContinuousLinearMap.id_apply, torusTranslationStructure_realCovector,
      torusPeriodMatrix_stdTorusConePt, Matrix.one_mulVec,
      gaussianTorusTranslationStructure_realCovector]⟩

/-- The canonical horizontal unit flat cylinder $(\mathbb{R}/\mathbb{Z}) \times (0, 1)$ on
`Dynamics.gaussianTorusTranslationStructure` with circumference $1$, height $1$, and angle $0$. -/
def gaussianTorusHorizontalCylinder : FlatCylinder gaussianTorusTranslationStructure where
  circumference := 1
  circumference_pos := one_pos
  height := 1
  height_pos := one_pos
  angle := 0
  toFun p := torusProj ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
  continuousOn_closed := (contMDiff_torusProj.continuous.comp
    ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))).continuousOn
  periodic_closed s t _ := by
    rw [gaussianLattice.orbitRelQuotient_mk_eq_mk_iff]
    refine mem_gaussianLattice_iff.mpr ⟨1, 0, ?_⟩
    push_cast; ring
  mapsTo_compl_range s t ht hmem := by
    obtain ⟨i, hi⟩ := hmem
    have h0 : torusProj ((s : ℂ) + (t : ℂ) * Complex.I) = torusProj 0 := by
      simpa [Fin.eq_zero i] using hi.symm
    obtain ⟨m, n, hmn⟩ := mem_gaussianLattice_iff.mp
      (by simpa using gaussianLattice.orbitRelQuotient_mk_eq_mk_iff.mp h0)
    have him : t = (n : ℝ) := by simpa using congrArg Complex.im hmn
    have hn0 : (0 : ℤ) < n := Int.cast_pos (R := ℝ).mp (by linarith [ht.1])
    have hn1 : n < (1 : ℤ) := Int.cast_lt (R := ℝ).mp (by rw [Int.cast_one]; linarith [ht.2])
    omega
  injOn_strip := by
    rintro ⟨s₁, t₁⟩ ⟨hs₁, ht₁⟩ ⟨s₂, t₂⟩ ⟨hs₂, ht₂⟩ heq
    obtain ⟨m, n, hmn⟩ := mem_gaussianLattice_iff.mp
      (gaussianLattice.orbitRelQuotient_mk_eq_mk_iff.mp heq)
    have hre : s₁ - s₂ = (m : ℝ) := by simpa using congrArg Complex.re hmn
    have him : t₁ - t₂ = (n : ℝ) := by simpa using congrArg Complex.im hmn
    have hs₁' : 0 ≤ s₁ ∧ s₁ < 1 := hs₁
    have hs₂' : 0 ≤ s₂ ∧ s₂ < 1 := hs₂
    have ht₁' : 0 < t₁ ∧ t₁ < 1 := ht₁
    have ht₂' : 0 < t₂ ∧ t₂ < 1 := ht₂
    have hm : m = 0 := by
      have h1 : (-1 : ℤ) < m := Int.cast_lt (R := ℝ).mp (by push_cast; linarith)
      have h2 : m < (1 : ℤ) := Int.cast_lt (R := ℝ).mp (by push_cast; linarith)
      omega
    have hn : n = 0 := by
      have h1 : (-1 : ℤ) < n := Int.cast_lt (R := ℝ).mp (by push_cast; linarith)
      have h2 : n < (1 : ℤ) := Int.cast_lt (R := ℝ).mp (by push_cast; linarith)
      omega
    exact Prod.ext (by subst hm; simp at hre; linarith) (by subst hn; simp at him; linarith)
  contMDiffOn := by
    let φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
    have hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 1 φ :=
      contMDiff_iff_contDiff.mpr <|
        ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
          ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))
    exact (contMDiff_torusProj.comp hφ).contMDiffOn
  covector_eq s t _ v := by
    let φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
    let Lφ : ℝ × ℝ →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) Complex.I
    have hφ_eq : φ = Lφ := funext fun p ↦ by
      simp [φ, Lφ, Complex.real_smul]
    have hφ_md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) φ (s, t) := by
      rw [hφ_eq]
      exact (contMDiff_iff_contDiff.mpr Lφ.contDiff (s, t)).mdifferentiableAt one_ne_zero
    have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (torusProj ∘ φ) (s, t)
          ((NormedSpace.fromTangentSpace (s, t)).symm v) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) torusProj (φ (s, t))
          ((NormedSpace.fromTangentSpace (φ (s, t))).symm (Lφ v)) := by
      rw [mfderiv_comp_apply (s, t) ((contMDiff_torusProj (φ (s, t))).mdifferentiableAt one_ne_zero)
        hφ_md]
      congr 1
      have hcast : NormedSpace.fromTangentSpace (φ (s, t))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) φ (s, t)
            ((NormedSpace.fromTangentSpace (s, t)).symm v)) = Lφ v := by
        simp only [mfderiv, hφ_md, ↓reduceIte, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
          NormedSpace.fromTangentSpace, modelWithCornersSelf_coe, range_id, fderivWithin_univ,
          writtenInExtChartAt, extChartAt_self_apply, Function.comp_def, id_eq]
        change (fderiv ℝ φ (s, t)) v = Lφ v
        rw [hφ_eq, Lφ.fderiv]
      exact (NormedSpace.fromTangentSpace (φ (s, t))).injective (by simpa using hcast)
    change gaussianTorusTranslationStructure.complexCovector (torusProj (φ (s, t)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (torusProj ∘ φ) (s, t)
        ((NormedSpace.fromTangentSpace (s, t)).symm v)) = _
    rw [hcomp, gaussianTorusTranslationStructure_complexCovector,
      tangentSpaceCastModel_mfderiv_torusProj]
    simp [Lφ, Complex.real_smul]
  boundary_bottom := ⟨0, ⟨0, by simp⟩⟩
  boundary_top := ⟨0, ⟨0, by
    symm
    change torusProj ((0 : ℂ) + (1 : ℂ) * Complex.I) = torusProj 0
    rw [gaussianLattice.orbitRelQuotient_mk_eq_mk_iff]
    exact mem_gaussianLattice_iff.mpr ⟨0, 1, by simp⟩⟩⟩

/-- Circumference of `Dynamics.gaussianTorusHorizontalCylinder` is `1`. -/
@[simp] lemma gaussianTorusHorizontalCylinder_circumference :
    gaussianTorusHorizontalCylinder.circumference = 1 := rfl

/-- Height of `Dynamics.gaussianTorusHorizontalCylinder` is `1`. -/
@[simp] lemma gaussianTorusHorizontalCylinder_height :
    gaussianTorusHorizontalCylinder.height = 1 := rfl

/-- Angle of `Dynamics.gaussianTorusHorizontalCylinder` is `0`. -/
@[simp] lemma gaussianTorusHorizontalCylinder_angle :
    gaussianTorusHorizontalCylinder.angle = 0 := rfl

/-- Area of `Dynamics.gaussianTorusHorizontalCylinder` is `1`. -/
@[simp] lemma gaussianTorusHorizontalCylinder_area :
    gaussianTorusHorizontalCylinder.area = 1 := by
  simp [FlatCylinder.area_eq_mul]

/-- Modulus of `Dynamics.gaussianTorusHorizontalCylinder` is `1`. -/
@[simp] lemma gaussianTorusHorizontalCylinder_modulus :
    gaussianTorusHorizontalCylinder.modulus = 1 := by
  simp [FlatCylinder.modulus_eq_div]

/-- The flat area of the standard Gaussian torus `Dynamics.gaussianTorusTranslationStructure`
equals `1`. -/
theorem flatArea_gaussianTorusTranslationStructure :
    flatArea gaussianTorusTranslationStructure = 1 := by
  have _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  have hcompl : (gaussianTorusHorizontalCylinder.image)ᶜ =
      torusProj '' {z : ℂ | z.im = 0} := by
    ext x; obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
    simp only [Set.mem_compl_iff, FlatCylinder.mem_image_iff, Set.mem_image, Set.mem_Ioo,
      Set.mem_ofPred_eq]
    constructor
    · intro hnot
      have hint : ∃ n : ℤ, z.im = n := by
        by_contra hno
        have ht0 : 0 < Int.fract z.im := lt_of_le_of_ne (Int.fract_nonneg _) fun h0 ↦
          hno ⟨⌊z.im⌋, by linarith [Int.fract_add_floor z.im]⟩
        refine hnot ⟨z.re, Int.fract z.im, ⟨ht0, Int.fract_lt_one _⟩, ?_⟩
        change torusProj ((z.re : ℂ) + ((Int.fract z.im : ℝ) : ℂ) * Complex.I) = torusProj z
        rw [gaussianLattice.orbitRelQuotient_mk_eq_mk_iff]
        refine mem_gaussianLattice_iff.mpr ⟨0, -⌊z.im⌋, ?_⟩
        apply Complex.ext
        · simp
        · simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add,
            Int.cast_neg, Int.cast_zero, Complex.neg_re, Complex.intCast_re]
          linarith [Int.fract_add_floor z.im]
      obtain ⟨n, hn⟩ := hint
      refine ⟨(z.re : ℂ), by simp, ?_⟩
      rw [gaussianLattice.orbitRelQuotient_mk_eq_mk_iff]
      refine mem_gaussianLattice_iff.mpr ⟨0, -n, ?_⟩
      apply Complex.ext <;> simp [hn]
    · rintro ⟨w, hw, hweq⟩ ⟨s, t, ⟨ht0, ht1⟩, hst⟩
      have hts : torusProj ((s : ℂ) + (t : ℂ) * Complex.I) = torusProj w := hst.trans hweq.symm
      obtain ⟨m, n, hmn⟩ := mem_gaussianLattice_iff.mp
        (gaussianLattice.orbitRelQuotient_mk_eq_mk_iff.mp hts)
      have him : t = (n : ℝ) := by simpa [hw] using congrArg Complex.im hmn
      have ht1' : t < 1 := ht1
      have hn0 : (0 : ℤ) < n := Int.cast_pos (R := ℝ).mp (by linarith)
      have hn1 : n < (1 : ℤ) := Int.cast_lt (R := ℝ).mp (by rw [Int.cast_one]; linarith)
      omega
  have hmeas_compl : areaMeasure gaussianTorusTranslationStructure
      (gaussianTorusHorizontalCylinder.image)ᶜ = 0 := by
    rw [hcompl]
    have hsub : torusProj '' {z : ℂ | z.im = 0} ⊆
        torusProj '' ((fun s : ℝ ↦ (s : ℂ)) '' Set.Icc (0 : ℝ) 1) := by
      rintro _ ⟨z, hz, rfl⟩
      have hzim : z.im = 0 := hz
      refine ⟨((Int.fract z.re : ℝ) : ℂ), ⟨Int.fract z.re,
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩, ?_⟩
      rw [gaussianLattice.orbitRelQuotient_mk_eq_mk_iff]
      refine mem_gaussianLattice_iff.mpr ⟨-⌊z.re⌋, 0, ?_⟩
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.ofReal_re, Int.cast_neg, Int.cast_zero,
          Complex.neg_re, Complex.intCast_re, zero_mul, add_zero]
        linarith [Int.fract_add_floor z.re]
      · simp [hzim]
    have hline_vol : (volume : Measure ℂ) {w : ℂ | w.im = 0} = 0 := by
      have hmap : Measure.map Complex.measurableEquivRealProd (volume : Measure ℂ) = volume :=
        Complex.volume_preserving_equiv_real_prod.map_eq
      have hpre : Complex.measurableEquivRealProd ⁻¹' (Set.univ ×ˢ ({0} : Set ℝ)) =
          {w : ℂ | w.im = 0} := by ext w; simp [Complex.measurableEquivRealProd]
      rw [← hpre, ← Measure.map_apply Complex.measurableEquivRealProd.measurable
        (MeasurableSet.univ.prod (measurableSet_singleton 0)), hmap, Measure.volume_eq_prod,
        Measure.prod_prod, Real.volume_singleton, mul_zero]
    have hcomp_T : IsCompact (torusProj '' ((fun s : ℝ ↦ (s : ℂ)) '' Set.Icc (0 : ℝ) 1)) :=
      (isCompact_Icc.image Complex.continuous_ofReal).image contMDiff_torusProj.continuous
    obtain ⟨t, ht⟩ := hcomp_T.elim_finite_subcover
      (fun x : GaussianTorus ↦ (chartAt ℂ x).source)
      (fun x ↦ (chartAt ℂ x).open_source)
      (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, mem_chart_source ℂ x⟩)
    have hsub_fin : torusProj '' ((fun s : ℝ ↦ (s : ℂ)) '' Set.Icc (0 : ℝ) 1) ⊆
        ⋃ x ∈ t, (chartAt ℂ x).symm '' ((chartAt ℂ x).target ∩
          ⋃ l : gaussianLattice, (fun w : ℂ ↦ w + l.1) '' {w : ℂ | w.im = 0}) := by
      rintro y hy
      obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.mp (ht hy)
      refine Set.mem_iUnion₂.mpr ⟨x, hxt, chartAt ℂ x y, ⟨(chartAt ℂ x).map_source hyx, ?_⟩,
        (chartAt ℂ x).left_inv hyx⟩
      obtain ⟨_, ⟨s, _, rfl⟩, rfl⟩ := hy
      obtain ⟨_, hc_symm⟩ := TauCeti.exists_symm_eq_addQuotientMk_of_mem_atlas_addQuotient
        (chart_mem_atlas ℂ x)
      have hsymm : (chartAt ℂ x).symm (chartAt ℂ x (torusProj (s : ℂ))) =
          torusProj (chartAt ℂ x (torusProj (s : ℂ))) := by
        simpa using (hc_symm (chartAt ℂ x (torusProj (s : ℂ))) ((chartAt ℂ x).map_source hyx)).2
      have hq : torusProj (chartAt ℂ x (torusProj (s : ℂ))) = torusProj (s : ℂ) := by
        rw [← hsymm, (chartAt ℂ x).left_inv hyx]
      have hdiff : chartAt ℂ x (torusProj (s : ℂ)) - (s : ℂ) ∈ gaussianLattice :=
        gaussianLattice.orbitRelQuotient_mk_eq_mk_iff.mp hq
      exact Set.mem_iUnion.mpr ⟨⟨chartAt ℂ x (torusProj (s : ℂ)) - (s : ℂ), hdiff⟩,
        (s : ℂ), Complex.ofReal_im s, by ring⟩
    refine measure_mono_null (hsub.trans hsub_fin)
      ((measure_biUnion_null_iff t.countable_toSet).mpr fun x _ ↦ ?_)
    let c := chartAt ℂ x
    let E : Set ℂ := c.target ∩ ⋃ l : gaussianLattice, (fun w : ℂ ↦ w + l.1) '' {w : ℂ | w.im = 0}
    have htrans_eq : ∀ l : gaussianLattice,
        (fun w : ℂ ↦ w + l.1) '' {w : ℂ | w.im = 0} =
          (fun w : ℂ ↦ w + (-l.1)) ⁻¹' {w : ℂ | w.im = 0} := fun l ↦ by
      ext u; simp only [Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq]
      exact ⟨fun ⟨w, hw, h⟩ ↦ by rw [← h]; simpa using hw,
        fun hu ↦ ⟨u + (-l.1), hu, by ring⟩⟩
    have hE_meas : MeasurableSet E := by
      refine c.open_target.measurableSet.inter (MeasurableSet.iUnion fun l ↦ ?_)
      rw [htrans_eq l]
      exact (isClosed_eq Complex.continuous_im continuous_const).measurableSet.preimage
        (continuous_id.add continuous_const).measurable
    have hE_vol : (volume : Measure ℂ) E = 0 := by
      refine measure_mono_null Set.inter_subset_right (measure_iUnion_null fun l ↦ ?_)
      rw [htrans_eq l, MeasureTheory.measure_preimage_add_right, hline_vol]
    have hcE_sub : c.symm '' E ⊆ (extChartAt 𝓘(ℝ, ℂ) x).source := by
      rintro _ ⟨u, hu, rfl⟩; rw [extChartAt_source]; exact c.map_target hu.1
    have hcE_meas : MeasurableSet (c.symm '' E) :=
      hE_meas.image_of_continuousOn_injOn (c.continuousOn_symm.mono Set.inter_subset_left)
        (c.symm.injOn.mono Set.inter_subset_left)
    rw [areaMeasure_eq_baseAreaForm_measure gaussianTorusTranslationStructure,
      (baseAreaForm gaussianTorusTranslationStructure).measure_apply_of_subset hcE_meas hcE_sub]
    have himg_eq : extChartAt 𝓘(ℝ, ℂ) x '' (c.symm '' E) = E := by
      ext u; simp only [Set.mem_image, extChartAt_coe, modelWithCornersSelf_coe, Function.comp_def,
        id_eq, c]
      exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, huv⟩ ↦ by rw [← huv, (chartAt ℂ x).right_inv hv.1]; exact hv,
        fun hu ↦ ⟨(chartAt ℂ x).symm u, ⟨u, hu, rfl⟩, (chartAt ℂ x).right_inv hu.1⟩⟩
    have hE_haar : (Module.finBasisOfFinrankEq ℝ ℂ (Fact.out : Module.finrank ℝ ℂ = 2)).addHaar E =
        0 := by
      rw [Measure.isAddLeftInvariant_eq_smul
        (Module.finBasisOfFinrankEq ℝ ℂ (Fact.out : Module.finrank ℝ ℂ = 2)).addHaar
        (volume : Measure ℂ), smul_apply, hE_vol, smul_zero]
    rw [himg_eq, Measure.restrict_eq_zero.mpr hE_haar, lintegral_zero_measure]
  have hmeas_img : MeasurableSet gaussianTorusHorizontalCylinder.image := by
    rw [gaussianTorusHorizontalCylinder.image_eq_strip]
    exact (measurableSet_Ico.prod measurableSet_Ioo).image_of_continuousOn_injOn
      (gaussianTorusHorizontalCylinder.contMDiffOn.continuousOn.mono
        (Set.prod_mono (Set.subset_univ _) Subset.rfl))
      gaussianTorusHorizontalCylinder.injOn_strip
  have huniv : areaMeasure gaussianTorusTranslationStructure Set.univ = 1 := by
    have hsplit := measure_add_measure_compl hmeas_img
      (μ := areaMeasure gaussianTorusTranslationStructure)
    rw [gaussianTorusHorizontalCylinder.areaMeasure_image, gaussianTorusHorizontalCylinder_area,
      ENNReal.ofReal_one, hmeas_compl, add_zero] at hsplit
    exact hsplit.symm
  rw [← areaMeasure_univ gaussianTorusTranslationStructure, huniv, ENNReal.toReal_one]

/-- Positive `[Nontrivial]` witness for `Dynamics.HasCylinderInDirection`: the Gaussian torus
admits a horizontal flat cylinder. -/
theorem hasCylinderInDirection_gaussianTorus_zero :
    HasCylinderInDirection gaussianTorusTranslationStructure 0 :=
  ⟨gaussianTorusHorizontalCylinder, IsParallelAngle.refl 0⟩

/-- Positive `[Nontrivial]` witness for `Dynamics.IsPeriodicDirection`: the horizontal direction
`0` is periodic on `Dynamics.gaussianTorusTranslationStructure`. -/
theorem isPeriodicDirection_gaussianTorus_zero :
    IsPeriodicDirection gaussianTorusTranslationStructure 0 :=
  ⟨1, fun _ ↦ gaussianTorusHorizontalCylinder, Nat.zero_lt_one,
    fun _ ↦ IsParallelAngle.refl 0,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
    by simp [flatArea_gaussianTorusTranslationStructure]⟩

/-- Positive `[Nontrivial]` witness for `Dynamics.IsParabolicDirection`: the horizontal direction
`0` is parabolic on `Dynamics.gaussianTorusTranslationStructure`. -/
theorem isParabolicDirection_gaussianTorus_zero :
    IsParabolicDirection gaussianTorusTranslationStructure 0 :=
  ⟨1, fun _ ↦ gaussianTorusHorizontalCylinder,
    ⟨Nat.zero_lt_one, fun _ ↦ IsParallelAngle.refl 0,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
      by simp [flatArea_gaussianTorusTranslationStructure]⟩,
    fun _ _ ↦ ⟨1, by simp⟩⟩

/-- Exact identification of the relative period group of
`Dynamics.gaussianTorusTranslationStructure` as the Gaussian integer lattice
$\mathbb{Z}[i] \le \mathbb{C}$. -/
theorem relPeriodGroup_gaussianTorusTranslationStructure :
    relPeriodGroup gaussianTorusTranslationStructure = gaussianLattice.toAddSubgroup := by
  apply le_antisymm
  · refine (AddSubgroup.closure_le _).mpr ?_
    rintro z ⟨i, j, γ, rfl⟩
    have hγ0 : γ 0 = torusProj 0 := by simp
    have hγ1 : γ 1 = torusProj 0 := by simp
    have hcov :=
      (AddSubgroup.isAddQuotientCoveringMap_quotientMk gaussianLattice.toAddSubgroup).isCoveringMap
    obtain ⟨Γ, hΓπ, hΓ0⟩ := hcov.exists_path_lifts ⟨γ, γ.continuous⟩ (0 : ℂ) hγ0
    have hΓ1_lat : Γ 1 ∈ gaussianLattice := by
      have h1 : torusProj (Γ 1) = torusProj 0 := (congrFun hΓπ 1).trans hγ1
      simpa using gaussianLattice.orbitRelQuotient_mk_eq_mk_iff.mp h1
    let segT : Path (torusProj 0) (torusProj 0) :=
      { toFun := fun u ↦ torusProj ((u : ℝ) • Γ 1)
        continuous_toFun := contMDiff_torusProj.continuous.comp
          (continuous_subtype_val.smul continuous_const)
        source' := by simp
        target' := by simp [hΓ1_lat] }
    have hhom_T : γ.Homotopic segT := by
      refine ⟨{ toFun := fun p ↦ torusProj ((1 - (p.1 : ℝ)) • Γ p.2 + (p.1 : ℝ) • ((p.2 : ℝ) • Γ 1))
                continuous_toFun := contMDiff_torusProj.continuous.comp (by fun_prop)
                map_zero_left := fun u ↦ by
                  change torusProj ((1 - (0 : ℝ)) • Γ u + (0 : ℝ) • ((u : ℝ) • Γ 1)) = γ u
                  simp only [sub_zero, one_smul, zero_smul, add_zero]
                  exact congrFun hΓπ u
                map_one_left := fun u ↦ by
                  change torusProj ((1 - (1 : ℝ)) • Γ u + (1 : ℝ) • ((u : ℝ) • Γ 1)) =
                    torusProj ((u : ℝ) • Γ 1)
                  simp
                prop' := fun t u hu ↦ by
                  rcases hu with rfl | rfl
                  · change torusProj ((1 - (t : ℝ)) • Γ 0 + (t : ℝ) • ((0 : ℝ) • Γ 1)) = γ 0
                    simp [hΓ0, hγ0]
                  · change torusProj ((1 - (t : ℝ)) • Γ 1 + (t : ℝ) • ((1 : ℝ) • Γ 1)) = γ 1
                    rw [one_smul, ← add_smul, sub_add_cancel, one_smul]
                    exact (gaussianLattice.orbitRelQuotient_mk_eq_mk_iff.mpr
                      (by simpa using hΓ1_lat)).trans hγ1.symm }⟩
    have hper_eq : translationPathPeriod gaussianTorusTranslationStructure
          (Path.Homotopic.Quotient.mk γ) =
        translationPathPeriod gaussianTorusTranslationStructure
          (Path.Homotopic.Quotient.mk segT) :=
      congrArg (translationPathPeriod gaussianTorusTranslationStructure) (Quotient.sound hhom_T)
    rw [hper_eq]
    let f : ℝ → GaussianTorus := fun t ↦ torusProj (t • Γ 1)
    have hf_md : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 f :=
      contMDiff_torusProj.comp (contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const))
    have hper_seg : translationPathPeriod gaussianTorusTranslationStructure
          (Path.Homotopic.Quotient.mk segT) =
        gaussianTorusTranslationStructure.pathPeriod f :=
      translationPathPeriod_eq_pathPeriod gaussianTorusTranslationStructure hf_md segT
        (fun _ ↦ rfl)
    rw [hper_seg]
    change (∫ t in (0 : ℝ)..1, gaussianTorusTranslationStructure.complexCovector (f t)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) f t ((NormedSpace.fromTangentSpace t).symm 1))) ∈ _
    have hval : ∀ t : ℝ, gaussianTorusTranslationStructure.complexCovector (f t)
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) f t ((NormedSpace.fromTangentSpace t).symm 1)) = Γ 1 := fun t ↦ by
      have hlin : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (fun s : ℝ ↦ s • Γ 1) :=
        contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const)
      have hmd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun s : ℝ ↦ s • Γ 1) t :=
        (hlin t).mdifferentiableAt one_ne_zero
      have hcomp : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) f t ((NormedSpace.fromTangentSpace t).symm 1) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) torusProj (t • Γ 1)
            ((NormedSpace.fromTangentSpace (t • Γ 1)).symm (Γ 1)) := by
        rw [show f = torusProj ∘ (fun s : ℝ ↦ s • Γ 1) from rfl,
          mfderiv_comp_apply t ((contMDiff_torusProj _).mdifferentiableAt one_ne_zero) hmd]
        congr 1
        have hd : HasFDerivAt (fun s : ℝ ↦ s • Γ 1)
            (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (Γ 1)) t :=
          (hasFDerivAt_id t).smul_const (Γ 1)
        have hcast : NormedSpace.fromTangentSpace (t • Γ 1)
            (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun s : ℝ ↦ s • Γ 1) t
              ((NormedSpace.fromTangentSpace t).symm 1)) = Γ 1 := by
          simp only [mfderiv, hmd, ↓reduceIte, ContinuousLinearMap.comp_apply,
            ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
            NormedSpace.fromTangentSpace, modelWithCornersSelf_coe, range_id, fderivWithin_univ,
            writtenInExtChartAt, extChartAt_self_apply, Function.comp_def, id_eq]
          change (fderiv ℝ (fun s : ℝ ↦ s • Γ 1) t) 1 = Γ 1
          rw [hd.fderiv]; simp
        exact (NormedSpace.fromTangentSpace (t • Γ 1)).injective (by simpa using hcast)
      rw [hcomp, gaussianTorusTranslationStructure_complexCovector,
        tangentSpaceCastModel_mfderiv_torusProj]
    simp_rw [hval]
    simpa using hΓ1_lat
  · intro z hz
    obtain ⟨m, n, rfl⟩ := mem_gaussianLattice_iff.mp hz
    have h1_mem : (1 : ℂ) ∈ relPeriodGroup gaussianTorusTranslationStructure := by
      have hper := torusTranslationStructure_pathPeriod_torusLoop stdTorusConePt 0
      have hloop : (torusTranslationStructure stdTorusConePt).pathPeriod (torusLoop 0) = 1 := by
        rw [hper, periodSpaceToComplex_apply]; simp [stdTorusConePt]
      let γ : Path (torusProj 0) (torusProj 0) :=
        { toFun := fun u ↦ torusLoop 0 u
          continuous_toFun := (contMDiff_torusLoop 0).continuous.comp continuous_subtype_val
          source' := (torusLoop_zero_one 0).1
          target' := (torusLoop_zero_one 0).2 }
      rw [relPeriodGroup_eq_of_isMarkedDiffeoEquiv
        gaussianTorusTranslationStructure_isMarkedDiffeoEquiv_std, ← hloop,
        ← translationPathPeriod_eq_pathPeriod (torusTranslationStructure stdTorusConePt)
          (contMDiff_torusLoop 0) γ (fun _ ↦ rfl)]
      exact translationPathPeriod_mem_relPeriodGroup (torusTranslationStructure stdTorusConePt)
        (i := 0) (j := 0) γ
    have hI_mem : Complex.I ∈ relPeriodGroup gaussianTorusTranslationStructure := by
      have hper := torusTranslationStructure_pathPeriod_torusLoop stdTorusConePt 1
      have hloop : (torusTranslationStructure stdTorusConePt).pathPeriod (torusLoop 1) =
          Complex.I := by
        rw [hper, periodSpaceToComplex_apply]; simp [stdTorusConePt]
      let γ : Path (torusProj 0) (torusProj 0) :=
        { toFun := fun u ↦ torusLoop 1 u
          continuous_toFun := (contMDiff_torusLoop 1).continuous.comp continuous_subtype_val
          source' := (torusLoop_zero_one 1).1
          target' := (torusLoop_zero_one 1).2 }
      rw [relPeriodGroup_eq_of_isMarkedDiffeoEquiv
        gaussianTorusTranslationStructure_isMarkedDiffeoEquiv_std, ← hloop,
        ← translationPathPeriod_eq_pathPeriod (torusTranslationStructure stdTorusConePt)
          (contMDiff_torusLoop 1) γ (fun _ ↦ rfl)]
      exact translationPathPeriod_mem_relPeriodGroup (torusTranslationStructure stdTorusConePt)
        (i := 0) (j := 0) γ
    simpa [zsmul_eq_mul] using (relPeriodGroup gaussianTorusTranslationStructure).add_mem
      (zsmul_mem h1_mem m) (zsmul_mem hI_mem n)

/-- **Negative witness for `Dynamics.HasCylinderInDirection`**: any direction `θ` whose slope
`Real.tan θ` is irrational admits no flat cylinder on
`Dynamics.gaussianTorusTranslationStructure`. -/
theorem not_hasCylinderInDirection_gaussianTorus_of_irrational_tan {θ : ℝ}
    (hθ : Irrational (Real.tan θ)) :
    ¬ HasCylinderInDirection gaussianTorusTranslationStructure θ := by
  rintro ⟨C, hpar⟩
  have hmem : C.corePeriod ∈ gaussianLattice := by
    have h := C.corePeriod_mem_relPeriodGroup
    rwa [relPeriodGroup_gaussianTorusTranslationStructure] at h
  obtain ⟨m, n, hmn⟩ := mem_gaussianLattice_iff.mp hmem
  have hre : C.corePeriod.re = m := by simpa using congrArg Complex.re hmn
  have him : C.corePeriod.im = n := by simpa using congrArg Complex.im hmn
  have htan_eq : Real.tan C.angle = Real.tan θ := by
    obtain ⟨k, hk⟩ := hpar
    have : C.angle = θ + k * Real.pi := by linarith
    rw [this, Real.tan_add_int_mul_pi]
  have hre_val : C.corePeriod.re = C.circumference * Real.cos C.angle := C.corePeriod_re
  have him_val : C.corePeriod.im = C.circumference * Real.sin C.angle := C.corePeriod_im
  have hcos_ne : Real.cos C.angle ≠ 0 := by
    intro h0
    rw [← htan_eq, Real.tan_eq_sin_div_cos, h0, div_zero] at hθ
    exact hθ ⟨0, by simp⟩
  have hm_ne : (m : ℝ) ≠ 0 := by
    rw [← hre, hre_val]; exact mul_ne_zero C.circumference_pos.ne' hcos_ne
  refine hθ ⟨(n : ℚ) / (m : ℚ), ?_⟩
  push_cast
  rw [← htan_eq, Real.tan_eq_sin_div_cos, ← him, ← hre, him_val, hre_val,
    mul_div_mul_left _ _ C.circumference_pos.ne']

/-- Concrete negative witness for `Dynamics.HasCylinderInDirection`: the direction
`Real.arctan √2` admits no flat cylinder on `Dynamics.gaussianTorusTranslationStructure`. -/
theorem not_hasCylinderInDirection_gaussianTorus_arctan_sqrt_two :
    ¬ HasCylinderInDirection gaussianTorusTranslationStructure (Real.arctan (Real.sqrt 2)) :=
  not_hasCylinderInDirection_gaussianTorus_of_irrational_tan <| by
    rw [Real.tan_arctan]; exact irrational_sqrt_two

/-- Exact identification of the Veech group of `Dynamics.gaussianTorusTranslationStructure` as
$\mathrm{SL}_2(\mathbb{Z}) \le \mathrm{SL}_2(\mathbb{R})$. -/
theorem translationVeechGroup_gaussianTorusTranslationStructure :
    translationVeechGroup gaussianTorusTranslationStructure = specialLinearIntSubgroup 2 := by
  rw [translationVeechGroup_eq_of_isMarkedDiffeoEquiv
    gaussianTorusTranslationStructure_isMarkedDiffeoEquiv_std]
  ext B
  rw [mem_translationVeechGroup_iff, mem_specialLinearIntSubgroup_iff]
  have hdef : (torusTranslationStructure stdTorusConePt).IsLinearlyDeformedBy B.1
      (torusTranslationStructure (B • stdTorusConePt)) := fun x v ↦ by
    rw [torusTranslationStructure_realCovector, torusTranslationStructure_realCovector,
      torusPeriodMatrix_sl2_smul, Matrix.mulVec_mulVec]
  have hveech_iff : (∃ f : GaussianTorus ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ GaussianTorus,
      (∀ i, f (torusProj 0) = torusProj 0) ∧ ∀ (x : GaussianTorus) (v : TangentSpace 𝓘(ℝ, ℂ) x),
        (torusTranslationStructure stdTorusConePt).realCovector (f x)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) =
          B.1.mulVec ((torusTranslationStructure stdTorusConePt).realCovector x v)) ↔
      (torusTranslationStructure (B • stdTorusConePt)).IsMarkedDiffeoEquiv
        (torusTranslationStructure stdTorusConePt) :=
    ⟨fun ⟨f, hfp, hfω⟩ ↦ ⟨f, hfp, fun x v ↦ (hfω x v).trans (hdef x v).symm⟩,
     fun ⟨f, hfp, hfω⟩ ↦ ⟨f, hfp, fun x v ↦ (hfω x v).trans (hdef x v)⟩⟩
  rw [hveech_iff, isMarkedDiffeoEquiv_torusTranslationStructure_iff,
    torusPeriodConeProj_sl2_smul]
  have hto : torusPeriodConeToPosSL2 stdTorusConePt = (⟨1, one_pos⟩, (1 : SL(2, ℝ))) := by
    apply torusPeriodConeToPosSL2.symm.injective
    rw [torusPeriodConeToPosSL2.symm_apply_apply]
    apply Subtype.ext; rw [torusPeriodConeToPosSL2_symm_val]
    apply Prod.ext <;> ext j <;> fin_cases j <;> simp [stdTorusConePt]
  have hproj_std : torusPeriodConeProj stdTorusConePt =
      ((⟨1, one_pos⟩ : {r : ℝ // 0 < r}), (QuotientGroup.mk 1 : UnitAreaTorusStratum)) := by
    change ((torusPeriodConeToPosSL2 stdTorusConePt).1,
      QuotientGroup.mk (torusPeriodConeToPosSL2 stdTorusConePt).2) = _
    rw [hto]
  rw [hproj_std]
  change ((⟨1, one_pos⟩ : {r : ℝ // 0 < r}),
      B • (QuotientGroup.mk 1 : UnitAreaTorusStratum)) =
    ((⟨1, one_pos⟩ : {r : ℝ // 0 < r}), (QuotientGroup.mk 1 : UnitAreaTorusStratum)) ↔ _
  simp only [Prod.mk.injEq, true_and]
  change (QuotientGroup.mk (B * 1) : UnitAreaTorusStratum) = QuotientGroup.mk 1 ↔ _
  rw [mul_one, QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff, TauCeti.Lie.mem_integralSL2Subgroup]

private instance : LocallyCompactSpace SL(2, ℝ) :=
  let _ : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) := Pi.locallyCompactSpace_of_finite
  Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

private instance : SecondCountableTopology SL(2, ℝ) :=
  let _ : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.secondCountableTopology

private lemma isMeasureLattice_of_exists_finite_cover_sl2
    {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [Countable Γ]
    {μ : Measure SL(2, ℝ)} [μ.IsHaarMeasure]
    {S : Set SL(2, ℝ)} (hS_meas : MeasurableSet S) (hS_ne : μ S ≠ ⊤)
    (hcov : ∀ g : SL(2, ℝ), ∃ γ ∈ Γ, γ * g ∈ S) :
    Γ.IsMeasureLattice μ := by
  have hfree : (TauCeti.freeLocus Γ SL(2, ℝ) : Set SL(2, ℝ))ᶜ = ∅ := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not,
      SetLike.mem_coe, TauCeti.mem_freeLocus, Subgroup.eq_bot_iff_forall]
    exact fun γ hγ ↦ Subtype.ext (mul_eq_right.mp (MulAction.mem_stabilizer_iff.mp hγ))
  obtain ⟨F, hF_meas, hF_disj, hF⟩ :=
    μ.exists_isFundamentalDomain_of_properlyDiscontinuousSMul (G := Γ)
      (by rw [hfree, measure_empty])
  have : SMulInvariantMeasure Γ SL(2, ℝ) μ := ⟨fun γ _ _ ↦ measure_preimage_mul μ (γ : SL(2, ℝ)) _⟩
  have hF_le : μ F ≤ μ S := by
    have hsmul : ∀ γ : Γ, (γ : SL(2, ℝ)) • (F ∩ (γ : SL(2, ℝ))⁻¹ • S) = (γ • F) ∩ S := fun γ ↦ by
      ext y; simp only [Set.mem_smul_set, Set.mem_inter_iff, Subgroup.smul_def]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, ⟨hxF, ⟨s, hsS, hxs⟩⟩, rfl⟩
        exact ⟨⟨x, hxF, rfl⟩, by rwa [← hxs, smul_eq_mul, smul_eq_mul, mul_inv_cancel_left]⟩
      · rintro ⟨⟨x, hxF, rfl⟩, hγxS⟩
        exact ⟨x, ⟨hxF, ⟨(γ : SL(2, ℝ)) * x, hγxS, by simp⟩⟩, rfl⟩
    calc μ F ≤ μ (⋃ γ : Γ, F ∩ (γ : SL(2, ℝ))⁻¹ • S) := measure_mono fun x hx ↦ by
            obtain ⟨γ, hγ, hγx⟩ := hcov x
            exact Set.mem_iUnion.mpr ⟨⟨γ, hγ⟩, hx, ⟨γ * x, hγx, by simp⟩⟩
      _ ≤ ∑' γ : Γ, μ (F ∩ (γ : SL(2, ℝ))⁻¹ • S) := measure_iUnion_le _
      _ = ∑' γ : Γ, μ ((γ • F) ∩ S) := tsum_congr fun γ ↦ by rw [← hsmul γ, measure_smul]
      _ = μ (⋃ γ : Γ, (γ • F) ∩ S) := (measure_iUnion
          (fun _ _ hne ↦ (hF_disj hne).mono Set.inter_subset_left Set.inter_subset_left)
          (fun γ ↦ (hF_meas.const_smul γ).inter hS_meas)).symm
      _ ≤ μ S := measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_right)
  exact (Subgroup.isMeasureLattice_iff Γ μ).mpr ⟨inferInstance, inferInstance, ⟨F, hF⟩,
    (MeasureTheory.covolume_pos (G := Γ) (α := SL(2, ℝ)) (μ := μ) (NeZero.ne μ)).ne',
    by rw [hF.covolume_eq_volume μ]; exact ne_top_of_le_ne_top hS_ne hF_le⟩

private def mulLeftLinTwo (B : Matrix (Fin 2) (Fin 2) ℝ) :
    (Fin 2 → Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → Fin 2 → ℝ) where
  toFun A i j := (B * Matrix.of A) i j
  map_add' A C := funext fun i ↦ funext fun j ↦ by
    change (B * (Matrix.of A + Matrix.of C)) i j = (B * Matrix.of A) i j + (B * Matrix.of C) i j
    rw [Matrix.mul_add, Matrix.add_apply]
  map_smul' c A := funext fun i ↦ funext fun j ↦ by
    change (B * (c • Matrix.of A)) i j = c * (B * Matrix.of A) i j
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]

private def posDetSetTwo : Set (Fin 2 → Fin 2 → ℝ) := {A | 0 < (Matrix.of A).det}

private lemma continuous_det_of_two : Continuous (fun A : Fin 2 → Fin 2 → ℝ ↦ (Matrix.of A).det) :=
  Continuous.matrix_det (continuous_matrix fun i j ↦ continuous_apply_apply i j)

private noncomputable def glPosHaarTwo : Measure (Fin 2 → Fin 2 → ℝ) :=
  (volume.restrict posDetSetTwo).withDensity (fun A ↦ ENNReal.ofReal (((Matrix.of A).det ^ 2)⁻¹))

private lemma glPosHaarTwo_preimage_mulLeft (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : 0 < B.det)
    {E : Set (Fin 2 → Fin 2 → ℝ)} (hE : MeasurableSet E) :
    glPosHaarTwo (mulLeftLinTwo B ⁻¹' E) = glPosHaarTwo E := by
  have hdet_L : LinearMap.det (mulLeftLinTwo B) = B.det ^ 2 := by
    let e : (Fin 2 → Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → Fin 2 → ℝ) :=
      { toFun := fun A j i ↦ A i j, invFun := fun A i j ↦ A j i
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hconj : e.toLinearMap.comp ((mulLeftLinTwo B).comp e.symm.toLinearMap) =
        LinearMap.pi fun j : Fin 2 ↦ (Matrix.toLin' B).comp (LinearMap.proj j) := by
      ext A j i; simp [mulLeftLinTwo, Matrix.mulVec, dotProduct, Matrix.mul_apply, e]
    have hdet := LinearMap.det_conj (mulLeftLinTwo B) e
    rw [hconj, LinearMap.det_pi] at hdet; rw [← hdet]; simp [LinearMap.det_toLin']
  have hL_meas : Measurable (mulLeftLinTwo B) :=
    (LinearMap.continuous_of_finiteDimensional (mulLeftLinTwo B)).measurable
  have hopen : IsOpen posDetSetTwo := isOpen_lt continuous_const continuous_det_of_two
  have hmap_vol : Measure.map (mulLeftLinTwo B) (volume : Measure (Fin 2 → Fin 2 → ℝ)) =
      ENNReal.ofReal ((B.det ^ 2)⁻¹) • volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (hdet_L ▸ (pow_pos hB 2).ne'), hdet_L,
      abs_of_pos (inv_pos.mpr (pow_pos hB 2))]
  have hdens : Measurable (fun A : Fin 2 → Fin 2 → ℝ ↦
      ENNReal.ofReal (((Matrix.of A).det ^ 2)⁻¹)) :=
    ((continuous_det_of_two.measurable.pow_const 2).inv).ennreal_ofReal
  have hpre_pos : mulLeftLinTwo B ⁻¹' posDetSetTwo = posDetSetTwo := by
    ext A; change 0 < (B * Matrix.of A).det ↔ 0 < (Matrix.of A).det
    rw [Matrix.det_mul]; exact mul_pos_iff_of_pos_left hB
  let g : (Fin 2 → Fin 2 → ℝ) → ℝ≥0∞ :=
    (posDetSetTwo ∩ E).indicator (fun A ↦ ENNReal.ofReal (((Matrix.of A).det ^ 2)⁻¹))
  have hcomp : ∀ A, g (mulLeftLinTwo B A) = ENNReal.ofReal ((B.det ^ 2)⁻¹) *
      (posDetSetTwo ∩ mulLeftLinTwo B ⁻¹' E).indicator
        (fun A ↦ ENNReal.ofReal (((Matrix.of A).det ^ 2)⁻¹)) A := fun A ↦ by
    dsimp only [g]
    by_cases hA : A ∈ posDetSetTwo ∩ mulLeftLinTwo B ⁻¹' E
    · have hLA : mulLeftLinTwo B A ∈ posDetSetTwo ∩ E :=
        ⟨by rw [← hpre_pos] at hA; exact hA.1, hA.2⟩
      rw [Set.indicator_of_mem hLA, Set.indicator_of_mem hA,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_pos hB 2).le)]
      congr 1; change (((B * Matrix.of A).det) ^ 2)⁻¹ = (B.det ^ 2)⁻¹ * ((Matrix.of A).det ^ 2)⁻¹
      rw [Matrix.det_mul, mul_pow, mul_inv]
    · have hLA : mulLeftLinTwo B A ∉ posDetSetTwo ∩ E := fun h ↦
        hA ⟨by rw [← hpre_pos]; exact h.1, h.2⟩
      rw [Set.indicator_of_notMem hLA, Set.indicator_of_notMem hA, mul_zero]
  have hlint : ∫⁻ A, g (mulLeftLinTwo B A) ∂volume =
      ENNReal.ofReal ((B.det ^ 2)⁻¹) * ∫⁻ C, g C ∂volume := by
    rw [← lintegral_map (hdens.indicator (hopen.measurableSet.inter hE)) hL_meas,
      hmap_vol, lintegral_smul_measure, smul_eq_mul]
  rw [show ∫⁻ A, g (mulLeftLinTwo B A) ∂volume =
      ENNReal.ofReal ((B.det ^ 2)⁻¹) * glPosHaarTwo (mulLeftLinTwo B ⁻¹' E) by
    simp_rw [hcomp]
    rw [lintegral_const_mul _ (hdens.indicator (hopen.measurableSet.inter (hL_meas hE))),
      glPosHaarTwo, withDensity_apply _ (hL_meas hE), Measure.restrict_restrict (hL_meas hE),
      ← lintegral_indicator ((hL_meas hE).inter hopen.measurableSet), Set.inter_comm],
    show ∫⁻ C, g C ∂volume = glPosHaarTwo E by
      rw [glPosHaarTwo, withDensity_apply _ hE, Measure.restrict_restrict hE,
        ← lintegral_indicator (hE.inter hopen.measurableSet), Set.inter_comm]] at hlint
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hB 2))).ne'
    ENNReal.ofReal_ne_top).mp hlint

private def coneMapTwo (p : Multiplicative ℝ × SL(2, ℝ)) : Fin 2 → Fin 2 → ℝ :=
  fun i j ↦ Real.exp p.1.toAdd * p.2.1 i j

private lemma det_coneMapTwo (p : Multiplicative ℝ × SL(2, ℝ)) :
    (Matrix.of (coneMapTwo p)).det = Real.exp p.1.toAdd ^ 2 := by
  have hmat : Matrix.of (coneMapTwo p) = Real.exp p.1.toAdd • p.2.1 := by ext i j; rfl
  rw [hmat, Matrix.det_smul, Fintype.card_fin, p.2.2, mul_one]

private lemma coneMapTwo_mul (p q : Multiplicative ℝ × SL(2, ℝ)) :
    coneMapTwo (p * q) = mulLeftLinTwo (Matrix.of (coneMapTwo p)) (coneMapTwo q) := funext fun i ↦
  funext fun j ↦ by
    simp only [coneMapTwo, mulLeftLinTwo, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_mul,
      Prod.snd_mul, toAdd_mul, Real.exp_add, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma coneMapTwo_mem_posDetSetTwo (p : Multiplicative ℝ × SL(2, ℝ)) :
    coneMapTwo p ∈ posDetSetTwo := by
  change 0 < (Matrix.of (coneMapTwo p)).det; rw [det_coneMapTwo]; exact pow_pos (Real.exp_pos _) 2

private def coneHomeoTwo : (Multiplicative ℝ × SL(2, ℝ)) ≃ₜ posDetSetTwo where
  toFun p := ⟨coneMapTwo p, coneMapTwo_mem_posDetSetTwo p⟩
  invFun A :=
    let s : ℝ := Real.sqrt (Matrix.of A.1).det
    (Multiplicative.ofAdd (Real.log s), ⟨s⁻¹ • Matrix.of A.1, by
      rw [Matrix.det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt A.2.le,
        inv_mul_cancel₀ A.2.ne']⟩)
  left_inv := fun ⟨u, g⟩ ↦ by
    have hs : Real.sqrt (Matrix.of (coneMapTwo (u, g))).det = Real.exp u.toAdd := by
      rw [det_coneMapTwo, Real.sqrt_sq (Real.exp_pos u.toAdd).le]
    exact Prod.ext (by simp [hs]) (Subtype.ext <| Matrix.ext fun i j ↦ by simp [coneMapTwo, hs])
  right_inv A := Subtype.ext <| funext fun i ↦ funext fun j ↦ by
    have hs_pos : 0 < Real.sqrt (Matrix.of A.1).det := Real.sqrt_pos.mpr A.2
    simp [coneMapTwo, Real.exp_log hs_pos, mul_inv_cancel_left₀ hs_pos.ne']
  continuous_toFun := by
    have hsl := Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℝ) |>.continuous
    exact Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦
      (Real.continuous_exp.comp ((continuous_id : Continuous Multiplicative.toAdd).comp
        continuous_fst)).mul (((continuous_apply j).comp ((continuous_apply i).comp hsl)).comp
          continuous_snd)) _
  continuous_invFun := by
    have hs : Continuous (fun A : posDetSetTwo ↦ Real.sqrt (Matrix.of A.1).det) :=
      Real.continuous_sqrt.comp (continuous_det_of_two.comp continuous_subtype_val)
    exact Continuous.prodMk ((continuous_id : Continuous Multiplicative.ofAdd).comp
      (hs.log fun A ↦ (Real.sqrt_pos.mpr A.2).ne')) (Continuous.subtype_mk (continuous_pi fun i ↦
        continuous_pi fun j ↦ (hs.inv₀ fun A ↦ (Real.sqrt_pos.mpr A.2).ne').mul
          ((continuous_apply_apply i j).comp continuous_subtype_val)) _)

private lemma isHaarMeasure_comap_coneMapTwo
    {ms : MeasurableSpace (Multiplicative ℝ)} (hms : @BorelSpace (Multiplicative ℝ) _ ms) :
    (glPosHaarTwo.comap coneMapTwo).IsHaarMeasure := by
  have : BorelSpace (Multiplicative ℝ) := hms
  have : SecondCountableTopology (Multiplicative ℝ) := inferInstanceAs (SecondCountableTopology ℝ)
  have hΦ_oe : IsOpenEmbedding coneMapTwo :=
    (isOpen_lt continuous_const continuous_det_of_two).isOpenEmbedding_subtypeVal.comp
      coneHomeoTwo.isOpenEmbedding
  have hΦ_me : MeasurableEmbedding coneMapTwo := hΦ_oe.measurableEmbedding
  have hμH_apply : ∀ {E : Set (Multiplicative ℝ × SL(2, ℝ))}, MeasurableSet E →
      (glPosHaarTwo.comap coneMapTwo) E = glPosHaarTwo (coneMapTwo '' E) := fun hE ↦
    Measure.comap_apply coneMapTwo hΦ_me.injective hΦ_me.measurableSet_image' _ hE
  have : (glPosHaarTwo.comap coneMapTwo).IsMulLeftInvariant := ⟨fun x ↦ Measure.ext fun E hE ↦ by
    rw [Measure.map_apply (continuous_const_mul x).measurable hE,
      hμH_apply ((continuous_const_mul x).measurable hE), hμH_apply hE]
    have hB_pos : 0 < (Matrix.of (coneMapTwo x)).det := coneMapTwo_mem_posDetSetTwo x
    have hpre_eq : coneMapTwo '' ((x * ·) ⁻¹' E) =
        mulLeftLinTwo (Matrix.of (coneMapTwo x)) ⁻¹' (coneMapTwo '' E) := by
      ext A; simp only [Set.mem_image, Set.mem_preimage]
      refine ⟨fun ⟨y, hy, hyA⟩ ↦ ⟨x * y, hy, by rw [← hyA]; exact coneMapTwo_mul x y⟩,
        fun ⟨z, hz, hAz⟩ ↦ ?_⟩
      have hA_pos : A ∈ posDetSetTwo := (mul_pos_iff_of_pos_left hB_pos).mp <| by
        rw [← Matrix.det_mul, show (Matrix.of (coneMapTwo x) * Matrix.of A).det =
          (Matrix.of (coneMapTwo z)).det from congrArg (fun M ↦ (Matrix.of M).det) hAz.symm]
        exact coneMapTwo_mem_posDetSetTwo z
      let y := coneHomeoTwo.symm ⟨A, hA_pos⟩
      have hyA : coneMapTwo y = A := congrArg Subtype.val (coneHomeoTwo.apply_symm_apply _)
      exact ⟨y, (hΦ_me.injective (by rw [coneMapTwo_mul, hyA, hAz]) : x * y = z) ▸ hz, hyA⟩
    rw [hpre_eq, glPosHaarTwo_preimage_mulLeft _ hB_pos (hΦ_me.measurableSet_image' hE)]⟩
  let B : Set (Fin 2 → Fin 2 → ℝ) := Metric.closedBall (coneMapTwo 1) (1 / 4)
  have hB_det : ∀ A ∈ B, (1 / 2 : ℝ) ≤ (Matrix.of A).det ∧ (Matrix.of A).det ≤ 2 := fun A hA ↦ by
    have h1 : ∀ i j : Fin 2, |A i j - (if i = j then (1 : ℝ) else 0)| ≤ 1 / 4 := fun i j ↦ by
      simpa [Real.dist_eq, coneMapTwo, Matrix.one_apply] using
        (dist_le_pi_dist _ _ j).trans ((dist_le_pi_dist _ _ i).trans (Metric.mem_closedBall.mp hA))
    have h00 := abs_sub_le_iff.mp (h1 0 0); have h01 := abs_sub_le_iff.mp (h1 0 1)
    have h10 := abs_sub_le_iff.mp (h1 1 0); have h11 := abs_sub_le_iff.mp (h1 1 1)
    simp only [Fin.reduceEq, ↓reduceIte] at h00 h01 h10 h11
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply]; constructor <;> nlinarith
  have hB_pos : B ⊆ posDetSetTwo := fun A hA ↦ by
    change 0 < (Matrix.of A).det; linarith [(hB_det A hA).1]
  let K : Set (Multiplicative ℝ × SL(2, ℝ)) := coneMapTwo ⁻¹' B
  have hK_img : coneMapTwo '' K = B := Set.image_preimage_eq_of_subset fun A hA ↦
    ⟨coneHomeoTwo.symm ⟨A, hB_pos hA⟩, congrArg Subtype.val (coneHomeoTwo.apply_symm_apply _)⟩
  have hK_comp : IsCompact K := by
    rw [hΦ_oe.isInducing.isCompact_iff, hK_img]; exact isCompact_closedBall _ _
  have hμK : (glPosHaarTwo.comap coneMapTwo) K =
      ∫⁻ A in B, ENNReal.ofReal (((Matrix.of A).det ^ 2)⁻¹) ∂(volume.restrict posDetSetTwo) := by
    rw [hμH_apply hK_comp.measurableSet, hK_img, glPosHaarTwo,
      withDensity_apply _ Metric.isClosed_closedBall.measurableSet]
  refine Measure.isHaarMeasure_of_isCompact_nonempty_interior _ K hK_comp
    ⟨1, mem_interior.mpr ⟨coneMapTwo ⁻¹' Metric.ball (coneMapTwo 1) (1 / 4),
      Set.preimage_mono Metric.ball_subset_closedBall,
      Metric.isOpen_ball.preimage hΦ_oe.continuous, Metric.mem_ball_self (by norm_num)⟩⟩ ?_ ?_
  · rw [hμK]
    refine ne_of_gt <| lt_of_lt_of_le (b := ENNReal.ofReal (1 / 4) *
        volume (Metric.ball (coneMapTwo 1) (1 / 4)))
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
        (Metric.isOpen_ball.measure_pos volume ⟨_, Metric.mem_ball_self (by norm_num)⟩).ne') ?_
    calc ENNReal.ofReal (1 / 4) * volume (Metric.ball (coneMapTwo 1) (1 / 4))
        ≤ ENNReal.ofReal (1 / 4) * (volume.restrict posDetSetTwo) B := by
          rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet,
            Set.inter_eq_left.mpr hB_pos]
          exact mul_le_mul_right (measure_mono Metric.ball_subset_closedBall) _
      _ = ∫⁻ _ in B, ENNReal.ofReal (1 / 4) ∂(volume.restrict posDetSetTwo) :=
          (setLIntegral_const B _).symm
      _ ≤ ∫⁻ A in B, ENNReal.ofReal (((Matrix.of A).det ^ 2)⁻¹) ∂(volume.restrict posDetSetTwo) :=
          setLIntegral_mono_ae
            (((continuous_det_of_two.measurable.pow_const 2).inv).ennreal_ofReal.aemeasurable)
            (Filter.Eventually.of_forall fun A hA ↦ ENNReal.ofReal_le_ofReal <| by
              have hd := hB_det A hA
              calc (1 / 4 : ℝ) = (4 : ℝ)⁻¹ := by norm_num
                _ ≤ ((Matrix.of A).det ^ 2)⁻¹ := inv_anti₀ (by nlinarith) (by nlinarith))
  · rw [hμK]
    refine ne_of_lt <| calc
      ∫⁻ A in B, ENNReal.ofReal (((Matrix.of A).det ^ 2)⁻¹) ∂(volume.restrict posDetSetTwo)
        ≤ ∫⁻ _ in B, ENNReal.ofReal 4 ∂(volume.restrict posDetSetTwo) :=
          setLIntegral_mono_ae measurable_const.aemeasurable (Filter.Eventually.of_forall fun A hA ↦
            ENNReal.ofReal_le_ofReal <| by
              have hd := hB_det A hA
              calc ((Matrix.of A).det ^ 2)⁻¹ ≤ ((1 / 2 : ℝ) ^ 2)⁻¹ :=
                    inv_anti₀ (by norm_num) (by nlinarith)
                _ = 4 := by norm_num)
      _ = ENNReal.ofReal 4 * (volume.restrict posDetSetTwo) B := setLIntegral_const B _
      _ ≤ ENNReal.ofReal 4 * volume B := mul_le_mul_right (Measure.restrict_le_self _) _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall _ _).measure_lt_top

private lemma exists_haar_isMeasureLattice_specialLinearIntSubgroup_two :
    ∃ μ : Measure SL(2, ℝ),
      μ.IsHaarMeasure ∧ (specialLinearIntSubgroup 2).IsMeasureLattice μ := by
  let _ : MeasurableSpace (Multiplicative ℝ) := inferInstanceAs (MeasurableSpace ℝ)
  have hms : BorelSpace (Multiplicative ℝ) := inferInstanceAs (BorelSpace ℝ)
  have : SecondCountableTopology (Multiplicative ℝ) := inferInstanceAs (SecondCountableTopology ℝ)
  have : T2Space (Multiplicative ℝ) := inferInstanceAs (T2Space ℝ)
  have hΦ_me : MeasurableEmbedding coneMapTwo :=
    ((isOpen_lt continuous_const continuous_det_of_two).isOpenEmbedding_subtypeVal.comp
      coneHomeoTwo.isOpenEmbedding).measurableEmbedding
  let μSL : Measure SL(2, ℝ) := Measure.haar
  let μR : Measure (Multiplicative ℝ) := Measure.haar
  let μH : Measure (Multiplicative ℝ × SL(2, ℝ)) := glPosHaarTwo.comap coneMapTwo
  have : μH.IsHaarMeasure := isHaarMeasure_comap_coneMapTwo hms
  let J : Set (Multiplicative ℝ) := {u | Real.log (1 / 2) < u.toAdd ∧ u.toAdd < 0}
  have hto : Continuous (Multiplicative.toAdd : Multiplicative ℝ → ℝ) := continuous_id
  have hJ_open : IsOpen J := (isOpen_lt continuous_const hto).inter (isOpen_lt hto continuous_const)
  have hJ_pos : 0 < μR J := hJ_open.measure_pos μR ⟨Multiplicative.ofAdd (Real.log (3 / 4)),
    Real.log_lt_log (by norm_num) (by norm_num), Real.log_neg (by norm_num) (by norm_num)⟩
  have hJ_half : ∀ {u : Multiplicative ℝ}, u ∈ J → (1 / 2 : ℝ) ≤ Real.exp u.toAdd := fun hu ↦ by
    have h := Real.exp_le_exp.mpr hu.1.le; rwa [Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)] at h
  have hS_meas : MeasurableSet (siegelLeftSet 2) := (isOpen_siegelLeftSet 2).measurableSet
  have hμH_fin : μH (J ×ˢ siegelLeftSet 2) < ⊤ := by
    rw [Measure.comap_apply coneMapTwo hΦ_me.injective hΦ_me.measurableSet_image' _
      (hJ_open.measurableSet.prod hS_meas), glPosHaarTwo,
      withDensity_apply _ (hΦ_me.measurableSet_image' (hJ_open.measurableSet.prod hS_meas))]
    have himg_sub : coneMapTwo '' (J ×ˢ siegelLeftSet 2) ⊆
        {A | ∃ t ∈ Set.Icc ((1 : ℝ) / 2) 1, ∃ g ∈ siegelLeftSet 2, Matrix.of A = t • g.1} := by
      rintro A ⟨⟨u, g⟩, ⟨hu, hg⟩, rfl⟩
      exact ⟨Real.exp u.toAdd, ⟨hJ_half hu, (Real.exp_lt_one_iff.mpr hu.2).le⟩, g, hg,
        by ext i j; rfl⟩
    calc ∫⁻ A in coneMapTwo '' (J ×ˢ siegelLeftSet 2),
            ENNReal.ofReal (((Matrix.of A).det ^ 2)⁻¹) ∂(volume.restrict posDetSetTwo)
        ≤ ∫⁻ _ in coneMapTwo '' (J ×ˢ siegelLeftSet 2),
            ENNReal.ofReal 16 ∂(volume.restrict posDetSetTwo) :=
          setLIntegral_mono_ae measurable_const.aemeasurable (Filter.Eventually.of_forall <| by
            rintro A ⟨p, ⟨hu, _⟩, rfl⟩; rw [det_coneMapTwo, ← pow_mul]
            exact ENNReal.ofReal_le_ofReal (by
              calc (Real.exp p.1.toAdd ^ 4)⁻¹ ≤ ((1 / 2 : ℝ) ^ 4)⁻¹ :=
                    inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) (hJ_half hu) 4)
                _ = 16 := by norm_num))
      _ = ENNReal.ofReal 16 * (volume.restrict posDetSetTwo)
            (coneMapTwo '' (J ×ˢ siegelLeftSet 2)) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal 16 * volume {A : Fin 2 → Fin 2 → ℝ |
            ∃ t ∈ Set.Icc ((1 : ℝ) / 2) 1, ∃ g ∈ siegelLeftSet 2, Matrix.of A = t • g.1} :=
          mul_le_mul_right ((Measure.restrict_le_self _).trans (measure_mono himg_sub)) _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_annulus_siegelLeftSet_lt_top 2)
  have hS_ne_top : μSL (siegelLeftSet 2) ≠ ⊤ := fun htop ↦ hμH_fin.ne <| by
    rw [Measure.isMulLeftInvariant_eq_smul μH (μR.prod μSL), smul_apply, ENNReal.smul_def,
      smul_eq_mul, Measure.prod_prod, htop, ENNReal.mul_top hJ_pos.ne', ENNReal.mul_top
        (ENNReal.coe_ne_zero.mpr (Measure.haarScalarFactor_pos_of_isHaarMeasure μH _).ne')]
  have : DiscreteTopology (specialLinearIntSubgroup 2) :=
    discreteTopology_specialLinearIntSubgroup 2
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  have : Countable SL(2, ℤ) := Subtype.val_injective.countable
  have : Countable (specialLinearIntSubgroup 2) :=
    (by rw [specialLinearIntSubgroup_def, MonoidHom.coe_range]
        exact Set.countable_range (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) :
      (specialLinearIntSubgroup 2 : Set SL(2, ℝ)).Countable).to_subtype
  exact ⟨μSL, inferInstance, isMeasureLattice_of_exists_finite_cover_sl2 hS_meas hS_ne_top
    (exists_slInt_mul_mem_siegelLeftSet (by decide))⟩

/-- Positive `[Nontrivial]` witness for `Dynamics.IsVeechTranslation`: the Gaussian torus
translation structure has Veech group $\mathrm{SL}_2(\mathbb{Z})$, a finite-covolume measure
lattice in $\mathrm{SL}_2(\mathbb{R})$. -/
theorem isVeechTranslation_gaussianTorusTranslationStructure :
    IsVeechTranslation gaussianTorusTranslationStructure := by
  rw [isVeechTranslation_iff, translationVeechGroup_gaussianTorusTranslationStructure]
  exact exists_haar_isMeasureLattice_specialLinearIntSubgroup_two

/-- Positive `[Nontrivial]` witness for `Dynamics.IsVeechSurface`: every point of the genus-$1$
torus stratum `Dynamics.TorusStratum` is a Veech surface. -/
theorem isVeechSurface_torusStratum (x : TorusStratum) : IsVeechSurface x := by
  obtain ⟨r, u⟩ := x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
  have hpt : (r, (QuotientGroup.mk g : UnitAreaTorusStratum)) =
      g • (r, (QuotientGroup.mk 1 : UnitAreaTorusStratum)) :=
    Prod.ext rfl (by change QuotientGroup.mk g = QuotientGroup.mk (g * 1); rw [mul_one])
  rw [hpt, isVeechSurface_smul_iff, isVeechSurface_iff]
  have hstab : MulAction.stabilizer SL(2, ℝ) (r, (QuotientGroup.mk 1 : UnitAreaTorusStratum)) =
      specialLinearIntSubgroup 2 := by
    ext B
    rw [MulAction.mem_stabilizer_iff, mem_specialLinearIntSubgroup_iff]
    change (r, (QuotientGroup.mk (B * 1) : UnitAreaTorusStratum)) =
      (r, (QuotientGroup.mk 1 : UnitAreaTorusStratum)) ↔ _
    simp only [Prod.mk.injEq, true_and, mul_one, QuotientGroup.eq, Subgroup.inv_mem_iff,
      TauCeti.Lie.mem_integralSL2Subgroup]
  rw [hstab]
  exact exists_haar_isMeasureLattice_specialLinearIntSubgroup_two

/-- Negative `[Nontrivial]` witness for `Dynamics.IsVeechSurface`: on the nontrivial homogeneous
space `SL(2, ℝ) ⧸ upperParabolicSubgroup`, the basepoint coset `QuotientGroup.mk 1` is not a Veech
surface because its stabilizer `upperParabolicSubgroup` contains the continuous upper horocycle
one-parameter subgroup and is therefore not discrete. -/
theorem not_isVeechSurface_coset_upperParabolicSubgroup :
    ¬ IsVeechSurface (QuotientGroup.mk 1 : SL(2, ℝ) ⧸ upperParabolicSubgroup) := by
  rintro ⟨μ, _, hLat⟩
  have hstab : MulAction.stabilizer SL(2, ℝ)
      (QuotientGroup.mk 1 : SL(2, ℝ) ⧸ upperParabolicSubgroup) = upperParabolicSubgroup := by
    ext g
    rw [MulAction.mem_stabilizer_iff]
    change (QuotientGroup.mk (g * 1) : SL(2, ℝ) ⧸ upperParabolicSubgroup) = QuotientGroup.mk 1 ↔ _
    rw [mul_one, QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff]
  rw [hstab] at hLat
  have _ : DiscreteTopology upperParabolicSubgroup := hLat.discreteTopology
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp
    (isOpen_discrete ({(1 : upperParabolicSubgroup)} : Set upperParabolicSubgroup))
  have h1U : (1 : SL(2, ℝ)) ∈ U := by
    change (1 : upperParabolicSubgroup) ∈ Subtype.val ⁻¹' U; rw [hU_eq]; rfl
  have hpre_nhds : sl2UpperHorocycle ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    (hU_open.preimage continuous_sl2UpperHorocycle).mem_nhds
      (show (0 : ℝ) ∈ sl2UpperHorocycle ⁻¹' U by simpa [sl2UpperHorocycle_zero] using h1U)
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hpre_nhds
  have hmemU : sl2UpperHorocycle (ε / 2) ∈ U := hε_sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε_pos)]; linarith)
  have heq1 : (⟨sl2UpperHorocycle (ε / 2), sl2UpperHorocycle_mem_upperParabolicSubgroup (ε / 2)⟩ :
      upperParabolicSubgroup) = 1 := by
    have : (⟨sl2UpperHorocycle (ε / 2), sl2UpperHorocycle_mem_upperParabolicSubgroup (ε / 2)⟩ :
        upperParabolicSubgroup) ∈ Subtype.val ⁻¹' U := hmemU
    rwa [hU_eq, Set.mem_singleton_iff] at this
  have hval := congrArg (fun M : upperParabolicSubgroup ↦ M.1.1 0 1) heq1
  simp [sl2UpperHorocycle_apply] at hval
  linarith

end GaussianTorusWitnesses

end Dynamics
end
