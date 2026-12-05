module
public import PaperLib.Geometry.Riemannian.ClosedSpectrum
public import PaperLib.NumberTheory.SelbergZeta.Defs
public import PaperLib.Topology.Algebra.OrbitSpaceCompact.OrbitalMetric
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding
public import TauCeti.Analysis.Complex.Fuchsian.DirichletDomain.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Systole
public import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.SMulGroupoid.Basic
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Between
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Analysis.Complex.UpperHalfPlane.Translation
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.Degree.Homological
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.MeasureTheory.Group.DirichletDomain.Compact
/-! # Closed Fuchsian Groups, Quotient Hyperbolic Surfaces, and Selberg Carrier Bridge -/
public section
noncomputable section
open Bundle Filter Function MeasureTheory Metric MulAction Set TopologicalSpace Topology
  UpperHalfPlane Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup
  TauCeti.SurfaceGroup TauCeti.UpperHalfPlane
open TauCeti (HomologicalOrientation Isom RiemannianIsometry WithMetric chartRiemannianMetric
  chartRiemannianMetric_inner complexManifoldOrientation contMDiffAt_chartAt_comp
  contMDiffChartRiemannianMetric contMDiffChartRiemannianMetric_inner dirichletDomain
  exists_symm_eq_quotientMk_of_mem_atlas_quotient exists_trans_eq_of_mem_atlas_quotient freeLocus
  hasGroupoid_smulGroupoid_quotient hasMFDerivAt_chartAt_comp
  isManifold_of_hasGroupoid_smulGroupoid mem_dirichletDomain mem_freeLocus pslS pslS_inv
  smulGroupoid smulGroupoid_le)
open TauCeti.Manifold (Orientation SobolevH1)
open scoped ContDiff ENNReal InnerProductSpace Manifold MatrixGroups Pointwise
namespace WeilPetersson
local instance instWeilPeterssonContMDiffConstSMulRealPSL2 : ContMDiffConstSMul 𝓘(ℝ, ℂ) ∞ PSL(2, ℝ)
  ℍ := ContMDiffConstSMul.restrictScalars ℝ UpperHalfPlane.instContMDiffConstSMulPSL2

private abbrev 𝕀 := 𝓘(ℝ, ℂ)

private abbrev i₀ : ℍ := UpperHalfPlane.I

private theorem tangentSpaceCastModel_mfderiv_pslSmul (q : PSL(2, ℝ)) (z : ℍ) (v : TangentSpace 𝕀 z)
  : tangentSpaceCastModel 𝕀 (q • z) (mfderiv 𝕀 𝕀 (q • ·) z v) = tangentSpaceCastModel 𝕀 z v *
  smulDeriv q z := by
  rw [((contMDiff_const_smul (I := 𝕀) (n := ∞) q).mdifferentiableAt
    (by simp)).tangentSpaceCastModel_mfderiv_apply]
  have hloc : writtenInExtChartAt 𝕀 𝕀 z (q • ·) =ᶠ[𝓝 (z : ℂ)] fun w : ℂ ↦ ((q • ofComplex w : ℍ) :
    ℂ) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos] with w hw;
      simp only [writtenInExtChartAt, comp_apply]; have hs : (extChartAt 𝕀 z).symm w = ofComplex w
      := UpperHalfPlane.ext <| ((extChartAt 𝕀 z).right_inv (by simpa using hw)).trans (congrArg
      UpperHalfPlane.coe (ofComplex_apply_of_im_pos hw)).symm; rw
      [show ∀ p : ℍ, extChartAt 𝕀 (q • z) p = (p : ℂ) from fun _ ↦ by simp, hs]
  have hfd := (hasStrictDerivAt_coe_smul q z).hasDerivAt.hasFDerivAt.restrictScalars ℝ; rw
    [show extChartAt 𝕀 z z = (z : ℂ) by simp, hloc.fderiv_eq, hfd.fderiv]; simp
    [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]

/-- Every `q : PSL(2, ℝ)` acts on `(ℍ, poincareRiemannianMetric)` as a Riemannian isometry. -/
@[expose] def pslRiemannianIsometry (q : PSL(2, ℝ)) : Isom 𝓘(ℝ, ℂ) ℍ where
  toDiffeomorph := ⟨⟨(q • ·), (q⁻¹ • ·), inv_smul_smul q, smul_inv_smul q⟩, contMDiff_const_smul q,
    contMDiff_const_smul q⁻¹⟩
  inner_mfderiv' z v w := by
    rw [ContMDiffRiemannianMetric.inner_riemannianBundle,
      ContMDiffRiemannianMetric.inner_riemannianBundle]; change poincareRiemannianMetric.inner (q •
      z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (q • ·) z v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (q • ·) z w) =
      poincareRiemannianMetric.inner z v w
    rw [poincareRiemannianMetric_inner, poincareRiemannianMetric_inner,
      tangentSpaceCastModel_mfderiv_pslSmul, tangentSpaceCastModel_mfderiv_pslSmul,
      show ∀ u w' c : ℂ, inner ℝ (u * c) (w' * c) = Complex.normSq c * inner ℝ u w' from
        fun _ _ _ ↦ by simp [Complex.inner, Complex.normSq_apply]; ring]
    induction q using QuotientGroup.induction_on with | H g =>
    have him : ((g : PSL(2, ℝ)) • z).im = z.im / Complex.normSq (denom (mapGL ℝ g) (z : ℂ)) := by
      rw [pslMk_smul, MulAction.compHom_smul_def, im_smul_eq_div_normSq, det_mapGL, Units.val_one,
        abs_one, one_mul]
    have hdn : Complex.normSq (denom (mapGL ℝ g) (z : ℂ)) ≠ 0 :=
      (Complex.normSq_pos.mpr (denom_ne_zero _ z)).ne'
    have hiz : z.im ≠ 0 := z.im_ne_zero; rw [smulDeriv_coe, map_inv₀, map_pow, him]; field_simp

@[simp, grind =] theorem pslRiemannianIsometry_apply (q : PSL(2, ℝ)) (z : ℍ) : pslRiemannianIsometry
  q z = q • z := by rfl

@[simp, grind =] theorem pslRiemannianIsometry_symm_apply (q : PSL(2, ℝ)) (z : ℍ) :
  (pslRiemannianIsometry q).symm z = q⁻¹ • z := (pslRiemannianIsometry q).injective <| by
    change pslRiemannianIsometry q ((pslRiemannianIsometry q).symm z) =
      pslRiemannianIsometry q (q⁻¹ • z)
    rw [RiemannianIsometry.apply_symm_apply, pslRiemannianIsometry_apply, smul_inv_smul]

/-- Group homomorphism `PSL(2, ℝ) →* TauCeti.Isom 𝓘(ℝ, ℂ) ℍ`. -/
def pslToIsom : PSL(2, ℝ) →* Isom 𝓘(ℝ, ℂ) ℍ :=
  ⟨⟨pslRiemannianIsometry, by ext z; simp⟩, fun _ _ ↦ by ext z; simp [mul_smul]⟩

@[simp, grind =] theorem pslToIsom_apply (q : PSL(2, ℝ)) : pslToIsom q = pslRiemannianIsometry q :=
  by rfl

/-- Intrinsic hyperbolic translation length `ℓ(γ) = ⨅ z : ℍ, dist (γ • z) z` of `γ : PSL(2, ℝ)`. -/
@[expose] def pslTranslationLength (γ : PSL(2, ℝ)) : ℝ := ⨅ z : ℍ, dist (γ • z) z

theorem pslTranslationLength_def (γ : PSL(2, ℝ)) :
  pslTranslationLength γ = ⨅ z : ℍ, dist (γ • z) z := rfl

theorem pslTranslationLength_nonneg (γ : PSL(2, ℝ)) : 0 ≤ pslTranslationLength γ :=
  le_ciInf fun _ ↦ dist_nonneg

theorem pslTranslationLength_le_dist (γ : PSL(2, ℝ)) (z : ℍ) :
  pslTranslationLength γ ≤ dist (γ • z) z := ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩ z

@[simp, grind =] theorem pslTranslationLength_one : pslTranslationLength 1 = 0 := le_antisymm
  (by simpa using pslTranslationLength_le_dist 1 UpperHalfPlane.I) (pslTranslationLength_nonneg 1)

@[simp, grind =] theorem pslTranslationLength_inv (γ : PSL(2, ℝ)) : pslTranslationLength γ⁻¹ =
  pslTranslationLength γ := by
  rw [pslTranslationLength_def, pslTranslationLength_def]; congr 1; ext z
  rw [← dist_smul γ (γ⁻¹ • z) z, smul_inv_smul, dist_comm]

@[simp, grind =] theorem pslTranslationLength_conj (σ γ : PSL(2, ℝ)) : pslTranslationLength (σ * γ *
  σ⁻¹) = pslTranslationLength γ := by
  rw [pslTranslationLength_def, pslTranslationLength_def, ← (toPerm σ⁻¹).iInf_comp (g := fun w : ℍ ↦
    dist (γ • w) w)]; congr 1; ext z; simp only [toPerm_apply]; rw [mul_smul, mul_smul, ← dist_smul
    σ⁻¹ (σ • _) z, inv_smul_smul]

@[simp, grind =] theorem pslTranslationLength_dilation (s : ℝ) : pslTranslationLength (↑(dilation
  s)) = |s| := le_antisymm ((pslTranslationLength_le_dist _ UpperHalfPlane.I).trans_eq
  (by rw [pslMk_smul, dist_dilation_smul_I])) (le_ciInf fun z ↦
  (by rw [pslMk_smul]; exact abs_le_dist_dilation_smul s z))

theorem pslTranslationLength_pow_le (γ : PSL(2, ℝ)) (k : ℕ) : pslTranslationLength (γ ^ k) ≤ (k : ℝ)
  * pslTranslationLength γ := by
  have hp (z : ℍ) : dist ((γ ^ k) • z) z ≤ (k : ℝ) * dist (γ • z) z := Nat.rec (by simp) (fun n ih ↦
    by rw [pow_succ', mul_smul]; push_cast
       linarith [dist_triangle (γ • ((γ ^ n) • z)) (γ • z) z, dist_smul γ ((γ ^ n) • z) z]) k
  rcases Nat.eq_zero_or_pos k with rfl | hk; · simp
  rw [← div_le_iff₀' (Nat.cast_pos.mpr hk : (0 : ℝ) < k)]; exact le_ciInf fun z ↦ (div_le_iff₀'
    (Nat.cast_pos.mpr hk)).mpr ((pslTranslationLength_le_dist (γ ^ k) z).trans (hp z))

theorem pslTranslationLength_zpow_conj_dilation (σ : PSL(2, ℝ)) (s : ℝ) (k : ℤ) :
  pslTranslationLength ((σ * ↑(dilation s) * σ⁻¹) ^ k) = |(k : ℝ)| * |s| := by
  rw [← MulAut.conj_apply, ← map_zpow, MulAut.conj_apply, ← QuotientGroup.mk_zpow, dilation_zpow,
    pslTranslationLength_conj, pslTranslationLength_dilation, abs_mul]

/-- Every parabolic element of `PSL(2, ℝ)` has intrinsic translation length `0`. -/
theorem pslTranslationLength_of_isParabolic {γ : PSL(2, ℝ)} (hγ : IsParabolic γ) :
  pslTranslationLength γ = 0 := by
  obtain ⟨σ, x, -, rfl⟩ := isParabolic_iff_exists_conj_upperRightHom.mp hγ; rw
    [pslTranslationLength_conj]; refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (pslTranslationLength_nonneg _); rw [zero_add]; have hsh_pos : 0 < Real.sinh (ε / 2) :=
    Real.sinh_pos_iff.mpr (half_pos hε); set y : ℝ := |x| / (2 * Real.sinh (ε / 2)) + 1; set z : ℍ
    := UpperHalfPlane.mk ⟨0, y⟩ (by positivity); refine (pslTranslationLength_le_dist _ z).trans ?_
  rw [upperRightHom_smul]; have hsh : Real.sinh (dist (x +ᵥ z) z / 2) ≤ Real.sinh (ε / 2) := by
    rw [sinh_half_dist_vadd, show z.im = y from rfl, div_le_iff₀ (by positivity)]
    linarith [show 2 * y * Real.sinh (ε / 2) = |x| + 2 * Real.sinh (ε / 2) by
      simp only [y]; field_simp [hsh_pos.ne']]
  linarith [Real.sinh_strictMono.le_iff_le.mp hsh]

/-- The intrinsic min-displacement locus `{z : ℍ | dist (γ • z) z = pslTranslationLength γ}`. -/
@[expose] def pslAxis (γ : PSL(2, ℝ)) : Set ℍ := {z | dist (γ • z) z = pslTranslationLength γ}

@[simp, grind =] theorem mem_pslAxis_iff (γ : PSL(2, ℝ)) (z : ℍ) :
    z ∈ pslAxis γ ↔ dist (γ • z) z = pslTranslationLength γ := Iff.rfl

@[simp, grind =] theorem pslAxis_inv (γ : PSL(2, ℝ)) : pslAxis γ⁻¹ = pslAxis γ := by ext z; simp
  [mem_pslAxis_iff, pslTranslationLength_inv, ← dist_smul γ (γ⁻¹ • z) z, smul_inv_smul, dist_comm]

@[simp, grind =] theorem pslAxis_conj (σ γ : PSL(2, ℝ)) : pslAxis (σ * γ * σ⁻¹) = σ • pslAxis γ :=
  by ext z; rw [mem_smul_set_iff_inv_smul_mem, mem_pslAxis_iff, mem_pslAxis_iff,
      pslTranslationLength_conj, mul_smul, mul_smul, ← dist_smul σ⁻¹ (σ • _) z, inv_smul_smul]

theorem pslAxis_conj_dilation (σ : PSL(2, ℝ)) {s : ℝ} (hs : s ≠ 0) : pslAxis (σ * ↑(dilation s) *
  σ⁻¹) = range (geodesicLine σ) := by
  rw [pslAxis_conj]; ext z; rw [mem_smul_set_iff_inv_smul_mem, mem_pslAxis_iff,
    pslTranslationLength_dilation, mem_range_geodesicLine_iff, pslMk_smul]; set w : ℍ := σ⁻¹ • z;
    have hcs : 0 < Real.cosh s - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr hs)
  refine ⟨fun hd ↦ ?_, fun hre ↦ Real.cosh_strictMonoOn.injOn dist_nonneg (abs_nonneg s) <| by
    rw [cosh_dist_dilation_smul, hre, zero_div, zero_pow two_ne_zero, add_zero, mul_one,
      add_sub_cancel, Real.cosh_abs]⟩
  have hch : Real.cosh (dist (dilation s • w) w) = Real.cosh s := (by rw [hd, Real.cosh_abs]); rw
    [cosh_dist_dilation_smul] at hch; exact (div_eq_zero_iff.mp (sq_eq_zero_iff.mp
    (by nlinarith : (w.re / w.im) ^ 2 = 0))) |>.resolve_right w.im_ne_zero

/-- Closed Fuchsian surface group of genus `g`: discrete, free, cocompact, covolume `4π(g-1)`. -/
structure IsClosedFuchsianGroup (g : ℕ) (Γ : Subgroup PSL(2, ℝ)) : Prop where
  (discrete : DiscreteTopology Γ) (cancelSMul : IsCancelSMul Γ ℍ)
  compactQuotient : CompactSpace (orbitRel.Quotient Γ ℍ)
  covolume_eq : covolume Γ ℍ = ENNReal.ofReal (4 * Real.pi * ((g : ℝ) - 1))
  nonempty_mulEquiv : Nonempty (Γ ≃* Orientable g 0)

theorem isClosedFuchsianGroup_two_le {g : ℕ} {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsClosedFuchsianGroup g
  Γ) : 2 ≤ g := by have := hΓ.discrete; have hp : 0 < covolume Γ ℍ := covolume_pos (G := Γ) (α := ℍ)
                    (Measure.measure_univ_pos.mp (isOpen_univ.measure_pos volume univ_nonempty)); rw
                    [hΓ.covolume_eq, ENNReal.ofReal_pos] at hp; exact Nat.succ_le_of_lt
                    (by exact_mod_cast (by nlinarith [Real.pi_pos] : (1 : ℝ) < (g : ℝ)))

theorem isClosedFuchsianGroup_hyperbolicSurfaceGroup {g : ℕ} (hg : 2 ≤ g) : IsClosedFuchsianGroup g
  (hyperbolicSurfaceGroup hg) := ⟨inferInstance, inferInstance, inferInstance,
  covolume_hyperbolicSurfaceGroup hg, ⟨hyperbolicSurfaceGroupMulEquiv hg⟩⟩

/-- Canonical multiplicative isomorphism `Γ ≃* Γ.map (MulAut.conj σ).toMonoidHom`. -/
@[expose] def conjSubgroupMulEquiv (Γ : Subgroup PSL(2, ℝ)) (σ : PSL(2, ℝ)) :
    Γ ≃* Γ.map (MulAut.conj σ).toMonoidHom where
  toFun γ := ⟨σ * γ.1 * σ⁻¹, γ.1, γ.2, rfl⟩; invFun γ' := ⟨σ⁻¹ * γ'.1 * σ, by
    rcases γ' with ⟨_, γ, hγ, rfl⟩; simpa [MulAut.conj_apply, mul_assoc] using hγ⟩
  left_inv _ := by ext; group
  right_inv _ := by ext; group
  map_mul' _ _ := by ext; simp only [Subgroup.coe_mul]; group

theorem discreteTopology_map_conj (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] (σ : PSL(2, ℝ)) :
  DiscreteTopology (Γ.map (MulAut.conj σ).toMonoidHom) := Homeomorph.discreteTopology
  ⟨(conjSubgroupMulEquiv Γ σ).toEquiv, Continuous.subtype_mk ((continuous_const.mul
  continuous_subtype_val).mul continuous_const) _, Continuous.subtype_mk ((continuous_const.mul
  continuous_subtype_val).mul continuous_const) _⟩

theorem isCancelSMul_map_conj (Γ : Subgroup PSL(2, ℝ)) [h : IsCancelSMul Γ ℍ] (σ : PSL(2, ℝ)) :
  IsCancelSMul (Γ.map (MulAut.conj σ).toMonoidHom) ℍ := by
  rw [isCancelSMul_iff_stabilizer_eq_bot] at h ⊢; intro z; rw [Subgroup.eq_bot_iff_forall]; rintro
    ⟨_, γ, hγ, rfl⟩ hz; rw [mem_stabilizer_iff, Subgroup.smul_def] at hz; dsimp only
    [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hz; rw [mul_smul, mul_smul] at hz; have hs :
    (⟨γ, hγ⟩ : Γ) ∈ stabilizer Γ (σ⁻¹ • z) := mem_stabilizer_iff.mpr (MulAction.injective σ
    (by simpa [Subgroup.smul_def, smul_inv_smul] using hz)); rw [h (σ⁻¹ • z), Subgroup.mem_bot]
    at hs; have h1 : γ = 1 := congrArg Subtype.val hs; subst h1; ext; simp

private lemma conj_smul_eq (Γ : Subgroup PSL(2, ℝ)) (σ : PSL(2, ℝ)) (γ : Γ) (b : ℍ) :
  (conjSubgroupMulEquiv Γ σ γ) • (σ • b) = σ • (γ • b) := by
  change (σ * γ.1 * σ⁻¹) • (σ • b) = σ • (γ.1 • b); rw [mul_smul, mul_smul, inv_smul_smul]

theorem subgroup_map_conj_inv_self (Γ : Subgroup PSL(2, ℝ)) (σ : PSL(2, ℝ)) : (Γ.map (MulAut.conj
  σ).toMonoidHom).map (MulAut.conj σ⁻¹).toMonoidHom = Γ := by
  rw [Subgroup.map_map]; convert Subgroup.map_id Γ; ext a; simp

theorem isClosedFuchsianGroup_conj {g : ℕ} {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsClosedFuchsianGroup g Γ)
  (σ : PSL(2, ℝ)) : IsClosedFuchsianGroup g (Γ.map (MulAut.conj σ).toMonoidHom) where
  discrete := have := hΓ.discrete; discreteTopology_map_conj Γ σ
  cancelSMul := have := hΓ.cancelSMul; isCancelSMul_map_conj Γ σ
  compactQuotient := by
    have := hΓ.compactQuotient
    let φ : orbitRel.Quotient Γ ℍ → orbitRel.Quotient (Γ.map (MulAut.conj σ).toMonoidHom) ℍ :=
      Quotient.lift (fun z ↦ Quotient.mk _ (σ • z)) fun a b ⟨γ, hγ⟩ ↦
        (hγ : γ • b = a) ▸ Quotient.sound ⟨conjSubgroupMulEquiv Γ σ γ, conj_smul_eq ..⟩
    have hsurj : Surjective φ := fun q ↦ let ⟨w, hw⟩ := Quotient.mk_surjective q
      ⟨Quotient.mk _ (σ⁻¹ • w), hw ▸ congrArg (Quotient.mk _) (smul_inv_smul σ w)⟩
    exact hsurj.compactSpace (Continuous.quotient_lift (continuous_quotient_mk'.comp
      (continuous_const_smul σ)) _)
  covolume_eq := by have := hΓ.discrete; rw [show Γ.map (MulAut.conj σ).toMonoidHom =
                     ConjAct.toConjAct σ • Γ from rfl, covolume_conjAct_smul, hΓ.covolume_eq]
  nonempty_mulEquiv := let ⟨e₀⟩ := hΓ.nonempty_mulEquiv; ⟨(conjSubgroupMulEquiv Γ σ).symm.trans e₀⟩

/-- The quotient surface `Γ \ ℍ` of the upper half-plane modulo `Γ ≤ PSL(2, ℝ)`. -/
@[expose] def QuotientSurface (Γ : Subgroup PSL(2, ℝ)) : Type := orbitRel.Quotient Γ ℍ

/-- Canonical orbit-space projection `ℍ → QuotientSurface Γ`. -/
@[expose] def QuotientSurface.mk (Γ : Subgroup PSL(2, ℝ)) (z : ℍ) : QuotientSurface Γ :=
  Quotient.mk _ z

instance instTopologicalSpaceQuotientSurface (Γ : Subgroup PSL(2, ℝ)) :
    TopologicalSpace (QuotientSurface Γ) :=
  inferInstanceAs (TopologicalSpace (orbitRel.Quotient _ _))

instance instNonemptyQuotientSurface (Γ : Subgroup PSL(2, ℝ)) : Nonempty (QuotientSurface Γ) :=
  ⟨QuotientSurface.mk Γ UpperHalfPlane.I⟩

private lemma connectedSpace_uhp : ConnectedSpace ℍ := (show Surjective (fun w : ℂ ↦
    UpperHalfPlane.mk ⟨w.re, Real.exp w.im⟩ (Real.exp_pos w.im)) from fun z ↦ ⟨⟨z.re,
    Real.log z.im⟩, UpperHalfPlane.ext (Complex.ext rfl (Real.exp_log z.im_pos))⟩).connectedSpace
  (UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
    (Complex.equivRealProdCLM.symm.continuous.comp (Complex.continuous_re.prodMk
      (Real.continuous_exp.comp Complex.continuous_im))))

instance instConnectedSpaceQuotientSurface (Γ : Subgroup PSL(2, ℝ)) :
    ConnectedSpace (QuotientSurface Γ) :=
  have := connectedSpace_uhp; Quotient.mk_surjective.connectedSpace continuous_quotient_mk'

theorem isClosed_orbit_of_discrete (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] (x : ℍ) :
    IsClosed (orbit Γ x) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro y hy
  have hf : {γ : Γ | ((γ • ·) '' ({x} : Set ℍ) ∩ closedBall y 1).Nonempty}.Finite :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image isCompact_singleton
      (isCompact_closedBall y 1)
  have hof : (orbit Γ x ∩ closedBall y 1).Finite := (hf.image fun γ : Γ ↦ γ • x).subset
    fun z ⟨⟨γ, hγ⟩, hz⟩ ↦ ⟨γ, ⟨γ • x, ⟨x, mem_singleton x, rfl⟩, by simpa [hγ] using hz⟩, hγ⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hof.isClosed.isOpen_compl y fun h ↦ hy h.1
  exact ⟨min ε 1, lt_min hε zero_lt_one, fun z hz hzo ↦
    hb (mem_ball.mpr ((mem_ball.mp hz).trans_le (min_le_left ε 1)))
      ⟨hzo, mem_closedBall.mpr ((mem_ball.mp hz).le.trans (min_le_right ε 1))⟩⟩

instance instMetricSpaceQuotientSurface (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] :
    MetricSpace (QuotientSurface Γ) :=
  PaperLib.MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit Γ ℍ
    (isClosed_orbit_of_discrete Γ)

instance instChartedSpaceUHPQuotientSurface (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] : ChartedSpace ℍ (QuotientSurface Γ) :=
  inferInstanceAs (ChartedSpace ℍ (orbitRel.Quotient Γ ℍ))

instance instHasGroupoidIsomQuotientSurface (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] : HasGroupoid (QuotientSurface Γ) (smulGroupoid (Isom 𝓘(ℝ, ℂ) ℍ) ℍ) :=
  hasGroupoid_of_le (hasGroupoid_smulGroupoid_quotient Γ (X := ℍ))
    (smulGroupoid_le fun γ : Γ ↦ ⟨pslRiemannianIsometry γ.1, fun _ ↦ rfl⟩)

instance instChartedSpaceComplexQuotientSurface (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] : ChartedSpace ℂ (QuotientSurface Γ) :=
  ChartedSpace.comp ℂ ℍ (QuotientSurface Γ)

instance instIsManifoldInftyQuotientSurface (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] : IsManifold 𝓘(ℝ, ℂ) ∞ (QuotientSurface Γ) :=
  isManifold_of_hasGroupoid_smulGroupoid 𝓘(ℝ, ℂ) ∞ (Isom 𝓘(ℝ, ℂ) ℍ) _

instance instIsManifoldOneQuotientSurface (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] : IsManifold 𝓘(ℝ, ℂ) 1 (QuotientSurface Γ) :=
  IsManifold.of_le (n := ∞) (by simp)

/-- Descended smooth Poincaré Riemannian metric on `QuotientSurface Γ`. -/
@[expose] def quotientPoincareMetric {g : ℕ} {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsClosedFuchsianGroup g Γ) :
    let _ := hΓ.discrete; let _ := hΓ.cancelSMul
    ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun x : QuotientSurface Γ ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
  let _ := hΓ.discrete; let _ := hΓ.cancelSMul; contMDiffChartRiemannianMetric 𝓘(ℝ, ℂ) ℍ _ ∞

/-- Metric-carrying closed smooth Riemannian surface for `hΓ : IsClosedFuchsianGroup g Γ`. -/
abbrev RiemannianQuotientSurface {g : ℕ} {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsClosedFuchsianGroup g Γ) :
    Type := let _ := hΓ.discrete; let _ := hΓ.cancelSMul; WithMetric (quotientPoincareMetric hΓ)

instance instCompactSpaceRiemannianQuotientSurface {g : ℕ} {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsClosedFuchsianGroup g Γ) : CompactSpace (RiemannianQuotientSurface hΓ) := by
  have := hΓ.discrete; have := hΓ.cancelSMul
  have : CompactSpace (QuotientSurface Γ) := hΓ.compactQuotient
  exact (WithMetric.homeomorph (quotientPoincareMetric hΓ)).symm.compactSpace

instance instT2SpaceRiemannianQuotientSurface {g : ℕ} {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsClosedFuchsianGroup g Γ) : T2Space (RiemannianQuotientSurface hΓ) := by
  have := hΓ.discrete; have := hΓ.cancelSMul; let _ := instMetricSpaceQuotientSurface Γ
  have : T2Space (QuotientSurface Γ) := ⟨fun {x y} hne ↦
    have hp := half_pos (dist_pos.mpr hne)
    ⟨ball x _, ball y _, isOpen_ball, isOpen_ball, mem_ball_self hp, mem_ball_self hp,
      disjoint_left.mpr fun z hzx hzy ↦ by
        rw [mem_ball] at hzx hzy; linarith [dist_triangle x z y, dist_comm x z]⟩⟩
  exact (WithMetric.homeomorph (quotientPoincareMetric hΓ)).symm.t2Space

instance instNonemptyRiemannianQuotientSurface {g : ℕ} {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsClosedFuchsianGroup g Γ) : Nonempty (RiemannianQuotientSurface hΓ) :=
  let _ := hΓ.discrete; let _ := hΓ.cancelSMul
  ⟨WithMetric.toWithMetric _ (Quotient.mk _ UpperHalfPlane.I)⟩

instance instIsManifoldOneRiemannianQuotientSurface {g : ℕ} {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsClosedFuchsianGroup g Γ) : IsManifold 𝓘(ℝ, ℂ) 1 (RiemannianQuotientSurface hΓ) := by
  have := hΓ.discrete; have := hΓ.cancelSMul; exact IsManifold.of_le (n := ∞) (by simp)

instance instIsContMDiffRiemannianBundleOneRiemannianQuotientSurface {g : ℕ}
    {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsClosedFuchsianGroup g Γ) : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 1 ℂ
    (fun x : RiemannianQuotientSurface hΓ ↦ TangentSpace 𝓘(ℝ, ℂ) x) := by
  have := hΓ.discrete; have := hΓ.cancelSMul
  exact IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)

/-- Conjugation by `σ : PSL(2, ℝ)` descends to a metric `IsometryEquiv` on `QuotientSurface`. -/
def quotientConjIsometryEquiv (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] (σ : PSL(2, ℝ)) :
    let _ := discreteTopology_map_conj Γ σ
    QuotientSurface Γ ≃ᵢ QuotientSurface (Γ.map (MulAut.conj σ).toMonoidHom) := by
  have := discreteTopology_map_conj Γ σ
  refine ⟨⟨Quotient.lift (fun z : ℍ ↦ QuotientSurface.mk _ (σ • z)) (fun a b ⟨γ, hγ⟩ ↦
    Quotient.sound ⟨conjSubgroupMulEquiv Γ σ γ, hγ ▸ conj_smul_eq ..⟩), Quotient.lift (fun w : ℍ ↦
    QuotientSurface.mk Γ (σ⁻¹ • w)) (fun a b ⟨⟨_, γ, hγ, rfl⟩, hγ'⟩ ↦ by
      rw [← (hγ' : (⟨σ * γ * σ⁻¹, γ, hγ, rfl⟩ : Γ.map (MulAut.conj σ).toMonoidHom) • b = a)]
      exact Quotient.sound ⟨⟨γ, hγ⟩, by
        change γ • (σ⁻¹ • b) = σ⁻¹ • ((σ * γ * σ⁻¹) • b); rw [mul_smul, mul_smul, inv_smul_smul]⟩),
    fun q ↦ Quotient.inductionOn q fun z ↦ (by
      change Quotient.mk (orbitRel Γ ℍ) (σ⁻¹ • (σ • z)) = _; rw [inv_smul_smul]),
    fun q ↦ Quotient.inductionOn q fun w ↦ (by
      change Quotient.mk (orbitRel _ ℍ) (σ • (σ⁻¹ • w)) = _; rw [smul_inv_smul])⟩,
    Isometry.of_dist_eq fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun x y ↦ by
      change PaperLib.MulAction.orbitDist (Γ.map (MulAut.conj σ).toMonoidHom)
          (Quotient.mk _ (σ • x)) (Quotient.mk _ (σ • y)) =
        PaperLib.MulAction.orbitDist Γ (Quotient.mk _ x) (Quotient.mk _ y)
      rw [PaperLib.MulAction.orbitDist_mk, PaperLib.MulAction.orbitDist_mk, ←
        (conjSubgroupMulEquiv Γ σ).surjective.range_comp]
      congr 2; ext γ; rw [comp_apply, conj_smul_eq, dist_smul]⟩

theorem quotientConjIsometryEquiv_mk (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] (σ :
  PSL(2, ℝ)) (z : ℍ) : quotientConjIsometryEquiv Γ σ (QuotientSurface.mk Γ z) = QuotientSurface.mk
  (Γ.map (MulAut.conj σ).toMonoidHom) (σ • z) := (rfl)

private lemma chartAt_uhp_proj (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (x y
  : QuotientSurface Γ) (hy : y ∈ (chartAt ℍ x).source) : QuotientSurface.mk Γ (chartAt ℍ x y) = y :=
  by obtain ⟨s, _, hs_eq, hs_proj⟩ := exists_trans_eq_of_mem_atlas_quotient (G := Γ) (M := ℍ) (H :=
      ℍ) (chart_mem_atlas ℍ x); have hs : s = chartAt ℍ x := (by simpa using hs_eq); subst hs; exact
      hs_proj y hy

private lemma chartAt_comp_conj_eventuallyEq (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (σ : PSL(2, ℝ)) (x : QuotientSurface Γ) :
    let _ := discreteTopology_map_conj Γ σ; let _ := isCancelSMul_map_conj Γ σ
    ∃ q : PSL(2, ℝ), (fun y : QuotientSurface Γ ↦ chartAt ℍ (quotientConjIsometryEquiv Γ σ x)
      (quotientConjIsometryEquiv Γ σ y)) =ᶠ[𝓝 x] fun y ↦ q • chartAt ℍ x y := by
  set Γ' := Γ.map (MulAut.conj σ).toMonoidHom; have := discreteTopology_map_conj Γ σ; have :=
    isCancelSMul_map_conj Γ σ; let Φ := quotientConjIsometryEquiv Γ σ; let e' := chartAt ℍ (Φ x);
    have hx := mem_chart_source ℍ x; have hΦx := mem_chart_source ℍ (Φ x)
  have hproj : QuotientSurface.mk Γ' (e' (Φ x)) = QuotientSurface.mk Γ' (σ • chartAt ℍ x x) := by
    have h2 := congrArg Φ (chartAt_uhp_proj Γ x x hx).symm; rw [quotientConjIsometryEquiv_mk] at h2;
      exact (chartAt_uhp_proj Γ' (Φ x) (Φ x) hΦx).trans h2
  obtain ⟨γ', hγ'⟩ := Quotient.exact hproj.symm; have hγ'_eq : γ'.1 • e' (Φ x) = σ • chartAt ℍ x x
    := (by simpa [Subgroup.smul_def] using hγ'); set q : PSL(2, ℝ) := (γ'⁻¹ : PSL(2, ℝ)) * σ; refine
    ⟨q, ?_⟩
  have hmt : q • chartAt ℍ x x ∈ e'.target := by
    rw [show q = _ from rfl, mul_smul, ← hγ'_eq, inv_smul_smul]; exact e'.map_source hΦx
  have hev : ∀ᶠ y in 𝓝 x, q • chartAt ℍ x y ∈ e'.target := ((continuous_const_smul
    q).continuousAt.comp ((chartAt ℍ x).continuousAt hx)).eventually (e'.open_target.mem_nhds hmt);
    filter_upwards [(chartAt ℍ x).open_source.mem_nhds hx, hev] with y hy ht
  have hs : e'.symm (q • chartAt ℍ x y) = Φ y := by
    obtain ⟨z, hz⟩ := exists_symm_eq_quotientMk_of_mem_atlas_quotient (G := Γ') (M := ℍ) (H := ℍ)
      (chart_mem_atlas ℍ (Φ x)); have hzs : e'.symm (q • chartAt ℍ x y) = QuotientSurface.mk Γ' (q •
      chartAt ℍ x y) := (hz (q • chartAt ℍ x y) ht).2; rw [hzs, show q = _ from rfl, mul_smul, show
      QuotientSurface.mk Γ' ((γ'⁻¹ : PSL(2, ℝ)) • (σ • chartAt ℍ x y)) = QuotientSurface.mk Γ' (σ •
      chartAt ℍ x y) from Quotient.sound ⟨γ'⁻¹, by simp [Subgroup.smul_def]⟩, ←
      quotientConjIsometryEquiv_mk Γ σ (chartAt ℍ x y), chartAt_uhp_proj Γ x y hy]
  exact (congrArg e' hs).symm.trans (e'.right_inv ht)

private lemma contMDiffAt_chartAt_symm (Δ : Subgroup PSL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ
  ℍ] (x : QuotientSurface Δ) : ContMDiffAt 𝕀 𝕀 ∞ (chartAt ℍ x).symm (chartAt ℍ x x) := by
  rw [contMDiffAt_iff (I := 𝕀) (I' := 𝕀)]; refine ⟨(chartAt ℍ x).continuousAt_symm (mem_chart_target
    ℍ x), ?_⟩; let z₀ : ℍ := chartAt ℍ x x; let ez := extChartAt 𝕀 z₀; have hsrc : (chartAt ℍ
    x).symm z₀ = x := (chartAt ℍ x).left_inv (mem_chart_source ℍ x)
  have hloc : writtenInExtChartAt 𝕀 𝕀 z₀ (chartAt ℍ x).symm =ᶠ[𝓝 (ez z₀)] id := by
    have ho : IsOpen (ez.target ∩ ez.symm ⁻¹' (chartAt ℍ x).target) := (continuousOn_extChartAt_symm
      (I := 𝕀) z₀).isOpen_inter_preimage (isOpen_extChartAt_target (I := 𝕀) _) (chartAt ℍ
      x).open_target
    have hmem : ez z₀ ∈ ez.target ∩ ez.symm ⁻¹' (chartAt ℍ x).target := ⟨mem_extChartAt_target (I :=
      𝕀) z₀, by
        change ez.symm (ez z₀) ∈ (chartAt ℍ x).target
        rw [ez.left_inv (mem_extChartAt_source (I := 𝕀) z₀)]; exact mem_chart_target ℍ x⟩
    filter_upwards [ho.mem_nhds hmem] with w hw; simp only [writtenInExtChartAt, comp_apply, id_eq,
      hsrc]; change ez ((chartAt ℍ x) ((chartAt ℍ x).symm (ez.symm w))) = w; rw [(chartAt ℍ
      x).right_inv hw.2, ez.right_inv hw.1]
  exact contDiffWithinAt_id.congr_of_eventuallyEq (hloc.filter_mono nhdsWithin_le_nhds)
    hloc.self_of_nhds

private def quotientConjDiffeomorph (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (σ : PSL(2, ℝ)) : let _ := discreteTopology_map_conj Γ σ; let _ := isCancelSMul_map_conj Γ σ
    QuotientSurface Γ ≃ₘ^∞⟮𝕀, 𝕀⟯ QuotientSurface (Γ.map (MulAut.conj σ).toMonoidHom) := by
  set Γ' := Γ.map (MulAut.conj σ).toMonoidHom; have := discreteTopology_map_conj Γ σ
  have := isCancelSMul_map_conj Γ σ; let Ψ := quotientConjIsometryEquiv Γ σ
  have hΨ : ContMDiff 𝕀 𝕀 ∞ Ψ := fun x ↦ by
    obtain ⟨q, hq⟩ := chartAt_comp_conj_eventuallyEq Γ σ x; refine ((contMDiffAt_chartAt_symm Γ' (Ψ
      x)).comp x (((contMDiff_const_smul (I := 𝕀) (n := ∞) q).contMDiffAt.comp x
      (contMDiffAt_chartAt_comp x)).congr_of_eventuallyEq hq)).congr_of_eventuallyEq ?_;
      filter_upwards [(Ψ.continuous.tendsto x).eventually ((chartAt ℍ (Ψ x)).open_source.mem_nhds
      (mem_chart_source ℍ (Ψ x)))] with y hy; exact ((chartAt ℍ (Ψ x)).left_inv hy).symm
  have hΨi : ContMDiff 𝕀 𝕀 ∞ Ψ.symm := fun y ↦ by
    let x := Ψ.symm y; obtain ⟨q, hq⟩ := chartAt_comp_conj_eventuallyEq Γ σ x; have hyx : Ψ x = y :=
      Ψ.apply_symm_apply y
    have hpt : q⁻¹ • chartAt ℍ y y = chartAt ℍ x x := by
      have h0 := hq.self_of_nhds; dsimp only at h0; rw [hyx] at h0; rw [h0, inv_smul_smul]
    refine ((contMDiffAt_chartAt_symm Γ x).comp_of_eq ((contMDiff_const_smul (I := 𝕀) (n := ∞)
      q⁻¹).contMDiffAt.comp y (contMDiffAt_chartAt_comp y)) hpt).congr_of_eventuallyEq ?_;
      filter_upwards [(Ψ.symm.continuous.tendsto y).eventually hq, (Ψ.symm.continuous.tendsto
      y).eventually ((chartAt ℍ x).open_source.mem_nhds (mem_chart_source ℍ x))] with y' hy' hs;
      dsimp only at hy'; rw [hyx, Ψ.apply_symm_apply] at hy'; change Ψ.symm y' = (chartAt ℍ x).symm
      (q⁻¹ • chartAt ℍ y y'); rw [hy', inv_smul_smul, (chartAt ℍ x).left_inv hs]
  exact ⟨Ψ.toEquiv, hΨ, hΨi⟩

private lemma quotientConjDiffeomorph_inner (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
  [IsCancelSMul Γ ℍ] (σ : PSL(2, ℝ)) (x : QuotientSurface Γ) (v w : TangentSpace 𝕀 x)
  [DiscreteTopology (Γ.map (MulAut.conj σ).toMonoidHom)] [IsCancelSMul (Γ.map (MulAut.conj
  σ).toMonoidHom) ℍ] (dB : QuotientSurface Γ ≃ₘ^∞⟮𝕀, 𝕀⟯ QuotientSurface (Γ.map (MulAut.conj
  σ).toMonoidHom)) (hdB : ⇑dB = ⇑(quotientConjIsometryEquiv Γ σ)) : (chartRiemannianMetric 𝕀 ℍ
  (QuotientSurface (Γ.map (MulAut.conj σ).toMonoidHom))).inner (dB x) (mfderiv 𝕀 𝕀 dB x v) (mfderiv
  𝕀 𝕀 dB x w) = (chartRiemannianMetric 𝕀 ℍ (QuotientSurface Γ)).inner x v w := by
  set Γ' := Γ.map (MulAut.conj σ).toMonoidHom; obtain ⟨q, hq⟩ := chartAt_comp_conj_eventuallyEq Γ σ
    x; have hq' : (fun z ↦ chartAt ℍ (dB x) (dB z)) =ᶠ[𝓝 x] fun z ↦ q • chartAt ℍ x z :=
    (by simpa only [hdB] using hq); have hd_y := hasMFDerivAt_chartAt_comp (I := 𝕀) (X := ℍ) (N :=
    QuotientSurface Γ') (dB x); have hd_x := hasMFDerivAt_chartAt_comp (I := 𝕀) (X := ℍ) (N :=
    QuotientSurface Γ) x; have hd_dB := (dB.mdifferentiable (by simp) x).hasMFDerivAt; have hd_q :
    HasMFDerivAt 𝕀 𝕀 (q • ·) (chartAt ℍ x x) _ := ((pslRiemannianIsometry q).mdifferentiableAt
    (chartAt ℍ x x)).hasMFDerivAt; have hmf := hasMFDerivAt_unique ((hd_y.comp x
    hd_dB).congr_of_eventuallyEq hq'.symm) (hd_q.comp x hd_x)
  have hm (u : TangentSpace 𝕀 x) : tangentSpaceCast 𝕀 (chartAt ℍ (dB x) (dB x)) (q • chartAt ℍ x x)
    (mfderiv 𝕀 𝕀 dB x u) = mfderiv 𝕀 𝕀 (pslRiemannianIsometry q) (chartAt ℍ x x) u := by
    have h1 := congrArg (· u) hmf; simp only [ContinuousLinearMap.comp_apply] at h1; exact h1
  have hpt : chartAt ℍ (dB x) (dB x) = q • chartAt ℍ x x := hq'.self_of_nhds; rw
    [chartRiemannianMetric_inner, chartRiemannianMetric_inner, hd_y.mfderiv, hd_x.mfderiv]; have h1
    (a b : TangentSpace 𝕀 (dB x)) : @inner ℝ (TangentSpace 𝕀 (chartAt ℍ (dB x) (dB x))) _ a b =
    @inner ℝ (TangentSpace 𝕀 (q • chartAt ℍ x x)) _ (tangentSpaceCast 𝕀 (chartAt ℍ (dB x) (dB x)) (q
    • chartAt ℍ x x) a) (tangentSpaceCast 𝕀 (chartAt ℍ (dB x) (dB x)) (q • chartAt ℍ x x) b) :=
    (by rw [hpt]; rfl); refine (h1 (mfderiv 𝕀 𝕀 dB x v) (mfderiv 𝕀 𝕀 dB x w)).trans ?_; rw [hm v, hm
    w]; exact (pslRiemannianIsometry q).inner_mfderiv (chartAt ℍ x x) v w

private lemma withMetric_conj_inner_eq {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝕀 ∞ M] [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝕀 ∞ N] (g₁ :
  ContMDiffRiemannianMetric 𝕀 ∞ ℂ (fun x : M ↦ TangentSpace 𝕀 x)) (g₂ : ContMDiffRiemannianMetric 𝕀
  ∞ ℂ (fun y : N ↦ TangentSpace 𝕀 y)) (dB : M ≃ₘ^∞⟮𝕀, 𝕀⟯ N) (hinner : ∀ x v w, g₂.inner (dB x)
  (mfderiv 𝕀 𝕀 dB x v) (mfderiv 𝕀 𝕀 dB x w) = g₁.inner x v w) (dF : WithMetric g₁ ≃ₘ^∞⟮𝕀, 𝕀⟯
  WithMetric g₂) (hdF : ⇑dF = WithMetric.toWithMetric g₂ ∘ ⇑dB ∘ WithMetric.ofWithMetric) (p :
  WithMetric g₁) (v w : TangentSpace 𝕀 p) : inner ℝ (mfderiv 𝕀 𝕀 dF p v) (mfderiv 𝕀 𝕀 dF p w) =
  inner ℝ v w := by
  let x : M := p.ofWithMetric; have hd_dB := (dB.mdifferentiable (by simp) x).hasMFDerivAt; have
    hd_to := WithMetric.hasMFDerivAt_toWithMetric (I := 𝕀) (g := g₂) (dB x); have hd_of :=
    WithMetric.hasMFDerivAt_ofWithMetric (I := 𝕀) (g := g₁) p; have hd_comp : HasMFDerivAt 𝕀 𝕀 (⇑dF)
    p _ := hdF ▸ hd_to.comp p (hd_dB.comp p hd_of); have hdf : ∀ u : TangentSpace 𝕀 p, mfderiv 𝕀 𝕀
    dF p u = mfderiv 𝕀 𝕀 dB x u := fun u ↦ (congrArg (· u) hd_comp.mfderiv).trans rfl; have hpt :
    (dF p).ofWithMetric = dB x := (by rw [congrFun hdF p]; rfl); rw [WithMetric.inner_def,
    WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply,
    WithMetric.mfderiv_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply,
    WithMetric.mfderiv_ofWithMetric_apply, hdf v, hdf w, hpt]; exact hinner x v w

/-- Conjugation by `σ : PSL(2, ℝ)` descends to a smooth `RiemannianIsometry`. -/
def riemannianQuotientConjIsometry {g : ℕ} {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsClosedFuchsianGroup g Γ)
  (σ : PSL(2, ℝ)) : RiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (RiemannianQuotientSurface hΓ)
  (RiemannianQuotientSurface (isClosedFuchsianGroup_conj hΓ σ)) :=
  let _ := hΓ.discrete; let _ := hΓ.cancelSMul; let hΓ' := isClosedFuchsianGroup_conj hΓ σ
  let _ := hΓ'.discrete; let _ := hΓ'.cancelSMul; let dB := quotientConjDiffeomorph Γ σ
  let dF : RiemannianQuotientSurface hΓ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ RiemannianQuotientSurface hΓ' :=
    ((WithMetric.diffeomorph (quotientPoincareMetric hΓ) ∞).trans dB).trans
      (WithMetric.diffeomorph (quotientPoincareMetric hΓ') ∞).symm
  ⟨dF, fun p v w ↦ withMetric_conj_inner_eq (quotientPoincareMetric hΓ) (quotientPoincareMetric hΓ')
    dB (fun x v' w' ↦ (by
          dsimp only [quotientPoincareMetric]; rw [contMDiffChartRiemannianMetric_inner,
            contMDiffChartRiemannianMetric_inner]
          exact quotientConjDiffeomorph_inner Γ σ x v' w' dB rfl))
        dF (by funext z; simp only [dF, Diffeomorph.coe_trans, comp_apply,
          WithMetric.coe_diffeomorph, WithMetric.coe_diffeomorph_symm]) p v w⟩

/-- Nonemptiness of the `(k + 1)`-dimensional Courant–Fischer test-subspace family. -/
theorem courantFischerSet_nonempty_riemannianQuotientSurface {g : ℕ} {Γ : Subgroup PSL(2, ℝ)} (hΓ :
  IsClosedFuchsianGroup g Γ) (k : ℕ) : (((SobolevH1.dirichletForm (I := 𝓘(ℝ, ℂ)) (M :=
  RiemannianQuotientSurface hΓ)).toBilinForm.courantFischerSet (SobolevH1.massForm (I := 𝓘(ℝ, ℂ)) (M
  := RiemannianQuotientSurface hΓ)).toBilinForm ⊤ k)).Nonempty := by
  have := hΓ.discrete; have := hΓ.cancelSMul; set M := RiemannianQuotientSurface hΓ
  have hInf : Infinite M := by
    obtain ⟨x₀⟩ := instNonemptyRiemannianQuotientSurface hΓ; let ex := extChartAt 𝕀 x₀; obtain ⟨ε,
      hε, hb⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target (I := 𝕀) x₀) _
      (mem_extChartAt_target (I := 𝕀) x₀)
    have hm (n : ℕ) : ex x₀ + ((ε / ((n : ℝ) + 2) : ℝ) : ℂ) ∈ ex.target := hb <| mem_ball.mpr <| by
      rw [dist_self_add_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact
        div_lt_self hε (by linarith [Nat.cast_nonneg (α := ℝ) n])
    refine Infinite.of_injective (fun n : ℕ ↦ ex.symm (ex x₀ + ((ε / ((n : ℝ) + 2) : ℝ) : ℂ))) fun m
      n hmn ↦ ?_; have hv := congrArg ex hmn; rw [ex.right_inv (hm m), ex.right_inv (hm n),
      add_right_inj, Complex.ofReal_inj, div_eq_div_iff (by positivity) (by positivity)] at hv
    exact_mod_cast (by nlinarith [hε] : (m : ℝ) = (n : ℝ))
  let x : Fin (k + 1) → M := fun i ↦ Infinite.natEmbedding M i.val; have hxi : Injective x :=
    (Infinite.natEmbedding M).injective.comp Fin.val_injective
  have hbp : ∀ i : Fin (k + 1), ∃ u : C^∞⟮𝕀, M; ℝ⟯, u (x i) = 1 ∧ ∀ j : Fin (k + 1), j ≠ i → u (x j)
    = 0 := fun i ↦ by
    have hm : ((Set.univ \ {i}).image x)ᶜ ∈ 𝓝 (x i) := ((toFinite _).image
      x).isClosed.isOpen_compl.mem_nhds fun ⟨_, hj, hxj⟩ ↦ hj.2 (hxi hxj); obtain ⟨f, hfs, -⟩ :=
      (SmoothBumpFunction.nhds_basis_support (I := 𝕀) hm).mem_iff.mp hm
    exact ⟨⟨f, f.contMDiff⟩, f.eq_one, fun j hji ↦ by
      by_contra hn; exact hfs (subset_tsupport f hn) ⟨j, ⟨trivial, hji⟩, rfl⟩⟩
  choose u hu1 hu0 using hbp; let v : Fin (k + 1) → SobolevH1 𝕀 M := fun i ↦ SobolevH1.ofSmooth (u
    i)
  have hlin : LinearIndependent ℝ v := Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
    have hsm : ∑ i : Fin (k + 1), c i • u i = 0 := SobolevH1.ofSmooth_injective
      (by rw [map_sum, map_zero]; simpa only [map_smul, v] using hc); have hev := DFunLike.congr_fun
      hsm (x j); simp only [ContMDiffMap.coe_zero, Pi.zero_apply] at hev; have hse (s : Finset (Fin
      (k + 1))) : (∑ i ∈ s, c i • u i) (x j) = ∑ i ∈ s, c i * u i (x j) := Finset.induction_on s
      (by simp) fun a s ha ih ↦ (by simp [Finset.sum_insert ha, ih]); rw [hse, Finset.sum_eq_single
      j (fun i _ hij ↦ by simp [hu0 i j hij.symm]) (by simp)] at hev; simpa [hu1 j] using hev
  exact ⟨_, Submodule.span ℝ (range v), ⟨le_top, Module.Finite.span_of_finite ℝ (finite_range v),
    by rw [finrank_span_eq_card hlin, Fintype.card_fin]⟩, rfl⟩

/-- Orientation-preserving self-homeomorphism `f : ℍ ≃ₜ ℍ` fixing homological orientations. -/
@[expose] def IsOrientationPreservingHomeomorph (f : ℍ ≃ₜ ℍ) : Prop :=
  ∀ o : HomologicalOrientation ℍ ℂ 2, o.comap f.isOpenEmbedding = o

theorem isOrientationPreservingHomeomorph_refl : IsOrientationPreservingHomeomorph (Homeomorph.refl
  ℍ) := fun o ↦ HomologicalOrientation.comap_id o

theorem IsOrientationPreservingHomeomorph.trans {f₁ f₂ : ℍ ≃ₜ ℍ} (h₁ :
  IsOrientationPreservingHomeomorph f₁) (h₂ : IsOrientationPreservingHomeomorph f₂) :
  IsOrientationPreservingHomeomorph (f₁.trans f₂) := fun o ↦ (o.comap_congr (f₁.trans
  f₂).isOpenEmbedding (f₂.isOpenEmbedding.comp f₁.isOpenEmbedding) rfl).trans
  (by rw [← o.comap_comap f₂.isOpenEmbedding f₁.isOpenEmbedding, h₂ o, h₁ o])

theorem IsOrientationPreservingHomeomorph.symm {f : ℍ ≃ₜ ℍ} (hf : IsOrientationPreservingHomeomorph
  f) : IsOrientationPreservingHomeomorph f.symm := fun o ↦ (hf (o.comap
  f.symm.isOpenEmbedding)).symm.trans (o.comap_symm_comap f.symm)

theorem isOrientationPreservingHomeomorph_smul (q : PSL(2, ℝ)) : IsOrientationPreservingHomeomorph
  (Homeomorph.smul q) := by
  have := connectedSpace_uhp; have h2 := Complex.finrank_real_complex; have h2c : 2 * Module.finrank
    ℂ ℂ = 2 := (by simp); set om := (complexManifoldOrientation ℂ ℍ).reindex (finCongr h2c); set o₀
    := om.toHomologicalOrientation h2; let φ : C(ℍ, ℍ) := ⟨fun z : ℍ ↦ q • z, continuous_const_smul
    q⟩; let hbh : ℍ ≃ₘ^∞⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ ℍ := ⟨⟨(q • ·), (q⁻¹ • ·), inv_smul_smul q, smul_inv_smul
    q⟩, contMDiff_const_smul q, contMDiff_const_smul q⁻¹⟩
  have hp : Orientation.IsOrientationPreservingAt om om φ i₀ := by
    obtain ⟨e, he, hmap⟩ := (Orientation.isOrientationPreservingAt_iff _ _ _ _).mp
      (hbh.isOrientationPreservingAt_complexManifoldOrientation ∞ i₀); refine
      (Orientation.isOrientationPreservingAt_iff _ _ _ _).mpr ⟨e, he, ?_⟩; simp only [om,
      Orientation.orientationAt_reindex, _root_.Orientation.map_reindex]; exact congrArg
      (_root_.Orientation.reindex ℝ _ (finCongr h2c)) hmap
  let eq := (Homeomorph.smul (α := ℍ) q).isOpenEmbedding; let eu := (isOpen_univ (X :=
    ℍ)).isOpenEmbedding_subtypeVal
  have hic : (o₀.comap eq).localIndex o₀ φ i₀ = 1 := by
    rw [(o₀.comap eq).localIndex_eq_iff o₀ h2 φ rfl isOpen_univ (mem_univ _) (fun _ _ hz ↦
      MulAction.injective q hz), one_zsmul, show (eu.localOrientationEquiv ⟨i₀, mem_univ _⟩ 2).symm
      (o₀.comap eq i₀) = ((eq.comp eu).localOrientationEquiv ⟨i₀, mem_univ _⟩ 2).symm (o₀
      (Homeomorph.smul q i₀)) from
      (by rw [HomologicalOrientation.comap_apply, ← eu.localOrientationEquiv_trans eq]; rfl)]; exact
      (eq.comp eu).localHomologyMap_localOrientationEquiv_symm ⟨i₀, mem_univ _⟩ _ _
  have ho₀ : o₀.comap eq = o₀ := (o₀.eq_or_eq_neg h2 _).resolve_right fun h ↦ by
    rw [h, HomologicalOrientation.localIndex_neg_left o₀ o₀ h2,
      Orientation.localIndex_toHomologicalOrientation h2 h2 om om φ
        hp.isInvertible_mfderiv,
      Orientation.orientationSign_of_isOrientationPreservingAt hp] at hic; omega
  exact fun o ↦ (o₀.eq_or_eq_neg h2 o).elim (· ▸ ho₀)
    (fun h ↦ by rw [h, HomologicalOrientation.comap_neg, ho₀])

/-- Canonical bridge from `WeilPetersson.IsClosedFuchsianGroup g Γ` to
`TauCeti.Fuchsian.IsCocompactTorsionFree Γ`. -/
theorem IsClosedFuchsianGroup.toIsCocompactTorsionFree {g : ℕ} {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsClosedFuchsianGroup g Γ) : TauCeti.Fuchsian.IsCocompactTorsionFree Γ :=
  ⟨hΓ.discrete, hΓ.compactQuotient, hΓ.cancelSMul⟩

/-- Exact equality between `WeilPetersson.pslTranslationLength` and
`TauCeti.Fuchsian.translationLength` on `PSL(2, ℝ)`. -/
theorem pslTranslationLength_eq_translationLength (γ : PSL(2, ℝ)) :
    pslTranslationLength γ = TauCeti.Fuchsian.translationLength γ := by
  rw [pslTranslationLength_def, TauCeti.Fuchsian.translationLength_def]
  congr 1; funext z; exact dist_comm _ _

/-- Every `IsClosedFuchsianGroup g Γ` has `TauCeti.Fuchsian.surfaceGenus Γ = g`. -/
theorem IsClosedFuchsianGroup.fuchsianSurfaceGenus_eq {g : ℕ} {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsClosedFuchsianGroup g Γ) : TauCeti.Fuchsian.surfaceGenus Γ = g :=
  TauCeti.Fuchsian.surfaceGenus_eq_of_covolume (isClosedFuchsianGroup_two_le hΓ) hΓ.covolume_eq

private lemma isClosed_range_geodesicLine {σ : PSL(2, ℝ)} :
    IsClosed (Set.range (geodesicLine σ)) := by
  rw [show Set.range (geodesicLine σ) = σ • Set.range (geodesicLine 1) by
    rw [smul_range_geodesicLine, mul_one], range_geodesicLine_one]
  exact (Homeomorph.smul σ).isClosed_image.mpr
    (isClosed_eq UpperHalfPlane.continuous_re continuous_const)

/-- Compactness of the image of `pslAxis γ.1` in `QuotientSurface Γ` for hyperbolic `γ ∈ Γ`. -/
theorem isCompact_quotient_pslAxis {Γ : Subgroup PSL(2, ℝ)}
    {γ : Γ} {σ : PSL(2, ℝ)} {s : ℝ} (hs : 0 < s) (heq : γ.1 = σ * ↑(dilation s) * σ⁻¹) :
    IsCompact (QuotientSurface.mk Γ '' pslAxis γ.1) := by
  rw [heq, pslAxis_conj_dilation σ hs.ne']
  have himg : QuotientSurface.mk Γ '' Set.range (geodesicLine σ) =
      (QuotientSurface.mk Γ ∘ geodesicLine σ) '' Set.Icc 0 s := by
    ext q; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Function.comp_apply,
      Set.mem_Icc]
    refine ⟨fun ⟨t, hqt⟩ ↦ ?_, fun ⟨t, _, hqt⟩ ↦ ⟨t, hqt⟩⟩
    set k : ℤ := Int.floor (t / s)
    refine ⟨t - k * s, ⟨sub_nonneg.mpr ((le_div_iff₀ hs).mp (Int.floor_le _)),
      sub_le_iff_le_add.mpr (by
        have := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (t / s)); linarith)⟩, ?_⟩
    rw [← hqt]; symm; refine Quotient.sound ⟨γ ^ k, ?_⟩
    have hpow : (γ ^ k : Γ).1 = σ * ↑(dilation (k * s)) * σ⁻¹ := by
      rw [Subgroup.coe_zpow, heq, ← MulAut.conj_apply, ← map_zpow, MulAut.conj_apply,
        ← QuotientGroup.mk_zpow, dilation_zpow]
    change (γ ^ k : Γ).1 • geodesicLine σ (t - k * s) = geodesicLine σ t
    rw [hpow, smul_geodesicLine, mul_assoc, inv_mul_cancel, mul_one, geodesicLine_mul_dilation]
    congr 1; ring
  rw [himg]
  exact isCompact_Icc.image (continuous_quotient_mk'.comp (isometry_geodesicLine σ).continuous)

/-- Connectedness and nonemptiness of `QuotientSurface.mk Γ '' pslAxis γ` for hyperbolic `γ`. -/
theorem isPreconnected_and_nonempty_quotient_pslAxis (Γ : Subgroup PSL(2, ℝ))
    {γ σ : PSL(2, ℝ)} {s : ℝ} (hs : 0 < s) (heq : γ = σ * ↑(dilation s) * σ⁻¹) :
    IsPreconnected (QuotientSurface.mk Γ '' pslAxis γ) ∧
      (QuotientSurface.mk Γ '' pslAxis γ).Nonempty := by
  rw [heq, pslAxis_conj_dilation σ hs.ne']
  have himg : QuotientSurface.mk Γ '' Set.range (geodesicLine σ) =
      (QuotientSurface.mk Γ ∘ geodesicLine σ) '' Set.univ := by
    rw [Set.image_univ, Set.range_comp]
  rw [himg]
  exact ⟨isPreconnected_univ.image _
      (continuous_quotient_mk'.comp (isometry_geodesicLine σ).continuous).continuousOn,
    ⟨_, ⟨0, Set.mem_univ 0, rfl⟩⟩⟩

/-- Two primitive hyperbolic elements of a closed Fuchsian group whose `pslAxis` images satisfy
inclusion on `QuotientSurface Γ` are conjugate up to inversion. -/
theorem IsClosedFuchsianGroup.conj_or_conj_inv_of_quotient_pslAxis_subset {g : ℕ}
    {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsClosedFuchsianGroup g Γ) {a₁ a₂ : Γ}
    (ha₁ : a₁ ≠ 1) (hp₁ : ∀ (δ : Γ) (k : ℕ), 2 ≤ k → a₁ ≠ δ ^ k)
    (ha₂ : a₂ ≠ 1) (hp₂ : ∀ (δ : Γ) (k : ℕ), 2 ≤ k → a₂ ≠ δ ^ k)
    {σ₁ σ₂ : PSL(2, ℝ)} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (heq₁ : a₁.1 = σ₁ * ↑(dilation s₁) * σ₁⁻¹) (heq₂ : a₂.1 = σ₂ * ↑(dilation s₂) * σ₂⁻¹)
    (him : QuotientSurface.mk Γ '' pslAxis a₁.1 ⊆ QuotientSurface.mk Γ '' pslAxis a₂.1) :
    ∃ δ : Γ, a₂ = δ * a₁ * δ⁻¹ ∨ a₂ = δ * a₁⁻¹ * δ⁻¹ := by
  have := hΓ.discrete; have := hΓ.cancelSMul
  have : Countable Γ := by
    obtain ⟨e⟩ := hΓ.nonempty_mulEquiv
    have : Finite (OrientableGenerator g 0) :=
      Finite.of_equiv _ (OrientableGenerator.equivSum g 0).symm
    have : Countable (OrientableGenerator g 0) := Finite.to_countable
    have : Countable (FreeGroup (OrientableGenerator g 0)) :=
      Function.Surjective.countable Quot.exists_rep
    have : Countable (Orientable g 0) := Function.Surjective.countable Quot.exists_rep
    exact Function.Injective.countable e.injective
  let E : Γ → Set ℝ := fun δ ↦ {t : ℝ | δ.1 • geodesicLine σ₁ t ∈ Set.range (geodesicLine σ₂)}
  have hE_closed (δ : Γ) : IsClosed (E δ) :=
    isClosed_range_geodesicLine.preimage
      ((continuous_const_smul δ.1).comp (isometry_geodesicLine σ₁).continuous)
  have hE_union : (⋃ δ : Γ, E δ) = Set.univ := by
    ext t; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, E, Set.mem_ofPred_eq]
    have hq : QuotientSurface.mk Γ (geodesicLine σ₁ t) ∈ QuotientSurface.mk Γ '' pslAxis a₁.1 := by
      rw [heq₁, pslAxis_conj_dilation σ₁ hs₁.ne']; exact ⟨geodesicLine σ₁ t, ⟨t, rfl⟩, rfl⟩
    have hq' := him hq
    rw [heq₂, pslAxis_conj_dilation σ₂ hs₂.ne'] at hq'
    obtain ⟨w, hw, hwq⟩ := hq'; obtain ⟨δ, hδ⟩ := Quotient.exact hwq
    change δ.1 • geodesicLine σ₁ t = w at hδ
    exact ⟨δ, hδ ▸ hw⟩
  obtain ⟨δ, t₀, ht₀⟩ := nonempty_interior_of_iUnion_of_closed hE_closed hE_union
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior t₀ ht₀
  have ht₁ : t₀ ∈ E δ := interior_subset ht₀
  have ht₂ : t₀ + ε / 2 ∈ E δ :=
    interior_subset (hball (Metric.mem_ball.mpr (by simp [abs_of_pos hε]; linarith)))
  set τ : PSL(2, ℝ) := δ.1 * σ₁
  have haxis : Set.range (geodesicLine τ) = Set.range (geodesicLine σ₂) := by
    refine range_geodesicLine_eq_of_mem ((geodesicLine_injective τ).ne (by linarith))
      ⟨t₀, rfl⟩ ⟨t₀ + ε / 2, rfl⟩ ?_ ?_
    · simpa only [E, Set.mem_ofPred_eq, τ, ← smul_geodesicLine] using ht₁
    · simpa only [E, Set.mem_ofPred_eq, τ, ← smul_geodesicLine] using ht₂
  let u : Γ := δ * a₁ * δ⁻¹
  have hu_conj : u.1 = τ * ↑(dilation s₁) * τ⁻¹ := by
    change δ.1 * a₁.1 * δ.1⁻¹ = (δ.1 * σ₁) * ↑(dilation s₁) * (δ.1 * σ₁)⁻¹
    rw [heq₁, mul_inv_rev]; group
  have hu_ne : u ≠ 1 := fun h ↦ ha₁ (by simpa [u] using h)
  have hpu (γ₀ : Γ) (k : ℕ) (hk : 2 ≤ k) : u ≠ γ₀ ^ k := fun h ↦
    hp₁ (δ⁻¹ * γ₀ * δ) k hk (by
      have h1 : a₁ = δ⁻¹ * u * δ := by simp [u, mul_assoc]
      have hc : δ⁻¹ * γ₀ ^ k * δ = (δ⁻¹ * γ₀ * δ) ^ k := by
        rw [show δ⁻¹ * γ₀ ^ k * δ = MulAut.conj δ⁻¹ (γ₀ ^ k) from by simp,
          map_pow, MulAut.conj_apply, inv_inv]
      rw [h1, h, hc])
  let L : Set ℍ := Set.range (geodesicLine τ)
  let H := MulAction.stabilizer Γ L
  have hu_mem : u ∈ H := by
    rw [MulAction.mem_stabilizer_iff,
      show L = pslAxis u.1 from (hu_conj ▸ pslAxis_conj_dilation τ hs₁.ne').symm]
    change u.1 • pslAxis u.1 = pslAxis u.1
    rw [← pslAxis_conj, mul_assoc, mul_inv_cancel, mul_one]
  have hv_mem : a₂ ∈ H := by
    rw [MulAction.mem_stabilizer_iff,
      show L = pslAxis a₂.1 by dsimp [L]; rw [haxis, heq₂, pslAxis_conj_dilation σ₂ hs₂.ne']]
    change a₂.1 • pslAxis a₂.1 = pslAxis a₂.1
    rw [← pslAxis_conj, mul_assoc, mul_inv_cancel, mul_one]
  have hmem_L (γ : H) (t : ℝ) : ∃ s : ℝ, γ.1.1 • geodesicLine τ t = geodesicLine τ s := by
    have hz : γ.1.1 • geodesicLine τ t ∈ (γ.1 : Γ) • L := ⟨geodesicLine τ t, ⟨t, rfl⟩, rfl⟩
    rw [MulAction.mem_stabilizer_iff.mp γ.2] at hz
    obtain ⟨s, hs⟩ := hz; exact ⟨s, hs.symm⟩
  let tOf (γ : H) : ℝ := (hmem_L γ 0).choose
  have htOf0 (γ : H) : γ.1.1 • geodesicLine τ 0 = geodesicLine τ (tOf γ) :=
    (hmem_L γ 0).choose_spec
  have hshift (γ : H) (t : ℝ) : γ.1.1 • geodesicLine τ t = geodesicLine τ (t + tOf γ) := by
    obtain ⟨s₁', hs₁'⟩ := hmem_L γ 1
    have hd1 : |s₁' - tOf γ| = 1 := by
      rw [← dist_geodesicLine τ, ← hs₁', ← htOf0 γ, dist_smul, dist_geodesicLine]; norm_num
    have hpos_dir : s₁' - tOf γ = 1 := by
      rcases (abs_eq zero_le_one).mp hd1 with hpos | hneg
      · exact hpos
      · exfalso; obtain ⟨sm, hsm⟩ := hmem_L γ (tOf γ / 2)
        have hdm0 : |sm - tOf γ| = |tOf γ / 2| := by
          rw [← dist_geodesicLine τ, ← hsm, ← htOf0 γ, dist_smul, dist_geodesicLine, sub_zero]
        have hdm1 : |sm - s₁'| = |tOf γ / 2 - 1| := by
          rw [← dist_geodesicLine τ, ← hsm, ← hs₁', dist_smul, dist_geodesicLine]
        have hsq0 : (sm - tOf γ) ^ 2 = (tOf γ / 2) ^ 2 := by
          rw [← sq_abs (sm - tOf γ), hdm0, sq_abs]
        have hsq1 : (sm - s₁') ^ 2 = (tOf γ / 2 - 1) ^ 2 := by
          rw [← sq_abs (sm - s₁'), hdm1, sq_abs]
        have hs₁_eq : s₁' = tOf γ - 1 := by linarith
        rw [hs₁_eq] at hsq1
        have hsm_eq : sm = tOf γ / 2 := by linarith
        rw [hsm_eq] at hsm
        have hγ1 : γ.1 = 1 := (Subgroup.eq_bot_iff_forall _ |>.mp
          ((isCancelSMul_iff_stabilizer_eq_bot.mp hΓ.cancelSMul) (geodesicLine τ (tOf γ / 2)))
          γ.1 (MulAction.mem_stabilizer_iff.mpr hsm))
        have ht0z : tOf γ = 0 := geodesicLine_injective τ (by rw [← htOf0 γ, hγ1]; simp)
        have hs1z : s₁' = 1 := geodesicLine_injective τ (by rw [← hs₁', hγ1]; simp)
        linarith
    obtain ⟨s, hs⟩ := hmem_L γ t
    have hdt0 : |s - tOf γ| = |t| := by
      rw [← dist_geodesicLine τ, ← hs, ← htOf0 γ, dist_smul, dist_geodesicLine, sub_zero]
    have hdt1 : |s - s₁'| = |t - 1| := by
      rw [← dist_geodesicLine τ, ← hs, ← hs₁', dist_smul, dist_geodesicLine]
    have hsq0 : (s - tOf γ) ^ 2 = t ^ 2 := by rw [← sq_abs (s - tOf γ), hdt0, sq_abs]
    have hsq1 : (s - s₁') ^ 2 = (t - 1) ^ 2 := by rw [← sq_abs (s - s₁'), hdt1, sq_abs]
    have hs₁_eq : s₁' = tOf γ + 1 := by linarith
    rw [hs₁_eq] at hsq1
    have hs_eq : s = t + tOf γ := by linarith
    rwa [hs_eq] at hs
  have htOf_one : tOf 1 = 0 := geodesicLine_injective τ (by rw [← htOf0 1]; simp)
  have htOf_mul (x y : H) : tOf (x * y) = tOf x + tOf y := geodesicLine_injective τ (by
    rw [← htOf0 (x * y)]; change (x.1.1 * y.1.1) • geodesicLine τ 0 = _
    rw [mul_smul, hshift y 0, zero_add, hshift x (tOf y), add_comm])
  have htOf_inv (x : H) : tOf x⁻¹ = -tOf x := by
    have h := htOf_mul x x⁻¹; rw [mul_inv_cancel, htOf_one] at h; linarith
  have htOf_zpow (x : H) (m : ℤ) : tOf (x ^ m) = (m : ℝ) * tOf x := by
    induction m using Int.induction_on with
    | zero => simp [htOf_one]
    | succ k ih => rw [zpow_add, zpow_one, htOf_mul, ih]; push_cast; ring
    | pred k ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, htOf_mul, htOf_inv, ih]; push_cast; ring
  have htOf_eq_zero {x : H} (hx : tOf x = 0) : x = 1 := by
    apply Subtype.ext
    refine (Subgroup.eq_bot_iff_forall _ |>.mp
      ((isCancelSMul_iff_stabilizer_eq_bot.mp hΓ.cancelSMul) (geodesicLine τ 0))
      x.1 (MulAction.mem_stabilizer_iff.mpr ?_))
    change x.1.1 • geodesicLine τ 0 = geodesicLine τ 0; rw [htOf0 x, hx]
  have htu : tOf ⟨u, hu_mem⟩ = s₁ := geodesicLine_injective τ (by
    rw [← htOf0 ⟨u, hu_mem⟩]; change u.1 • geodesicLine τ 0 = geodesicLine τ s₁
    rw [hu_conj, smul_geodesicLine, mul_assoc, inv_mul_cancel, mul_one,
      geodesicLine_mul_dilation, add_zero])
  let S : Set H := {γ : H | 0 < tOf γ ∧ tOf γ ≤ s₁}
  have hS_fin : S.Finite := by
    let T : Set Γ := {α | ((α • ·) '' ({geodesicLine τ 0} : Set ℍ) ∩
      closedBall (geodesicLine τ 0) s₁).Nonempty}
    have hT_fin : T.Finite := ProperlyDiscontinuousSMul.finite_disjoint_inter_image
      isCompact_singleton (isCompact_closedBall _ s₁)
    refine (hT_fin.preimage Subtype.val_injective.injOn).subset fun γ hγ ↦ ?_
    refine ⟨γ.1.1 • geodesicLine τ 0, ⟨geodesicLine τ 0, rfl, rfl⟩, mem_closedBall.mpr ?_⟩
    change dist (γ.1.1 • geodesicLine τ 0) (geodesicLine τ 0) ≤ s₁
    rw [htOf0 γ, dist_geodesicLine, sub_zero, abs_of_pos hγ.1]; exact hγ.2
  obtain ⟨g₀, hg₀_mem, hg₀_min⟩ := hS_fin.toFinset.exists_min_image tOf
    ⟨⟨u, hu_mem⟩, hS_fin.mem_toFinset.mpr ⟨htu ▸ hs₁, htu ▸ le_rfl⟩⟩
  have hg₀_pos : 0 < tOf g₀ := (hS_fin.mem_toFinset.mp hg₀_mem).1
  have hg₀_le : tOf g₀ ≤ s₁ := (hS_fin.mem_toFinset.mp hg₀_mem).2
  have hcyc (γ : H) : ∃ m : ℤ, γ = g₀ ^ m := by
    let m : ℤ := Int.floor (tOf γ / tOf g₀); let r : H := γ * g₀ ^ (-m)
    have hr0 : 0 ≤ tOf r := by
      have hm := (le_div_iff₀ hg₀_pos).mp (Int.floor_le (tOf γ / tOf g₀))
      change 0 ≤ tOf (γ * g₀ ^ (-m)); rw [htOf_mul, htOf_zpow, Int.cast_neg]; linarith
    have hr_lt : tOf r < tOf g₀ := by
      have hm := (div_lt_iff₀ hg₀_pos).mp (Int.lt_floor_add_one (tOf γ / tOf g₀))
      change tOf (γ * g₀ ^ (-m)) < tOf g₀; rw [htOf_mul, htOf_zpow, Int.cast_neg]; linarith
    have hrz : tOf r = 0 := by
      by_contra hne
      exact (hg₀_min r (hS_fin.mem_toFinset.mpr
        ⟨lt_of_le_of_ne hr0 (Ne.symm hne), hr_lt.le.trans hg₀_le⟩)).not_gt hr_lt
    have hr1 : γ * (g₀ ^ m)⁻¹ = 1 := by rw [← zpow_neg]; exact htOf_eq_zero hrz
    exact ⟨m, mul_inv_eq_one.mp hr1⟩
  have hpow_prim {x : Γ} (hx1 : x ≠ 1) (hxp : ∀ (γ₀ : Γ) (k : ℕ), 2 ≤ k → x ≠ γ₀ ^ k)
      (hxH : x ∈ H) : x = g₀.1 ∨ x = g₀.1⁻¹ := by
    obtain ⟨m, hm⟩ := hcyc ⟨x, hxH⟩
    have hx_eq : x = g₀.1 ^ m := by simpa using congrArg Subtype.val hm
    have hm0 : m ≠ 0 := fun h0 ↦ hx1 (by rw [hx_eq, h0, zpow_zero])
    by_cases hm1 : m = 1
    · exact Or.inl (by rw [hx_eq, hm1, zpow_one])
    · by_cases hmn1 : m = -1
      · exact Or.inr (by rw [hx_eq, hmn1, zpow_neg_one])
      · exfalso; rcases lt_or_gt_of_ne hm0 with hneg | hpos
        · let k : ℕ := (-m).toNat
          have hk2 : 2 ≤ k := by omega
          have hm' : m = -(k : ℤ) := by omega
          refine hxp g₀.1⁻¹ k hk2 ?_; rw [hx_eq, hm', zpow_neg, zpow_natCast, inv_pow]
        · let k : ℕ := m.toNat
          have hk2 : 2 ≤ k := by omega
          have hm' : m = (k : ℤ) := by omega
          refine hxp g₀.1 k hk2 ?_; rw [hx_eq, hm', zpow_natCast]
  rcases hpow_prim hu_ne hpu hu_mem with hu_g | hu_g <;>
    rcases hpow_prim ha₂ hp₂ hv_mem with hv_g | hv_g
  · exact ⟨δ, Or.inl (hv_g.trans hu_g.symm)⟩
  · exact ⟨δ, Or.inr (by rw [hv_g, ← hu_g]; simp [u, mul_assoc])⟩
  · exact ⟨δ, Or.inr (by rw [hv_g, ← inv_inv g₀.1, ← hu_g]; simp [u, mul_assoc])⟩
  · exact ⟨δ, Or.inl (hv_g.trans hu_g.symm)⟩

/-- Two primitive hyperbolic elements of a closed Fuchsian group whose `pslAxis` images coincide on
`QuotientSurface Γ` are conjugate up to inversion. -/
theorem IsClosedFuchsianGroup.conj_or_conj_inv_of_quotient_pslAxis_eq {g : ℕ}
    {Γ : Subgroup PSL(2, ℝ)} (hΓ : IsClosedFuchsianGroup g Γ) {a₁ a₂ : Γ}
    (ha₁ : a₁ ≠ 1) (hp₁ : ∀ (δ : Γ) (k : ℕ), 2 ≤ k → a₁ ≠ δ ^ k)
    (ha₂ : a₂ ≠ 1) (hp₂ : ∀ (δ : Γ) (k : ℕ), 2 ≤ k → a₂ ≠ δ ^ k)
    {σ₁ σ₂ : PSL(2, ℝ)} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (heq₁ : a₁.1 = σ₁ * ↑(dilation s₁) * σ₁⁻¹) (heq₂ : a₂.1 = σ₂ * ↑(dilation s₂) * σ₂⁻¹)
    (him : QuotientSurface.mk Γ '' pslAxis a₁.1 = QuotientSurface.mk Γ '' pslAxis a₂.1) :
    ∃ δ : Γ, a₂ = δ * a₁ * δ⁻¹ ∨ a₂ = δ * a₁⁻¹ * δ⁻¹ :=
  hΓ.conj_or_conj_inv_of_quotient_pslAxis_subset ha₁ hp₁ ha₂ hp₂ hs₁ hs₂ heq₁ heq₂ him.subset

/-- If a nonempty preconnected set in a `T2Space` is covered by a finite family of pairwise disjoint
compact sets, it lies inside a single member of the family. -/
theorem exists_mem_subset_of_isPreconnected_subset_biUnion {α ι : Type*} [TopologicalSpace α]
    [T2Space α] {s : Set α} (hs_conn : IsPreconnected s) (hs_ne : s.Nonempty)
    {B : Finset ι} {f : ι → Set α} (hf_comp : ∀ i ∈ B, IsCompact (f i))
    (hf_disj : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (f i) (f j))
    (hsub : s ⊆ ⋃ i ∈ B, f i) : ∃ i ∈ B, s ⊆ f i := by
  classical
  obtain ⟨x, hx⟩ := hs_ne
  obtain ⟨i, hiB, hxi⟩ := Set.mem_iUnion₂.mp (hsub hx)
  have hC₁ : IsClosed (f i) := (hf_comp i hiB).isClosed
  have hC₂ : IsClosed (⋃ j ∈ B.erase i, f j) :=
    (B.erase i).finite_toSet.isClosed_biUnion fun j hj ↦
      (hf_comp j (Finset.mem_of_mem_erase hj)).isClosed
  have hd : Disjoint (f i) (⋃ j ∈ B.erase i, f j) :=
    Set.disjoint_iUnion₂_right.mpr fun j hj ↦
      hf_disj i hiB j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
  have hcov : s ⊆ f i ∪ ⋃ j ∈ B.erase i, f j := hsub.trans fun y hy ↦ by
    obtain ⟨j, hjB, hyj⟩ := Set.mem_iUnion₂.mp hy
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hyj)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, hjB⟩, hyj⟩)
  have hinter : s ∩ (f i ∩ ⋃ j ∈ B.erase i, f j) = ∅ :=
    Set.subset_empty_iff.mp fun y ⟨_, h1, h2⟩ ↦ Set.disjoint_left.mp hd h1 h2
  refine ⟨i, hiB, (isPreconnected_iff_subset_of_disjoint_closed.mp hs_conn _ _ hC₁ hC₂ hcov
    hinter).resolve_right fun h2 ↦ Set.disjoint_left.mp hd hxi (h2 hx)⟩

private lemma exists_closedBall_cover {g : ℕ} {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsClosedFuchsianGroup g Γ) : ∃ R₀ ≥ 0, ∀ z : ℍ, ∃ β : Γ, β.1 • z ∈ closedBall i₀ R₀ := by
  have := hΓ.discrete; obtain ⟨K, hK, hcov⟩ :=
    (TauCeti.MulAction.compactSpace_orbitRelQuotient_iff_exists_isCompact (G := Γ) (X := ℍ)).mp
    hΓ.compactQuotient; obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall i₀; exact ⟨max R 0,
    le_max_right R 0, fun z ↦ let ⟨β, hβ⟩ := hcov z; ⟨β, (hR.trans (closedBall_subset_closedBall
    (le_max_left R 0))) hβ⟩⟩

/-- Nontrivial elements of a closed Fuchsian group have uniform positive displacement `δ > 0`. -/
theorem IsClosedFuchsianGroup.exists_pos_le_dist_smul {g : ℕ} {Γ : Subgroup PSL(2, ℝ)} (hΓ :
  IsClosedFuchsianGroup g Γ) : ∃ δ > 0, ∀ γ : Γ, γ ≠ 1 → ∀ z : ℍ, δ ≤ dist ((γ : PSL(2, ℝ)) • z) z
  := by
  have := hΓ.discrete; have := hΓ.cancelSMul; obtain ⟨R₀, hR₀, hcov⟩ := exists_closedBall_cover hΓ;
    set B₀ := closedBall i₀ R₀; set B₁ := closedBall i₀ (R₀ + 1); have hfin : {u : {α : Γ // α ≠ 1}
    | ((u.1 • ·) '' B₀ ∩ B₁).Nonempty}.Finite :=
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (isCompact_closedBall _ R₀)
    (isCompact_closedBall _ (R₀ + 1))).preimage Subtype.val_injective.injOn
  have hmin (u : {α : Γ // α ≠ 1}) : ∃ m > 0, ∀ y ∈ B₀, m ≤ dist (u.1.1 • y) y := by
    obtain ⟨y₀, _, hm⟩ := (isCompact_closedBall i₀ R₀).exists_isMinOn ⟨i₀, mem_closedBall_self hR₀⟩
      ((continuous_const_smul u.1.1).dist continuous_id).continuousOn; refine ⟨dist (u.1.1 • y₀) y₀,
      dist_pos.mpr fun hfix ↦ u.2 ?_, fun y hy ↦ hm hy⟩; have hs : u.1 ∈ stabilizer Γ y₀ :=
      mem_stabilizer_iff.mpr (by simpa [Subgroup.smul_def] using hfix); rwa
      [isCancelSMul_iff_stabilizer_eq_bot.mp hΓ.cancelSMul y₀, Subgroup.mem_bot] at hs
  let _ := Classical.propDecidable; let S : Finset ℝ := insert 1 (hfin.toFinset.image fun u ↦ (hmin
    u).choose); refine ⟨S.min' (Finset.insert_nonempty _ _), (Finset.lt_min'_iff _ _).mpr fun r hr ↦
    ?_, fun γ hγ z ↦ ?_⟩
  · rcases Finset.mem_insert.mp hr with rfl | hr'; · exact zero_lt_one
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hr'; exact (hmin u).choose_spec.1
  · obtain ⟨β, hyB⟩ := hcov z; let y : ℍ := β.1 • z
    let u : {α : Γ // α ≠ 1} := ⟨β * γ * β⁻¹, fun h1 ↦ hγ (by
      simpa [mul_assoc] using congrArg (fun w : Γ ↦ β⁻¹ * w * β) h1)⟩
    rw [show dist (γ.1 • z) z = dist (u.1.1 • y) y by
      rw [show u.1.1 • y = β.1 • (γ.1 • z) by simp [u, y, mul_smul], dist_smul]]
    by_cases hlt : dist (u.1.1 • y) y ≤ 1
    · have huF : u ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨u.1.1 • y, ⟨y, hyB, rfl⟩,
        mem_closedBall.mpr (by linarith [mem_closedBall.mp hyB, dist_triangle (u.1.1 • y) y i₀])⟩;
        exact (Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, huF, rfl⟩))
        ).trans ((hmin u).choose_spec.2 y hyB)
    · exact (Finset.min'_le S 1 (Finset.mem_insert_self _ _)).trans (le_of_not_ge hlt)

/-- Nontrivial elements of a closed Fuchsian group are hyperbolic (`σ * dilation s * σ⁻¹`). -/
theorem IsClosedFuchsianGroup.exists_eq_conj_dilation {g : ℕ} {Γ : Subgroup PSL(2, ℝ)} (hΓ :
  IsClosedFuchsianGroup g Γ) {γ : Γ} (hγ : γ ≠ 1) : ∃ (σ : PSL(2, ℝ)) (s : ℝ), 0 < s ∧ (γ : PSL(2,
  ℝ)) = σ * ↑(dilation s) * σ⁻¹ := by
  obtain ⟨δ, hδ, hd⟩ := hΓ.exists_pos_le_dist_smul; obtain ⟨A, hA⟩ :=
    QuotientGroup.mk_surjective γ.1
  have htr : 2 < |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
    by_contra hle; rcases lt_or_eq_of_le (le_of_not_gt hle) with hlt | heq
    · let gA : GL (Fin 2) ℝ := mapGL ℝ A; have hell : gA.IsElliptic :=
        (Matrix.isElliptic_iff_abs_trace_lt_two A.det_coe).2 hlt; let w : ℍ := fixedPt gA hell
      have hw : γ.1 • w = w := by
        rw [← hA, pslMk_smul]; exact (gl_smul_eq_self_iff_eq_fixedPt (by simp [gA]) hell).2 rfl
      have h0 := hd γ hγ w; rw [hw, dist_self] at h0; linarith
    · rcases eq_one_or_isParabolic_of_trace_sq_eq_four
        (by rw [← sq_abs, heq]; norm_num : (A : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 = 4) with
        h1 | hp
      · exact hγ (Subtype.ext (hA ▸ h1))
      · linarith [pslTranslationLength_of_isParabolic (hA ▸ hp), show δ ≤ pslTranslationLength γ.1
          from le_ciInf fun z ↦ hd γ hγ z]
  obtain ⟨σ, s, hs, heq⟩ := exists_eq_conj_dilation_of_two_lt_abs_trace htr
  rw [hA] at heq; rcases lt_or_gt_of_ne hs with hneg | hpos
  · refine ⟨σ * pslS, -s, neg_pos.mpr hneg, ?_⟩
    rw [heq, mul_inv_rev, pslS_inv, show σ * pslS * ↑(dilation (-s)) * (pslS * σ⁻¹) =
      σ * (pslS * ↑(dilation (-s)) * pslS) * σ⁻¹ by group, pslS_mul_dilation_mul_pslS, neg_neg]
  · exact ⟨σ, s, hpos, heq⟩

/-- Every closed Fuchsian surface group contains a nontrivial element. -/
theorem IsClosedFuchsianGroup.nonempty_ne_one {g : ℕ} {Γ : Subgroup PSL(2, ℝ)} (hΓ :
  IsClosedFuchsianGroup g Γ) : Nonempty {γ : Γ // γ ≠ 1} := by
  have hg : 2 ≤ g := isClosedFuchsianGroup_two_le hΓ; obtain ⟨e⟩ := hΓ.nonempty_mulEquiv
  let f : Orientable g 0 →* Multiplicative ℤ := Orientable.lift (fun i ↦ if i.val = 0 then
    Multiplicative.ofAdd (1 : ℤ) else 1) (fun _ ↦ 1) Fin.elim0 (by
      rw [orientableWord_def, List.prod_eq_one fun _ hx ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; split_ifs <;> simp, one_mul]
      exact List.prod_eq_one fun _ hx ↦ Fin.elim0 (List.mem_ofFn.mp hx).choose)
  have ha : Orientable.a g 0 ⟨0, by omega⟩ ≠ 1 := fun h1 ↦
    (by have hf := congrArg f h1; simp [f] at hf); exact ⟨⟨e.symm (Orientable.a g 0 ⟨0, by omega⟩),
    fun h1 ↦ ha (e.symm.injective (h1.trans (map_one e.symm).symm))⟩⟩

/-- Conjugacy-class finiteness for bounded translation length in a closed Fuchsian group. -/
theorem exists_finite_conj_length_le {g : ℕ} {Γ : Subgroup PSL(2, ℝ)} (hΓ :
  IsClosedFuchsianGroup g Γ) (L : ℝ) : ∃ F : Set Γ, F.Finite ∧ ∀ γ : Γ, γ ≠ 1 → pslTranslationLength
  γ.1 ≤ L → ∃ β : Γ, β * γ * β⁻¹ ∈ F := by
  have := hΓ.discrete; obtain ⟨R₀, _, hcov⟩ := exists_closedBall_cover hΓ; set B₀ := closedBall i₀
    R₀; set B₁ := closedBall i₀ (R₀ + max L 0); refine ⟨{α : Γ | ((α • ·) '' B₀ ∩ B₁).Nonempty},
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image (isCompact_closedBall _ R₀)
    (isCompact_closedBall _ (R₀ + max L 0)), fun γ hγ hlen ↦ ?_⟩; obtain ⟨σ, s, hs, heq⟩ :=
    hΓ.exists_eq_conj_dilation hγ
  have hsL : s ≤ L := by
    rwa [heq, pslTranslationLength_conj, pslTranslationLength_dilation, abs_of_pos hs] at hlen
  obtain ⟨β, hyB⟩ := hcov (σ • i₀); set y : ℍ := β.1 • (σ • i₀)
  have hdy : dist ((β * γ * β⁻¹ : Γ).1 • y) y = s := by
    rw [show (β * γ * β⁻¹ : Γ).1 • y = β.1 • (γ.1 • (σ • i₀)) by simp [y, mul_smul],
      dist_smul, heq, mul_smul, mul_smul, inv_smul_smul, dist_smul, pslMk_smul,
      dist_dilation_smul_I, abs_of_pos hs]
  refine ⟨β, (β * γ * β⁻¹ : Γ).1 • y, ⟨y, hyB, rfl⟩, mem_closedBall.mpr ?_⟩; linarith
    [mem_closedBall.mp hyB, dist_triangle ((β * γ * β⁻¹ : Γ).1 • y) y i₀, le_max_left L 0]

/-- Conjugation by `σ : PSL(2, ℝ)` preserves finiteness and cardinality of quotient-surface axis
intersections. -/
theorem quotient_pslAxis_inter_conj_iff {Γ₁ Γ₂ : Subgroup PSL(2, ℝ)} (σ : PSL(2, ℝ))
    (hg : Γ₂ = Γ₁.map (MulAut.conj σ).toMonoidHom) {g₁ g₂ h₁ h₂ : PSL(2, ℝ)}
    (he₁ : h₁ = σ * g₁ * σ⁻¹) (he₂ : h₂ = σ * g₂ * σ⁻¹) (k : ℕ) :
    ((QuotientSurface.mk Γ₁ '' pslAxis g₁) ∩ (QuotientSurface.mk Γ₁ '' pslAxis g₂)).Finite ∧
      ncard ((QuotientSurface.mk Γ₁ '' pslAxis g₁) ∩ (QuotientSurface.mk Γ₁ '' pslAxis g₂)) = k ↔
    ((QuotientSurface.mk Γ₂ '' pslAxis h₁) ∩ (QuotientSurface.mk Γ₂ '' pslAxis h₂)).Finite ∧
      ncard ((QuotientSurface.mk Γ₂ '' pslAxis h₁) ∩ (QuotientSurface.mk Γ₂ '' pslAxis h₂)) = k
    := by
  let e : QuotientSurface Γ₁ ≃ QuotientSurface Γ₂ :=
    { toFun := Quotient.lift (fun z ↦ QuotientSurface.mk Γ₂ (σ • z))
        fun z₁ z₂ ⟨γ, hγ⟩ ↦ Quotient.sound ⟨⟨σ * γ.1 * σ⁻¹, hg ▸ ⟨γ.1, γ.2, rfl⟩⟩, by
          change (σ * γ.1 * σ⁻¹) • (σ • z₂) = σ • z₁
          rw [mul_smul, mul_smul, inv_smul_smul, ← Subgroup.smul_def]; exact congrArg (σ • ·) hγ⟩
      invFun := Quotient.lift (fun z ↦ QuotientSurface.mk Γ₁ (σ⁻¹ • z))
        fun z₁ z₂ ⟨γ, hγ⟩ ↦ by
          have hγ2 : γ.1 ∈ Γ₁.map (MulAut.conj σ).toMonoidHom := hg ▸ γ.2
          have hmem : σ⁻¹ * γ.1 * σ ∈ Γ₁ := by
            obtain ⟨δ, hδ, hδeq⟩ := hγ2
            have hδeq' : σ * δ * σ⁻¹ = γ.1 := hδeq
            exact (show σ⁻¹ * γ.1 * σ = δ by rw [← hδeq']; group) ▸ hδ
          exact Quotient.sound ⟨⟨σ⁻¹ * γ.1 * σ, hmem⟩, by
            change (σ⁻¹ * γ.1 * σ) • (σ⁻¹ • z₂) = σ⁻¹ • z₁
            rw [mul_smul, mul_smul, smul_inv_smul, ← Subgroup.smul_def]
            exact congrArg (σ⁻¹ • ·) hγ⟩
      left_inv := fun q ↦ Quotient.inductionOn q fun z ↦ by
        change QuotientSurface.mk Γ₁ (σ⁻¹ • (σ • z)) = QuotientSurface.mk Γ₁ z; rw [inv_smul_smul]
      right_inv := fun q ↦ Quotient.inductionOn q fun z ↦ by
        change QuotientSurface.mk Γ₂ (σ • (σ⁻¹ • z)) = QuotientSurface.mk Γ₂ z; rw [smul_inv_smul] }
  have himg {g h : PSL(2, ℝ)} (he : h = σ * g * σ⁻¹) :
      e '' (QuotientSurface.mk Γ₁ '' pslAxis g) = QuotientSurface.mk Γ₂ '' pslAxis h := by
    rw [he, pslAxis_conj]; ext q
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hq⟩ ↦ ⟨σ • z, smul_mem_smul_set hz, hq⟩,
      fun ⟨_, ⟨z, hz, rfl⟩, hq⟩ ↦ ⟨QuotientSurface.mk Γ₁ z, ⟨z, hz, rfl⟩, hq⟩⟩
  have hinter : e '' ((QuotientSurface.mk Γ₁ '' pslAxis g₁) ∩
      (QuotientSurface.mk Γ₁ '' pslAxis g₂)) =
      (QuotientSurface.mk Γ₂ '' pslAxis h₁) ∩ (QuotientSurface.mk Γ₂ '' pslAxis h₂) := by
    rw [Set.image_inter e.injective, himg he₁, himg he₂]
  rw [← hinter, Set.finite_image_iff e.injective.injOn, Set.ncard_image_of_injective _ e.injective]

end WeilPetersson
