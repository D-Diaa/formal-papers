module

public import PaperLib.Geometry.WaveFront.CuspidalEdgeCurvature
public import PaperLib.Geometry.WaveFront.SecondKind
public import PaperLib.Geometry.WaveFront.D4Singularity
public import PaperLib.Geometry.WaveFront.PlanarRecognition

/-!
# Extended Null Fields & Intrinsic Non-Degenerate Front Singularities (`FrontNullFields`)

Standard Lean axioms connecting coordinate-free non-degenerate singular points of frontals and wave
fronts to smooth extended null vector fields, diffeomorphism pullbacks, and necessity of front
singularity criteria:

1. **Extended null vector fields and intrinsic first/second-kind non-degenerate singular points**:
   `WaveFront.exists_openPartialHomeomorph_contDiffOn`, `WaveFront.IsFrontNullFieldAt`,
   `WaveFront.IsFirstKindNonDegenerateAt`, `WaveFront.IsSecondKindNonDegenerateAt`. We prove under
   standard Lean axioms that every non-degenerate singular point of a smooth frontal has `df(p) ≠ 0`
   (`WaveFront.IsFrontalOn.fderiv_front_ne_zero_of_isNonDegenerateSingularPoint`), admits a smooth
   extended null vector field on the entire open domain `U` via Lagrange's vector triple product
   (`WaveFront.IsFrontalOn.exists_contDiffOn_isFrontNullFieldAt`), satisfies collinearity of null
   fields at `p`, splits into a disjoint dichotomy between first and second kind, and agrees with
   the singular-curve determinant criterion $\det(\gamma'(0), \eta(p)) \neq 0$ resp. $= 0$.
2. **Diffeomorphism pullbacks and standard Lean axioms necessity of front singularity criteria**:
   `WaveFront.cross3Map`, `WaveFront.signedAreaDensity_comp`, `WaveFront.IsFrontOn.comp_diffeo`,
   standard Lean axioms necessity of Kokubu–Rossman–Saji–Umehara–Yamada's criteria for cuspidal
   edges
   (`WaveFront.IsFrontalOn.isFirstKindNonDegenerateAt_of_isCuspidalEdgeAt`) and swallowtail fronts
   (`WaveFront.IsFrontalOn.isSecondKindNonDegenerateAt_of_isSwallowtailFrontAt`), plus the sharpness
   counterexample `WaveFront.planarFoldFrontal_sharpness` showing why the Legendrian front
   hypothesis `IsFrontOn` cannot be weakened to `IsFrontalOn`.

## Main declarations

* `WaveFront.exists_openPartialHomeomorph_contDiffOn`,
  `WaveFront.exists_regular_levelCurve_contDiffOn`.
* `WaveFront.IsFrontNullFieldAt`, `WaveFront.IsFirstKindNonDegenerateAt`,
  `WaveFront.IsSecondKindNonDegenerateAt`.
* `WaveFront.IsFrontalOn.fderiv_front_ne_zero_of_isNonDegenerateSingularPoint`,
  `WaveFront.IsFrontalOn.exists_contDiffOn_isFrontNullFieldAt`,
  `WaveFront.IsFrontalOn.exists_isFrontNullFieldAt_of_isNonDegenerateSingularPoint`,
  `WaveFront.IsFrontalOn.isFirstKindNonDegenerateAt_iff_det_singularCurve`,
  `WaveFront.IsFrontalOn.isSecondKindNonDegenerateAt_iff_det_singularCurve`.
* `WaveFront.IsFrontalOn.isFirstKindNonDegenerateAt_of_isCuspidalEdgeAt`,
  `WaveFront.IsFrontalOn.isSecondKindNonDegenerateAt_of_isSwallowtailFrontAt`,
  `WaveFront.planarFoldFrontal_sharpness`.
-/

@[expose] public section

open Filter InnerProductGeometry Matrix Set Topology WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace WaveFront

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Extended null vector fields and intrinsic first/second-kind non-degenerate points -/

/-- Construct a smooth `OpenPartialHomeomorph ℝ² ℝ²` at `p ∈ W` from a map `Φ : ℝ² → ℝ²` that is
$C^\infty$ on an open set `W` with `planarJacDet Φ p ≠ 0`, together with an open ball
`Metric.ball (Φ p) δ` on which `φ.symm` is $C^\infty$ and maps into `φ.source ∩ W`. -/
theorem exists_openPartialHomeomorph_contDiffOn {Φ : ℝ² → ℝ²} {W : Set ℝ²} {p : ℝ²}
    (hW : IsOpen W) (hp : p ∈ W) (hΦ : ContDiffOn ℝ ∞ Φ W) (hdet : planarJacDet Φ p ≠ 0) :
    ∃ (φ : OpenPartialHomeomorph ℝ² ℝ²) (δ : ℝ),
      0 < δ ∧ (φ : ℝ² → ℝ²) = Φ ∧ p ∈ φ.source ∧
      Metric.ball (Φ p) δ ⊆ φ.target ∧
      MapsTo φ.symm (Metric.ball (Φ p) δ) (φ.source ∩ W) ∧
      ContDiffOn ℝ ∞ φ.symm (Metric.ball (Φ p) δ) := by
  have hΦ_at : ∀ {q : ℝ²}, q ∈ W → ContDiffAt ℝ ∞ Φ q :=
    fun hq ↦ hΦ.contDiffAt (hW.mem_nhds hq)
  obtain ⟨φ, hcoe, hp_src, _, hφs_at⟩ :=
    exists_openPartialHomeomorph_of_planarJacDet_ne_zero (hΦ_at hp) hdet
  have hdet_ev : ∀ᶠ q in 𝓝 p, q ∈ φ.source ∧ q ∈ W ∧ planarJacDet Φ q ≠ 0 := by
    filter_upwards [φ.open_source.mem_nhds hp_src, hW.mem_nhds hp,
      (planarJacDet_contDiffAt (hΦ_at hp)).continuousAt.eventually_ne hdet] with q h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have htgt_p : Φ p ∈ φ.target := hcoe ▸ φ.map_source hp_src
  have hsp : φ.symm (Φ p) = p := by
    have hfp : φ p = Φ p := congrFun hcoe p
    rw [← hfp]; exact φ.left_inv hp_src
  have hy_ev : ∀ᶠ y in 𝓝 (Φ p),
      y ∈ φ.target ∧ φ.symm y ∈ φ.source ∧ φ.symm y ∈ W ∧ planarJacDet Φ (φ.symm y) ≠ 0 := by
    filter_upwards [φ.open_target.mem_nhds htgt_p,
      (hsp ▸ hφs_at.continuousAt.tendsto).eventually hdet_ev] with y hy hq
    exact ⟨hy, hq⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hy_ev
  refine ⟨φ, δ, hδ_pos, hcoe, hp_src, fun y hy ↦ (hball hy).1,
    fun y hy ↦ ⟨(hball hy).2.1, (hball hy).2.2.1⟩, fun y hy ↦ ?_⟩
  obtain ⟨hy_tgt, _, hq_W, hq_det⟩ := hball hy
  set q := φ.symm y
  have hΦq : ContDiffAt ℝ ∞ Φ q := hΦ_at hq_W
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hA_ker : LinearMap.ker (fderiv ℝ Φ q : ℝ² →ₗ[ℝ] ℝ²) = ⊥ := by
    have hdet_mat : (LinearMap.toMatrix b b (fderiv ℝ Φ q : ℝ² →ₗ[ℝ] ℝ²)).det ≠ 0 := by
      rwa [← planarJacDet_eq_det_toMatrix]
    rw [Submodule.eq_bot_iff]; intro v hv
    have hAv : fderiv ℝ Φ q v = 0 := hv
    have hmv : (LinearMap.toMatrix b b (fderiv ℝ Φ q : ℝ² →ₗ[ℝ] ℝ²)).mulVec (b.repr v) = 0 := by
      rw [LinearMap.toMatrix_mulVec_repr]; change ⇑(b.repr (fderiv ℝ Φ q v)) = 0; simp [hAv]
    have hrepr : ⇑(b.repr v) = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_mat hmv
    have hrepr' : b.repr v = 0 := Finsupp.ext fun i ↦ congrFun hrepr i
    exact b.repr.injective (by simpa using hrepr')
  have hA_range : LinearMap.range (fderiv ℝ Φ q : ℝ² →ₗ[ℝ] ℝ²) = ⊤ :=
    LinearMap.range_eq_top.mpr
      (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hA_ker))
  let eq_equiv : ℝ² ≃L[ℝ] ℝ² := ContinuousLinearEquiv.ofBijective (fderiv ℝ Φ q) hA_ker hA_range
  have hfd_q : HasFDerivAt φ (eq_equiv : ℝ² →L[ℝ] ℝ²) q :=
    hcoe ▸ (hΦq.differentiableAt (by simp)).hasFDerivAt
  exact (φ.contDiffAt_symm hy_tgt hfd_q (hcoe ▸ hΦq)).contDiffWithinAt

/-- Lagrange's vector triple product identity in `ℝ³`:
`u × (v × u) = ⟨u, u⟩ • v - ⟨u, v⟩ • u`. -/
theorem cross3_triple_right (u v : ℝ³) :
    cross3 u (cross3 v u) = inner ℝ u u • v - inner ℝ u v • u := by
  ext i
  fin_cases i <;>
    simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross3_apply_zero, cross3_apply_one,
      cross3_apply_two, EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_three] <;>
    ring

/-- For a smooth frontal `(f, ν)` on `U`, the tangent cross product equals
`signedAreaDensity f ν q • ν q` at every `q ∈ U`. -/
theorem IsFrontalOn.cross3_partialU_partialV_eq {f ν : ℝ² → ℝ³} {U : Set ℝ²}
    (hf : IsFrontalOn f ν U) {q : ℝ²} (hq : q ∈ U) :
    cross3 (partialU f q) (partialV f q) = signedAreaDensity f ν q • ν q := by
  obtain ⟨hν1, hfu, hfv⟩ := hf.2.2.2 q hq
  have hnc : ParametricSurface.normalCross f q = cross3 (partialU f q) (partialV f q) := by
    rw [ParametricSurface.normalCross_def, cross3_def, partialU_eq_paramTangent,
      partialV_eq_paramTangent]
  have hperp : inner ℝ (cross3 (partialU f q) (partialV f q)) (ν q) =
      signedAreaDensity f ν q := by
    rw [signedAreaDensity_def, tripleProduct3_eq_inner_cross3_left]
  by_cases h0 : ParametricSurface.normalCross f q = 0
  · rw [hnc] at h0
    rw [h0, ← hperp, h0, inner_zero_left, zero_smul]
  · have hν_mem : ν q ∈ (fderiv ℝ f q).rangeᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨w, rfl⟩
      change inner ℝ (fderiv ℝ f q w) (ν q) = 0
      rw [fderiv_eq_partialU_add_partialV, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, hfu, hfv, mul_zero, mul_zero, add_zero]
    have hν_eq := ParametricSurface.eq_smul_unitNormal_of_mem_orthogonal h0 hν_mem
    set c := inner ℝ (ParametricSurface.unitNormal f q) (ν q)
    have hc2 : c ^ 2 = 1 := by
      have h1 : ‖ν q‖ = |c| * ‖ParametricSurface.unitNormal f q‖ := by
        conv_lhs => rw [hν_eq]
        rw [norm_smul, Real.norm_eq_abs]
      rw [hν1, ParametricSurface.norm_unitNormal_of_ne_zero h0, mul_one] at h1
      rw [← sq_abs, ← h1]; norm_num
    have hcross_eq : ParametricSurface.normalCross f q =
        ‖ParametricSurface.normalCross f q‖ • ParametricSurface.unitNormal f q := by
      rw [ParametricSurface.unitNormal_def, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]
    rw [← hperp, ← hnc]
    calc ParametricSurface.normalCross f q
        = (‖ParametricSurface.normalCross f q‖ * c * c) • ParametricSurface.unitNormal f q := by
            rw [mul_assoc, ← sq, hc2, mul_one]; exact hcross_eq
      _ = (‖ParametricSurface.normalCross f q‖ * c) • ν q := by rw [hν_eq, smul_smul]
      _ = inner ℝ (ParametricSurface.normalCross f q) (ν q) • ν q := by
            congr 1
            conv_rhs => rw [hcross_eq]
            rw [real_inner_smul_left]

/-- Smoothness of `signedAreaDensity f ν` on `U` for any smooth frontal `(f, ν)` on `U`. -/
theorem IsFrontalOn.contDiffOn_signedAreaDensity {f ν : ℝ² → ℝ³} {U : Set ℝ²}
    (hf : IsFrontalOn f ν U) : ContDiffOn ℝ ∞ (signedAreaDensity f ν) U := by
  have hopen := hf.isOpen
  have hfu : ContDiffOn ℝ ∞ (partialU f) U := hf.contDiffOn_front.partialU hopen (m := ∞) (by simp)
  have hfv : ContDiffOn ℝ ∞ (partialV f) U := hf.contDiffOn_front.partialV hopen (m := ∞) (by simp)
  have heq : signedAreaDensity f ν =
      fun q ↦ inner ℝ (cross3 (partialU f q) (partialV f q)) (ν q) :=
    funext fun _ ↦ tripleProduct3_eq_inner_cross3_left _ _ _
  rw [heq]
  exact (contDiff_cross3_prod.comp_contDiffOn (hfu.prodMk hfv)).inner ℝ hf.contDiffOn_normal

/-- Smoothness of `signedAreaDensity f ν` at `p ∈ U` for a smooth frontal `(f, ν)` on `U`. -/
theorem IsFrontalOn.contDiffAt_signedAreaDensity {f ν : ℝ² → ℝ³} {U : Set ℝ²}
    (hf : IsFrontalOn f ν U) {p : ℝ²} (hp : p ∈ U) :
    ContDiffAt ℝ ∞ (signedAreaDensity f ν) p :=
  hf.contDiffOn_signedAreaDensity.contDiffAt (hf.isOpen.mem_nhds hp)

/-- At a non-degenerate singular point `p ∈ U` of a smooth frontal `(f, ν)`, `fderiv ℝ f p ≠ 0`
(so `f` has rank `1` at `p`). -/
theorem IsFrontalOn.fderiv_front_ne_zero_of_isNonDegenerateSingularPoint {f ν : ℝ² → ℝ³}
    {U : Set ℝ²} (hf : IsFrontalOn f ν U) {p : ℝ²} (hp : p ∈ U)
    (hnd : IsNonDegenerateSingularPoint f ν p) : fderiv ℝ f p ≠ 0 := by
  intro hdf0
  have hpu : partialU f p = 0 := by simp [partialU_def, hdf0]
  have hpv : partialV f p = 0 := by simp [partialV_def, hdf0]
  have hnhds := hf.isOpen.mem_nhds hp
  have hf_at := hf.contDiffOn_front.contDiffAt hnhds
  have hν_at := hf.contDiffOn_normal.contDiffAt hnhds
  have hfu_d : DifferentiableAt ℝ (partialU f) p :=
    (hf_at.partialU (m := ∞) (by simp)).differentiableAt (by simp)
  have hfv_d : DifferentiableAt ℝ (partialV f) p :=
    (hf_at.partialV (m := ∞) (by simp)).differentiableAt (by simp)
  have hν_d : DifferentiableAt ℝ ν p := hν_at.differentiableAt (by simp)
  have hlam_u : partialU (signedAreaDensity f ν) p = 0 := by
    change partialU (fun q ↦ tripleProduct3 (partialU f q) (partialV f q) (ν q)) p = 0
    rw [partialU_tripleProduct3 hfu_d hfv_d hν_d, hpu, hpv]
    simp [tripleProduct3_eq_inner_cross3_left, cross3_zero_left, cross3_zero_right]
  have hlam_v : partialV (signedAreaDensity f ν) p = 0 := by
    change partialV (fun q ↦ tripleProduct3 (partialU f q) (partialV f q) (ν q)) p = 0
    rw [partialV_tripleProduct3 hfu_d hfv_d hν_d, hpu, hpv]
    simp [tripleProduct3_eq_inner_cross3_left, cross3_zero_left, cross3_zero_right]
  rcases (fderiv_ne_zero_iff_partialU_or_partialV (signedAreaDensity f ν) p).mp hnd.2 with hu | hv
  · exact hu hlam_u
  · exact hv hlam_v

/-- A smooth planar vector field `η : ℝ² → ℝ²` is an **extended null vector field** of a frontal
`(f, ν)` at `p` if `η` is $C^\infty$ at `p`, `η p ≠ 0`, and `fderiv ℝ f q (η q) = 0` at every
singular point `q` near `p` (where `signedAreaDensity f ν q = 0`). -/
def IsFrontNullFieldAt (f ν : ℝ² → ℝ³) (η : ℝ² → ℝ²) (p : ℝ²) : Prop :=
  ContDiffAt ℝ ∞ η p ∧ η p ≠ 0 ∧
    ∀ᶠ q in 𝓝 p, signedAreaDensity f ν q = 0 → fderiv ℝ f q (η q) = 0

/-- Definitional unfolding of `WaveFront.IsFrontNullFieldAt`. -/
@[simp, grind =] theorem isFrontNullFieldAt_def (f ν : ℝ² → ℝ³) (η : ℝ² → ℝ²) (p : ℝ²) :
    IsFrontNullFieldAt f ν η p ↔
      ContDiffAt ℝ ∞ η p ∧ η p ≠ 0 ∧
        ∀ᶠ q in 𝓝 p, signedAreaDensity f ν q = 0 → fderiv ℝ f q (η q) = 0 := Iff.rfl

/-- A non-degenerate singular point `p` of a frontal `(f, ν)` is **of the first kind** if there
exists an extended null vector field `η` at `p` such that `dirDeriv η (signedAreaDensity f ν) p ≠ 0`
(equivalently, `η(p)` is transverse to the singular curve `S(f)` at `p`). -/
def IsFirstKindNonDegenerateAt (f ν : ℝ² → ℝ³) (p : ℝ²) : Prop :=
  IsNonDegenerateSingularPoint f ν p ∧
    ∃ η : ℝ² → ℝ², IsFrontNullFieldAt f ν η p ∧ dirDeriv η (signedAreaDensity f ν) p ≠ 0

/-- Definitional unfolding of `WaveFront.IsFirstKindNonDegenerateAt`. -/
@[simp, grind =] theorem isFirstKindNonDegenerateAt_def (f ν : ℝ² → ℝ³) (p : ℝ²) :
    IsFirstKindNonDegenerateAt f ν p ↔
      IsNonDegenerateSingularPoint f ν p ∧
        ∃ η : ℝ² → ℝ², IsFrontNullFieldAt f ν η p ∧
          dirDeriv η (signedAreaDensity f ν) p ≠ 0 := Iff.rfl

/-- A non-degenerate singular point `p` of a frontal `(f, ν)` is **of the second kind** if every
extended null vector field `η` at `p` satisfies `dirDeriv η (signedAreaDensity f ν) p = 0`
(equivalently, the null direction `η(p)` is tangent to the singular curve `S(f)` at `p`). -/
def IsSecondKindNonDegenerateAt (f ν : ℝ² → ℝ³) (p : ℝ²) : Prop :=
  IsNonDegenerateSingularPoint f ν p ∧
    ∀ η : ℝ² → ℝ², IsFrontNullFieldAt f ν η p → dirDeriv η (signedAreaDensity f ν) p = 0

/-- Definitional unfolding of `WaveFront.IsSecondKindNonDegenerateAt`. -/
@[simp, grind =] theorem isSecondKindNonDegenerateAt_def (f ν : ℝ² → ℝ³) (p : ℝ²) :
    IsSecondKindNonDegenerateAt f ν p ↔
      IsNonDegenerateSingularPoint f ν p ∧
        ∀ η : ℝ² → ℝ², IsFrontNullFieldAt f ν η p →
          dirDeriv η (signedAreaDensity f ν) p = 0 := Iff.rfl

private theorem contDiffOn_toLp2 {U : Set ℝ²} {a b : ℝ² → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (fun q : ℝ² ↦ (toLp 2 ![a q, b q] : ℝ²)) U := by
  have heq : (fun q : ℝ² ↦ (toLp 2 ![a q, b q] : ℝ²)) =
      fun q ↦ a q • EuclideanSpace.single 0 (1 : ℝ) +
        b q • EuclideanSpace.single 1 (1 : ℝ) := by
    funext q; ext i; fin_cases i <;> simp
  rw [heq]; exact (ha.smul contDiffOn_const).add (hb.smul contDiffOn_const)

private theorem contDiffAt_toLp2 {p : ℝ²} {a b : ℝ² → ℝ}
    (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p) :
    ContDiffAt ℝ ∞ (fun q : ℝ² ↦ (toLp 2 ![a q, b q] : ℝ²)) p := by
  have heq : (fun q : ℝ² ↦ (toLp 2 ![a q, b q] : ℝ²)) =
      fun q ↦ a q • EuclideanSpace.single 0 (1 : ℝ) +
        b q • EuclideanSpace.single 1 (1 : ℝ) := by
    funext q; ext i; fin_cases i <;> simp
  rw [heq]; exact (ha.smul contDiffAt_const).add (hb.smul contDiffAt_const)

/-- Every non-degenerate singular point `p ∈ U` of a smooth frontal `(f, ν)` admits an explicit
extended null vector field `η` at `p` that is $C^\infty$ on the entire open domain `U`. -/
theorem IsFrontalOn.exists_contDiffOn_isFrontNullFieldAt {f ν : ℝ² → ℝ³} {U : Set ℝ²}
    (hf : IsFrontalOn f ν U) {p : ℝ²} (hp : p ∈ U) (hnd : IsNonDegenerateSingularPoint f ν p) :
    ∃ η : ℝ² → ℝ², ContDiffOn ℝ ∞ η U ∧ IsFrontNullFieldAt f ν η p := by
  have hdf := hf.fderiv_front_ne_zero_of_isNonDegenerateSingularPoint hp hnd
  have hne := (fderiv_ne_zero_iff_partialU_or_partialV f p).mp hdf
  have hnhds := hf.isOpen.mem_nhds hp
  have hfu_c : ContDiffOn ℝ ∞ (partialU f) U :=
    hf.contDiffOn_front.partialU hf.isOpen (m := ∞) (by simp)
  have hfv_c : ContDiffOn ℝ ∞ (partialV f) U :=
    hf.contDiffOn_front.partialV hf.isOpen (m := ∞) (by simp)
  let hvec_c := @contDiffOn_toLp2 U
  by_cases hpu : partialU f p = 0
  · have hpv : partialV f p ≠ 0 := hne.resolve_left (not_not.mpr hpu)
    let η : ℝ² → ℝ² := fun q ↦
      toLp 2 ![inner ℝ (partialV f q) (partialV f q), -inner ℝ (partialU f q) (partialV f q)]
    have hη_on : ContDiffOn ℝ ∞ η U := hvec_c (hfv_c.inner ℝ hfv_c) (hfu_c.inner ℝ hfv_c).neg
    refine ⟨η, hη_on, hη_on.contDiffAt hnhds, ?_, ?_⟩
    · intro h0
      have h00 : inner ℝ (partialV f p) (partialV f p) = 0 := by
        simpa [η] using congrArg (fun v : ℝ² ↦ v 0) h0
      exact hpv (inner_self_eq_zero.mp h00)
    · filter_upwards [hnhds] with q hq hlam0
      rw [fderiv_eq_partialU_add_partialV]
      have hη0 : η q 0 = inner ℝ (partialV f q) (partialV f q) := by simp [η]
      have hη1 : η q 1 = -inner ℝ (partialU f q) (partialV f q) := by simp [η]
      rw [hη0, hη1, neg_smul, ← sub_eq_add_neg, real_inner_comm (partialV f q) (partialU f q),
        ← cross3_triple_right, hf.cross3_partialU_partialV_eq hq, hlam0, zero_smul,
        cross3_zero_right]
  · let η : ℝ² → ℝ² := fun q ↦
      toLp 2 ![-inner ℝ (partialU f q) (partialV f q), inner ℝ (partialU f q) (partialU f q)]
    have hη_on : ContDiffOn ℝ ∞ η U := hvec_c (hfu_c.inner ℝ hfv_c).neg (hfu_c.inner ℝ hfu_c)
    refine ⟨η, hη_on, hη_on.contDiffAt hnhds, ?_, ?_⟩
    · intro h0
      have h01 : inner ℝ (partialU f p) (partialU f p) = 0 := by
        simpa [η] using congrArg (fun v : ℝ² ↦ v 1) h0
      exact hpu (inner_self_eq_zero.mp h01)
    · filter_upwards [hnhds] with q hq hlam0
      rw [fderiv_eq_partialU_add_partialV]
      have hη0 : η q 0 = -inner ℝ (partialU f q) (partialV f q) := by simp [η]
      have hη1 : η q 1 = inner ℝ (partialU f q) (partialU f q) := by simp [η]
      have hcr0 : cross3 (partialV f q) (partialU f q) = 0 := by
        rw [cross3_anticomm, hf.cross3_partialU_partialV_eq hq, hlam0, zero_smul, neg_zero]
      rw [hη0, hη1, add_comm, neg_smul, ← sub_eq_add_neg, ← cross3_triple_right, hcr0,
        cross3_zero_right]

/-- Every non-degenerate singular point `p ∈ U` of a smooth frontal `(f, ν)` admits an explicit
smooth extended null vector field `η` at `p`. -/
theorem IsFrontalOn.exists_isFrontNullFieldAt_of_isNonDegenerateSingularPoint {f ν : ℝ² → ℝ³}
    {U : Set ℝ²} (hf : IsFrontalOn f ν U) {p : ℝ²} (hp : p ∈ U)
    (hnd : IsNonDegenerateSingularPoint f ν p) :
    ∃ η : ℝ² → ℝ², IsFrontNullFieldAt f ν η p :=
  let ⟨η, _, hη⟩ := hf.exists_contDiffOn_isFrontNullFieldAt hp hnd
  ⟨η, hη⟩

/-- Any two extended null vector fields `η₁, η₂` of a frontal `(f, ν)` at a non-degenerate singular
point `p ∈ U` are nonzero scalar multiples of each other at `p`. -/
theorem IsFrontalOn.isFrontNullFieldAt_collinear {f ν : ℝ² → ℝ³} {U : Set ℝ²}
    (hf : IsFrontalOn f ν U) {p : ℝ²} (hp : p ∈ U)
    (hnd : IsNonDegenerateSingularPoint f ν p)
    {η₁ η₂ : ℝ² → ℝ²} (hη₁ : IsFrontNullFieldAt f ν η₁ p) (hη₂ : IsFrontNullFieldAt f ν η₂ p) :
    ∃ c : ℝ, c ≠ 0 ∧ η₂ p = c • η₁ p := by
  have hdf := hf.fderiv_front_ne_zero_of_isNonDegenerateSingularPoint hp hnd
  have hne := (fderiv_ne_zero_iff_partialU_or_partialV f p).mp hdf
  have hk1 : fderiv ℝ f p (η₁ p) = 0 := hη₁.2.2.self_of_nhds hnd.1
  have hk2 : fderiv ℝ f p (η₂ p) = 0 := hη₂.2.2.self_of_nhds hnd.1
  rw [fderiv_eq_partialU_add_partialV] at hk1 hk2
  by_cases hpu : partialU f p = 0
  · have hpv : partialV f p ≠ 0 := hne.resolve_left (not_not.mpr hpu)
    rw [hpu, smul_zero, zero_add] at hk1 hk2
    have h1_1 : η₁ p 1 = 0 := (smul_eq_zero.mp hk1).resolve_right hpv
    have h2_1 : η₂ p 1 = 0 := (smul_eq_zero.mp hk2).resolve_right hpv
    have h1_0 : η₁ p 0 ≠ 0 := fun hz ↦ hη₁.2.1 (by ext i; fin_cases i <;> assumption)
    have h2_0 : η₂ p 0 ≠ 0 := fun hz ↦ hη₂.2.1 (by ext i; fin_cases i <;> assumption)
    refine ⟨η₂ p 0 / η₁ p 0, div_ne_zero h2_0 h1_0, ?_⟩
    ext i; fin_cases i
    · simp [div_mul_cancel₀ _ h1_0]
    · simp [h1_1, h2_1]
  · have hdet_vec : (η₁ p 0 * η₂ p 1 - η₂ p 0 * η₁ p 1) • partialU f p = 0 := by
      calc (η₁ p 0 * η₂ p 1 - η₂ p 0 * η₁ p 1) • partialU f p
          = η₂ p 1 • (η₁ p 0 • partialU f p + η₁ p 1 • partialV f p) -
              η₁ p 1 • (η₂ p 0 • partialU f p + η₂ p 1 • partialV f p) := by module
        _ = 0 := by rw [hk1, hk2, smul_zero, smul_zero, sub_self]
    have hdet0 : η₁ p 0 * η₂ p 1 - η₂ p 0 * η₁ p 1 = 0 :=
      (smul_eq_zero.mp hdet_vec).resolve_right hpu
    by_cases h10 : η₁ p 0 = 0
    · have h11 : η₁ p 1 ≠ 0 := fun hz ↦ hη₁.2.1 (by ext i; fin_cases i <;> assumption)
      rw [h10, zero_mul, zero_sub, neg_eq_zero] at hdet0
      have h20 : η₂ p 0 = 0 := (mul_eq_zero.mp hdet0).resolve_right h11
      have h21 : η₂ p 1 ≠ 0 := fun hz ↦ hη₂.2.1 (by ext i; fin_cases i <;> assumption)
      refine ⟨η₂ p 1 / η₁ p 1, div_ne_zero h21 h11, ?_⟩
      ext i; fin_cases i
      · simp [h10, h20]
      · simp [div_mul_cancel₀ _ h11]
    · have h21_eq : η₂ p 1 = (η₂ p 0 / η₁ p 0) * η₁ p 1 := by
        field_simp [h10]; linarith
      have h20 : η₂ p 0 ≠ 0 := fun hz ↦ hη₂.2.1 (by
        ext i; fin_cases i
        · exact hz
        · simp [h21_eq, hz])
      refine ⟨η₂ p 0 / η₁ p 0, div_ne_zero h20 h10, ?_⟩
      ext i; fin_cases i
      · simp [div_mul_cancel₀ _ h10]
      · simp [h21_eq]

/-- Dichotomy: every non-degenerate singular point `p` of `(f, ν)` is either of the first kind or
of the second kind. -/
theorem isFirstKindNonDegenerateAt_or_isSecondKindNonDegenerateAt {f ν : ℝ² → ℝ³} {p : ℝ²}
    (hnd : IsNonDegenerateSingularPoint f ν p) :
    IsFirstKindNonDegenerateAt f ν p ∨ IsSecondKindNonDegenerateAt f ν p := by
  by_cases h1 : ∃ η, IsFrontNullFieldAt f ν η p ∧ dirDeriv η (signedAreaDensity f ν) p ≠ 0
  · exact Or.inl ⟨hnd, h1⟩
  · refine Or.inr ⟨hnd, fun η hη ↦ ?_⟩
    by_contra hne
    exact h1 ⟨η, hη, hne⟩

/-- First-kind and second-kind non-degenerate singular points are mutually exclusive. -/
theorem not_isFirstKind_and_isSecondKind (f ν : ℝ² → ℝ³) (p : ℝ²) :
    ¬ (IsFirstKindNonDegenerateAt f ν p ∧ IsSecondKindNonDegenerateAt f ν p) :=
  fun ⟨⟨_, η, hη, hne⟩, ⟨_, hall⟩⟩ ↦ hne (hall η hη)

/-- For any single extended null vector field `η` at `p ∈ U` of a frontal `(f, ν)` with
non-degenerate singular point `p`, `p` is of the first kind iff
`dirDeriv η (signedAreaDensity f ν) p ≠ 0`, and of the second kind iff
`dirDeriv η (signedAreaDensity f ν) p = 0`. -/
theorem IsFrontalOn.isFirstKindNonDegenerateAt_iff_of_nullField {f ν : ℝ² → ℝ³} {U : Set ℝ²}
    (hf : IsFrontalOn f ν U) {p : ℝ²} (hp : p ∈ U)
    (hnd : IsNonDegenerateSingularPoint f ν p) {η : ℝ² → ℝ²} (hη : IsFrontNullFieldAt f ν η p) :
    IsFirstKindNonDegenerateAt f ν p ↔ dirDeriv η (signedAreaDensity f ν) p ≠ 0 := by
  refine ⟨fun ⟨_, η', hη', hne⟩ ↦ ?_, fun hne ↦ ⟨hnd, η, hη, hne⟩⟩
  obtain ⟨c, hc0, hcol⟩ := hf.isFrontNullFieldAt_collinear hp hnd hη hη'
  rw [dirDeriv_def, hcol, map_smul, smul_eq_mul] at hne
  exact right_ne_zero_of_mul hne

/-- Single-null-field characterization of `IsSecondKindNonDegenerateAt`. -/
theorem IsFrontalOn.isSecondKindNonDegenerateAt_iff_of_nullField {f ν : ℝ² → ℝ³} {U : Set ℝ²}
    (hf : IsFrontalOn f ν U) {p : ℝ²} (hp : p ∈ U)
    (hnd : IsNonDegenerateSingularPoint f ν p) {η : ℝ² → ℝ²} (hη : IsFrontNullFieldAt f ν η p) :
    IsSecondKindNonDegenerateAt f ν p ↔ dirDeriv η (signedAreaDensity f ν) p = 0 := by
  refine ⟨fun ⟨_, hall⟩ ↦ hall η hη, fun h0 ↦ ⟨hnd, fun η' hη' ↦ ?_⟩⟩
  obtain ⟨c, _, hcol⟩ := hf.isFrontNullFieldAt_collinear hp hnd hη hη'
  rw [dirDeriv_def, hcol, map_smul, smul_eq_mul, ← dirDeriv_def, h0, mul_zero]

/-- Smooth Implicit Function Theorem for a regular level curve `Λ = 0` in `ℝ²` through `p`. -/
theorem exists_regular_levelCurve_of_fderiv_ne_zero {Λ : ℝ² → ℝ} {p : ℝ²}
    (hΛc : ContDiffAt ℝ ∞ Λ p) (hΛ0 : Λ p = 0) (hdΛ : fderiv ℝ Λ p ≠ 0) :
    ∃ γ : ℝ → ℝ², ContDiffAt ℝ ∞ γ 0 ∧ γ 0 = p ∧ deriv γ 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), Λ (γ t) = 0 := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hP0_u : partialU (⇑P0) p = 1 := by rw [partialU_def, P0.fderiv]; simp [P0]
  have hP0_v : partialV (⇑P0) p = 0 := by rw [partialV_def, P0.fderiv]; simp [P0]
  have hP1_u : partialU (⇑P1) p = 0 := by rw [partialU_def, P1.fderiv]; simp [P1]
  have hP1_v : partialV (⇑P1) p = 1 := by rw [partialV_def, P1.fderiv]; simp [P1]
  let hvec_c := @contDiffAt_toLp2 p
  have hne := (fderiv_ne_zero_iff_partialU_or_partialV Λ p).mp hdΛ
  by_cases hpv : partialV Λ p = 0
  · have hpu : partialU Λ p ≠ 0 := hne.resolve_right (not_not.mpr hpv)
    let Φ : ℝ² → ℝ² := fun q ↦ toLp 2 ![Λ q, q 1 - p 1]
    have hΦ_c : ContDiffAt ℝ ∞ Φ p := hvec_c hΛc (P1.contDiff.contDiffAt.sub contDiffAt_const)
    have hΦp : Φ p = 0 := by ext i; fin_cases i <;> simp [Φ, hΛ0]
    have hΦ_det : planarJacDet Φ p ≠ 0 := by
      have hΛd := hΛc.differentiableAt (by simp)
      have heq : Φ = fun q ↦ Λ q • EuclideanSpace.single 0 (1 : ℝ) +
          (P1 q - p 1) • EuclideanSpace.single 1 (1 : ℝ) := by
        funext q; ext i; fin_cases i <;> simp [Φ, P1]
      have hd1 : DifferentiableAt ℝ (fun q ↦ P1 q - p 1) p :=
        P1.differentiableAt.fun_sub (differentiableAt_const _)
      have hU : partialU Φ p = partialU Λ p • EuclideanSpace.single 0 (1 : ℝ) := by
        rw [heq, partialU_add (hΛd.fun_smul (differentiableAt_const _))
            (hd1.fun_smul (differentiableAt_const _)),
          partialU_smul hΛd (differentiableAt_const _),
          partialU_smul hd1 (differentiableAt_const _),
          partialU_const, partialU_const, smul_zero, smul_zero, add_zero, add_zero,
          partialU_sub P1.differentiableAt (differentiableAt_const _), partialU_const, sub_zero,
          hP1_u, zero_smul, add_zero]
      have hV : partialV Φ p = partialV Λ p • EuclideanSpace.single 0 (1 : ℝ) +
          (1 : ℝ) • EuclideanSpace.single 1 (1 : ℝ) := by
        rw [heq, partialV_add (hΛd.fun_smul (differentiableAt_const _))
            (hd1.fun_smul (differentiableAt_const _)),
          partialV_smul hΛd (differentiableAt_const _),
          partialV_smul hd1 (differentiableAt_const _),
          partialV_const, partialV_const, smul_zero, smul_zero, add_zero, add_zero,
          partialV_sub P1.differentiableAt (differentiableAt_const _), partialV_const, sub_zero,
          hP1_v]
      rw [planarJacDet_def, hU, hV]; simpa using hpu
    obtain ⟨φ, hφ_coe, hp_φ, _, hφs_c⟩ :=
      exists_openPartialHomeomorph_of_planarJacDet_ne_zero hΦ_c hΦ_det
    rw [hΦp] at hφs_c
    let ι₁ : ℝ → ℝ² := fun t ↦ t • EuclideanSpace.single 1 (1 : ℝ)
    have hι₁_c : ContDiff ℝ ∞ ι₁ := contDiff_id.smul contDiff_const
    have hι₁0 : ι₁ 0 = 0 := by simp [ι₁]
    let γ : ℝ → ℝ² := φ.symm ∘ ι₁
    have hγ_c : ContDiffAt ℝ ∞ γ 0 := (hι₁0.symm ▸ hφs_c).comp 0 hι₁_c.contDiffAt
    have hγ0 : γ 0 = p := by
      dsimp [γ]; rw [hι₁0, ← hΦp, ← congrFun hφ_coe p]; exact φ.left_inv hp_φ
    have h_ev : ∀ᶠ t in 𝓝 (0 : ℝ), Φ (γ t) = ι₁ t := by
      have htgt : (0 : ℝ²) ∈ φ.target := hΦp ▸ hφ_coe ▸ φ.map_source hp_φ
      filter_upwards [hι₁_c.continuous.continuousAt.tendsto.eventually
        (hι₁0.symm ▸ φ.open_target.mem_nhds htgt)] with t ht
      rw [← hφ_coe]; exact φ.right_inv ht
    have hγ1_ev : (fun t ↦ γ t 1) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ t + p 1 := by
      filter_upwards [h_ev] with t ht
      have h1 := congrArg (fun v : ℝ² ↦ v 1) ht
      simp [Φ, ι₁] at h1; linarith
    have hdγ_ne : deriv γ 0 ≠ 0 := by
      intro hd0
      have hd1 : deriv (P1 ∘ γ) 0 = 0 := by
        rw [fderiv_comp_deriv 0 P1.differentiableAt (hγ_c.differentiableAt (by simp)), hd0,
          map_zero]
      have hd2 : deriv (P1 ∘ γ) 0 = 1 := by
        have hev' : P1 ∘ γ =ᶠ[𝓝 (0 : ℝ)] fun t ↦ t + p 1 := hγ1_ev
        rw [hev'.deriv_eq]
        have hd_add : HasDerivAt (fun t : ℝ ↦ t + p 1) (1 + 0) 0 :=
          (hasDerivAt_id 0).add (hasDerivAt_const 0 (p 1))
        rw [hd_add.deriv]; ring
      linarith
    refine ⟨γ, hγ_c, hγ0, hdγ_ne, ?_⟩
    filter_upwards [h_ev] with t ht
    simpa [Φ, ι₁] using congrArg (fun v : ℝ² ↦ v 0) ht
  · let Φ : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0 - p 0, Λ q]
    have hΦ_c : ContDiffAt ℝ ∞ Φ p := hvec_c (P0.contDiff.contDiffAt.sub contDiffAt_const) hΛc
    have hΦp : Φ p = 0 := by ext i; fin_cases i <;> simp [Φ, hΛ0]
    have hΦ_det : planarJacDet Φ p ≠ 0 := by
      have hΛd := hΛc.differentiableAt (by simp)
      have heq : Φ = fun q ↦ (P0 q - p 0) • EuclideanSpace.single 0 (1 : ℝ) +
          Λ q • EuclideanSpace.single 1 (1 : ℝ) := by
        funext q; ext i; fin_cases i <;> simp [Φ, P0]
      have hd0 : DifferentiableAt ℝ (fun q ↦ P0 q - p 0) p :=
        P0.differentiableAt.fun_sub (differentiableAt_const _)
      have hU : partialU Φ p = (1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) +
          partialU Λ p • EuclideanSpace.single 1 (1 : ℝ) := by
        rw [heq, partialU_add (hd0.fun_smul (differentiableAt_const _))
            (hΛd.fun_smul (differentiableAt_const _)),
          partialU_smul hd0 (differentiableAt_const _),
          partialU_smul hΛd (differentiableAt_const _),
          partialU_const, partialU_const, smul_zero, smul_zero, add_zero, add_zero,
          partialU_sub P0.differentiableAt (differentiableAt_const _), partialU_const, sub_zero,
          hP0_u]
      have hV : partialV Φ p = partialV Λ p • EuclideanSpace.single 1 (1 : ℝ) := by
        rw [heq, partialV_add (hd0.fun_smul (differentiableAt_const _))
            (hΛd.fun_smul (differentiableAt_const _)),
          partialV_smul hd0 (differentiableAt_const _),
          partialV_smul hΛd (differentiableAt_const _),
          partialV_const, partialV_const, smul_zero, smul_zero, add_zero, add_zero,
          partialV_sub P0.differentiableAt (differentiableAt_const _), partialV_const, sub_zero,
          hP0_v, zero_smul, zero_add]
      rw [planarJacDet_def, hU, hV]; simpa using hpv
    obtain ⟨φ, hφ_coe, hp_φ, _, hφs_c⟩ :=
      exists_openPartialHomeomorph_of_planarJacDet_ne_zero hΦ_c hΦ_det
    rw [hΦp] at hφs_c
    let ι₀ : ℝ → ℝ² := fun t ↦ t • EuclideanSpace.single 0 (1 : ℝ)
    have hι₀_c : ContDiff ℝ ∞ ι₀ := contDiff_id.smul contDiff_const
    have hι₀0 : ι₀ 0 = 0 := by simp [ι₀]
    let γ : ℝ → ℝ² := φ.symm ∘ ι₀
    have hγ_c : ContDiffAt ℝ ∞ γ 0 := (hι₀0.symm ▸ hφs_c).comp 0 hι₀_c.contDiffAt
    have hγ0 : γ 0 = p := by
      dsimp [γ]; rw [hι₀0, ← hΦp, ← congrFun hφ_coe p]; exact φ.left_inv hp_φ
    have h_ev : ∀ᶠ t in 𝓝 (0 : ℝ), Φ (γ t) = ι₀ t := by
      have htgt : (0 : ℝ²) ∈ φ.target := hΦp ▸ hφ_coe ▸ φ.map_source hp_φ
      filter_upwards [hι₀_c.continuous.continuousAt.tendsto.eventually
        (hι₀0.symm ▸ φ.open_target.mem_nhds htgt)] with t ht
      rw [← hφ_coe]; exact φ.right_inv ht
    have hγ0_ev : (fun t ↦ γ t 0) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ t + p 0 := by
      filter_upwards [h_ev] with t ht
      have h0 := congrArg (fun v : ℝ² ↦ v 0) ht
      simp [Φ, ι₀] at h0; linarith
    have hdγ_ne : deriv γ 0 ≠ 0 := by
      intro hd0
      have hd1 : deriv (P0 ∘ γ) 0 = 0 := by
        rw [fderiv_comp_deriv 0 P0.differentiableAt (hγ_c.differentiableAt (by simp)), hd0,
          map_zero]
      have hd2 : deriv (P0 ∘ γ) 0 = 1 := by
        have hev' : P0 ∘ γ =ᶠ[𝓝 (0 : ℝ)] fun t ↦ t + p 0 := hγ0_ev
        rw [hev'.deriv_eq]
        have hd_add : HasDerivAt (fun t : ℝ ↦ t + p 0) (1 + 0) 0 :=
          (hasDerivAt_id 0).add (hasDerivAt_const 0 (p 0))
        rw [hd_add.deriv]; ring
      linarith
    refine ⟨γ, hγ_c, hγ0, hdγ_ne, ?_⟩
    filter_upwards [h_ev] with t ht
    simpa [Φ, ι₀] using congrArg (fun v : ℝ² ↦ v 1) ht

/-- Smooth Implicit Function Theorem on an open domain `U`: for `ContDiffOn ℝ ∞ Λ U` with `p ∈ U`,
`Λ p = 0`, and `fderiv ℝ Λ p ≠ 0`, there exist `δ > 0` and `γ : ℝ → ℝ²` that is $C^\infty$ on
`Metric.ball 0 δ` with `γ 0 = p`, `deriv γ 0 ≠ 0`, and `γ t ∈ U ∧ Λ (γ t) = 0` on
`Metric.ball 0 δ`. -/
theorem exists_regular_levelCurve_contDiffOn {Λ : ℝ² → ℝ} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hΛ : ContDiffOn ℝ ∞ Λ U) (hΛ0 : Λ p = 0)
    (hdΛ : fderiv ℝ Λ p ≠ 0) :
    ∃ (γ : ℝ → ℝ²) (δ : ℝ),
      0 < δ ∧ ContDiffOn ℝ ∞ γ (Metric.ball 0 δ) ∧ γ 0 = p ∧ deriv γ 0 ≠ 0 ∧
      ∀ t ∈ Metric.ball (0 : ℝ) δ, γ t ∈ U ∧ Λ (γ t) = 0 := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hP0_u : partialU (⇑P0) p = 1 := by rw [partialU_def, P0.fderiv]; simp [P0]
  have hP0_v : partialV (⇑P0) p = 0 := by rw [partialV_def, P0.fderiv]; simp [P0]
  have hP1_u : partialU (⇑P1) p = 0 := by rw [partialU_def, P1.fderiv]; simp [P1]
  have hP1_v : partialV (⇑P1) p = 1 := by rw [partialV_def, P1.fderiv]; simp [P1]
  have hΛc : ContDiffAt ℝ ∞ Λ p := hΛ.contDiffAt (hU.mem_nhds hp)
  let hvec_on := @contDiffOn_toLp2 U
  have hne := (fderiv_ne_zero_iff_partialU_or_partialV Λ p).mp hdΛ
  by_cases hpv : partialV Λ p = 0
  · have hpu : partialU Λ p ≠ 0 := hne.resolve_right (not_not.mpr hpv)
    let Φ : ℝ² → ℝ² := fun q ↦ toLp 2 ![Λ q, q 1 - p 1]
    have hΦ_on : ContDiffOn ℝ ∞ Φ U := hvec_on hΛ (P1.contDiff.contDiffOn.sub contDiffOn_const)
    have hΦp : Φ p = 0 := by ext i; fin_cases i <;> simp [Φ, hΛ0]
    have hΦ_det : planarJacDet Φ p ≠ 0 := by
      have hΛd := hΛc.differentiableAt (by simp)
      have heq : Φ = fun q ↦ Λ q • EuclideanSpace.single 0 (1 : ℝ) +
          (P1 q - p 1) • EuclideanSpace.single 1 (1 : ℝ) := by
        funext q; ext i; fin_cases i <;> simp [Φ, P1]
      have hd1 : DifferentiableAt ℝ (fun q ↦ P1 q - p 1) p :=
        P1.differentiableAt.fun_sub (differentiableAt_const _)
      have hU_eq : partialU Φ p = partialU Λ p • EuclideanSpace.single 0 (1 : ℝ) := by
        rw [heq, partialU_add (hΛd.fun_smul (differentiableAt_const _))
            (hd1.fun_smul (differentiableAt_const _)),
          partialU_smul hΛd (differentiableAt_const _),
          partialU_smul hd1 (differentiableAt_const _),
          partialU_const, partialU_const, smul_zero, smul_zero, add_zero, add_zero,
          partialU_sub P1.differentiableAt (differentiableAt_const _), partialU_const, sub_zero,
          hP1_u, zero_smul, add_zero]
      have hV_eq : partialV Φ p = partialV Λ p • EuclideanSpace.single 0 (1 : ℝ) +
          (1 : ℝ) • EuclideanSpace.single 1 (1 : ℝ) := by
        rw [heq, partialV_add (hΛd.fun_smul (differentiableAt_const _))
            (hd1.fun_smul (differentiableAt_const _)),
          partialV_smul hΛd (differentiableAt_const _),
          partialV_smul hd1 (differentiableAt_const _),
          partialV_const, partialV_const, smul_zero, smul_zero, add_zero, add_zero,
          partialV_sub P1.differentiableAt (differentiableAt_const _), partialV_const, sub_zero,
          hP1_v]
      rw [planarJacDet_def, hU_eq, hV_eq]; simpa using hpu
    obtain ⟨φ, δ, hδ_pos, hφ_coe, hp_φ, htgt_sub, hmaps_s, hφs_on⟩ :=
      exists_openPartialHomeomorph_contDiffOn hU hp hΦ_on hΦ_det
    rw [hΦp] at htgt_sub hmaps_s hφs_on
    let ι₁ : ℝ → ℝ² := fun t ↦ t • EuclideanSpace.single 1 (1 : ℝ)
    have hι₁_c : ContDiff ℝ ∞ ι₁ := contDiff_id.smul contDiff_const
    have hnorm1 : ‖(EuclideanSpace.single 1 (1 : ℝ) : ℝ²)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]; simp
    have hι₁_maps : MapsTo ι₁ (Metric.ball (0 : ℝ) δ) (Metric.ball (0 : ℝ²) δ) := by
      intro t ht
      rw [Metric.mem_ball, dist_zero_right] at ht ⊢
      simpa [ι₁, norm_smul, hnorm1] using ht
    let γ : ℝ → ℝ² := φ.symm ∘ ι₁
    have hγ_on : ContDiffOn ℝ ∞ γ (Metric.ball 0 δ) := hφs_on.comp hι₁_c.contDiffOn hι₁_maps
    have hγ_c : ContDiffAt ℝ ∞ γ 0 :=
      hγ_on.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
    have hγ0 : γ 0 = p := by
      dsimp [γ, ι₁]; rw [zero_smul, ← hΦp, ← congrFun hφ_coe p]; exact φ.left_inv hp_φ
    have h_ball : ∀ t ∈ Metric.ball (0 : ℝ) δ, Φ (γ t) = ι₁ t := by
      intro t ht
      rw [← hφ_coe]; exact φ.right_inv (htgt_sub (hι₁_maps ht))
    have hγ1_ev : (fun t ↦ γ t 1) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ t + p 1 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)] with t ht
      have h1 := congrArg (fun v : ℝ² ↦ v 1) (h_ball t ht)
      simp [Φ, ι₁] at h1; linarith
    have hdγ_ne : deriv γ 0 ≠ 0 := by
      intro hd0
      have hd1 : deriv (P1 ∘ γ) 0 = 0 := by
        rw [fderiv_comp_deriv 0 P1.differentiableAt (hγ_c.differentiableAt (by simp)), hd0,
          map_zero]
      have hd2 : deriv (P1 ∘ γ) 0 = 1 := by
        have hev' : P1 ∘ γ =ᶠ[𝓝 (0 : ℝ)] fun t ↦ t + p 1 := hγ1_ev
        rw [hev'.deriv_eq]
        have hd_add : HasDerivAt (fun t : ℝ ↦ t + p 1) (1 + 0) 0 :=
          (hasDerivAt_id 0).add (hasDerivAt_const 0 (p 1))
        rw [hd_add.deriv]; ring
      linarith
    refine ⟨γ, δ, hδ_pos, hγ_on, hγ0, hdγ_ne, fun t ht ↦ ⟨(hmaps_s (hι₁_maps ht)).2, ?_⟩⟩
    simpa [Φ, ι₁] using congrArg (fun v : ℝ² ↦ v 0) (h_ball t ht)
  · let Φ : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0 - p 0, Λ q]
    have hΦ_on : ContDiffOn ℝ ∞ Φ U := hvec_on (P0.contDiff.contDiffOn.sub contDiffOn_const) hΛ
    have hΦp : Φ p = 0 := by ext i; fin_cases i <;> simp [Φ, hΛ0]
    have hΦ_det : planarJacDet Φ p ≠ 0 := by
      have hΛd := hΛc.differentiableAt (by simp)
      have heq : Φ = fun q ↦ (P0 q - p 0) • EuclideanSpace.single 0 (1 : ℝ) +
          Λ q • EuclideanSpace.single 1 (1 : ℝ) := by
        funext q; ext i; fin_cases i <;> simp [Φ, P0]
      have hd0 : DifferentiableAt ℝ (fun q ↦ P0 q - p 0) p :=
        P0.differentiableAt.fun_sub (differentiableAt_const _)
      have hU_eq : partialU Φ p = (1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) +
          partialU Λ p • EuclideanSpace.single 1 (1 : ℝ) := by
        rw [heq, partialU_add (hd0.fun_smul (differentiableAt_const _))
            (hΛd.fun_smul (differentiableAt_const _)),
          partialU_smul hd0 (differentiableAt_const _),
          partialU_smul hΛd (differentiableAt_const _),
          partialU_const, partialU_const, smul_zero, smul_zero, add_zero, add_zero,
          partialU_sub P0.differentiableAt (differentiableAt_const _), partialU_const, sub_zero,
          hP0_u]
      have hV_eq : partialV Φ p = partialV Λ p • EuclideanSpace.single 1 (1 : ℝ) := by
        rw [heq, partialV_add (hd0.fun_smul (differentiableAt_const _))
            (hΛd.fun_smul (differentiableAt_const _)),
          partialV_smul hd0 (differentiableAt_const _),
          partialV_smul hΛd (differentiableAt_const _),
          partialV_const, partialV_const, smul_zero, smul_zero, add_zero, add_zero,
          partialV_sub P0.differentiableAt (differentiableAt_const _), partialV_const, sub_zero,
          hP0_v, zero_smul, zero_add]
      rw [planarJacDet_def, hU_eq, hV_eq]; simpa using hpv
    obtain ⟨φ, δ, hδ_pos, hφ_coe, hp_φ, htgt_sub, hmaps_s, hφs_on⟩ :=
      exists_openPartialHomeomorph_contDiffOn hU hp hΦ_on hΦ_det
    rw [hΦp] at htgt_sub hmaps_s hφs_on
    let ι₀ : ℝ → ℝ² := fun t ↦ t • EuclideanSpace.single 0 (1 : ℝ)
    have hι₀_c : ContDiff ℝ ∞ ι₀ := contDiff_id.smul contDiff_const
    have hnorm0 : ‖(EuclideanSpace.single 0 (1 : ℝ) : ℝ²)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]; simp
    have hι₀_maps : MapsTo ι₀ (Metric.ball (0 : ℝ) δ) (Metric.ball (0 : ℝ²) δ) := by
      intro t ht
      rw [Metric.mem_ball, dist_zero_right] at ht ⊢
      simpa [ι₀, norm_smul, hnorm0] using ht
    let γ : ℝ → ℝ² := φ.symm ∘ ι₀
    have hγ_on : ContDiffOn ℝ ∞ γ (Metric.ball 0 δ) := hφs_on.comp hι₀_c.contDiffOn hι₀_maps
    have hγ_c : ContDiffAt ℝ ∞ γ 0 :=
      hγ_on.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
    have hγ0 : γ 0 = p := by
      dsimp [γ, ι₀]; rw [zero_smul, ← hΦp, ← congrFun hφ_coe p]; exact φ.left_inv hp_φ
    have h_ball : ∀ t ∈ Metric.ball (0 : ℝ) δ, Φ (γ t) = ι₀ t := by
      intro t ht
      rw [← hφ_coe]; exact φ.right_inv (htgt_sub (hι₀_maps ht))
    have hγ0_ev : (fun t ↦ γ t 0) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ t + p 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)] with t ht
      have h0 := congrArg (fun v : ℝ² ↦ v 0) (h_ball t ht)
      simp [Φ, ι₀] at h0; linarith
    have hdγ_ne : deriv γ 0 ≠ 0 := by
      intro hd0
      have hd1 : deriv (P0 ∘ γ) 0 = 0 := by
        rw [fderiv_comp_deriv 0 P0.differentiableAt (hγ_c.differentiableAt (by simp)), hd0,
          map_zero]
      have hd2 : deriv (P0 ∘ γ) 0 = 1 := by
        have hev' : P0 ∘ γ =ᶠ[𝓝 (0 : ℝ)] fun t ↦ t + p 0 := hγ0_ev
        rw [hev'.deriv_eq]
        have hd_add : HasDerivAt (fun t : ℝ ↦ t + p 0) (1 + 0) 0 :=
          (hasDerivAt_id 0).add (hasDerivAt_const 0 (p 0))
        rw [hd_add.deriv]; ring
      linarith
    refine ⟨γ, δ, hδ_pos, hγ_on, hγ0, hdγ_ne, fun t ht ↦ ⟨(hmaps_s (hι₀_maps ht)).2, ?_⟩⟩
    simpa [Φ, ι₀] using congrArg (fun v : ℝ² ↦ v 1) (h_ball t ht)

/-- **Singular-curve determinant characterization of first-kind non-degenerate singular points**:
for any regular $C^\infty$ parametrization `γ` of the singular curve `S(f)` through `p` (`γ 0 = p`,
`deriv γ 0 ≠ 0`, `signedAreaDensity f ν (γ t) = 0` near `0`) and any extended null vector field `η`
at `p`, `p` is of the first kind iff `deriv γ 0 0 * η p 1 - deriv γ 0 1 * η p 0 ≠ 0`. -/
theorem IsFrontalOn.isFirstKindNonDegenerateAt_iff_det_singularCurve {f ν : ℝ² → ℝ³}
    {U : Set ℝ²} (hf : IsFrontalOn f ν U) {p : ℝ²} (hp : p ∈ U)
    (hnd : IsNonDegenerateSingularPoint f ν p) {η : ℝ² → ℝ²} (hη : IsFrontNullFieldAt f ν η p)
    {γ : ℝ → ℝ²} (hγc : ContDiffAt ℝ ∞ γ 0) (hγ0 : γ 0 = p) (hdγ : deriv γ 0 ≠ 0)
    (hγ_sing : ∀ᶠ t in 𝓝 (0 : ℝ), signedAreaDensity f ν (γ t) = 0) :
    IsFirstKindNonDegenerateAt f ν p ↔
      deriv γ 0 0 * η p 1 - deriv γ 0 1 * η p 0 ≠ 0 := by
  rw [hf.isFirstKindNonDegenerateAt_iff_of_nullField hp hnd hη]
  set Λ := signedAreaDensity f ν
  have hΛd : DifferentiableAt ℝ Λ p :=
    (hf.contDiffAt_signedAreaDensity hp).differentiableAt (by simp)
  have hγd : DifferentiableAt ℝ γ 0 := hγc.differentiableAt (by simp)
  have hcomp0 : deriv (Λ ∘ γ) 0 = 0 := by
    have hev : Λ ∘ γ =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := hγ_sing
    rw [hev.deriv_eq]; simp
  rw [fderiv_comp_deriv 0 (hγ0.symm ▸ hΛd) hγd, hγ0, fderiv_eq_partialU_add_partialV,
    smul_eq_mul, smul_eq_mul] at hcomp0
  have hdir : dirDeriv η Λ p = η p 0 * partialU Λ p + η p 1 * partialV Λ p := by
    rw [dirDeriv_def, fderiv_eq_partialU_add_partialV, smul_eq_mul, smul_eq_mul]
  have hne := (fderiv_ne_zero_iff_partialU_or_partialV Λ p).mp hnd.2
  rw [hdir]
  by_cases hpu : partialU Λ p = 0
  · have hpv : partialV Λ p ≠ 0 := hne.resolve_left (not_not.mpr hpu)
    rw [hpu, mul_zero, zero_add] at hcomp0 ⊢
    have hγ0_1 : deriv γ 0 1 = 0 := (mul_eq_zero.mp hcomp0).resolve_right hpv
    have hγ0_0 : deriv γ 0 0 ≠ 0 := fun hz ↦ hdγ (by ext i; fin_cases i <;> assumption)
    rw [hγ0_1, zero_mul, sub_zero]
    exact ⟨fun h ↦ mul_ne_zero hγ0_0 (left_ne_zero_of_mul h),
      fun h ↦ mul_ne_zero (right_ne_zero_of_mul h) hpv⟩
  · have heq : deriv γ 0 0 = -(deriv γ 0 1 * partialV Λ p) / partialU Λ p := by
      field_simp [hpu]; linarith
    have hγ0_1 : deriv γ 0 1 ≠ 0 := fun hz ↦ hdγ (by
      ext i; fin_cases i
      · simp [heq, hz]
      · exact hz)
    have hrel : deriv γ 0 0 * η p 1 - deriv γ 0 1 * η p 0 =
        -(deriv γ 0 1 / partialU Λ p) * (η p 0 * partialU Λ p + η p 1 * partialV Λ p) := by
      rw [heq]; field_simp [hpu]; ring
    rw [hrel]
    have hc_ne : -(deriv γ 0 1 / partialU Λ p) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hγ0_1 hpu)
    exact ⟨fun h ↦ mul_ne_zero hc_ne h, fun h ↦ right_ne_zero_of_mul h⟩

/-- **Singular-curve determinant characterization of second-kind non-degenerate singular points**:
`p` is of the second kind iff `deriv γ 0 0 * η p 1 - deriv γ 0 1 * η p 0 = 0`. -/
theorem IsFrontalOn.isSecondKindNonDegenerateAt_iff_det_singularCurve {f ν : ℝ² → ℝ³}
    {U : Set ℝ²} (hf : IsFrontalOn f ν U) {p : ℝ²} (hp : p ∈ U)
    (hnd : IsNonDegenerateSingularPoint f ν p) {η : ℝ² → ℝ²} (hη : IsFrontNullFieldAt f ν η p)
    {γ : ℝ → ℝ²} (hγc : ContDiffAt ℝ ∞ γ 0) (hγ0 : γ 0 = p) (hdγ : deriv γ 0 ≠ 0)
    (hγ_sing : ∀ᶠ t in 𝓝 (0 : ℝ), signedAreaDensity f ν (γ t) = 0) :
    IsSecondKindNonDegenerateAt f ν p ↔
      deriv γ 0 0 * η p 1 - deriv γ 0 1 * η p 0 = 0 := by
  rw [hf.isSecondKindNonDegenerateAt_iff_of_nullField hp hnd hη]
  exact not_iff_not.mp ((hf.isFirstKindNonDegenerateAt_iff_of_nullField hp hnd hη).symm.trans
    (hf.isFirstKindNonDegenerateAt_iff_det_singularCurve hp hnd hη hγc hγ0 hdγ hγ_sing))

/-! ### 2. Diffeomorphism pullbacks and standard Lean axioms necessity of front singularity criteria
-/

/-- Cofactor action of a continuous linear map `B : ℝ³ →L[ℝ] ℝ³` on normal/bivector vectors:
`cross3 (B x) (B y) = cross3Map B (cross3 x y)`. -/
def cross3Map (B : ℝ³ →L[ℝ] ℝ³) (n : ℝ³) : ℝ³ :=
  n 0 • cross3 (B (EuclideanSpace.single 1 1)) (B (EuclideanSpace.single 2 1)) +
  n 1 • cross3 (B (EuclideanSpace.single 2 1)) (B (EuclideanSpace.single 0 1)) +
  n 2 • cross3 (B (EuclideanSpace.single 0 1)) (B (EuclideanSpace.single 1 1))

/-- Exact polynomial factorization `cross3 (B x) (B y) = cross3Map B (cross3 x y)`. -/
theorem cross3_apply_eq_cross3Map (B : ℝ³ →L[ℝ] ℝ³) (x y : ℝ³) :
    cross3 (B x) (B y) = cross3Map B (cross3 x y) := by
  have hx : x = x 0 • EuclideanSpace.single 0 (1 : ℝ) +
      x 1 • EuclideanSpace.single 1 (1 : ℝ) + x 2 • EuclideanSpace.single 2 (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  have hy : y = y 0 • EuclideanSpace.single 0 (1 : ℝ) +
      y 1 • EuclideanSpace.single 1 (1 : ℝ) + y 2 • EuclideanSpace.single 2 (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  have hBx : B x = x 0 • B (EuclideanSpace.single 0 1) +
      x 1 • B (EuclideanSpace.single 1 1) + x 2 • B (EuclideanSpace.single 2 1) := by
    conv_lhs => rw [hx]
    simp [map_add, map_smul]
  have hBy : B y = y 0 • B (EuclideanSpace.single 0 1) +
      y 1 • B (EuclideanSpace.single 1 1) + y 2 • B (EuclideanSpace.single 2 1) := by
    conv_lhs => rw [hy]
    simp [map_add, map_smul]
  rw [hBx, hBy, cross3Map]
  ext i
  fin_cases i <;>
    simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two] <;>
    ring

/-- `cross3Map` respects scalar multiplication. -/
theorem cross3Map_smul (B : ℝ³ →L[ℝ] ℝ³) (c : ℝ) (n : ℝ³) :
    cross3Map B (c • n) = c • cross3Map B n := by
  simp only [cross3Map, PiLp.smul_apply, smul_eq_mul, mul_smul, smul_add]

/-- If `A ∘SL B = id` on `ℝ³`, then `cross3Map A (cross3Map B n) = n` for all `n : ℝ³`. -/
theorem cross3Map_comp_inv {A B : ℝ³ →L[ℝ] ℝ³}
    (hinv : A.comp B = ContinuousLinearMap.id ℝ ℝ³) (n : ℝ³) :
    cross3Map A (cross3Map B n) = n := by
  have hAB : ∀ v : ℝ³, A (B v) = v := fun v ↦ by
    simpa using DFunLike.congr_fun hinv v
  have hadd (u v : ℝ³) : cross3Map A (u + v) = cross3Map A u + cross3Map A v := by
    simp only [cross3Map, PiLp.add_apply, add_smul]; abel
  conv_lhs =>
    arg 2
    rw [cross3Map]
  rw [hadd, hadd, cross3Map_smul, cross3Map_smul, cross3Map_smul,
    ← cross3_apply_eq_cross3Map, ← cross3_apply_eq_cross3Map, ← cross3_apply_eq_cross3Map,
    hAB, hAB, hAB]
  ext i
  fin_cases i <;> simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two]

/-- Transformation rule for `cross3 (partialU (f ∘ ψ) q) (partialV (f ∘ ψ) q)` under a
differentiable planar map `ψ : ℝ² → ℝ²`. -/
theorem cross3_partialU_partialV_comp {f : ℝ² → ℝ³} {ψ : ℝ² → ℝ²} {q : ℝ²}
    (hf : DifferentiableAt ℝ f (ψ q)) (hψ : DifferentiableAt ℝ ψ q) :
    cross3 (partialU (f ∘ ψ) q) (partialV (f ∘ ψ) q) =
      planarJacDet ψ q • cross3 (partialU f (ψ q)) (partialV f (ψ q)) := by
  have hU : partialU (f ∘ ψ) q =
      partialU ψ q 0 • partialU f (ψ q) + partialU ψ q 1 • partialV f (ψ q) := by
    rw [partialU_def, fderiv_comp q hf hψ, ContinuousLinearMap.comp_apply, ← partialU_def,
      fderiv_eq_partialU_add_partialV]
  have hV : partialV (f ∘ ψ) q =
      partialV ψ q 0 • partialU f (ψ q) + partialV ψ q 1 • partialV f (ψ q) := by
    rw [partialV_def, fderiv_comp q hf hψ, ContinuousLinearMap.comp_apply, ← partialV_def,
      fderiv_eq_partialU_add_partialV]
  rw [hU, hV, planarJacDet_def]
  ext i
  fin_cases i <;>
    simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two] <;>
    ring

/-- Transformation law for `signedAreaDensity` under a differentiable planar map `ψ : ℝ² → ℝ²`:
`signedAreaDensity (f ∘ ψ) (ν ∘ ψ) q = planarJacDet ψ q * signedAreaDensity f ν (ψ q)`. -/
theorem signedAreaDensity_comp {f ν : ℝ² → ℝ³} {ψ : ℝ² → ℝ²} {q : ℝ²}
    (hf : DifferentiableAt ℝ f (ψ q)) (hψ : DifferentiableAt ℝ ψ q) :
    signedAreaDensity (f ∘ ψ) (ν ∘ ψ) q = planarJacDet ψ q * signedAreaDensity f ν (ψ q) := by
  rw [signedAreaDensity_def, tripleProduct3_eq_inner_cross3_left,
    cross3_partialU_partialV_comp hf hψ, real_inner_smul_left, Function.comp_apply,
    ← tripleProduct3_eq_inner_cross3_left, ← signedAreaDensity_def]

/-- Pulling back a smooth frontal `(f, ν)` on `W` along a smooth map `ψ : ℝ² → ℝ²` mapping an open
set `U` into `W` yields a smooth frontal `(f ∘ ψ, ν ∘ ψ)` on `U`. -/
theorem IsFrontalOn.comp_smooth {f ν : ℝ² → ℝ³} {W U : Set ℝ²} (hf : IsFrontalOn f ν W)
    {ψ : ℝ² → ℝ²} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U) (hmaps : MapsTo ψ U W) :
    IsFrontalOn (f ∘ ψ) (ν ∘ ψ) U := by
  refine ⟨hU, hf.contDiffOn_front.comp hψ hmaps, hf.contDiffOn_normal.comp hψ hmaps,
    fun q hq ↦ ⟨hf.norm_normal_eq_one (hmaps hq), ?_, ?_⟩⟩
  · have hfd : DifferentiableAt ℝ f (ψ q) :=
      (hf.contDiffOn_front.contDiffAt (hf.isOpen.mem_nhds (hmaps hq))).differentiableAt (by simp)
    have hψd : DifferentiableAt ℝ ψ q := (hψ.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
    rw [partialU_def, fderiv_comp q hfd hψd, ContinuousLinearMap.comp_apply, Function.comp_apply,
      fderiv_eq_partialU_add_partialV, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hf.inner_partialU_normal (hmaps hq), hf.inner_partialV_normal (hmaps hq)]
    simp
  · have hfd : DifferentiableAt ℝ f (ψ q) :=
      (hf.contDiffOn_front.contDiffAt (hf.isOpen.mem_nhds (hmaps hq))).differentiableAt (by simp)
    have hψd : DifferentiableAt ℝ ψ q := (hψ.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
    rw [partialV_def, fderiv_comp q hfd hψd, ContinuousLinearMap.comp_apply, Function.comp_apply,
      fderiv_eq_partialU_add_partialV, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hf.inner_partialU_normal (hmaps hq), hf.inner_partialV_normal (hmaps hq)]
    simp

/-- Pulling back a wave front `(f, ν)` on `W` along a local diffeomorphism `ψ` on an open set `U`
(`MapsTo ψ U W` and `planarJacDet ψ q ≠ 0` on `U`) yields a wave front `(f ∘ ψ, ν ∘ ψ)` on `U`. -/
theorem IsFrontOn.comp_diffeo {f ν : ℝ² → ℝ³} {W U : Set ℝ²} (hf : IsFrontOn f ν W)
    {ψ : ℝ² → ℝ²} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U) (hmaps : MapsTo ψ U W)
    (hdet : ∀ q ∈ U, planarJacDet ψ q ≠ 0) :
    IsFrontOn (f ∘ ψ) (ν ∘ ψ) U := by
  refine ⟨hf.isFrontalOn.comp_smooth hU hψ hmaps, fun q hq w hfw hνw ↦ ?_⟩
  have hfd : DifferentiableAt ℝ f (ψ q) :=
    (hf.isFrontalOn.contDiffOn_front.contDiffAt
      (hf.isFrontalOn.isOpen.mem_nhds (hmaps hq))).differentiableAt (by simp)
  have hνd : DifferentiableAt ℝ ν (ψ q) :=
    (hf.isFrontalOn.contDiffOn_normal.contDiffAt
      (hf.isFrontalOn.isOpen.mem_nhds (hmaps hq))).differentiableAt (by simp)
  have hψd : DifferentiableAt ℝ ψ q := (hψ.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  rw [fderiv_comp q hfd hψd, ContinuousLinearMap.comp_apply] at hfw
  rw [fderiv_comp q hνd hψd, ContinuousLinearMap.comp_apply] at hνw
  have hker : fderiv ℝ ψ q w = 0 := hf.legendrian_immersion (hmaps hq) hfw hνw
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hdet_mat : (LinearMap.toMatrix b b (fderiv ℝ ψ q : ℝ² →ₗ[ℝ] ℝ²)).det ≠ 0 := by
    rw [← planarJacDet_eq_det_toMatrix]; exact hdet q hq
  have hmv : (LinearMap.toMatrix b b (fderiv ℝ ψ q : ℝ² →ₗ[ℝ] ℝ²)).mulVec (b.repr w) = 0 := by
    rw [LinearMap.toMatrix_mulVec_repr]; change ⇑(b.repr (fderiv ℝ ψ q w)) = 0; simp [hker]
  have hrepr : ⇑(b.repr w) = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_mat hmv
  have hrepr' : b.repr w = 0 := Finsupp.ext fun i ↦ congrFun hrepr i
  exact b.repr.injective (by simpa using hrepr')

/-- General factorization of `signedAreaDensity` and pullback of the canonical vertical null field
under `IsSurfaceAEquivAt f g p 0` when `cross3 (partialU g r) (partialV g r) = lam_g r • N_g r`. -/
private theorem IsFrontalOn.pullback_model_normal {f ν g N_g : ℝ² → ℝ³} {lam_g : ℝ² → ℝ}
    {U : Set ℝ²} (hf : IsFrontalOn f ν U) {p : ℝ²} (hp : p ∈ U)
    (haeq : IsSurfaceAEquivAt f g p 0) (hgc : ContDiff ℝ ∞ g) (hNc : ContDiff ℝ ∞ N_g)
    (hN0 : N_g 0 ≠ 0)
    (hcr : ∀ r : ℝ², cross3 (partialU g r) (partialV g r) = lam_g r • N_g r)
    (hgn : ∀ r : ℝ², lam_g r = 0 → partialV g r = 0)
    (hray : ∃ c : ℝ → ℝ², ContinuousAt c 0 ∧ c 0 = 0 ∧ ∀ᶠ t in 𝓝[≠] (0 : ℝ), lam_g (c t) ≠ 0) :
    ∃ (θ : OpenPartialHomeomorph ℝ² ℝ²) (μ : ℝ² → ℝ),
      p ∈ θ.source ∧ θ p = 0 ∧ ContDiffAt ℝ ∞ θ p ∧ ContDiffAt ℝ ∞ θ.symm 0 ∧
      ContDiffAt ℝ ∞ μ p ∧ μ p ≠ 0 ∧
      (signedAreaDensity f ν =ᶠ[𝓝 p] fun q ↦ μ q * lam_g (θ q)) ∧
      IsFrontNullFieldAt f ν
        (fun q ↦ fderiv ℝ θ.symm (θ q) (EuclideanSpace.single 1 1)) p := by
  obtain ⟨θ, Θ, hp_θ, hθp, hθ, hθs, hfp_Θ, hΘfp, hΘ, hΘs, heq⟩ := haeq
  have hfeq : f =ᶠ[𝓝 p] fun q ↦ Θ.symm (g (θ q)) :=
    heq.mono fun q ⟨hfq, hq⟩ ↦ by dsimp only; rw [← hq, Θ.left_inv hfq]
  let B : ℝ² → (ℝ³ →L[ℝ] ℝ³) := fun q ↦ fderiv ℝ Θ.symm (g (θ q))
  have hBc : ContDiffAt ℝ ∞ B p := by
    have hgs : ContDiffAt ℝ ∞ Θ.symm (g (θ p)) := hθp.symm ▸ hΘs
    exact (hgs.fderiv_right (m := ∞) (by simp)).comp p (hgc.contDiffAt.comp p hθ)
  let M : ℝ² → ℝ³ := fun q ↦ cross3Map (B q) (N_g (θ q))
  have hMc : ContDiffAt ℝ ∞ M p := by
    have hBi (i : Fin 3) : ContDiffAt ℝ ∞ (fun q ↦ B q (EuclideanSpace.single i 1)) p :=
      hBc.clm_apply contDiffAt_const
    have hcr_ij (i j : Fin 3) : ContDiffAt ℝ ∞
        (fun q ↦ cross3 (B q (EuclideanSpace.single i 1)) (B q (EuclideanSpace.single j 1))) p :=
      contDiff_cross3_prod.contDiffAt.comp p ((hBi i).prodMk (hBi j))
    let P3 (i : Fin 3) : ℝ³ →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i
    have hNi (i : Fin 3) : ContDiffAt ℝ ∞ (fun q ↦ N_g (θ q) i) p :=
      (P3 i).contDiff.contDiffAt.comp p (hNc.contDiffAt.comp p hθ)
    exact (((hNi 0).smul (hcr_ij 1 2)).add ((hNi 1).smul (hcr_ij 2 0))).add
      ((hNi 2).smul (hcr_ij 0 1))
  have hMp_ne : M p ≠ 0 := by
    intro h0
    have hpt : Θ (f p) ∈ Θ.target := Θ.map_source hfp_Θ
    have hsp : Θ.symm (Θ (f p)) = f p := Θ.left_inv hfp_Θ
    have hev_r : Θ ∘ Θ.symm =ᶠ[𝓝 (Θ (f p))] id :=
      Filter.eventually_of_mem (Θ.open_target.mem_nhds hpt) fun y hy ↦ Θ.right_inv hy
    have h1 := hev_r.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_id, fderiv_comp (Θ (f p)) (hsp.symm ▸ hΘ.differentiableAt (by simp))
      ((hΘfp.symm ▸ hΘs).differentiableAt (by simp)), hsp, hΘfp] at h1
    have hinvN : cross3Map (fderiv ℝ Θ (f p)) (M p) = N_g 0 := by
      dsimp only [M, B]
      rw [hθp]; exact cross3Map_comp_inv h1 (N_g 0)
    rw [h0, show (0 : ℝ³) = (0 : ℝ) • N_g 0 by simp, cross3Map_smul, zero_smul] at hinvN
    exact hN0 hinvN.symm
  let μ : ℝ² → ℝ := fun q ↦ planarJacDet θ q * inner ℝ (M q) (ν q)
  have hν_at : ContDiffAt ℝ ∞ ν p := hf.contDiffOn_normal.contDiffAt (hf.isOpen.mem_nhds hp)
  have hμc : ContDiffAt ℝ ∞ μ p :=
    (planarJacDet_contDiffAt hθ).mul (hMc.inner ℝ hν_at)
  have hcr_ev : ∀ᶠ q in 𝓝 p,
      (planarJacDet θ q * lam_g (θ q)) • M q = signedAreaDensity f ν q • ν q := by
    have hθ_ev := ((hθ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun _ hy ↦ hy.differentiableAt (by simp)
    have hΘs_ev := (hgc.contDiffAt.comp p hθ).continuousAt.tendsto.eventually
      (((hθp.symm ▸ hΘs).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp) |>.mono
        fun _ hy ↦ hy.differentiableAt (by simp))
    filter_upwards [hf.isOpen.mem_nhds hp, hfeq.eventually_nhds, hθ_ev, hΘs_ev] with
      q hqU (hfq : f =ᶠ[𝓝 q] fun r ↦ Θ.symm (g (θ r))) hθq hΘsq
    rw [← hf.cross3_partialU_partialV_eq hqU]
    have hgd : DifferentiableAt ℝ (g ∘ θ) q := (hgc.differentiable (by simp) (θ q)).comp q hθq
    have hfu : partialU f q = B q (partialU (g ∘ θ) q) := by
      rw [partialU_def, hfq.fderiv_eq (𝕜 := ℝ),
        show (fun r ↦ Θ.symm (g (θ r))) = Θ.symm ∘ (g ∘ θ) from rfl,
        fderiv_comp q hΘsq hgd, ContinuousLinearMap.comp_apply, ← partialU_def]
      rfl
    have hfv : partialV f q = B q (partialV (g ∘ θ) q) := by
      rw [partialV_def, hfq.fderiv_eq (𝕜 := ℝ),
        show (fun r ↦ Θ.symm (g (θ r))) = Θ.symm ∘ (g ∘ θ) from rfl,
        fderiv_comp q hΘsq hgd, ContinuousLinearMap.comp_apply, ← partialV_def]
      rfl
    rw [hfu, hfv, cross3_apply_eq_cross3Map,
      cross3_partialU_partialV_comp (hgc.differentiable (by simp) (θ q)) hθq,
      hcr (θ q), smul_smul, cross3Map_smul]
  have hθ_det_ne : planarJacDet θ p ≠ 0 :=
    planarJacDet_ne_zero_of_openPartialHomeomorph hp_θ hθ (hθp ▸ hθs)
  have hμp_ne : μ p ≠ 0 := by
    obtain ⟨c, hc_cont, hc0, hc_ne⟩ := hray
    let γ : ℝ → ℝ² := θ.symm ∘ c
    have hθs0 : θ.symm 0 = p := hθp ▸ θ.left_inv hp_θ
    have hγ0 : γ 0 = p := by simp [γ, hc0, hθs0]
    have hγ_cont : ContinuousAt γ 0 := (hc0.symm ▸ hθs.continuousAt).comp hc_cont
    have hγ_tend : Tendsto γ (𝓝[≠] (0 : ℝ)) (𝓝 p) :=
      (hγ0 ▸ hγ_cont.tendsto).mono_left nhdsWithin_le_nhds
    have htgt0 : (0 : ℝ²) ∈ θ.target := hθp ▸ θ.map_source hp_θ
    have hθ_γ : ∀ᶠ t in 𝓝[≠] (0 : ℝ), θ (γ t) = c t := by
      have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ θ.target :=
        hc_cont.tendsto.eventually (hc0.symm ▸ θ.open_target.mem_nhds htgt0)
      exact (hmem.filter_mono nhdsWithin_le_nhds).mono fun t ht ↦ θ.right_inv ht
    have hdet_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), planarJacDet θ (γ t) ≠ 0 :=
      hγ_tend.eventually ((planarJacDet_contDiffAt hθ).continuousAt.eventually_ne hθ_det_ne)
    have hU_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), γ t ∈ U :=
      hγ_tend.eventually (hf.isOpen.mem_nhds hp)
    have hcr_γ : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        (planarJacDet θ (γ t) * lam_g (θ (γ t))) • M (γ t) =
          signedAreaDensity f ν (γ t) • ν (γ t) :=
      hγ_tend.eventually hcr_ev
    have hsq_ev : (fun t ↦ ‖M (γ t)‖ ^ 2) =ᶠ[𝓝[≠] (0 : ℝ)]
        fun t ↦ inner ℝ (M (γ t)) (ν (γ t)) ^ 2 := by
      filter_upwards [hc_ne, hθ_γ, hdet_ev, hU_ev, hcr_γ] with t hlamt hθt hdett hUt hcrt
      rw [hθt] at hcrt
      have hne_coeff : planarJacDet θ (γ t) * lam_g (c t) ≠ 0 := mul_ne_zero hdett hlamt
      have hMeq : M (γ t) =
          (signedAreaDensity f ν (γ t) / (planarJacDet θ (γ t) * lam_g (c t))) • ν (γ t) := by
        calc M (γ t)
            = (planarJacDet θ (γ t) * lam_g (c t))⁻¹ •
                ((planarJacDet θ (γ t) * lam_g (c t)) • M (γ t)) := by
                rw [inv_smul_smul₀ hne_coeff]
          _ = (signedAreaDensity f ν (γ t) / (planarJacDet θ (γ t) * lam_g (c t))) • ν (γ t) := by
                rw [hcrt, smul_smul, div_eq_inv_mul, mul_comm]
      have hν1 : ‖ν (γ t)‖ = 1 := hf.norm_normal_eq_one hUt
      rw [hMeq, norm_smul, Real.norm_eq_abs, real_inner_smul_left, real_inner_self_eq_norm_sq, hν1]
      simp only [one_pow, mul_one, sq_abs]
    have hMγ : ContinuousAt (fun t ↦ M (γ t)) 0 :=
      ContinuousAt.comp (g := M) (f := γ) (hγ0.symm ▸ hMc.continuousAt) hγ_cont
    have hνγ : ContinuousAt (fun t ↦ ν (γ t)) 0 :=
      ContinuousAt.comp (g := ν) (f := γ) (hγ0.symm ▸ hν_at.continuousAt) hγ_cont
    have hinγ : ContinuousAt (fun t ↦ inner ℝ (M (γ t)) (ν (γ t))) 0 := hMγ.inner hνγ
    have ht1 : Tendsto (fun t ↦ ‖M (γ t)‖ ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (‖M p‖ ^ 2)) := by
      have hc1 : ContinuousAt (fun t ↦ ‖M (γ t)‖ ^ 2) 0 := hMγ.norm.pow 2
      simpa only [hγ0] using hc1.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun t ↦ inner ℝ (M (γ t)) (ν (γ t)) ^ 2) (𝓝[≠] (0 : ℝ))
        (𝓝 (inner ℝ (M p) (ν p) ^ 2)) := by
      have hc2 : ContinuousAt (fun t ↦ inner ℝ (M (γ t)) (ν (γ t)) ^ 2) 0 := hinγ.pow 2
      simpa only [hγ0] using hc2.tendsto.mono_left nhdsWithin_le_nhds
    have hsq_eq : ‖M p‖ ^ 2 = inner ℝ (M p) (ν p) ^ 2 :=
      tendsto_nhds_unique (ht1.congr' hsq_ev) ht2
    have hin_ne : inner ℝ (M p) (ν p) ≠ 0 := by
      intro hz; rw [hz, zero_pow two_ne_zero, sq_eq_zero_iff, norm_eq_zero] at hsq_eq
      exact hMp_ne hsq_eq
    exact mul_ne_zero hθ_det_ne hin_ne
  have hlam_eq : signedAreaDensity f ν =ᶠ[𝓝 p] fun q ↦ μ q * lam_g (θ q) := by
    filter_upwards [hf.isOpen.mem_nhds hp, hcr_ev] with q hqU hcrq
    have hν1 : ‖ν q‖ = 1 := hf.norm_normal_eq_one hqU
    have hin := congrArg (fun v : ℝ³ ↦ inner ℝ v (ν q)) hcrq
    rw [real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν1, one_pow,
      mul_one] at hin
    dsimp only [μ]; linarith
  set η_f : ℝ² → ℝ² := fun q ↦ fderiv ℝ θ.symm (θ q) (EuclideanSpace.single 1 1)
  have hη_c : ContDiffAt ℝ ∞ η_f p :=
    contDiffAt_pullbackField hθ (hθp ▸ hθs) contDiffAt_const
  have hη_ne : η_f p ≠ 0 := by
    intro hz
    have hinv := (fderiv_openPartialHomeomorph_comp_symm hp_θ
      (hθ.differentiableAt (by simp)) ((hθp ▸ hθs).differentiableAt (by simp))).1
    have hpush : fderiv ℝ θ p (η_f p) = EuclideanSpace.single 1 1 := by
      simpa [η_f] using DFunLike.congr_fun hinv (EuclideanSpace.single 1 1)
    rw [hz, map_zero] at hpush
    have h1 := congrArg (fun v : ℝ² ↦ v 1) hpush; simp at h1
  have hη_null : ∀ᶠ q in 𝓝 p, signedAreaDensity f ν q = 0 → fderiv ℝ f q (η_f q) = 0 := by
    have hθ_ev := ((hθ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun _ hy ↦ hy.differentiableAt (by simp)
    have hθs_ev := hθ.continuousAt.tendsto.eventually
      (((hθp ▸ hθs).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp) |>.mono
        fun _ hy ↦ hy.differentiableAt (by simp))
    have hΘs_ev := (hgc.contDiffAt.comp p hθ).continuousAt.tendsto.eventually
      (((hθp.symm ▸ hΘs).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp) |>.mono
        fun _ hy ↦ hy.differentiableAt (by simp))
    filter_upwards [hlam_eq, hμc.continuousAt.eventually_ne hμp_ne, hfeq.eventually_nhds,
      θ.open_source.mem_nhds hp_θ, hθ_ev, hθs_ev, hΘs_ev] with
      q hlamq hμq (hfq : f =ᶠ[𝓝 q] fun r ↦ Θ.symm (g (θ r))) hq_src hθq hθsq hΘsq hlam0
    rw [hlamq] at hlam0
    have hlamg0 : lam_g (θ q) = 0 := (mul_eq_zero.mp hlam0).resolve_left hμq
    have hpush : fderiv ℝ θ q (η_f q) = EuclideanSpace.single 1 1 := by
      simpa [η_f] using DFunLike.congr_fun
        (fderiv_openPartialHomeomorph_comp_symm hq_src hθq hθsq).1 (EuclideanSpace.single 1 1)
    have hgd : DifferentiableAt ℝ (g ∘ θ) q := (hgc.differentiable (by simp) (θ q)).comp q hθq
    rw [hfq.fderiv_eq (𝕜 := ℝ), show (fun r ↦ Θ.symm (g (θ r))) = Θ.symm ∘ (g ∘ θ) from rfl,
      fderiv_comp q hΘsq hgd, fderiv_comp q (hgc.differentiable (by simp) (θ q)) hθq,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hpush,
      ← partialV_def, hgn (θ q) hlamg0, map_zero]
  exact ⟨θ, μ, hp_θ, hθp, hθ, hθs, hμc, hμp_ne, hlam_eq, hη_c, hη_ne, hη_null⟩

/-- `cuspidalEdgeModel` is globally $C^\infty$. -/
theorem contDiff_cuspidalEdgeModel : ContDiff ℝ ∞ cuspidalEdgeModel := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have heq : cuspidalEdgeModel =
      fun q ↦ P0 q • EuclideanSpace.single 0 (1 : ℝ) +
        (P1 q ^ 2) • EuclideanSpace.single 1 (1 : ℝ) +
        (P1 q ^ 3) • EuclideanSpace.single 2 (1 : ℝ) := by
    funext q; ext i; fin_cases i <;> simp [P0, P1]
  rw [heq]
  exact (((P0.contDiff.smul contDiff_const).add ((P1.contDiff.pow 2).smul contDiff_const)).add
    ((P1.contDiff.pow 3).smul contDiff_const))

/-- `swallowtailFrontModel` is globally $C^\infty$. -/
theorem contDiff_swallowtailFrontModel : ContDiff ℝ ∞ swallowtailFrontModel := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have heq : swallowtailFrontModel =
      fun q ↦ P0 q • EuclideanSpace.single 0 (1 : ℝ) +
        (3 * P1 q ^ 4 + P0 q * P1 q ^ 2) • EuclideanSpace.single 1 (1 : ℝ) +
        (4 * P1 q ^ 3 + 2 * P0 q * P1 q) • EuclideanSpace.single 2 (1 : ℝ) := by
    funext q; ext i; fin_cases i <;> simp [P0, P1]
  rw [heq]
  exact (((P0.contDiff.smul contDiff_const).add
    (((contDiff_const.mul (P1.contDiff.pow 4)).add
      (P0.contDiff.mul (P1.contDiff.pow 2))).smul contDiff_const)).add
    (((contDiff_const.mul (P1.contDiff.pow 3)).add
      ((contDiff_const.mul P0.contDiff).mul P1.contDiff)).smul contDiff_const))

/-- **Necessity of the cuspidal-edge criterion (under standard Lean axioms)**:
if `(f, ν)` is a smooth frontal on `U`, `p ∈ U`, and `IsCuspidalEdgeAt f p`, then `p` is a
first-kind non-degenerate singular point of `(f, ν)`. -/
theorem IsFrontalOn.isFirstKindNonDegenerateAt_of_isCuspidalEdgeAt {f ν : ℝ² → ℝ³} {U : Set ℝ²}
    (hf : IsFrontalOn f ν U) {p : ℝ²} (hp : p ∈ U) (hce : IsCuspidalEdgeAt f p) :
    IsFirstKindNonDegenerateAt f ν p := by
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let N_ce : ℝ² → ℝ³ := fun r ↦ toLp 2 ![0, -3 * r 1, 2]
  have hNc : ContDiff ℝ ∞ N_ce := by
    have heq : N_ce = fun r ↦ (-3 * P1 r) • EuclideanSpace.single 1 (1 : ℝ) +
        (2 : ℝ) • EuclideanSpace.single 2 (1 : ℝ) := by
      funext r; ext i; fin_cases i <;> simp [N_ce, P1]
    rw [heq]; exact ((contDiff_const.mul P1.contDiff).smul contDiff_const).add contDiff_const
  have hN0 : N_ce 0 ≠ 0 := by
    intro h0; have := congrArg (fun v : ℝ³ ↦ v 2) h0; simp [N_ce] at this
  have hgu : ∀ r : ℝ², partialU cuspidalEdgeModel r = toLp 2 ![1, 0, 0] := by
    intro r; rw [partialU_eq_deriv (contDiff_cuspidalEdgeModel.differentiable (by simp) r)]
    have hline : (fun t : ℝ ↦ cuspidalEdgeModel (toLp 2 ![t, r 1])) =
        fun t ↦ t • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) + toLp 2 ![0, r 1 ^ 2, r 1 ^ 3] := by
      funext t; ext i; fin_cases i <;> simp
    have hd : HasDerivAt (fun t : ℝ ↦ t • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) +
        toLp 2 ![0, r 1 ^ 2, r 1 ^ 3]) ((1 : ℝ) • EuclideanSpace.single 0 1 + 0) (r 0) :=
      ((hasDerivAt_id (r 0)).smul_const _).add (hasDerivAt_const _ _)
    rw [hline, hd.deriv]; ext i; fin_cases i <;> simp
  have hgv : ∀ r : ℝ², partialV cuspidalEdgeModel r = toLp 2 ![0, 2 * r 1, 3 * r 1 ^ 2] := by
    intro r; rw [partialV_eq_deriv (contDiff_cuspidalEdgeModel.differentiable (by simp) r)]
    have hline : (fun t : ℝ ↦ cuspidalEdgeModel (toLp 2 ![r 0, t])) =
        fun t ↦ r 0 • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) +
          (t ^ 2) • EuclideanSpace.single 1 1 + (t ^ 3) • EuclideanSpace.single 2 1 := by
      funext t; ext i; fin_cases i <;> simp
    have hd : HasDerivAt (fun t : ℝ ↦ r 0 • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) +
        (t ^ 2) • EuclideanSpace.single 1 1 + (t ^ 3) • EuclideanSpace.single 2 1)
        (0 + ((2 : ℕ) * r 1 ^ (2 - 1)) • EuclideanSpace.single 1 1 +
          ((3 : ℕ) * r 1 ^ (3 - 1)) • EuclideanSpace.single 2 1) (r 1) :=
      ((hasDerivAt_const _ _).add ((hasDerivAt_pow 2 (r 1)).smul_const _)).add
        ((hasDerivAt_pow 3 (r 1)).smul_const _)
    rw [hline, hd.deriv]; ext i; fin_cases i <;> simp
  have hcr : ∀ r : ℝ², cross3 (partialU cuspidalEdgeModel r) (partialV cuspidalEdgeModel r) =
      P1 r • N_ce r := by
    intro r; rw [hgu r, hgv r]
    ext i
    (fin_cases i <;> simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two, N_ce, P1]) <;>
      ring
  have hgn : ∀ r : ℝ², P1 r = 0 → partialV cuspidalEdgeModel r = 0 := by
    intro r hr0; rw [hgv r]; ext i; fin_cases i <;> simp [show r 1 = 0 from hr0]
  have hray : ∃ c : ℝ → ℝ², ContinuousAt c 0 ∧ c 0 = 0 ∧ ∀ᶠ t in 𝓝[≠] (0 : ℝ), P1 (c t) ≠ 0 := by
    refine ⟨fun t ↦ t • EuclideanSpace.single 1 (1 : ℝ),
      (continuous_id.smul continuous_const).continuousAt, by simp, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa [P1] using Set.mem_compl_singleton_iff.mp ht
  obtain ⟨θ, μ, hp_θ, hθp, hθ, hθs, hμc, hμp_ne, hlam_eq, hη_f⟩ :=
    hf.pullback_model_normal hp hce contDiff_cuspidalEdgeModel hNc hN0 hcr hgn hray
  have hlamp0 : signedAreaDensity f ν p = 0 := by
    rw [hlam_eq.self_of_nhds]; dsimp only; rw [hθp]; simp [P1]
  have hev1 := iterDirDeriv_pullback_eventuallyEq hp_θ hθ (hθp ▸ hθs)
    (contDiffAt_const (c := (EuclideanSpace.single 1 1 : ℝ²))) P1.contDiff.contDiffAt 1
  have hdir_P1 : dirDeriv (fun q ↦ fderiv ℝ θ.symm (θ q) (EuclideanSpace.single 1 1))
      (P1 ∘ θ) p = 1 := by
    have hval := hev1.self_of_nhds
    simp only [iterDirDeriv_one, Function.comp_apply, hθp] at hval
    rw [hval, dirDeriv_def, P1.fderiv]; simp [P1]
  have hdir_lam : dirDeriv (fun q ↦ fderiv ℝ θ.symm (θ q) (EuclideanSpace.single 1 1))
      (signedAreaDensity f ν) p ≠ 0 := by
    rw [dirDeriv_def, hlam_eq.fderiv_eq (𝕜 := ℝ)]
    change dirDeriv (fun q ↦ fderiv ℝ θ.symm (θ q) (EuclideanSpace.single 1 1))
      (fun q ↦ μ q * (P1 ∘ θ) q) p ≠ 0
    rw [dirDeriv_mul_of_eq_zero (hμc.differentiableAt (by simp))
        (P1.differentiableAt.comp p (hθ.differentiableAt (by simp))) (by simp [hθp, P1]),
      hdir_P1, mul_one]
    exact hμp_ne
  have hdlam_ne : fderiv ℝ (signedAreaDensity f ν) p ≠ 0 := by
    intro h0; simp [dirDeriv_def, h0] at hdir_lam
  exact ⟨⟨hlamp0, hdlam_ne⟩, _, hη_f, hdir_lam⟩

/-- **Necessity of the swallowtail-front criterion (under standard Lean axioms)**:
if `(f, ν)` is a smooth frontal on `U`, `p ∈ U`, and `IsSwallowtailFrontAt f p`, then `p` is a
second-kind non-degenerate singular point of `(f, ν)` and there exists an extended null vector field
`η` at `p` with `iterDirDeriv η 2 (signedAreaDensity f ν) p ≠ 0`. -/
theorem IsFrontalOn.isSecondKindNonDegenerateAt_of_isSwallowtailFrontAt {f ν : ℝ² → ℝ³}
    {U : Set ℝ²} (hf : IsFrontalOn f ν U) {p : ℝ²} (hp : p ∈ U)
    (hsw : IsSwallowtailFrontAt f p) :
    IsSecondKindNonDegenerateAt f ν p ∧
      ∃ η : ℝ² → ℝ², IsFrontNullFieldAt f ν η p ∧
        iterDirDeriv η 2 (signedAreaDensity f ν) p ≠ 0 := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let lam_sw : ℝ² → ℝ := fun r ↦ 12 * r 1 ^ 2 + 2 * r 0
  let N_sw : ℝ² → ℝ³ := fun r ↦ toLp 2 ![-r 1 ^ 2, -1, r 1]
  have hlamc : ContDiff ℝ ∞ lam_sw :=
    (contDiff_const.mul (P1.contDiff.pow 2)).add (contDiff_const.mul P0.contDiff)
  have hNc : ContDiff ℝ ∞ N_sw := by
    have heq : N_sw = fun r ↦ (-(P1 r ^ 2)) • EuclideanSpace.single 0 (1 : ℝ) +
        (-1 : ℝ) • EuclideanSpace.single 1 (1 : ℝ) +
        P1 r • EuclideanSpace.single 2 (1 : ℝ) := by
      funext r; ext i; fin_cases i <;> simp [N_sw, P1]
    rw [heq]
    exact ((((P1.contDiff.pow 2).neg).smul contDiff_const).add contDiff_const).add
      (P1.contDiff.smul contDiff_const)
  have hN0 : N_sw 0 ≠ 0 := by
    intro h0; have := congrArg (fun v : ℝ³ ↦ v 1) h0; simp [N_sw] at this
  have hgu : ∀ r : ℝ², partialU swallowtailFrontModel r =
      toLp 2 ![1, r 1 ^ 2, 2 * r 1] := by
    intro r; rw [partialU_eq_deriv (contDiff_swallowtailFrontModel.differentiable (by simp) r)]
    have hline : (fun t : ℝ ↦ swallowtailFrontModel (toLp 2 ![t, r 1])) =
        fun t ↦ t • (toLp 2 ![1, r 1 ^ 2, 2 * r 1] : ℝ³) +
          toLp 2 ![0, 3 * r 1 ^ 4, 4 * r 1 ^ 3] := by
      funext t; ext i; fin_cases i <;> simp <;> ring
    have hd : HasDerivAt (fun t : ℝ ↦ t • (toLp 2 ![1, r 1 ^ 2, 2 * r 1] : ℝ³) +
        toLp 2 ![0, 3 * r 1 ^ 4, 4 * r 1 ^ 3])
        ((1 : ℝ) • (toLp 2 ![1, r 1 ^ 2, 2 * r 1] : ℝ³) + 0) (r 0) :=
      ((hasDerivAt_id (r 0)).smul_const _).add (hasDerivAt_const _ _)
    rw [hline, hd.deriv]; ext i; fin_cases i <;> simp
  have hgv : ∀ r : ℝ², partialV swallowtailFrontModel r =
      lam_sw r • toLp 2 ![0, r 1, 1] := by
    intro r; rw [partialV_eq_deriv (contDiff_swallowtailFrontModel.differentiable (by simp) r)]
    have hline : (fun t : ℝ ↦ swallowtailFrontModel (toLp 2 ![r 0, t])) =
        fun t ↦ r 0 • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) +
          (3 * t ^ 4 + r 0 * t ^ 2) • EuclideanSpace.single 1 1 +
          (4 * t ^ 3 + 2 * r 0 * t) • EuclideanSpace.single 2 1 := by
      funext t; ext i; fin_cases i <;> simp
    have hd1 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 4 + r 0 * t ^ 2)
        (3 * ((4 : ℕ) * r 1 ^ (4 - 1)) + r 0 * ((2 : ℕ) * r 1 ^ (2 - 1))) (r 1) :=
      ((hasDerivAt_pow 4 (r 1)).const_mul 3).add ((hasDerivAt_pow 2 (r 1)).const_mul (r 0))
    have hd2 : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 3 + 2 * r 0 * t)
        (4 * ((3 : ℕ) * r 1 ^ (3 - 1)) + 2 * r 0 * 1) (r 1) :=
      ((hasDerivAt_pow 3 (r 1)).const_mul 4).add ((hasDerivAt_id (r 1)).const_mul (2 * r 0))
    have hd : HasDerivAt (fun t : ℝ ↦ r 0 • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) +
        (3 * t ^ 4 + r 0 * t ^ 2) • EuclideanSpace.single 1 1 +
        (4 * t ^ 3 + 2 * r 0 * t) • EuclideanSpace.single 2 1)
        (0 + (3 * ((4 : ℕ) * r 1 ^ (4 - 1)) + r 0 * ((2 : ℕ) * r 1 ^ (2 - 1))) •
          EuclideanSpace.single 1 1 +
          (4 * ((3 : ℕ) * r 1 ^ (3 - 1)) + 2 * r 0 * 1) • EuclideanSpace.single 2 1) (r 1) :=
      ((hasDerivAt_const _ _).add (hd1.smul_const _)).add (hd2.smul_const _)
    rw [hline, hd.deriv]; ext i; fin_cases i <;> simp [lam_sw] <;> ring
  have hcr : ∀ r : ℝ², cross3 (partialU swallowtailFrontModel r)
      (partialV swallowtailFrontModel r) = lam_sw r • N_sw r := by
    intro r; rw [hgu r, hgv r]
    ext i
    (fin_cases i <;>
      simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two, N_sw, lam_sw]); ring
  have hgn : ∀ r : ℝ², lam_sw r = 0 → partialV swallowtailFrontModel r = 0 := by
    intro r hr0; rw [hgv r, hr0, zero_smul]
  have hray : ∃ c : ℝ → ℝ², ContinuousAt c 0 ∧ c 0 = 0 ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), lam_sw (c t) ≠ 0 := by
    refine ⟨fun t ↦ t • EuclideanSpace.single 0 (1 : ℝ),
      (continuous_id.smul continuous_const).continuousAt, by simp, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
    simp [lam_sw, ht0]
  obtain ⟨θ, μ, hp_θ, hθp, hθ, hθs, hμc, hμp_ne, hlam_eq, hη_f⟩ :=
    hf.pullback_model_normal hp hsw contDiff_swallowtailFrontModel hNc hN0 hcr hgn hray
  set η_f : ℝ² → ℝ² := fun q ↦ fderiv ℝ θ.symm (θ q) (EuclideanSpace.single 1 1)
  have hlamp0 : signedAreaDensity f ν p = 0 := by
    rw [hlam_eq.self_of_nhds]; dsimp only; rw [hθp]; simp [lam_sw]
  have hlamsw_u0 : partialU lam_sw 0 = 2 := by
    rw [partialU_eq_deriv (hlamc.differentiable (by simp) 0)]
    have hline : (fun t : ℝ ↦ lam_sw (toLp 2 ![t, (0 : ℝ²) 1])) = fun t ↦ 2 * t := by
      funext t; simp [lam_sw]
    rw [hline]; simp only [PiLp.zero_apply]
    rw [show (fun t : ℝ ↦ 2 * t) = fun t ↦ 2 * id t from rfl,
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).deriv]; ring
  have hdlam_ne : fderiv ℝ (signedAreaDensity f ν) p ≠ 0 := by
    intro h0
    rw [hlam_eq.fderiv_eq (𝕜 := ℝ)] at h0
    change fderiv ℝ (fun q ↦ μ q * (lam_sw ∘ θ) q) p = 0 at h0
    rw [fderiv_fun_mul (hμc.differentiableAt (by simp))
      ((hlamc.differentiable (by simp) (θ p)).comp p (hθ.differentiableAt (by simp))),
      show (lam_sw ∘ θ) p = 0 by simp [hθp, lam_sw], zero_smul, add_zero, smul_eq_zero] at h0
    have hcomp0 : fderiv ℝ (lam_sw ∘ θ) p = 0 := h0.resolve_left hμp_ne
    rw [fderiv_comp p (hlamc.differentiable (by simp) (θ p)) (hθ.differentiableAt (by simp)),
      hθp] at hcomp0
    have hinv := (fderiv_openPartialHomeomorph_comp_symm hp_θ
      (hθ.differentiableAt (by simp)) ((hθp ▸ hθs).differentiableAt (by simp))).1
    rw [hθp] at hinv
    have hmul := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L.comp (fderiv ℝ θ.symm 0)) hcomp0
    simp only [ContinuousLinearMap.comp_assoc, hinv, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.zero_comp] at hmul
    have hu0 : partialU lam_sw 0 = 0 := by simp [partialU_def, hmul]
    linarith
  have hlamsw_v : ∀ r : ℝ², partialV lam_sw r = 24 * r 1 := by
    intro r; rw [partialV_eq_deriv (hlamc.differentiable (by simp) r)]
    have hline : (fun t : ℝ ↦ lam_sw (toLp 2 ![r 0, t])) = fun t ↦ 12 * t ^ 2 + 2 * r 0 := by
      funext t; simp [lam_sw]
    have hd : HasDerivAt (fun t : ℝ ↦ 12 * t ^ 2 + 2 * r 0)
        (12 * ((2 : ℕ) * r 1 ^ (2 - 1)) + 0) (r 1) :=
      ((hasDerivAt_pow 2 (r 1)).const_mul 12).add (hasDerivAt_const _ _)
    rw [hline, hd.deriv]; ring
  have hev1 := iterDirDeriv_pullback_eventuallyEq hp_θ hθ (hθp ▸ hθs)
    (contDiffAt_const (c := (EuclideanSpace.single 1 1 : ℝ²))) hlamc.contDiffAt 1
  have hev2 := iterDirDeriv_pullback_eventuallyEq hp_θ hθ (hθp ▸ hθs)
    (contDiffAt_const (c := (EuclideanSpace.single 1 1 : ℝ²))) hlamc.contDiffAt 2
  have hdir1_pull : dirDeriv η_f (lam_sw ∘ θ) p = 0 := by
    have hval := hev1.self_of_nhds
    simp only [iterDirDeriv_one, Function.comp_apply, hθp] at hval
    rw [hval]; change partialV lam_sw 0 = 0; simp [hlamsw_v]
  have hdir2_pull : iterDirDeriv η_f 2 (lam_sw ∘ θ) p = 24 := by
    have hval := hev2.self_of_nhds
    simp only [Function.comp_apply, hθp] at hval
    rw [hval, iterDirDeriv_two]
    have heq : dirDeriv (fun _ : ℝ² ↦ (EuclideanSpace.single 1 1 : ℝ²)) lam_sw =
        fun r ↦ 24 * P1 r := funext fun r ↦ hlamsw_v r
    rw [heq]; change partialV (fun r ↦ 24 * P1 r) 0 = 24
    rw [partialV_def, fderiv_const_mul P1.differentiableAt, P1.fderiv]; simp [P1]
  have hdir1_lam : dirDeriv η_f (signedAreaDensity f ν) p = 0 := by
    rw [dirDeriv_def, hlam_eq.fderiv_eq (𝕜 := ℝ)]
    change dirDeriv η_f (fun q ↦ μ q * (lam_sw ∘ θ) q) p = 0
    rw [dirDeriv_mul_of_eq_zero (hμc.differentiableAt (by simp))
        ((hlamc.differentiable (by simp) (θ p)).comp p (hθ.differentiableAt (by simp)))
        (by simp [hθp, lam_sw]), hdir1_pull, mul_zero]
  have hnd : IsNonDegenerateSingularPoint f ν p := ⟨hlamp0, hdlam_ne⟩
  have hsk : IsSecondKindNonDegenerateAt f ν p :=
    (hf.isSecondKindNonDegenerateAt_iff_of_nullField hp hnd hη_f).mpr hdir1_lam
  have hdir2_lam : iterDirDeriv η_f 2 (signedAreaDensity f ν) p ≠ 0 := by
    have h1_ev : dirDeriv η_f (signedAreaDensity f ν) =ᶠ[𝓝 p]
        dirDeriv η_f (fun q ↦ μ q * (lam_sw ∘ θ) q) :=
      hlam_eq.eventually_nhds.mono fun q (hq : signedAreaDensity f ν =ᶠ[𝓝 q] _) ↦ by
        rw [dirDeriv_def, hq.fderiv_eq (𝕜 := ℝ), ← dirDeriv_def]; rfl
    rw [iterDirDeriv_two, dirDeriv_def, h1_ev.fderiv_eq (𝕜 := ℝ), ← dirDeriv_def,
      ← iterDirDeriv_two,
      iterDirDeriv_two_mul_of_eq_zero (hη_f.1.of_le (by simp)) (hμc.of_le (by simp))
        ((hlamc.contDiffAt.comp p hθ).of_le (by simp)) (by simp [hθp, lam_sw]) hdir1_pull,
      hdir2_pull]
    exact mul_ne_zero hμp_ne (by norm_num)
  exact ⟨hsk, η_f, hη_f, hdir2_lam⟩

/-- **Sharpness counterexample for KRSUY's front hypothesis**: the planar fold frontal
`f(u, v) = (u, v^2, 0)` with constant unit normal `ν(u, v) = (0, 0, 1)` is a smooth frontal on
`Set.univ` and `0` is a first-kind non-degenerate singular point (`IsFirstKindNonDegenerateAt`),
yet `(f, ν)` is **not** a wave front (`¬ IsFrontOn`) and `f` is **not** a cuspidal edge at `0`
(`¬ IsCuspidalEdgeAt`). -/
def planarFoldFrontal (q : ℝ²) : ℝ³ := toLp 2 ![q 0, q 1 ^ 2, 0]

/-- Constant vertical unit normal `ν(u, v) = (0, 0, 1)` for `planarFoldFrontal`. -/
def planarFoldNormal (_ : ℝ²) : ℝ³ := toLp 2 ![0, 0, 1]

/-- Sharpness theorem (under standard Lean axioms) for `planarFoldFrontal`: satisfies `IsFrontalOn`
  and
`IsFirstKindNonDegenerateAt` at `0`, but fails `IsFrontOn` and `IsCuspidalEdgeAt`. -/
theorem planarFoldFrontal_sharpness :
    IsFrontalOn planarFoldFrontal planarFoldNormal Set.univ ∧
    IsFirstKindNonDegenerateAt planarFoldFrontal planarFoldNormal 0 ∧
    ¬ IsFrontOn planarFoldFrontal planarFoldNormal Set.univ ∧
    ¬ IsCuspidalEdgeAt planarFoldFrontal 0 := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hf_c : ContDiff ℝ ∞ planarFoldFrontal := by
    have heq : planarFoldFrontal = fun q ↦ P0 q • EuclideanSpace.single 0 (1 : ℝ) +
        (P1 q ^ 2) • EuclideanSpace.single 1 (1 : ℝ) := by
      funext q; ext i; fin_cases i <;> simp [planarFoldFrontal, P0, P1]
    rw [heq]; exact (P0.contDiff.smul contDiff_const).add ((P1.contDiff.pow 2).smul contDiff_const)
  have hfu : ∀ q : ℝ², partialU planarFoldFrontal q = toLp 2 ![1, 0, 0] := by
    intro q; rw [partialU_eq_deriv (hf_c.differentiable (by simp) q)]
    have hline : (fun t : ℝ ↦ planarFoldFrontal (toLp 2 ![t, q 1])) =
        fun t ↦ t • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) + toLp 2 ![0, q 1 ^ 2, 0] := by
      funext t; ext i; fin_cases i <;> simp [planarFoldFrontal]
    have hd : HasDerivAt (fun t : ℝ ↦ t • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) +
        toLp 2 ![0, q 1 ^ 2, 0]) ((1 : ℝ) • EuclideanSpace.single 0 1 + 0) (q 0) :=
      ((hasDerivAt_id (q 0)).smul_const _).add (hasDerivAt_const _ _)
    rw [hline, hd.deriv]; ext i; fin_cases i <;> simp
  have hfv : ∀ q : ℝ², partialV planarFoldFrontal q = toLp 2 ![0, 2 * q 1, 0] := by
    intro q; rw [partialV_eq_deriv (hf_c.differentiable (by simp) q)]
    have hline : (fun t : ℝ ↦ planarFoldFrontal (toLp 2 ![q 0, t])) =
        fun t ↦ q 0 • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) +
          (t ^ 2) • EuclideanSpace.single 1 1 := by
      funext t; ext i; fin_cases i <;> simp [planarFoldFrontal]
    have hd : HasDerivAt (fun t : ℝ ↦ q 0 • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) +
        (t ^ 2) • EuclideanSpace.single 1 1)
        (0 + ((2 : ℕ) * q 1 ^ (2 - 1)) • EuclideanSpace.single 1 1) (q 1) :=
      (hasDerivAt_const _ _).add ((hasDerivAt_pow 2 (q 1)).smul_const _)
    rw [hline, hd.deriv]; ext i; fin_cases i <;> simp
  have hfrontal : IsFrontalOn planarFoldFrontal planarFoldNormal Set.univ := by
    refine ⟨isOpen_univ, hf_c.contDiffOn, contDiff_const.contDiffOn, fun q _ ↦ ⟨?_, ?_, ?_⟩⟩
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three, planarFoldNormal]
    · rw [hfu q, EuclideanSpace.inner_eq_star_dotProduct]; simp [planarFoldNormal]
    · rw [hfv q, EuclideanSpace.inner_eq_star_dotProduct]; simp [planarFoldNormal]
  have hlam : signedAreaDensity planarFoldFrontal planarFoldNormal = fun q ↦ 2 * P1 q := by
    funext q
    have hcr_q : cross3 (toLp 2 ![1, 0, 0]) (toLp 2 ![0, 2 * q 1, 0]) =
        toLp 2 ![0, 0, 2 * q 1] := by
      ext i; fin_cases i <;> simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two]
    rw [signedAreaDensity_def, tripleProduct3_eq_inner_cross3_left, hfu q, hfv q, hcr_q,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [planarFoldNormal, P1]
  have h1st : IsFirstKindNonDegenerateAt planarFoldFrontal planarFoldNormal 0 := by
    have hlam0 : signedAreaDensity planarFoldFrontal planarFoldNormal 0 = 0 := by simp [hlam, P1]
    have hlamv : partialV (signedAreaDensity planarFoldFrontal planarFoldNormal) 0 = 2 := by
      rw [hlam, partialV_def, fderiv_const_mul P1.differentiableAt, P1.fderiv]; simp [P1]
    have hdlam : fderiv ℝ (signedAreaDensity planarFoldFrontal planarFoldNormal) 0 ≠ 0 :=
      (fderiv_ne_zero_iff_partialU_or_partialV _ 0).mpr (Or.inr (by linarith))
    refine ⟨⟨hlam0, hdlam⟩, fun _ ↦ EuclideanSpace.single 1 1, ⟨contDiffAt_const, ?_, ?_⟩, ?_⟩
    · intro h0; have := congrArg (fun v : ℝ² ↦ v 1) h0; simp at this
    · refine Eventually.of_forall fun q hq0 ↦ ?_
      rw [hlam] at hq0; have hq1 : q 1 = 0 := by simpa [P1] using hq0
      change partialV planarFoldFrontal q = 0
      rw [hfv q, hq1]; ext i; fin_cases i <;> simp
    · change partialV (signedAreaDensity planarFoldFrontal planarFoldNormal) 0 ≠ 0
      linarith
  have hnot_front : ¬ IsFrontOn planarFoldFrontal planarFoldNormal Set.univ := by
    intro hfr
    have hν0 : fderiv ℝ planarFoldNormal 0 (EuclideanSpace.single 1 1) = 0 := by
      change fderiv ℝ (fun _ : ℝ² ↦ (toLp 2 ![0, 0, 1] : ℝ³)) 0 (EuclideanSpace.single 1 1) = 0
      simp
    have h1 := hfr.legendrian_immersion (mem_univ (0 : ℝ²)) (w := EuclideanSpace.single 1 1)
      (by change partialV planarFoldFrontal 0 = 0; rw [hfv 0]; ext i; fin_cases i <;> simp) hν0
    have := congrArg (fun v : ℝ² ↦ v 1) h1; simp at this
  have hnot_ce : ¬ IsCuspidalEdgeAt planarFoldFrontal 0 := by
    intro ⟨θ, _, hp_θ, _, _, _, _, _, _, _, heq⟩
    let invV : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, -q 1]
    have hinvV_cont : Continuous invV := by
      have heq' : invV = fun q ↦ P0 q • EuclideanSpace.single 0 (1 : ℝ) +
          (-P1 q) • EuclideanSpace.single 1 (1 : ℝ) := by
        funext q; ext i; fin_cases i <;> simp [invV, P0, P1]
      rw [heq']; exact (P0.continuous.smul continuous_const).add
        (P1.continuous.neg.smul continuous_const)
    have hinvV0 : invV 0 = 0 := by ext i; fin_cases i <;> simp [invV]
    have hf_even : ∀ q : ℝ², planarFoldFrontal (invV q) = planarFoldFrontal q := by
      intro q; ext i; fin_cases i <;> simp [planarFoldFrontal, invV]
    have hce_inj : Function.Injective cuspidalEdgeModel := by
      intro a b hab
      have h0 : a 0 = b 0 := by simpa using congrArg (fun v : ℝ³ ↦ v 0) hab
      have h1 : a 1 ^ 2 = b 1 ^ 2 := by simpa using congrArg (fun v : ℝ³ ↦ v 1) hab
      have h2 : a 1 ^ 3 = b 1 ^ 3 := by simpa using congrArg (fun v : ℝ³ ↦ v 2) hab
      have hv : a 1 = b 1 := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h
        · exact h
        · rw [h] at h2
          have hb3 : b 1 ^ 3 = 0 := by linarith
          have hb0 : b 1 = 0 := (pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp hb3
          rw [h, hb0, neg_zero]
      ext i; fin_cases i <;> assumption
    have hinv_tend : Tendsto invV (𝓝 0) (𝓝 0) := by
      simpa only [hinvV0] using (hinvV_cont.continuousAt (x := 0)).tendsto
    have heq_inv := hinv_tend.eventually heq
    have hsrc_inv := hinv_tend.eventually (θ.open_source.mem_nhds hp_θ)
    have hfix : ∀ᶠ q in 𝓝 (0 : ℝ²), invV q = q := by
      filter_upwards [heq, heq_inv, θ.open_source.mem_nhds hp_θ, hsrc_inv] with
        q ⟨_, hq⟩ ⟨_, hqi⟩ hqs hqis
      rw [hf_even q, hq] at hqi
      exact θ.injOn hqis hqs (hce_inj hqi.symm)
    obtain ⟨r, hr_pos, hball⟩ := Metric.eventually_nhds_iff.mp hfix
    have hnorm1 : ‖(EuclideanSpace.single 1 (1 : ℝ) : ℝ²)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]; simp
    let q_test : ℝ² := (r / 2) • EuclideanSpace.single 1 (1 : ℝ)
    have hdist : dist q_test 0 < r := by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos),
        hnorm1, mul_one]
      exact half_lt_self hr_pos
    have hfq := congrArg (fun v : ℝ² ↦ v 1) (hball hdist)
    simp [invV, q_test] at hfq
    linarith
  exact ⟨hfrontal, h1st, hnot_front, hnot_ce⟩

end

end WaveFront
