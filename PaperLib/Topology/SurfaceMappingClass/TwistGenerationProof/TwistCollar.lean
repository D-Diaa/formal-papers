module

public import PaperLib.Topology.SurfaceMappingClass.DehnTwist
public import PaperLib.Topology.SurfaceMappingClass.PantsGeodesic

import PaperLib.Topology.SurfaceMappingClass.PantsCollar
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Non-Separating Geodesic Curves and Geodesic Annular Collars

Foundations (under standard Lean axioms) for the Dehn twist calculus on canonical simple closed
geodesics of closed
hyperbolic surfaces `TopologicalSpace.HyperbolicSurface g hg` (`2 ≤ g`):

1. **Non-separating essential curve classes**:
   - `TopologicalSpace.IsNonSeparatingCurve`, `isNonSeparatingCurve_def`,
     `isNonSeparatingCurve_smul_iff`, and `isNonSeparatingCurve_of_inter_eq_one`.
2. **Embedded geodesic annular collars & disjoint twist invariance**:
   - `TopologicalSpace.exists_geodesicCollar_disjoint_openEmbedding`: open-embedding collar
     `Circle × Ioo (-δ) δ → HyperbolicSurface g hg` around `geodesicSet hg α` avoiding any closed
     set `K` disjoint from `geodesicSet hg α`.
   - `TopologicalSpace.exists_isAnnularCollar_geodesic_disjoint`: admissible `IsAnnularCollar ∅`
     collar centered on `geodesicSet hg α` and disjoint from `K`.
   - `TopologicalSpace.geodesicDehnTwist_smul_eq_of_disjoint`: a Dehn twist supported disjoint
     from `geodesicSet hg β` fixes `β`.
3. **Collar-uniqueness for Dehn twists**:
   - `TopologicalSpace.dehnTwist_eq_or_inv_of_core_eq`: any two `IsAnnularCollar ∅` collars on
     `HyperbolicSurface g hg` whose core circles represent the same `EssentialCurveClass` induce
     equal or inverse Dehn twist mapping classes.
   - `TopologicalSpace.dehnTwist_mem_subgroup_of_orbit`: orbit-closure transport of Dehn twists in
     any subgroup `H ≤ Homeomorph.MappingClassGroup (HyperbolicSurface g hg)`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set TauCeti TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups Pointwise Real unitInterval

namespace TopologicalSpace

/-! ### Section 1: Geodesic Open-Embedding Collars and Disjointness -/

section GeodesicCollars

/-- Given an essential curve class `α` on `HyperbolicSurface g hg` and a closed set `K` disjoint
from `geodesicSet hg α`, there exists `δ > 0` and an open embedding
`φ : C(Circle × Set.Ioo (-δ) δ, HyperbolicSurface g hg)` sending `Circle × {0}` onto
`geodesicSet hg α` with `Disjoint (Set.range φ) K`, given directly by `annularCoverProj ∘
annularCoverHomeo.symm`. -/
theorem exists_geodesicCollar_disjoint_openEmbedding {g : ℕ} (hg : 2 ≤ g)
    (α : EssentialCurveClass (HyperbolicSurface g hg))
    {K : Set (HyperbolicSurface g hg)} (hK : IsClosed K)
    (hdisj : Disjoint (geodesicSet hg α) K) :
    let r := geodesicRep hg α
    ∃ (δ : ℝ) (_ : 0 < δ),
      let e := annularCoverHomeo hg r.γ r.mem r.ne_one
      let p := annularCoverProj hg r.γ r.mem r.ne_one
      let φ : Circle × Set.Ioo (-δ) δ → HyperbolicSurface g hg :=
        fun q ↦ p (e.symm (q.1, q.2.1))
      Topology.IsOpenEmbedding φ ∧
      Disjoint (Set.range φ) K ∧
      φ '' (Set.univ ×ˢ {⟨(0 : ℝ), by linarith, by linarith⟩}) = geodesicSet hg α := by
  intro r
  set e := annularCoverHomeo hg r.γ r.mem r.ne_one
  set p := annularCoverProj hg r.γ r.mem r.ne_one
  obtain ⟨δ₀, hδ₀, hemb₀⟩ :=
    exists_geodesicCollar_openEmbedding hg r.mem r.ne_one r.prim r.axis_disj
  have hpe_cont : Continuous (fun q : Circle × ℝ ↦ p (e.symm q)) :=
    (isCoveringMap_annularCoverProj hg r.mem r.ne_one).continuous.comp e.symm.continuous
  have hcore_img : (fun q : Circle × ℝ ↦ p (e.symm q)) '' (Set.univ ×ˢ ({(0 : ℝ)} : Set ℝ)) =
      geodesicSet hg α := by
    have hax := annularCoverHomeo_image_axis hg r.mem r.ne_one
    ext x
    simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
    rw [geodesicSet_def, closedGeodesicSet_eq_image_hyperbolicAxis]
    constructor
    · rintro ⟨q, hq0, rfl⟩
      have hq : q ∈ e '' (annularCoverQuot hg r.γ r.mem r.ne_one ''
          hyperbolicAxis g hg r.γ r.mem r.ne_one) := by
        rw [hax]; exact ⟨trivial, hq0⟩
      obtain ⟨_, ⟨z, hz, rfl⟩, hzq⟩ := hq
      refine ⟨z, hz, ?_⟩
      rw [← hzq, e.symm_apply_apply]
      exact (annularCoverProj_quot hg r.mem r.ne_one z).symm
    · rintro ⟨z, hz, rfl⟩
      refine ⟨e (annularCoverQuot hg r.γ r.mem r.ne_one z), ?_, ?_⟩
      · have hm : e (annularCoverQuot hg r.γ r.mem r.ne_one z) ∈
            Set.univ ×ˢ ({(0 : ℝ)} : Set ℝ) := by
          rw [← hax]; exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact hm.2
      · rw [e.symm_apply_apply]
        exact annularCoverProj_quot hg r.mem r.ne_one z
  have hU_open : IsOpen ((fun q : Circle × ℝ ↦ p (e.symm q)) ⁻¹' Kᶜ) :=
    hK.isOpen_compl.preimage hpe_cont
  have htube : Set.univ ×ˢ ({(0 : ℝ)} : Set ℝ) ⊆
      (fun q : Circle × ℝ ↦ p (e.symm q)) ⁻¹' Kᶜ := by
    rintro q hq hmem
    exact Set.disjoint_left.mp hdisj (hcore_img ▸ ⟨q, hq, rfl⟩) hmem
  obtain ⟨U, V, hU, hV, hsubU, h0V, hUV⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton hU_open htube
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hV (0 : ℝ) (h0V rfl)
  set δ : ℝ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  refine ⟨δ, hδ, ?_, ?_, ?_⟩
  · let i : Circle × Set.Ioo (-δ) δ →
        ↥(e ⁻¹' (Set.univ ×ˢ Set.Ioo (-δ₀) δ₀)) :=
      fun q ↦ ⟨e.symm (q.1, q.2.1), by
        change e (e.symm (q.1, q.2.1)) ∈ Set.univ ×ˢ Set.Ioo (-δ₀) δ₀
        rw [e.apply_symm_apply]
        exact ⟨trivial, by linarith [q.2.2.1, min_le_left δ₀ δ₁],
          by linarith [q.2.2.2, min_le_left δ₀ δ₁]⟩⟩
    have hi_oe : Topology.IsOpenEmbedding i := by
      let emb₁ : Circle × Set.Ioo (-δ) δ → Circle × ℝ := fun q ↦ (q.1, q.2.1)
      have hemb₁ : Topology.IsOpenEmbedding emb₁ :=
        Topology.IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal
      have hcomp : (Subtype.val : ↥(e ⁻¹' (Set.univ ×ˢ Set.Ioo (-δ₀) δ₀)) → _) ∘ i =
          e.symm ∘ emb₁ := rfl
      have hoe_val : Topology.IsOpenEmbedding
          (Subtype.val : ↥(e ⁻¹' (Set.univ ×ˢ Set.Ioo (-δ₀) δ₀)) → _) :=
        ((isOpen_univ.prod isOpen_Ioo).preimage e.continuous).isOpenEmbedding_subtypeVal
      have hoe_comp : Topology.IsOpenEmbedding (e.symm ∘ emb₁) :=
        e.symm.isOpenEmbedding.comp hemb₁
      rw [← hcomp] at hoe_comp
      exact Topology.IsOpenEmbedding.of_comp _ hoe_val hoe_comp
    exact hemb₀.comp hi_oe
  · rw [Set.disjoint_left]
    rintro _ ⟨q, rfl⟩ hxK
    have hq_mem : (q.1, q.2.1) ∈ U ×ˢ V := by
      refine ⟨hsubU trivial, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [q.2.2.1, min_le_right δ₀ δ₁],
        by linarith [q.2.2.2, min_le_right δ₀ δ₁]⟩
    exact hUV hq_mem hxK
  · ext x
    rw [← hcore_img]
    simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
    constructor
    · rintro ⟨⟨u, t⟩, ht, rfl⟩
      have ht0 : t.1 = 0 := congrArg Subtype.val ht
      exact ⟨(u, 0), rfl, by rw [ht0]⟩
    · rintro ⟨⟨u, t⟩, ht0, rfl⟩
      have ht0' : t = 0 := ht0
      exact ⟨(u, ⟨0, neg_lt_zero.mpr hδ, hδ⟩), rfl, by rw [ht0']⟩

/-- **Embedded geodesic annular collar avoiding a closed set**: given an essential curve class `α`
on `HyperbolicSurface g hg` and a closed set `K` disjoint from `geodesicSet hg α`, there exists an
admissible annular collar `ι : C(CompactAnnulus, HyperbolicSurface g hg)` with
`IsAnnularCollar ∅ ι`, `Disjoint (Set.range ι) K`, and core circle equal to `geodesicSet hg α`. -/
theorem exists_isAnnularCollar_geodesic_disjoint {g : ℕ} (hg : 2 ≤ g)
    (α : EssentialCurveClass (HyperbolicSurface g hg))
    {K : Set (HyperbolicSurface g hg)} (hK : IsClosed K)
    (hdisj : Disjoint (geodesicSet hg α) K) :
    ∃ (ι : C(CompactAnnulus, HyperbolicSurface g hg))
      (_ : IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ι),
      Disjoint (Set.range ι) K ∧
      ι '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩}) = geodesicSet hg α := by
  obtain ⟨δ, hδ, hφ_oe, hφ_disj, hφ_core⟩ :=
    exists_geodesicCollar_disjoint_openEmbedding hg α hK hdisj
  set r := geodesicRep hg α
  set e := annularCoverHomeo hg r.γ r.mem r.ne_one
  set p := annularCoverProj hg r.γ r.mem r.ne_one
  let φ : Circle × Set.Ioo (-δ) δ → HyperbolicSurface g hg :=
    fun q ↦ p (e.symm (q.1, q.2.1))
  let δ' : ℝ := δ / 2
  have hδ' : 0 < δ' := half_pos hδ
  have hδ'_lt : δ' < δ := half_lt_self hδ
  let circEquiv : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let ψ : CompactAnnulus → Circle × Set.Ioo (-δ) δ :=
    fun q ↦ (circEquiv q.1, ⟨(2 * q.2.1 - 1) * δ', by
      have h0 := q.2.2.1; have h1 := q.2.2.2
      exact ⟨by nlinarith, by nlinarith⟩⟩)
  have hψ_cont : Continuous ψ :=
    (circEquiv.continuous.comp continuous_fst).prodMk
      (Continuous.subtype_mk
        (((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
          continuous_const).mul continuous_const) _)
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨θ₁, s₁⟩ ⟨θ₂, s₂⟩ h
    have h1 : circEquiv θ₁ = circEquiv θ₂ := congrArg Prod.fst h
    have h2 : (2 * s₁.1 - 1) * δ' = (2 * s₂.1 - 1) * δ' :=
      congrArg (fun q : Circle × Set.Ioo (-δ) δ ↦ q.2.1) h
    refine Prod.ext (circEquiv.injective h1) (Subtype.ext ?_)
    have h2' : 2 * s₁.1 - 1 = 2 * s₂.1 - 1 := mul_right_cancel₀ hδ'.ne' h2
    linarith
  let ι : C(CompactAnnulus, HyperbolicSurface g hg) :=
    ⟨φ ∘ ψ, hφ_oe.continuous.comp hψ_cont⟩
  have hι_inj : Function.Injective ι := hφ_oe.injective.comp hψ_inj
  have hψ_int : ψ '' annulusInterior =
      Set.univ ×ˢ {t : Set.Ioo (-δ) δ | -δ' < t.1 ∧ t.1 < δ'} := by
    ext ⟨u, t⟩
    simp only [Set.mem_image, mem_annulusInterior_iff, Set.mem_prod, Set.mem_univ,
      Set.mem_ofPred_eq, true_and]
    constructor
    · rintro ⟨⟨θ, s⟩, ⟨hs0, hs1⟩, hq⟩
      have ht : t.1 = (2 * s.1 - 1) * δ' :=
        (congrArg (fun q : Circle × Set.Ioo (-δ) δ ↦ q.2.1) hq).symm
      rw [ht]; exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨ht1, ht2⟩
      let s_val : ℝ := (t.1 / δ' + 1) / 2
      have hs0 : 0 < s_val := by
        dsimp only [s_val]
        have : -1 < t.1 / δ' := (lt_div_iff₀ hδ').mpr (by linarith)
        linarith
      have hs1 : s_val < 1 := by
        dsimp only [s_val]
        have : t.1 / δ' < 1 := (div_lt_iff₀ hδ').mpr (by linarith)
        linarith
      refine ⟨(circEquiv.symm u, ⟨s_val, hs0.le, hs1.le⟩), ⟨hs0, hs1⟩, ?_⟩
      refine Prod.ext (circEquiv.apply_symm_apply u) (Subtype.ext ?_)
      change (2 * ((t.1 / δ' + 1) / 2) - 1) * δ' = t.1
      field_simp [hδ'.ne']; ring
  have hι_open : IsOpen (ι '' annulusInterior) := by
    change IsOpen ((φ ∘ ψ) '' annulusInterior)
    rw [Set.image_comp, hψ_int]
    refine hφ_oe.isOpenMap _ (isOpen_univ.prod ?_)
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hι : IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ι :=
    IsAnnularCollar.of_injective hι_inj hι_open (Set.disjoint_empty _)
  have hι_disj : Disjoint (Set.range ι) K :=
    hφ_disj.mono_left (Set.range_comp_subset_range ψ φ)
  have hι_core : ι '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩}) =
      geodesicSet hg α := by
    rw [← hφ_core]
    change (φ ∘ ψ) '' _ = _
    rw [Set.image_comp]
    congr 1
    ext ⟨u, t⟩
    simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
    constructor
    · rintro ⟨⟨θ, s⟩, hs, hq⟩
      have hs' : s.1 = 1 / 2 := congrArg Subtype.val hs
      have ht : t.1 = (2 * s.1 - 1) * δ' :=
        (congrArg (fun q : Circle × Set.Ioo (-δ) δ ↦ q.2.1) hq).symm
      exact Subtype.ext (by rw [ht, hs']; ring)
    · intro ht
      refine ⟨(circEquiv.symm u, ⟨1 / 2, by norm_num, by norm_num⟩), rfl, ?_⟩
      refine Prod.ext (circEquiv.apply_symm_apply u) (Subtype.ext ?_)
      rw [congrArg Subtype.val ht]; change (2 * (1 / 2 : ℝ) - 1) * δ' = 0; ring
  exact ⟨ι, hι, hι_disj, hι_core⟩

/-- An implanted Dehn twist supported on a collar disjoint from `geodesicSet hg β` fixes the
essential curve class `β`. -/
theorem geodesicDehnTwist_smul_eq_of_disjoint {g : ℕ} (hg : 2 ≤ g)
    {ι : C(CompactAnnulus, HyperbolicSurface g hg)}
    (hι : IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ι)
    {β : EssentialCurveClass (HyperbolicSurface g hg)}
    (hdisj : Disjoint (Set.range ι) (geodesicSet hg β)) (k : ℤ) :
    Homeomorph.MappingClassGroup.mk (hι.twistHomeomorph k) • β = β := by
  have himg : (hι.twistHomeomorph k : HyperbolicSurface g hg → HyperbolicSurface g hg) ''
      geodesicSet hg β = geodesicSet hg β := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [hι.twistHomeomorph_apply_of_notMem_range k (Set.disjoint_right.mp hdisj hy)]
    · intro hx
      exact ⟨x, hx, hι.twistHomeomorph_apply_of_notMem_range k (Set.disjoint_right.mp hdisj hx)⟩
  have hsmul : Homeomorph.MappingClassGroup.mk (hι.twistHomeomorph k) • β =
      EssentialCurveClass.mk ((hι.twistHomeomorph k) '' geodesicSet hg β)
        ((geodesicSet_isEssential hg β).image (hι.twistHomeomorph k)) := by
    conv_lhs => rw [← mk_geodesicSet hg β]
    exact EssentialCurveClass.smul_mk (hι.twistHomeomorph k) _ _
  rw [hsmul]
  conv_rhs => rw [← mk_geodesicSet hg β]
  rw [EssentialCurveClass.mk_eq_mk_iff, himg]
  exact IsAmbientlyIsotopicSet.refl _

end GeodesicCollars

/-! ### Section 2: Non-Separating Essential Curve Classes -/

section NonSeparating

/-- An essential curve class `α` on `HyperbolicSurface g hg` is *non-separating* if the complement
of its canonical simple closed geodesic `geodesicSet hg α` is connected. -/
def IsNonSeparatingCurve {g : ℕ} (hg : 2 ≤ g)
    (α : EssentialCurveClass (HyperbolicSurface g hg)) : Prop :=
  IsConnected (geodesicSet hg α)ᶜ

/-- Definitional unfolding of `IsNonSeparatingCurve`. -/
theorem isNonSeparatingCurve_def {g : ℕ} (hg : 2 ≤ g)
    (α : EssentialCurveClass (HyperbolicSurface g hg)) :
    IsNonSeparatingCurve hg α ↔ IsConnected (geodesicSet hg α)ᶜ := Iff.rfl

/-- Mapping-class invariance of `IsNonSeparatingCurve`. -/
@[simp]
theorem isNonSeparatingCurve_smul_iff {g : ℕ} (hg : 2 ≤ g)
    (m : Homeomorph.MappingClassGroup (HyperbolicSurface g hg))
    (α : EssentialCurveClass (HyperbolicSurface g hg)) :
    IsNonSeparatingCurve hg (m • α) ↔ IsNonSeparatingCurve hg α := by
  obtain ⟨f, rfl⟩ := Homeomorph.MappingClassGroup.mk_surjective _ m
  have hmk : EssentialCurveClass.mk (f '' geodesicSet hg α)
      ((geodesicSet_isEssential hg α).image f) =
      Homeomorph.MappingClassGroup.mk f • α := by
    conv_rhs => rw [← mk_geodesicSet hg α]
    exact (EssentialCurveClass.smul_mk f _ _).symm
  have hiso : IsAmbientlyIsotopicSet (f '' geodesicSet hg α)
      (geodesicSet hg (Homeomorph.MappingClassGroup.mk f • α)) :=
    EssentialCurveClass.mk_eq_mk_iff.mp (hmk.trans (mk_geodesicSet hg _).symm)
  obtain ⟨Φ, hΦ⟩ := hiso
  let e : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg := f.trans Φ.finalHomeomorph
  have he_img : e '' geodesicSet hg α =
      geodesicSet hg (Homeomorph.MappingClassGroup.mk f • α) := by
    change (Φ.finalHomeomorph ∘ f) '' geodesicSet hg α = _
    rw [Set.image_comp, hΦ]
  have he_compl : e '' (geodesicSet hg α)ᶜ =
      (geodesicSet hg (Homeomorph.MappingClassGroup.mk f • α))ᶜ := by
    rw [← he_img, Set.image_compl_eq e.bijective]
  rw [isNonSeparatingCurve_def, isNonSeparatingCurve_def, ← he_compl]
  exact ⟨fun h ↦ by
      have h' := h.image e.symm e.symm.continuous.continuousOn
      rwa [Set.image_image, show (fun x ↦ e.symm (e x)) = id from
        funext e.symm_apply_apply, Set.image_id] at h',
    fun h ↦ h.image e e.continuous.continuousOn⟩

private lemma isConnected_sdiff_singleton_of_isSimpleClosedCurve' {X : Type*} [TopologicalSpace X]
    {D : Set X} (hD : IsSimpleClosedCurve D) {x : X} (hx : x ∈ D) :
    IsConnected (D \ {x}) := by
  obtain ⟨φ⟩ := hD
  let u₀ : Circle := φ.symm ⟨x, hx⟩
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective u₀
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let gmap : ℝ → X := fun t ↦ (φ (Circle.exp t) : X)
  have hg_cont : Continuous gmap :=
    continuous_subtype_val.comp (φ.continuous.comp Circle.exp.continuous)
  have hconn : IsConnected (gmap '' Set.Ioo θ₀ (θ₀ + 2 * Real.pi)) :=
    (isConnected_Ioo (by linarith : θ₀ < θ₀ + 2 * Real.pi)).image gmap hg_cont.continuousOn
  suffices h : gmap '' Set.Ioo θ₀ (θ₀ + 2 * Real.pi) = D \ {x} from h ▸ hconn
  ext y
  constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    refine ⟨(φ (Circle.exp t)).2, fun heq ↦ ?_⟩
    have hce : Circle.exp t = Circle.exp θ₀ := by
      have h1 : φ (Circle.exp t) = ⟨x, hx⟩ := Subtype.ext heq
      have h2 := congrArg φ.symm h1
      rw [φ.symm_apply_apply] at h2
      exact h2.trans hθ₀.symm
    have hce_c : Complex.exp ((t : ℂ) * Complex.I) = Complex.exp ((θ₀ : ℂ) * Complex.I) :=
      congrArg Subtype.val hce
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hce_c
    have hkr : t = θ₀ + (k : ℝ) * (2 * Real.pi) := by
      have hrewrite : (k : ℂ) * (2 * ↑Real.pi * Complex.I) =
          (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hrewrite] at hk
      have h2 := congrArg Complex.im hk
      simpa using h2
    have hk_gt : (0 : ℤ) < k := by
      by_contra hle; push Not at hle
      have : (k : ℝ) ≤ 0 := by exact_mod_cast hle
      nlinarith
    have hk_lt : k < 1 := by
      by_contra hge; push Not at hge
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
      nlinarith
    omega
  · rintro ⟨hyD, hyx⟩
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective (φ.symm ⟨y, hyD⟩)
    let m : ℤ := ⌊(θ - θ₀) / (2 * Real.pi)⌋
    let t : ℝ := θ - (m : ℝ) * (2 * Real.pi)
    have ht_ge : θ₀ ≤ t := by
      have hm := Int.floor_le ((θ - θ₀) / (2 * Real.pi))
      have := (le_div_iff₀ h2pi).mp hm
      dsimp only [t]; linarith
    have ht_lt : t < θ₀ + 2 * Real.pi := by
      have hm := Int.lt_floor_add_one ((θ - θ₀) / (2 * Real.pi))
      have := (div_lt_iff₀ h2pi).mp hm
      dsimp only [t]; linarith
    have hexp_t : Circle.exp t = Circle.exp θ := by
      apply Subtype.ext
      change Complex.exp ((t : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I)
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-m, by push_cast; dsimp only [t]; push_cast; ring⟩
    have ht_gt : θ₀ < t := by
      refine lt_of_le_of_ne ht_ge fun heq ↦ hyx ?_
      have h1 : φ.symm ⟨y, hyD⟩ = φ.symm ⟨x, hx⟩ := by
        rw [← hθ, ← hexp_t, ← heq, hθ₀]
      exact congrArg Subtype.val (φ.symm.injective h1)
    refine ⟨t, ⟨ht_gt, ht_lt⟩, ?_⟩
    change (φ (Circle.exp t) : X) = y
    rw [hexp_t, hθ, φ.apply_symm_apply]

/-- If two essential curve classes on `HyperbolicSurface g hg` have canonical geodesics
intersecting in a single point, then the first curve is non-separating. -/
theorem isNonSeparatingCurve_of_inter_eq_one {g : ℕ} (hg : 2 ≤ g)
    {α β : EssentialCurveClass (HyperbolicSurface g hg)}
    (hcard : (geodesicSet hg α ∩ geodesicSet hg β).ncard = 1) :
    IsNonSeparatingCurve hg α := by
  rw [isNonSeparatingCurve_def]
  set A := geodesicSet hg α
  set B := geodesicSet hg β
  have hA_ne_B : A ≠ B := by
    intro hAB
    rw [hAB, Set.inter_self] at hcard
    obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp hcard
    exact not_isEssentialSimpleClosedCurve_singleton p (hp ▸ geodesicSet_isEssential hg β)
  obtain ⟨δ, hδ, hφ_oe, -, hφ_core⟩ :=
    exists_geodesicCollar_disjoint_openEmbedding hg α isClosed_empty (Set.disjoint_empty _)
  set rA := geodesicRep hg α
  set rB := geodesicRep hg β
  set eA := annularCoverHomeo hg rA.γ rA.mem rA.ne_one
  set pA := annularCoverProj hg rA.γ rA.mem rA.ne_one
  let φ : Circle × Set.Ioo (-δ) δ → HyperbolicSurface g hg :=
    fun q ↦ pA (eA.symm (q.1, q.2.1))
  have hφ_core' : φ '' (Set.univ ×ˢ {⟨(0 : ℝ), neg_lt_zero.mpr hδ, hδ⟩}) = A := hφ_core
  let U_neg : Set (HyperbolicSurface g hg) := φ '' (Set.univ ×ˢ {t : Set.Ioo (-δ) δ | t.1 < 0})
  let U_pos : Set (HyperbolicSurface g hg) := φ '' (Set.univ ×ˢ {t : Set.Ioo (-δ) δ | 0 < t.1})
  have hU_neg_conn : IsConnected U_neg := by
    have hI : IsConnected {t : Set.Ioo (-δ) δ | t.1 < 0} := by
      let j : Set.Ioo (-δ) 0 → Set.Ioo (-δ) δ := fun t ↦ ⟨t.1, t.2.1, t.2.2.trans hδ⟩
      have hj_rng : Set.range j = {t : Set.Ioo (-δ) δ | t.1 < 0} := by
        ext t; constructor
        · rintro ⟨s, rfl⟩; exact s.2.2
        · intro ht; exact ⟨⟨t.1, t.2.1, ht⟩, rfl⟩
      rw [← hj_rng]
      have : ConnectedSpace (Set.Ioo (-δ) 0) :=
        Subtype.connectedSpace (isConnected_Ioo (neg_lt_zero.mpr hδ))
      exact isConnected_range (Continuous.subtype_mk continuous_subtype_val _)
    exact (isConnected_univ.prod hI).image φ hφ_oe.continuous.continuousOn
  have hU_pos_conn : IsConnected U_pos := by
    have hI : IsConnected {t : Set.Ioo (-δ) δ | 0 < t.1} := by
      let j : Set.Ioo 0 δ → Set.Ioo (-δ) δ := fun t ↦ ⟨t.1, (neg_lt_zero.mpr hδ).trans t.2.1, t.2.2⟩
      have hj_rng : Set.range j = {t : Set.Ioo (-δ) δ | 0 < t.1} := by
        ext t; constructor
        · rintro ⟨s, rfl⟩; exact s.2.1
        · intro ht; exact ⟨⟨t.1, ht, t.2.2⟩, rfl⟩
      rw [← hj_rng]
      have : ConnectedSpace (Set.Ioo 0 δ) := Subtype.connectedSpace (isConnected_Ioo hδ)
      exact isConnected_range (Continuous.subtype_mk continuous_subtype_val _)
    exact (isConnected_univ.prod hI).image φ hφ_oe.continuous.continuousOn
  have hU_neg_sub : U_neg ⊆ Aᶜ := by
    rintro _ ⟨q, hq, rfl⟩ hmem
    rw [← hφ_core'] at hmem
    obtain ⟨q₀, hq₀, heq⟩ := hmem
    have hqq : q = q₀ := hφ_oe.injective heq.symm
    have h0 : q.2.1 = 0 := by rw [hqq]; exact congrArg Subtype.val hq₀.2
    have hq2 : q.2.1 < 0 := hq.2
    linarith
  have hU_pos_sub : U_pos ⊆ Aᶜ := by
    rintro _ ⟨q, hq, rfl⟩ hmem
    rw [← hφ_core'] at hmem
    obtain ⟨q₀, hq₀, heq⟩ := hmem
    have hqq : q = q₀ := hφ_oe.injective heq.symm
    have h0 : q.2.1 = 0 := by rw [hqq]; exact congrArg Subtype.val hq₀.2
    have hq2 : 0 < q.2.1 := hq.2
    linarith
  obtain ⟨δ₀, hδ₀, hne₀, hint₀, hcover⟩ :=
    exists_crossing_lift_of_inter_eq_one hg rA.mem rA.ne_one rB.mem rB.ne_one hA_ne_B hcard
  set hA := hyperbolicAxisFrame g hg rA.γ rA.mem rA.ne_one
  set hB := hyperbolicAxisFrame g hg rB.γ rB.mem rB.ne_one
  set Φ := crossCoordsHomeo hA (δ₀ * hB) hne₀ hint₀
  set x₀ := hyperbolicSurfaceProj g hg (Φ (0, 0))
  have hx₀_mem : x₀ ∈ A ∩ B := by
    refine ⟨?_, ?_⟩
    · rw [show A = closedGeodesicSet hg rA.γ rA.mem rA.ne_one from rfl,
        closedGeodesicSet_eq_image_hyperbolicAxis]
      exact ⟨Φ (0, 0), (crossCoordsHomeo_zero_mem hne₀ hint₀).1, rfl⟩
    · rw [show B = closedGeodesicSet hg rB.γ rB.mem rB.ne_one from rfl,
        closedGeodesicSet_eq_image_hyperbolicAxis]
      refine ⟨δ₀⁻¹ • Φ (0, 0), ?_,
        hyperbolicSurfaceProj_smul g hg ⟨δ₀⁻¹, Subgroup.inv_mem _ hδ₀⟩ (Φ (0, 0))⟩
      rw [hyperbolicAxis_def, mem_range_geodesicLine_iff, ← geodesicCoordR_mul_smul δ₀,
        smul_inv_smul, geodesicCoordR_crossCoordsHomeo_right]
  have hB_sdiff_sub : B \ {x₀} ⊆ Aᶜ := fun y ⟨hyB, hyx⟩ hyA ↦ hyx (hcover ⟨hyA, hyB⟩)
  have hB_sdiff_conn : IsConnected (B \ {x₀}) :=
    isConnected_sdiff_singleton_of_isSimpleClosedCurve' (geodesicSet_isEssential hg β).1 hx₀_mem.2
  have hpt : ∀ r : ℝ, |r| < δ → r ≠ 0 →
      hyperbolicSurfaceProj g hg (Φ (r, 0)) ∈ B \ {x₀} ∧
        (r < 0 → hyperbolicSurfaceProj g hg (Φ (r, 0)) ∈ U_neg) ∧
        (0 < r → hyperbolicSurfaceProj g hg (Φ (r, 0)) ∈ U_pos) := by
    intro r hr hne0
    have hrIoo : r ∈ Set.Ioo (-δ) δ := abs_lt.mp hr
    have hmemB : hyperbolicSurfaceProj g hg (Φ (r, 0)) ∈ B := by
      rw [show B = closedGeodesicSet hg rB.γ rB.mem rB.ne_one from rfl,
        closedGeodesicSet_eq_image_hyperbolicAxis]
      refine ⟨δ₀⁻¹ • Φ (r, 0), ?_,
        hyperbolicSurfaceProj_smul g hg ⟨δ₀⁻¹, Subgroup.inv_mem _ hδ₀⟩ (Φ (r, 0))⟩
      rw [hyperbolicAxis_def, mem_range_geodesicLine_iff, ← geodesicCoordR_mul_smul δ₀,
        smul_inv_smul, geodesicCoordR_crossCoordsHomeo_right]
    have hφ_eq : φ ((eA (annularCoverQuot hg rA.γ rA.mem rA.ne_one (Φ (r, 0)))).1,
        ⟨r, hrIoo⟩) = hyperbolicSurfaceProj g hg (Φ (r, 0)) := by
      have hcoord := annularCoverHomeo_apply_geodesicCoord hg rA.mem rA.ne_one (Φ (r, 0))
      have h2 : (eA (annularCoverQuot hg rA.γ rA.mem rA.ne_one (Φ (r, 0)))).2 = r := by
        change (annularCoverHomeo hg rA.γ rA.mem rA.ne_one _).2 = r
        rw [hcoord, geodesicCoordR_crossCoordsHomeo_left]
      have hpair : ((eA (annularCoverQuot hg rA.γ rA.mem rA.ne_one (Φ (r, 0)))).1, r) =
          eA (annularCoverQuot hg rA.γ rA.mem rA.ne_one (Φ (r, 0))) :=
        Prod.ext rfl h2.symm
      change pA (eA.symm ((eA (annularCoverQuot hg rA.γ rA.mem rA.ne_one (Φ (r, 0)))).1, r)) = _
      rw [hpair, eA.symm_apply_apply]
      exact annularCoverProj_quot hg rA.mem rA.ne_one (Φ (r, 0))
    have hneg : r < 0 → hyperbolicSurfaceProj g hg (Φ (r, 0)) ∈ U_neg := fun hlt ↦
      ⟨(_, ⟨r, hrIoo⟩), ⟨trivial, hlt⟩, hφ_eq⟩
    have hpos : 0 < r → hyperbolicSurfaceProj g hg (Φ (r, 0)) ∈ U_pos := fun hgt ↦
      ⟨(_, ⟨r, hrIoo⟩), ⟨trivial, hgt⟩, hφ_eq⟩
    have hnotA : hyperbolicSurfaceProj g hg (Φ (r, 0)) ∉ A := by
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact hU_neg_sub (hneg hlt)
      · exact hU_pos_sub (hpos hgt)
    exact ⟨⟨hmemB, fun heq ↦ hnotA (heq ▸ hx₀_mem.1)⟩, hneg, hpos⟩
  have h1 := hpt (-(δ / 2)) (by rw [abs_neg, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
    (neg_ne_zero.mpr (half_pos hδ).ne')
  have h2 := hpt (δ / 2) (by rw [abs_of_pos (half_pos hδ)]; exact half_lt_self hδ) (half_pos hδ).ne'
  let C : Set (HyperbolicSurface g hg) := U_neg ∪ (B \ {x₀}) ∪ U_pos
  have hC_conn : IsConnected C :=
    (hU_neg_conn.union ⟨_, h1.2.1 (neg_lt_zero.mpr (half_pos hδ)), h1.1⟩ hB_sdiff_conn).union
      ⟨_, Or.inr h2.1, h2.2.2 (half_pos hδ)⟩ hU_pos_conn
  have hC_sub : C ⊆ Aᶜ :=
    Set.union_subset (Set.union_subset hU_neg_sub hB_sdiff_sub) hU_pos_sub
  refine ⟨hC_conn.nonempty.mono hC_sub, ?_⟩
  intro V₁ V₂ hV₁ hV₂ hcov hne1 hne2
  by_contra hdisjV
  rw [Set.not_nonempty_iff_eq_empty] at hdisjV
  have hC_cov : C ⊆ V₁ ∪ V₂ := hC_sub.trans hcov
  have hC_side : C ⊆ V₁ ∨ C ⊆ V₂ := by
    by_cases h1C : (C ∩ V₁).Nonempty
    · by_cases h2C : (C ∩ V₂).Nonempty
      · obtain ⟨y, hyC, hy1, hy2⟩ := hC_conn.isPreconnected V₁ V₂ hV₁ hV₂ hC_cov h1C h2C
        have : y ∈ Aᶜ ∩ (V₁ ∩ V₂) := ⟨hC_sub hyC, hy1, hy2⟩
        rw [hdisjV] at this; exact (Set.notMem_empty y this).elim
      · left; intro y hyC
        rcases hC_cov hyC with hy1 | hy2
        · exact hy1
        · exact False.elim (h2C ⟨y, hyC, hy2⟩)
    · right; intro y hyC
      rcases hC_cov hyC with hy1 | hy2
      · exact False.elim (h1C ⟨y, hyC, hy1⟩)
      · exact hy2
  have hsep : ∀ W₁ W₂ : Set (HyperbolicSurface g hg),
      IsOpen W₁ → IsOpen W₂ → Aᶜ ⊆ W₁ ∪ W₂ → Aᶜ ∩ (W₁ ∩ W₂) = ∅ →
      (Aᶜ ∩ W₂).Nonempty → C ⊆ W₁ → False := by
    intro W₁ W₂ hW₁ hW₂ hWcov hWdisj hW₂ne hCW₁
    have hA_closed : IsClosed A := (geodesicSet_isEssential hg α).1.isCompact.isClosed
    let W₂' : Set (HyperbolicSurface g hg) := W₂ ∩ Aᶜ
    have hW₂'_open : IsOpen W₂' := hW₂.inter hA_closed.isOpen_compl
    let W₁' : Set (HyperbolicSurface g hg) := (W₁ ∩ Aᶜ) ∪ Set.range φ
    have hW₁'_open : IsOpen W₁' := (hW₁.inter hA_closed.isOpen_compl).union hφ_oe.isOpen_range
    have hW_disj : Disjoint W₁' W₂' := by
      rw [Set.disjoint_left]
      rintro y (⟨hy1, hyAc⟩ | ⟨q, rfl⟩) ⟨hy2, hyAc'⟩
      · have : y ∈ Aᶜ ∩ (W₁ ∩ W₂) := ⟨hyAc, hy1, hy2⟩
        rw [hWdisj] at this; exact (Set.notMem_empty y this).elim
      · rcases lt_trichotomy q.2.1 0 with hlt | heq0 | hgt
        · have hy1 : φ q ∈ W₁ := hCW₁ (Or.inl (Or.inl ⟨q, ⟨trivial, hlt⟩, rfl⟩))
          have : φ q ∈ Aᶜ ∩ (W₁ ∩ W₂) := ⟨hyAc', hy1, hy2⟩
          rw [hWdisj] at this; exact (Set.notMem_empty _ this).elim
        · exact hyAc' (hφ_core' ▸ ⟨q, ⟨trivial, Subtype.ext heq0⟩, rfl⟩)
        · have hy1 : φ q ∈ W₁ := hCW₁ (Or.inr ⟨q, ⟨trivial, hgt⟩, rfl⟩)
          have : φ q ∈ Aᶜ ∩ (W₁ ∩ W₂) := ⟨hyAc', hy1, hy2⟩
          rw [hWdisj] at this; exact (Set.notMem_empty _ this).elim
    have hW_cov : Set.univ ⊆ W₁' ∪ W₂' := fun y _ ↦ by
      by_cases hyA : y ∈ A
      · left; right; rw [← hφ_core'] at hyA; obtain ⟨q, _, rfl⟩ := hyA; exact ⟨q, rfl⟩
      · rcases hWcov hyA with hy1 | hy2
        · left; left; exact ⟨hy1, hyA⟩
        · right; exact ⟨hy2, hyA⟩
    have hW₁'_ne : (Set.univ ∩ W₁').Nonempty := by
      obtain ⟨y, hy⟩ := (geodesicSet_isEssential hg α).1.nonempty
      rw [← hφ_core] at hy; obtain ⟨q, _, rfl⟩ := hy
      exact ⟨φ q, trivial, Or.inr ⟨q, rfl⟩⟩
    have hW₂'_ne : (Set.univ ∩ W₂').Nonempty := by
      obtain ⟨y, hyAc, hy2⟩ := hW₂ne; exact ⟨y, trivial, hy2, hyAc⟩
    obtain ⟨y, _, hy1, hy2⟩ :=
      isPreconnected_univ W₁' W₂' hW₁'_open hW₂'_open hW_cov hW₁'_ne hW₂'_ne
    exact Set.disjoint_left.mp hW_disj hy1 hy2
  rcases hC_side with hC1 | hC2
  · exact hsep V₁ V₂ hV₁ hV₂ hcov hdisjV hne2 hC1
  · exact hsep V₂ V₁ hV₂ hV₁ (by rwa [Set.union_comm])
      (by rwa [Set.inter_comm V₂ V₁]) hne1 hC2

end NonSeparating

end TopologicalSpace
