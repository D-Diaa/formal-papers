module

public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.TwistAction

import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import PaperLib.Topology.Path.Arc
import PaperLib.Topology.Path.ArcConnected
import PaperLib.Topology.Path.FirstHit
import PaperLib.Topology.SurfaceMappingClass.GeodesicBigon
import PaperLib.Topology.SurfaceMappingClass.GeodesicIsotopy
import PaperLib.Topology.SurfaceMappingClass.GeodesicLift
import PaperLib.Topology.SurfaceMappingClass.PlanarPolygonal
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.TwistArcRemoval
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.TwistCollarCrossing

/-!
# Collar Dual Loops and Non-Separation Transfer on Hyperbolic Surfaces

Point-set topological infrastructure supporting relative non-separating curve chains on
`TopologicalSpace.HyperbolicSurface g hg` (`2 ≤ g`):

- `TopologicalSpace.isNowhereDense_geodesicSet`, `TopologicalSpace.dense_compl_biUnion_geodesicSet`:
  every canonical closed geodesic is nowhere dense, so the complement of any finite union is dense.
- `TopologicalSpace.isOpenEmbedding_of_continuous_injective_collar`: invariance of domain for
  continuous injective collar maps `Circle × Set.Ioo (-η) η → HyperbolicSurface g hg`.
- `TopologicalSpace.exists_crossing_loop_of_openCollar_connected`: constructs an injective dual
  loop crossing a collared curve once transversely inside a connected complement.
- `TopologicalSpace.isEssential_of_isConnected_compl_union`: any simple closed curve disjoint from
  an essential geodesic and a finite geodesic system `F` with connected complement in `Kᶜ` is
  essential.
- `TopologicalSpace.exists_dual_and_nonSeparatingRel_of_openCollar`: transfers non-separation
  relative to `F` from a collared simple closed curve to its canonical geodesic representative.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set TauCeti TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TopologicalSpace

/-! ### Section 1: Nowhere-Density, Collar Invariance of Domain, and Dual Loops -/

section CollarDual

/-- Every canonical closed geodesic `geodesicSet hg α` has empty interior, hence is nowhere
dense in `HyperbolicSurface g hg`. -/
theorem isNowhereDense_geodesicSet {g : ℕ} (hg : 2 ≤ g)
    (α : EssentialCurveClass (HyperbolicSurface g hg)) :
    IsNowhereDense (geodesicSet hg α) := by
  rw [(isClosed_geodesicSet hg α).isNowhereDense_iff]
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨δ, hδ, hφ_oe, -, hφ_core⟩ :=
    exists_geodesicCollar_disjoint_openEmbedding hg α isClosed_empty (Set.disjoint_empty _)
  set rA := geodesicRep hg α
  set eA := annularCoverHomeo hg rA.γ rA.mem rA.ne_one
  set pA := annularCoverProj hg rA.γ rA.mem rA.ne_one
  let φ : Circle × Set.Ioo (-δ) δ → HyperbolicSurface g hg :=
    fun q ↦ pA (eA.symm (q.1, q.2.1))
  have hxA : x ∈ geodesicSet hg α := interior_subset hx
  rw [← hφ_core] at hxA
  obtain ⟨⟨u, r₀⟩, ⟨-, hr₀⟩, rfl⟩ := hxA
  have hr₀_eq : r₀ = ⟨0, neg_lt_zero.mpr hδ, hδ⟩ := hr₀
  subst hr₀_eq
  have hpre_open : IsOpen (φ ⁻¹' interior (geodesicSet hg α)) :=
    isOpen_interior.preimage hφ_oe.continuous
  have hpre_mem : (u, (⟨0, neg_lt_zero.mpr hδ, hδ⟩ : Set.Ioo (-δ) δ)) ∈
      φ ⁻¹' interior (geodesicSet hg α) := hx
  have hcont : Continuous (fun r : Set.Ioo (-δ) δ ↦ (u, r)) :=
    continuous_const.prodMk continuous_id
  have hopen_r : IsOpen ((fun r : Set.Ioo (-δ) δ ↦ (u, r)) ⁻¹'
      (φ ⁻¹' interior (geodesicSet hg α))) := hpre_open.preimage hcont
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_r ⟨0, neg_lt_zero.mpr hδ, hδ⟩ hpre_mem
  let t : ℝ := min (ε / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (half_pos hε) (half_pos hδ)
  have ht_lt_δ : t < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have ht_lt_ε : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  let r₁ : Set.Ioo (-δ) δ := ⟨t, by linarith, ht_lt_δ⟩
  have hr₁_mem : r₁ ∈ Metric.ball (⟨0, neg_lt_zero.mpr hδ, hδ⟩ : Set.Ioo (-δ) δ) ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact ht_lt_ε
  have hmemA : φ (u, r₁) ∈ geodesicSet hg α := interior_subset (hball hr₁_mem)
  rw [← hφ_core] at hmemA
  obtain ⟨⟨u', r'⟩, ⟨-, hr'⟩, heq⟩ := hmemA
  have hrr := congrArg (fun p : Circle × Set.Ioo (-δ) δ ↦ p.2.1) (hφ_oe.injective heq)
  have h0 : r'.1 = 0 := congrArg Subtype.val hr'
  linarith [hrr, h0, ht_pos]

/-- The complement of any finite union of canonical closed geodesics is dense in
`HyperbolicSurface g hg`. -/
theorem dense_compl_biUnion_geodesicSet {g : ℕ} (hg : 2 ≤ g)
    (F : Finset (EssentialCurveClass (HyperbolicSurface g hg))) :
    Dense ((⋃ γ ∈ F, geodesicSet hg γ)ᶜ) := by
  have hnd : IsNowhereDense (⋃ γ ∈ F, geodesicSet hg γ) := by
    classical
    induction F using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
      exact isNowhereDense_empty
    | @insert α s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (isNowhereDense_geodesicSet hg α).union ih
  have hcl : IsClosed (⋃ γ ∈ F, geodesicSet hg γ) :=
    F.finite_toSet.isClosed_biUnion fun γ _ ↦ isClosed_geodesicSet hg γ
  rw [dense_iff_closure_eq, closure_compl, hcl.isNowhereDense_iff.mp hnd, Set.compl_empty]

/-- Invariance of domain for collar maps: every continuous injective map
`e : Circle × Set.Ioo (-η) η → HyperbolicSurface g hg` (`0 < η`) is an open embedding. -/
theorem isOpenEmbedding_of_continuous_injective_collar {g : ℕ} (hg : 2 ≤ g)
    {η : ℝ}
    {e : Circle × Set.Ioo (-η) η → HyperbolicSurface g hg}
    (he_cont : Continuous e) (he_inj : Function.Injective e) :
    Topology.IsOpenEmbedding e := by
  classical
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap he_cont he_inj fun W hW ↦ ?_
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p₀, hp₀W, rfl⟩
  -- Local homeomorphism near `e p₀` into `ℍ ⊆ ℂ` via the covering projection.
  obtain ⟨z₀, hz₀⟩ := hyperbolicSurfaceProj_surjective g hg (e p₀)
  obtain ⟨φ_loc, hz₀_src, hφ_loc_eq⟩ :=
    (isCoveringMap_hyperbolicSurfaceProj g hg).isLocalHomeomorph z₀
  have hep₀_tgt : e p₀ ∈ φ_loc.target := by
    rw [← hz₀, congrFun hφ_loc_eq z₀]
    exact φ_loc.map_source hz₀_src
  -- Embed `Circle × Ioo (-η) η` into `ℂ` as an open annulus.
  let cMap : Circle × Set.Ioo (-η) η → ℂ :=
    fun q ↦ (circleProdRealHomeomorphComplZero (q.1, q.2.1) : ℂ)
  have hcMap_oe : Topology.IsOpenEmbedding cMap := by
    let incl : Circle × Set.Ioo (-η) η → Circle × ℝ := fun q ↦ (q.1, q.2.1)
    have hincl : Topology.IsOpenEmbedding incl :=
      Topology.IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal
    exact (isOpen_ne (x := (0 : ℂ))).isOpenEmbedding_subtypeVal.comp
      (circleProdRealHomeomorphComplZero.isOpenEmbedding.comp hincl)
  let W₁ : Set (Circle × Set.Ioo (-η) η) := W ∩ e ⁻¹' φ_loc.target
  have hW₁_open : IsOpen W₁ := hW.inter (φ_loc.open_target.preimage he_cont)
  have hp₀_W₁ : p₀ ∈ W₁ := ⟨hp₀W, hep₀_tgt⟩
  let U : Set ℂ := cMap '' W₁
  have hU_open : IsOpen U := hcMap_oe.isOpenMap W₁ hW₁_open
  let hEmb := hcMap_oe.isEmbedding.toHomeomorph
  have hEmb_symm_val : ∀ w : ↥(Set.range cMap), cMap (hEmb.symm w) = w.1 := fun w ↦
    congrArg Subtype.val (hEmb.apply_symm_apply w)
  let eU : ↥U ≃ₜ ↥W₁ :=
    { toFun := fun w ↦
        ⟨hEmb.symm ⟨w.1, by obtain ⟨q, _, hq⟩ := w.2; exact ⟨q, hq⟩⟩, by
          obtain ⟨q, hqW₁, hq⟩ := w.2
          have heq : hEmb.symm ⟨w.1, ⟨q, hq⟩⟩ = q :=
            hcMap_oe.injective ((hEmb_symm_val ⟨w.1, ⟨q, hq⟩⟩).trans hq.symm)
          rwa [heq]⟩
      invFun := fun q ↦ ⟨cMap q.1, ⟨q.1, q.2, rfl⟩⟩
      left_inv := fun w ↦ Subtype.ext (hEmb_symm_val ⟨w.1, by
        obtain ⟨q, _, hq⟩ := w.2; exact ⟨q, hq⟩⟩)
      right_inv := fun q ↦ Subtype.ext (hcMap_oe.injective (hEmb_symm_val ⟨cMap q.1, ⟨q.1, rfl⟩⟩))
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine hEmb.symm.continuous.comp (continuous_subtype_val.subtype_mk ?_)
        intro w; obtain ⟨q, _, hq⟩ := w.2; exact ⟨q, hq⟩
      continuous_invFun := (hcMap_oe.continuous.comp continuous_subtype_val).subtype_mk _ }
  let gMap : ℂ → ℂ := fun w ↦ if hw : w ∈ U then (φ_loc.symm (e (eU ⟨w, hw⟩).1) : ℂ) else 0
  have hgMap_cont : ContinuousOn gMap U := by
    have hcont' : Continuous (fun w : ↥U ↦ (φ_loc.symm (e (eU w).1) : ℂ)) :=
      UpperHalfPlane.continuous_coe.comp <|
        φ_loc.continuousOn_symm.comp_continuous
          (he_cont.comp (continuous_subtype_val.comp eU.continuous))
          fun w ↦ (eU w).2.2
    rw [continuousOn_iff_continuous_domRestrict]
    exact hcont'.congr fun w ↦ by simp [gMap, w.2]
  have hgMap_inj : Set.InjOn gMap U := fun w₁ hw₁ w₂ hw₂ h ↦ by
    simp only [gMap, hw₁, hw₂, ↓reduceDIte] at h
    have hℍ : φ_loc.symm (e (eU ⟨w₁, hw₁⟩).1) = φ_loc.symm (e (eU ⟨w₂, hw₂⟩).1) :=
      UpperHalfPlane.coe_injective h
    have he1 : e (eU ⟨w₁, hw₁⟩).1 = e (eU ⟨w₂, hw₂⟩).1 := by
      have h1 := φ_loc.right_inv (eU ⟨w₁, hw₁⟩).2.2
      have h2 := φ_loc.right_inv (eU ⟨w₂, hw₂⟩).2.2
      rw [← h1, ← h2, hℍ]
    exact congrArg Subtype.val (eU.injective (Subtype.ext (he_inj he1)))
  have hgMap_open : IsOpen (gMap '' U) :=
    hU_open.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) hgMap_cont hgMap_inj rfl
  let V : Set (HyperbolicSurface g hg) :=
    φ_loc.target ∩ (fun x ↦ (φ_loc.symm x : ℂ)) ⁻¹' (gMap '' U)
  have hV_open : IsOpen V :=
    φ_loc.isOpen_inter_preimage_symm (hgMap_open.preimage UpperHalfPlane.continuous_coe)
  have hep₀_V : e p₀ ∈ V := ⟨hep₀_tgt, ⟨(eU.symm ⟨p₀, hp₀_W₁⟩).1, (eU.symm ⟨p₀, hp₀_W₁⟩).2, by
    simp only [gMap, (eU.symm ⟨p₀, hp₀_W₁⟩).2, ↓reduceDIte, Subtype.coe_eta, eU.apply_symm_apply]⟩⟩
  have hV_sub : V ⊆ e '' W := by
    rintro x ⟨hx_tgt, ⟨w, hwU, hw⟩⟩
    simp only [gMap, hwU, ↓reduceDIte] at hw
    have hℍ : φ_loc.symm (e (eU ⟨w, hwU⟩).1) = φ_loc.symm x := UpperHalfPlane.coe_injective hw
    have hx_eq : e (eU ⟨w, hwU⟩).1 = x := by
      rw [← φ_loc.right_inv (eU ⟨w, hwU⟩).2.2, ← φ_loc.right_inv hx_tgt, hℍ]
    exact ⟨(eU ⟨w, hwU⟩).1, (eU ⟨w, hwU⟩).2.1, hx_eq⟩
  exact Filter.mem_of_superset (hV_open.mem_nhds hep₀_V) hV_sub

/-- Given a closed set `K` and an open-embedding collar `e : Circle × Ioo (-δ) δ → S` disjoint from
`K` whose core `C = e '' (univ ×ˢ {0})` satisfies `IsConnected (C ∪ K)ᶜ`, construct an injective
loop `ζ : C(Circle, S)` disjoint from `K` meeting `C` only at `e (1, 0)` and crossing `e`
radially from the negative side to the positive side near `1 : Circle`. -/
theorem exists_crossing_loop_of_openCollar_connected {g : ℕ} (hg : 2 ≤ g)
    {K : Set (HyperbolicSurface g hg)} (hK_closed : IsClosed K)
    {δ : ℝ} (hδ : 0 < δ)
    {e : Circle × Set.Ioo (-δ) δ → HyperbolicSurface g hg}
    (he_oe : Topology.IsOpenEmbedding e)
    (he_disjK : Disjoint (Set.range e) K)
    (hconn : IsConnected
      ((e '' (Set.univ ×ˢ {⟨(0 : ℝ), neg_lt_zero.mpr hδ, hδ⟩}) ∪ K)ᶜ)) :
    ∃ (ζ : C(Circle, HyperbolicSurface g hg)) (η : ℝ),
      0 < η ∧ η < 1 / 2 ∧
      Function.Injective ζ ∧
      Disjoint (Set.range ζ) K ∧
      Set.range ζ ∩ e '' (Set.univ ×ˢ {⟨(0 : ℝ), neg_lt_zero.mpr hδ, hδ⟩}) = {ζ 1} ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) η,
        ζ (Circle.exp (2 * Real.pi * t)) ∈
          e '' (Set.univ ×ˢ {r : Set.Ioo (-δ) δ | 0 < r.1})) ∧
      (∀ t ∈ Set.Ioo (-η) (0 : ℝ),
        ζ (Circle.exp (2 * Real.pi * t)) ∈
          e '' (Set.univ ×ˢ {r : Set.Ioo (-δ) δ | r.1 < 0})) := by
  have : LocallyPathConnectedSpace (HyperbolicSurface g hg) :=
    locallyPathConnectedSpace_hyperbolicSurface hg
  set C : Set (HyperbolicSurface g hg) :=
    e '' (Set.univ ×ˢ {⟨(0 : ℝ), neg_lt_zero.mpr hδ, hδ⟩})
  have hC_closed : IsClosed C :=
    ((isCompact_univ.prod isCompact_singleton).image he_oe.continuous).isClosed
  set W : Set (HyperbolicSurface g hg) := (C ∪ K)ᶜ
  have hW_open : IsOpen W := (hC_closed.union hK_closed).isOpen_compl
  have hW_pc : IsPathConnected W := hW_open.isConnected_iff_isPathConnected.mp hconn
  have he_W : ∀ (u : Circle) (r : Set.Ioo (-δ) δ), r.1 ≠ 0 → e (u, r) ∈ W := by
    intro u r hr hCK
    rcases hCK with hC | hKm
    · obtain ⟨⟨_, r'⟩, ⟨-, hr'⟩, heq⟩ := hC
      have h1 := congrArg (fun p : Circle × Set.Ioo (-δ) δ ↦ p.2.1) (he_oe.injective heq)
      exact hr (h1.symm.trans (congrArg Subtype.val hr'))
    · exact Set.disjoint_left.mp he_disjK ⟨(u, r), rfl⟩ hKm
  let pPos : HyperbolicSurface g hg := e (1, ⟨δ / 2, by linarith, by linarith⟩)
  let pNeg : HyperbolicSurface g hg := e (1, ⟨-(δ / 2), by linarith, by linarith⟩)
  have hpPos_W : pPos ∈ W := he_W 1 _ (half_pos hδ).ne'
  have hpNeg_W : pNeg ∈ W := he_W 1 _ (neg_lt_zero.mpr (half_pos hδ)).ne
  have hp_ne : pPos ≠ pNeg := fun h ↦ by
    have h1 := congrArg (fun p : Circle × Set.Ioo (-δ) δ ↦ p.2.1) (he_oe.injective h)
    dsimp only at h1; linarith
  obtain ⟨γ, hγ_inj, hγ_W⟩ := hW_pc.exists_injective_path hpPos_W hpNeg_W hp_ne
  -- Find `δ₀ ∈ (0, δ / 2)` such that `e '' (univ ×ˢ [-δ₀, δ₀])` is disjoint from `Set.range γ`.
  have hpre_open : IsOpen (e ⁻¹' (Set.range γ)ᶜ) :=
    (isCompact_range γ.continuous).isClosed.isOpen_compl.preimage he_oe.continuous
  have htube : Set.univ ×ˢ ({⟨(0 : ℝ), neg_lt_zero.mpr hδ, hδ⟩} : Set (Set.Ioo (-δ) δ)) ⊆
      e ⁻¹' (Set.range γ)ᶜ := by
    rintro p hp hrg
    exact (hγ_W hrg) (Or.inl ⟨p, hp, rfl⟩)
  obtain ⟨U, V, -, hV, hsubU, h0V, hUV⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton hpre_open htube
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hV ⟨0, neg_lt_zero.mpr hδ, hδ⟩ (h0V rfl)
  set δ₀ : ℝ := min (δ₁ / 2) (δ / 4)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ₁) (by linarith)
  have hδ₀_lt_half : δ₀ < δ / 2 := (min_le_right _ _).trans_lt (by linarith)
  have hδ₀_lt_δ₁ : δ₀ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁)
  have hγ_avoid_slab :
      ∀ (u : Circle) (r : Set.Ioo (-δ) δ), |r.1| ≤ δ₀ → e (u, r) ∉ Set.range γ := by
    intro u r hr
    refine hUV ⟨hsubU trivial, hball ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt hr hδ₀_lt_δ₁
  -- Closed disjoint radial segments `S₁` on `+`-side and `S₂` on `-`-side.
  let fS₁ : Set.Icc δ₀ (δ / 2) → HyperbolicSurface g hg :=
    fun r ↦ e (1, ⟨r.1, by linarith [r.2.1], by linarith [r.2.2]⟩)
  let fS₂ : Set.Icc δ₀ (δ / 2) → HyperbolicSurface g hg :=
    fun r ↦ e (1, ⟨-r.1, by linarith [r.2.2], by linarith [r.2.1]⟩)
  have hfS₁_cont : Continuous fS₁ := he_oe.continuous.comp <|
    continuous_const.prodMk (continuous_induced_rng.mpr continuous_subtype_val)
  have hfS₂_cont : Continuous fS₂ := he_oe.continuous.comp <|
    continuous_const.prodMk (continuous_induced_rng.mpr continuous_subtype_val.neg)
  set S₁ : Set (HyperbolicSurface g hg) := Set.range fS₁
  set S₂ : Set (HyperbolicSurface g hg) := Set.range fS₂
  have hS₁_closed : IsClosed S₁ := (isCompact_range hfS₁_cont).isClosed
  have hS₂_closed : IsClosed S₂ := (isCompact_range hfS₂_cont).isClosed
  have hS₁₂_disj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦ by
    have h1 := congrArg (fun p : Circle × Set.Ioo (-δ) δ ↦ p.2.1)
      (he_oe.injective (hr₁.trans hr₂.symm))
    dsimp only at h1; linarith [r₁.2.1, r₂.2.1]
  obtain ⟨a, b, hab, ha_fr, hb_fr, -, hmid_avoid⟩ :=
    γ.exists_subpath_between_disjoint_isClosed hS₁_closed hS₂_closed hS₁₂_disj
      ⟨⟨δ / 2, hδ₀_lt_half.le, le_rfl⟩, rfl⟩ ⟨⟨δ / 2, hδ₀_lt_half.le, le_rfl⟩, rfl⟩
  obtain ⟨⟨r₁, hr₁_Icc⟩, hr₁_eq⟩ := hS₁_closed.frontier_subset ha_fr
  obtain ⟨⟨r₂, hr₂_Icc⟩, hr₂_eq⟩ := hS₂_closed.frontier_subset hb_fr
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le hδ₀_pos hr₁_Icc.1
  have hr₂_pos : 0 < r₂ := lt_of_lt_of_le hδ₀_pos hr₂_Icc.1
  -- Build `P₁` from `e (1, 0)` to `γ b` (`+` radial then `mid`), and `P₂` back via `-` radial.
  let p₀ : HyperbolicSurface g hg := e (1, ⟨0, neg_lt_zero.mpr hδ, hδ⟩)
  let segPos : Path p₀ (γ a) :=
    { toFun := fun t ↦ e (1, ⟨(t : ℝ) * r₁, by nlinarith [t.2.1, hr₁_pos],
        by nlinarith [t.2.2, hr₁_Icc.2]⟩)
      continuous_toFun := he_oe.continuous.comp <| continuous_const.prodMk <|
        continuous_induced_rng.mpr (continuous_subtype_val.mul continuous_const)
      source' := by congr 2; ext; simp
      target' := by simpa [fS₁] using hr₁_eq }
  let mid : Path (γ a) (γ b) := γ.subpath a b
  let segNeg : Path (γ b) p₀ :=
    { toFun := fun t ↦ e (1, ⟨-((1 - (t : ℝ)) * r₂), by nlinarith [t.2.1, hr₂_Icc.2],
        by nlinarith [t.2.2, hr₂_pos]⟩)
      continuous_toFun := he_oe.continuous.comp <| continuous_const.prodMk <|
        continuous_induced_rng.mpr
          ((continuous_const.sub continuous_subtype_val).mul continuous_const).neg
      source' := by simpa [fS₂] using hr₂_eq
      target' := by congr 2; ext; simp }
  have hsegPos_inj : Function.Injective segPos := fun t u h ↦ by
    have h1 := congrArg (fun p : Circle × Set.Ioo (-δ) δ ↦ p.2.1) (he_oe.injective h)
    exact Subtype.ext (mul_right_cancel₀ hr₁_pos.ne' h1)
  have hmid_inj : Function.Injective mid := (Path.injective_subpath_iff hγ_inj a b).mpr hab.ne
  have hsegNeg_inj : Function.Injective segNeg := fun t u h ↦ by
    have h1 := congrArg (fun p : Circle × Set.Ioo (-δ) δ ↦ p.2.1) (he_oe.injective h)
    dsimp only at h1; exact Subtype.ext (by nlinarith)
  have hmeet₁ : Set.range segPos ∩ Set.range mid = {γ a} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨t, rfl⟩, ⟨u, hu⟩⟩
      by_cases hu0 : u = 0
      · rw [hu0, mid.source] at hu; exact hu.symm
      · by_cases hu1 : u = 1
        · rw [hu1, mid.target] at hu
          exfalso
          have h1 := congrArg (fun p : Circle × Set.Ioo (-δ) δ ↦ p.2.1)
            (he_oe.injective (hu.symm.trans hr₂_eq.symm))
          dsimp only [fS₂] at h1; nlinarith [t.2.1, hr₁_pos, hr₂_pos]
        · have hu_Ioo : u ∈ Set.Ioo (0 : I) 1 :=
            ⟨lt_of_le_of_ne u.2.1 (fun h ↦ hu0 (Subtype.ext (congrArg Subtype.val h).symm)),
             lt_of_le_of_ne u.2.2 (fun h ↦ hu1 (Subtype.ext (congrArg Subtype.val h)))⟩
          by_cases htr : (t : ℝ) * r₁ ≤ δ₀
          · exact False.elim (hγ_avoid_slab 1 _
              (by rw [abs_of_nonneg (mul_nonneg t.2.1 hr₁_pos.le)]; exact htr) ⟨_, hu⟩)
          · push Not at htr
            exact False.elim (hmid_avoid u hu_Ioo (Or.inl
              ⟨⟨(t : ℝ) * r₁, htr.le, by nlinarith [t.2.2, hr₁_Icc.2]⟩, hu.symm⟩))
    · rintro rfl; exact ⟨segPos.target_mem_range, mid.source_mem_range⟩
  let P₁ : Path p₀ (γ b) := segPos.trans mid
  have hP₁_inj : Function.Injective P₁ :=
    injective_path_trans_of_inter_singleton hsegPos_inj hmid_inj hmeet₁
  have hP₁₂_inter : Set.range P₁ ∩ Set.range segNeg = {p₀, γ b} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨t, rfl⟩, ⟨v, hv⟩⟩
      dsimp only [P₁]; rw [Path.trans_apply] at hv ⊢
      split_ifs at hv ⊢ with ht
      · have h1 := congrArg (fun p : Circle × Set.Ioo (-δ) δ ↦ p.2.1) (he_oe.injective hv)
        dsimp only at h1
        have h0 : 2 * (t : ℝ) = 0 := by nlinarith [t.2.1, v.2.2, hr₁_pos, hr₂_pos]
        left; change e (1, _) = e (1, _); congr 2; ext; dsimp; rw [h0, zero_mul]
      · set u : I := ⟨2 * (t : ℝ) - 1, ⟨by linarith, by linarith [t.2.2]⟩⟩
        by_cases hu0 : u = 0
        · rw [hu0, mid.source] at hv
          exfalso
          have h1 := congrArg (fun p : Circle × Set.Ioo (-δ) δ ↦ p.2.1)
            (he_oe.injective (hr₁_eq.trans hv.symm))
          dsimp only [fS₁] at h1; nlinarith [v.2.2, hr₁_pos, hr₂_pos]
        · by_cases hu1 : u = 1
          · rw [hu1]; exact Or.inr mid.target
          · have hu_Ioo : u ∈ Set.Ioo (0 : I) 1 :=
              ⟨lt_of_le_of_ne u.2.1 (fun h ↦ hu0 (Subtype.ext (congrArg Subtype.val h).symm)),
               lt_of_le_of_ne u.2.2 (fun h ↦ hu1 (Subtype.ext (congrArg Subtype.val h)))⟩
            by_cases hvr : (1 - (v : ℝ)) * r₂ ≤ δ₀
            · exact False.elim (hγ_avoid_slab 1 _
                (by
                  rw [abs_neg, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr v.2.2) hr₂_pos.le)]
                  exact hvr)
                ⟨_, hv.symm⟩)
            · push Not at hvr
              exact False.elim (hmid_avoid u hu_Ioo (Or.inr
                ⟨⟨(1 - (v : ℝ)) * r₂, hvr.le, by nlinarith [v.2.1, hr₂_Icc.2]⟩, hv⟩))
    · rintro (rfl | rfl)
      · exact ⟨P₁.source_mem_range, segNeg.target_mem_range⟩
      · exact ⟨P₁.target_mem_range, segNeg.source_mem_range⟩
  let ζ : C(Circle, HyperbolicSurface g hg) := loopToCircle (P₁.trans segNeg)
  have hζ_inj : Function.Injective ζ :=
    injective_loopToCircle_of_paths hP₁_inj hsegNeg_inj hP₁₂_inter
  have hζ_1 : ζ 1 = p₀ := by
    have h0 := loopToCircle_apply_exp_of_mem_Icc (P₁.trans segNeg)
      (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
    rw [show (2 * Real.pi * (0 : ℝ) : ℝ) = 0 by ring, Circle.exp_zero] at h0
    exact h0.trans (P₁.trans segNeg).source
  refine ⟨ζ, 1 / 8, by norm_num, by norm_num, hζ_inj, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro x hx_rg hxK
    rw [range_loopToCircle] at hx_rg
    obtain ⟨t, rfl⟩ := hx_rg
    rw [Path.trans_apply] at hxK; split_ifs at hxK with h1
    · dsimp only [P₁] at hxK; rw [Path.trans_apply] at hxK; split_ifs at hxK with h2
      · exact Set.disjoint_left.mp he_disjK ⟨_, rfl⟩ hxK
      · exact (hγ_W ⟨_, rfl⟩) (Or.inr hxK)
    · exact Set.disjoint_left.mp he_disjK ⟨_, rfl⟩ hxK
  · ext x; constructor
    · rintro ⟨hx_rg, hxC⟩
      rw [hζ_1]
      rw [range_loopToCircle] at hx_rg
      obtain ⟨t, rfl⟩ := hx_rg
      rw [Path.trans_apply] at hxC ⊢; split_ifs at hxC ⊢ with h1
      · dsimp only [P₁] at hxC ⊢; rw [Path.trans_apply] at hxC ⊢; split_ifs at hxC ⊢ with h2
        · obtain ⟨⟨_, r'⟩, ⟨-, hr'⟩, heq⟩ := hxC
          have h0 := congrArg (fun p : Circle × Set.Ioo (-δ) δ ↦ p.2.1) (he_oe.injective heq)
          have hr'0 : r'.1 = 0 := congrArg Subtype.val hr'
          change e (1, _) = e (1, _); congr 2; ext
          exact h0.symm.trans hr'0
        · exact False.elim ((hγ_W ⟨_, rfl⟩) (Or.inl hxC))
      · obtain ⟨⟨_, r'⟩, ⟨-, hr'⟩, heq⟩ := hxC
        have h0 := congrArg (fun p : Circle × Set.Ioo (-δ) δ ↦ p.2.1) (he_oe.injective heq)
        have hr'0 : r'.1 = 0 := congrArg Subtype.val hr'
        change e (1, _) = e (1, _); congr 2; ext
        exact h0.symm.trans hr'0
    · rintro rfl; exact ⟨⟨1, rfl⟩, hζ_1 ▸ ⟨(1, ⟨0, neg_lt_zero.mpr hδ, hδ⟩), ⟨trivial, rfl⟩, rfl⟩⟩
  · intro t ht
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, by linarith [ht.2]⟩
    rw [show ζ (Circle.exp (2 * Real.pi * t)) = (P₁.trans segNeg) ⟨t, ht_Icc⟩ from
      loopToCircle_apply_exp_of_mem_Icc (P₁.trans segNeg) ht_Icc]
    rw [Path.trans_apply, dite_eq_left (by change t ≤ 1 / 2; linarith [ht.2])]
    dsimp only [P₁]; rw [Path.trans_apply, dite_eq_left (by change 2 * t ≤ 1 / 2; linarith [ht.2])]
    exact ⟨_, ⟨trivial, by change 0 < (2 * (2 * t)) * r₁; nlinarith [ht.1, hr₁_pos]⟩, rfl⟩
  · intro t ht
    have ht1_Icc : t + 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hexp : Circle.exp (2 * Real.pi * t) = Circle.exp (2 * Real.pi * (t + 1)) :=
      circleExp2Pi_eq_iff.mpr ⟨-1, by push_cast; ring⟩
    rw [hexp, show ζ (Circle.exp (2 * Real.pi * (t + 1))) = (P₁.trans segNeg) ⟨t + 1, ht1_Icc⟩ from
      loopToCircle_apply_exp_of_mem_Icc (P₁.trans segNeg) ht1_Icc]
    rw [Path.trans_apply, dite_eq_right (by change ¬ (t + 1 ≤ 1 / 2); linarith [ht.1])]
    exact ⟨_, ⟨trivial, by
      change -((1 - (2 * (t + 1) - 1)) * r₂) < 0; nlinarith [ht.2, hr₂_pos]⟩, rfl⟩

/-- Any simple closed curve `Set.range f` disjoint from an essential closed geodesic `A` and from
a finite union `K` of closed geodesics whose complement `(Set.range f ∪ K)ᶜ` is connected is
automatically essential (`IsEssentialSimpleClosedCurve (Set.range f)`). -/
theorem isEssential_of_isConnected_compl_union {g : ℕ} (hg : 2 ≤ g)
    (F : Finset (EssentialCurveClass (HyperbolicSurface g hg)))
    {α : EssentialCurveClass (HyperbolicSurface g hg)}
    {f : C(Circle, HyperbolicSurface g hg)} (hf_inj : Function.Injective f)
    (hdisjA : Disjoint (Set.range f) (geodesicSet hg α))
    (hdisjF : ∀ γ ∈ F, Disjoint (Set.range f) (geodesicSet hg γ))
    (hconn : IsConnected ((Set.range f ∪ ⋃ γ ∈ F, geodesicSet hg γ)ᶜ)) :
    IsEssentialSimpleClosedCurve (Set.range f) := by
  have hS : IsSimpleClosedCurve (Set.range f) :=
    ⟨(f.continuous.isClosedEmbedding hf_inj).isEmbedding.toHomeomorph⟩
  refine ⟨hS, fun hnull ↦ ?_⟩
  obtain ⟨z₀, hz₀⟩ := hyperbolicSurfaceProj_surjective g hg (f 1)
  obtain ⟨c, γ, _, hproj, hper⟩ := exists_equivariant_lift_circleMap hg f hz₀
  have hγ1 : (γ : PSL(2, ℝ)) = 1 := by
    obtain ⟨x₀, ⟨H⟩⟩ := hnull
    rw [← nullhomotopic_circleMap_iff_deck_eq_one hg hproj hper]
    refine ⟨x₀, ⟨⟨⟨fun p ↦ H (p.1, ⟨f p.2, ⟨p.2, rfl⟩⟩),
      H.continuous.comp (continuous_fst.prodMk
        (Continuous.subtype_mk (f.continuous.comp continuous_snd) fun p ↦ ⟨p.2, rfl⟩))⟩,
      fun u ↦ H.apply_zero _, fun u ↦ H.apply_one _⟩⟩⟩
  have hc_per : ∀ t : ℝ, c (t + 1) = c t := fun t ↦ by
    rw [hper t, Subgroup.smul_def, hγ1, one_smul]
  let ftilde : C(Circle, ℍ) := descendPeriodicCircle c c.continuous hc_per
  have hproj_ft : ∀ u : Circle, hyperbolicSurfaceProj g hg (ftilde u) = f u := fun u ↦ by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [show θ = 2 * Real.pi * (θ / (2 * Real.pi)) by field_simp [h2pi]]
    dsimp only [ftilde]; rw [descendPeriodicCircle_apply_exp]; exact hproj _
  have hft_inj : Function.Injective ftilde := fun u₁ u₂ h ↦
    hf_inj (by rw [← hproj_ft u₁, ← hproj_ft u₂, h])
  set J : Set ℍ := Set.range ftilde
  have hJ_jordan : IsJordanCurve (UpperHalfPlane.coe '' J) := by
    rw [isJordanCurve_iff]
    let gmap : Circle → ℂ := fun u ↦ (ftilde u : ℂ)
    have hg_cont : Continuous gmap := UpperHalfPlane.continuous_coe.comp ftilde.continuous
    have hg_inj : Function.Injective gmap := UpperHalfPlane.coe_injective.comp hft_inj
    have hg_rg : Set.range gmap = UpperHalfPlane.coe '' J := by
      ext z; exact ⟨fun ⟨u, hu⟩ ↦ ⟨ftilde u, ⟨u, rfl⟩, hu⟩,
        fun ⟨_, ⟨u, rfl⟩, hz⟩ ↦ ⟨u, hz⟩⟩
    exact ⟨(((hg_cont.isClosedEmbedding hg_inj).isEmbedding.toHomeomorph).trans
      (Homeomorph.setCongr hg_rg)).symm⟩
  set D_ℍ : Set ℍ := UpperHalfPlane.coe ⁻¹' jordanInside (UpperHalfPlane.coe '' J)
  set FH_ℍ : Set ℍ := UpperHalfPlane.coe ⁻¹' filledHull (UpperHalfPlane.coe '' J)
  have hDℍ_open : IsOpen D_ℍ :=
    hJ_jordan.isOpen_jordanInside.preimage UpperHalfPlane.continuous_coe
  have hDℍ_conn : IsConnected D_ℍ := isConnected_preimage_jordanInside hJ_jordan
  have hFH_comp : IsCompact FH_ℍ := isCompact_preimage_filledHull hJ_jordan
  have hFH_eq : FH_ℍ = D_ℍ ∪ J := by
    ext z; simp only [FH_ℍ, D_ℍ, Set.mem_preimage, Set.mem_union]
    constructor
    · intro hz
      by_cases hzJ : (z : ℂ) ∈ UpperHalfPlane.coe '' J
      · obtain ⟨w, hw, hwz⟩ := hzJ; exact Or.inr (UpperHalfPlane.coe_injective hwz ▸ hw)
      · exact Or.inl (mem_jordanInside_iff.mpr ⟨hz, hzJ⟩)
    · rintro (hzD | hzJ)
      · exact jordanInside_subset_filledHull _ hzD
      · exact subset_filledHull ⟨z, hzJ, rfl⟩
  set D : Set (HyperbolicSurface g hg) := hyperbolicSurfaceProj g hg '' D_ℍ
  have hD_open : IsOpen D := (isCoveringMap_hyperbolicSurfaceProj g hg).isOpenMap D_ℍ hDℍ_open
  have hD_ne : D.Nonempty := hDℍ_conn.nonempty.image _
  -- Show `D` is disjoint from `Set.range f` by proper discontinuity.
  have hD_disj_f : Disjoint D (Set.range f) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hzD, rfl⟩ ⟨u, hu⟩
    obtain ⟨δ, hδ⟩ := (hyperbolicSurfaceProj_eq_iff g hg z (ftilde u)).mp
      ((hproj_ft u).trans hu).symm
    have hδ_ne : (δ : PSL(2, ℝ)) ≠ 1 := by
      intro h1
      rw [Subgroup.smul_def, h1, one_smul] at hδ
      have hzD' : (ftilde u : ℂ) ∈ jordanInside (UpperHalfPlane.coe '' J) := hδ ▸ hzD
      exact (mem_jordanInside_iff.mp hzD').2 ⟨ftilde u, ⟨u, rfl⟩, rfl⟩
    have hsmulJ_disj : Disjoint (UpperHalfPlane.coe '' ((δ : PSL(2, ℝ)) • J))
        (UpperHalfPlane.coe '' J) := by
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨_, ⟨u₁, rfl⟩, rfl⟩, rfl⟩ ⟨_, ⟨u₂, rfl⟩, hw⟩
      have heq : (δ : PSL(2, ℝ)) • ftilde u₁ = ftilde u₂ := UpperHalfPlane.coe_injective hw.symm
      have hfu : f u₁ = f u₂ := by
        rw [← hproj_ft u₁, ← hproj_ft u₂, ← hyperbolicSurfaceProj_smul g hg δ (ftilde u₁),
          Subgroup.smul_def, heq]
      have hu12 : u₁ = u₂ := hf_inj hfu
      subst hu12
      have hstab : δ • ftilde u₁ = ftilde u₁ := heq
      have hδ1 : δ = 1 := (Subgroup.eq_bot_iff_forall _).mp
        (stabilizer_hyperbolicSurfaceGroup_eq_bot g hg (ftilde u₁)) δ hstab
      exact hδ_ne (congrArg Subtype.val hδ1)
    have hsmulJ_conn : IsConnected (UpperHalfPlane.coe '' ((δ : PSL(2, ℝ)) • J)) :=
      (smul_jordan_upperHalfPlane (δ : PSL(2, ℝ)) hJ_jordan).1.isConnected
    have hsmulJ_meet : (UpperHalfPlane.coe '' ((δ : PSL(2, ℝ)) • J) ∩
        jordanInside (UpperHalfPlane.coe '' J)).Nonempty :=
      ⟨(z : ℂ), ⟨z, ⟨ftilde u, ⟨u, rfl⟩, hδ⟩, rfl⟩, hzD⟩
    have hsmulJ_sub : UpperHalfPlane.coe '' ((δ : PSL(2, ℝ)) • J) ⊆
        jordanInside (UpperHalfPlane.coe '' J) := by
      rcases hJ_jordan.subset_jordanInside_or_jordanOutside hsmulJ_conn.isPreconnected
          hsmulJ_disj with hin | hout
      · exact hin
      · obtain ⟨w, hw1, hw2⟩ := hsmulJ_meet
        exact absurd (jordanInside_subset_filledHull _ hw2) (mem_jordanOutside_iff.mp (hout hw1))
    have hsmulD_sub : (δ : PSL(2, ℝ)) • D_ℍ ⊆ D_ℍ := by
      intro w hw
      have hw_in : (w : ℂ) ∈ jordanInside (UpperHalfPlane.coe '' ((δ : PSL(2, ℝ)) • J)) := by
        rw [← (smul_jordan_upperHalfPlane (δ : PSL(2, ℝ)) hJ_jordan).2.1]
        exact ⟨w, hw, rfl⟩
      exact (jordanSubdisk_of_subset_filledHull hJ_jordan
        (smul_jordan_upperHalfPlane (δ : PSL(2, ℝ)) hJ_jordan).1
        (hsmulJ_sub.trans (jordanInside_subset_filledHull _))).2.1 hw_in
    have hpow : ∀ n : ℕ, (δ ^ n) • z ∈ FH_ℍ := by
      intro n
      have hmem : (δ ^ n) • z ∈ D_ℍ := by
        induction n with
        | zero => simpa using hzD
        | succ n ih =>
          rw [pow_succ', mul_smul]
          exact hsmulD_sub ⟨(δ ^ n) • z, ih, rfl⟩
      exact hFH_eq ▸ Or.inl hmem
    have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image
      (Γ := hyperbolicSurfaceGroup g hg) hFH_comp hFH_comp
    have hinf : Set.Infinite {g : hyperbolicSurfaceGroup g hg |
        ((g • FH_ℍ) ∩ FH_ℍ).Nonempty} := by
      refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ δ ^ n) ?_ ?_
      · intro m n hmn
        change δ ^ m = δ ^ n at hmn
        by_contra hne_mn
        wlog hlt : m < n generalizing m n
        · exact this hmn.symm (Ne.symm hne_mn) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne_mn))
        have h1 : δ ^ (n - m) = 1 := by
          have : δ ^ m * δ ^ (n - m) = δ ^ m * 1 := by
            rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hmn]
          exact mul_left_cancel this
        have h1' : ((δ : PSL(2, ℝ)) ^ ((n - m : ℕ) : ℤ)) = 1 := by
          rw [zpow_natCast]; exact_mod_cast congrArg Subtype.val h1
        exact zpow_ne_one_of_mem_hyperbolicSurfaceGroup hg δ.2 hδ_ne
          (by exact_mod_cast (Nat.sub_pos_of_lt hlt).ne') h1'
      · intro n
        exact ⟨(δ ^ n) • z, ⟨z, hFH_eq ▸ Or.inl hzD, rfl⟩, hpow n⟩
    exact hinf hfin
  -- Show `D` is disjoint from any closed geodesic disjoint from `Set.range f`.
  have hD_disj_geod : ∀ β : EssentialCurveClass (HyperbolicSurface g hg),
      Disjoint (Set.range f) (geodesicSet hg β) → Disjoint D (geodesicSet hg β) := by
    intro β hdisjβ
    rw [Set.disjoint_left]
    rintro _ ⟨z, hzD, rfl⟩ hxβ
    set rB := geodesicRep hg β
    rw [geodesicSet_def, closedGeodesicSet_eq_image_hyperbolicAxis] at hxβ
    obtain ⟨w, hwB, hwp⟩ := hxβ
    obtain ⟨μ, hμ⟩ := (hyperbolicSurfaceProj_eq_iff g hg z w).mp hwp.symm
    set L : Set ℍ := (μ : PSL(2, ℝ)) • hyperbolicAxis g hg rB.γ rB.mem rB.ne_one
    have hL_eq : L = Set.range (geodesicLine ((μ : PSL(2, ℝ)) *
        hyperbolicAxisFrame g hg rB.γ rB.mem rB.ne_one)) :=
      smul_hyperbolicAxis_eq_range_geodesicLine hg rB.mem rB.ne_one μ
    have hL_conn : IsConnected L := by
      rw [hL_eq]; exact isConnected_range (isometry_geodesicLine _).continuous
    have hL_disj_J : Disjoint (UpperHalfPlane.coe '' L) (UpperHalfPlane.coe '' J) := by
      rw [Set.disjoint_left]
      rintro _ ⟨u₁, hu₁L, rfl⟩ ⟨u₂, ⟨t₂, rfl⟩, hu⟩
      have heq : u₁ = ftilde t₂ := UpperHalfPlane.coe_injective hu.symm
      have hmemB : hyperbolicSurfaceProj g hg u₁ ∈ geodesicSet hg β := by
        obtain ⟨v, hv, rfl⟩ := hu₁L
        change hyperbolicSurfaceProj g hg (μ • v) ∈ geodesicSet hg β
        rw [hyperbolicSurfaceProj_smul, geodesicSet_def,
          closedGeodesicSet_eq_image_hyperbolicAxis]
        exact ⟨v, hv, rfl⟩
      rw [heq, hproj_ft] at hmemB
      exact Set.disjoint_left.mp hdisjβ ⟨t₂, rfl⟩ hmemB
    have hL_sub_D : L ⊆ D_ℍ := by
      have hL_im : IsPreconnected (UpperHalfPlane.coe '' L) :=
        (hL_conn.image UpperHalfPlane.coe UpperHalfPlane.continuous_coe.continuousOn).isPreconnected
      rcases hJ_jordan.subset_jordanInside_or_jordanOutside hL_im hL_disj_J with hin | hout
      · intro u huL; exact hin ⟨u, huL, rfl⟩
      · exfalso
        have hzL : z ∈ L := ⟨w, hwB, hμ⟩
        exact (mem_jordanOutside_iff.mp (hout ⟨z, hzL, rfl⟩)) (jordanInside_subset_filledHull _ hzD)
    -- Contradiction: `L` is unbounded in `ℍ` while `FH_ℍ` is compact!
    have hL_bdd : Bornology.IsBounded L :=
      hFH_comp.isBounded.subset (hL_sub_D.trans (hFH_eq ▸ Set.subset_union_left))
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall
      (geodesicLine ((μ : PSL(2, ℝ)) *
        hyperbolicAxisFrame g hg rB.γ rB.mem rB.ne_one) 0)).mp hL_bdd
    have hmem := hR (show geodesicLine ((μ : PSL(2, ℝ)) *
        hyperbolicAxisFrame g hg rB.γ rB.mem rB.ne_one) (|R| + 1) ∈ L by
      rw [hL_eq]; exact ⟨|R| + 1, rfl⟩)
    rw [Metric.mem_closedBall, (isometry_geodesicLine _).dist_eq, Real.dist_eq, sub_zero,
      abs_of_pos (by positivity)] at hmem
    linarith [le_abs_self R]
  -- `D` is clopen in `(Set.range f ∪ K)ᶜ`, nonempty, and avoids `geodesicSet hg α`, contradiction!
  set K : Set (HyperbolicSurface g hg) := ⋃ γ ∈ F, geodesicSet hg γ
  have hD_sub : D ⊆ (Set.range f ∪ K)ᶜ := by
    rintro x hxD (hxf | hxK)
    · exact Set.disjoint_left.mp hD_disj_f hxD hxf
    · obtain ⟨γ, hγF, hxγ⟩ := Set.mem_iUnion₂.mp hxK
      exact Set.disjoint_left.mp (hD_disj_geod γ (hdisjF γ hγF)) hxD hxγ
  have hclD : closure D ⊆ D ∪ Set.range f := by
    have hcomp : IsCompact (hyperbolicSurfaceProj g hg '' FH_ℍ) :=
      hFH_comp.image (isCoveringMap_hyperbolicSurfaceProj g hg).continuous
    have hsub : D ⊆ hyperbolicSurfaceProj g hg '' FH_ℍ :=
      Set.image_mono (hFH_eq ▸ Set.subset_union_left)
    have hcl_sub : closure D ⊆ hyperbolicSurfaceProj g hg '' FH_ℍ :=
      closure_minimal hsub hcomp.isClosed
    refine hcl_sub.trans ?_
    rw [hFH_eq, Set.image_union]
    refine Set.union_subset_union_right D ?_
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, (hproj_ft u).symm⟩
  have hD_compl_open : IsOpen (closure D)ᶜ := isClosed_closure.isOpen_compl
  have hcov : (Set.range f ∪ K)ᶜ ⊆ D ∪ (closure D)ᶜ := fun x hx ↦ by
    by_cases hxD : x ∈ D
    · exact Or.inl hxD
    · refine Or.inr fun hcl ↦ ?_
      rcases hclD hcl with h1 | h2
      · exact hxD h1
      · exact hx (Or.inl h2)
  have hne1 : ((Set.range f ∪ K)ᶜ ∩ D).Nonempty :=
    let ⟨x, hx⟩ := hD_ne; ⟨x, hD_sub hx, hx⟩
  have hne2 : ((Set.range f ∪ K)ᶜ ∩ (closure D)ᶜ).Nonempty := by
    obtain ⟨x, hxA⟩ := (geodesicSet_isEssential hg α).1.nonempty
    have hx_not_f : x ∉ Set.range f := fun h ↦ Set.disjoint_left.mp hdisjA h hxA
    have hx_not_cl : x ∉ closure D := fun hcl ↦
      (hclD hcl).elim (fun hD ↦ Set.disjoint_left.mp (hD_disj_geod α hdisjA) hD hxA) hx_not_f
    have hU_open : IsOpen ((closure D)ᶜ ∩ (Set.range f)ᶜ) :=
      hD_compl_open.inter (isCompact_range f.continuous).isClosed.isOpen_compl
    obtain ⟨y, hyU, hyK⟩ := (dense_compl_biUnion_geodesicSet hg F).inter_open_nonempty _ hU_open
      ⟨x, hx_not_cl, hx_not_f⟩
    exact ⟨y, fun h ↦ h.elim hyU.2 hyK, hyU.1⟩
  obtain ⟨y, -, hyD, hyncl⟩ :=
    hconn.isPreconnected D (closure D)ᶜ hD_open hD_compl_open hcov hne1 hne2
  exact hyncl (subset_closure hyD)

/-- **Relative non-separation & dual transfer from an open collar**:
given a finite family `F` with `K = ⋃ γ ∈ F, geodesicSet hg γ` having connected complement, an
essential curve class `α`, and an open-embedding collar `e : Circle × Ioo (-δ) δ → Kᶜ` whose core
`C = e '' (univ ×ˢ {0})` is disjoint from `geodesicSet hg α` and satisfies `IsConnected (C ∪ K)ᶜ`:
1. `C` is essential (`hC_ess : IsEssentialSimpleClosedCurve C`),
2. `γ := EssentialCurveClass.mk C hC_ess` has canonical geodesic disjoint from every curve in `F`,
3. `(geodesicSet hg γ ∪ K)ᶜ` is connected. -/
theorem exists_dual_and_nonSeparatingRel_of_openCollar {g : ℕ} (hg : 2 ≤ g)
    (F : Finset (EssentialCurveClass (HyperbolicSurface g hg)))
    (hK_conn : IsConnected ((⋃ γ ∈ F, geodesicSet hg γ)ᶜ))
    {α : EssentialCurveClass (HyperbolicSurface g hg)}
    {δ : ℝ} (hδ : 0 < δ)
    {e : Circle × Set.Ioo (-δ) δ → HyperbolicSurface g hg}
    (he_oe : Topology.IsOpenEmbedding e)
    (he_disjK : Disjoint (Set.range e) (⋃ γ ∈ F, geodesicSet hg γ))
    (hC_disjA :
      Disjoint (e '' (Set.univ ×ˢ {⟨(0 : ℝ), neg_lt_zero.mpr hδ, hδ⟩})) (geodesicSet hg α))
    (hC_conn : IsConnected
      ((e '' (Set.univ ×ˢ {⟨(0 : ℝ), neg_lt_zero.mpr hδ, hδ⟩}) ∪ ⋃ γ ∈ F, geodesicSet hg γ)ᶜ)) :
    ∃ hC_ess : IsEssentialSimpleClosedCurve
        (e '' (Set.univ ×ˢ {⟨(0 : ℝ), neg_lt_zero.mpr hδ, hδ⟩})),
      let γ := EssentialCurveClass.mk _ hC_ess
      (∀ E ∈ F, Disjoint (geodesicSet hg γ) (geodesicSet hg E)) ∧
      IsConnected ((geodesicSet hg γ ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ) := by
  set K : Set (HyperbolicSurface g hg) := ⋃ γ ∈ F, geodesicSet hg γ
  have hK_closed : IsClosed K :=
    F.finite_toSet.isClosed_biUnion fun γ _ ↦ isClosed_geodesicSet hg γ
  set C : Set (HyperbolicSurface g hg) :=
    e '' (Set.univ ×ˢ {⟨(0 : ℝ), neg_lt_zero.mpr hδ, hδ⟩})
  let fC : C(Circle, HyperbolicSurface g hg) :=
    ⟨fun u ↦ e (u, ⟨0, neg_lt_zero.mpr hδ, hδ⟩),
      he_oe.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hfC_inj : Function.Injective fC := fun u₁ u₂ h ↦
    congrArg Prod.fst (he_oe.injective h)
  have hfC_rg : Set.range fC = C := by
    ext x; constructor
    · rintro ⟨u, rfl⟩; exact ⟨(u, ⟨0, neg_lt_zero.mpr hδ, hδ⟩), ⟨trivial, rfl⟩, rfl⟩
    · rintro ⟨⟨u, r⟩, ⟨-, hr⟩, rfl⟩
      have hr0 : r = ⟨0, neg_lt_zero.mpr hδ, hδ⟩ := hr
      exact ⟨u, by rw [hr0]; rfl⟩
  have hC_disjK : Disjoint C K :=
    he_disjK.mono_left (Set.image_subset_range e _)
  have hC_disjF : ∀ E ∈ F, Disjoint C (geodesicSet hg E) := fun E hEF ↦
    hC_disjK.mono_right (Set.subset_biUnion_of_mem hEF)
  have hC_ess : IsEssentialSimpleClosedCurve C :=
    hfC_rg ▸ isEssential_of_isConnected_compl_union hg F hfC_inj
      (hfC_rg.symm ▸ hC_disjA) (fun E hEF ↦ hfC_rg.symm ▸ hC_disjF E hEF) (hfC_rg.symm ▸ hC_conn)
  set γ : EssentialCurveClass (HyperbolicSurface g hg) := EssentialCurveClass.mk C hC_ess
  -- Build a dual loop `ζ` in `Kᶜ` crossing `e` radially once at `e (1, 0)`.
  obtain ⟨ζ, η, hη_pos, hη_lt, hζ_inj, hζ_disjK, hζ_inter, hζ_pos, hζ_neg⟩ :=
    exists_crossing_loop_of_openCollar_connected hg hK_closed hδ he_oe he_disjK hC_conn
  -- Ambient isotopy carrying `C` onto `geodesicSet hg γ`.
  obtain ⟨Φ, hΦ⟩ := EssentialCurveClass.mk_eq_mk_iff.mp ((mk_geodesicSet hg γ).symm)
  let ψ : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg := Φ.finalHomeomorph
  have hψC : ψ '' C = geodesicSet hg γ := hΦ
  -- Push the collar `e` and dual loop `ζ` along `ψ` to `geodesicSet hg γ`.
  let e' : Circle × Set.Ioo (-δ) δ → HyperbolicSurface g hg := fun q ↦ ψ (e q)
  have he'_oe : Topology.IsOpenEmbedding e' := ψ.isOpenEmbedding.comp he_oe
  have he'_core : e' '' (Set.univ ×ˢ {⟨(0 : ℝ), neg_lt_zero.mpr hδ, hδ⟩}) = geodesicSet hg γ := by
    change (ψ ∘ e) '' _ = _; rw [Set.image_comp, hψC]
  -- Compare `e'` against the canonical geodesic collar `φG` of `γ`.
  obtain ⟨δG, hδG, hφG_oe, -, hφG_core⟩ :=
    exists_geodesicCollar_disjoint_openEmbedding hg γ isClosed_empty (Set.disjoint_empty _)
  set rG := geodesicRep hg γ
  set covG := annularCoverHomeo hg rG.γ rG.mem rG.ne_one
  set projG := annularCoverProj hg rG.γ rG.mem rG.ne_one
  let φG : Circle × Set.Ioo (-δG) δG → HyperbolicSurface g hg :=
    fun q ↦ projG (covG.symm (q.1, q.2.1))
  change φG '' (Set.univ ×ˢ {⟨(0 : ℝ), neg_lt_zero.mpr hδG, hδG⟩}) = geodesicSet hg γ at hφG_core
  -- Shrink `e'` into `Set.range φG` using `generalized_tube_lemma`.
  have hpre_φG : IsOpen (e' ⁻¹' Set.range φG) := hφG_oe.isOpen_range.preimage he'_oe.continuous
  have htube_φG : Set.univ ×ˢ ({⟨(0 : ℝ), neg_lt_zero.mpr hδ, hδ⟩} : Set (Set.Ioo (-δ) δ)) ⊆
      e' ⁻¹' Set.range φG := by
    rintro p hp
    have hmem : e' p ∈ geodesicSet hg γ := he'_core ▸ ⟨p, hp, rfl⟩
    rw [← hφG_core] at hmem
    obtain ⟨q, -, hq⟩ := hmem
    exact ⟨q, hq⟩
  obtain ⟨U₁, V₁, -, hV₁, hsubU₁, h0V₁, hUV₁⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton hpre_φG htube_φG
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hV₁ ⟨0, neg_lt_zero.mpr hδ, hδ⟩ (h0V₁ rfl)
  set δ' : ℝ := min (δ₁ / 2) (δ / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ₁) (half_pos hδ)
  have hδ'_lt_δ : δ' < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hδ'_lt_δ₁ : δ' < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁)
  -- The two half-collars of `e'` of width `δ'` map into opposite sides of `φG`.
  let Upos : Set (HyperbolicSurface g hg) := φG '' (Set.univ ×ˢ {r : Set.Ioo (-δG) δG | 0 < r.1})
  let Uneg : Set (HyperbolicSurface g hg) := φG '' (Set.univ ×ˢ {r : Set.Ioo (-δG) δG | r.1 < 0})
  have hUpos_open : IsOpen Upos :=
    hφG_oe.isOpenMap _ (isOpen_univ.prod (isOpen_lt continuous_const continuous_subtype_val))
  have hUneg_open : IsOpen Uneg :=
    hφG_oe.isOpenMap _ (isOpen_univ.prod (isOpen_lt continuous_subtype_val continuous_const))
  have hU_disj : Disjoint Upos Uneg := Set.disjoint_left.mpr fun _ ⟨q₁, hq₁, h1⟩ ⟨q₂, hq₂, h2⟩ ↦ by
    have hq := hφG_oe.injective (h1.trans h2.symm)
    rw [hq] at hq₁
    have hpos : (0 : ℝ) < q₂.2.1 := hq₁.2
    have hneg : q₂.2.1 < 0 := hq₂.2
    linarith
  let Hpos : Set (HyperbolicSurface g hg) :=
    e' '' (Set.univ ×ˢ {r : Set.Ioo (-δ) δ | 0 < r.1 ∧ r.1 < δ'})
  let Hneg : Set (HyperbolicSurface g hg) :=
    e' '' (Set.univ ×ˢ {r : Set.Ioo (-δ) δ | -δ' < r.1 ∧ r.1 < 0})
  have hHpos_conn : IsConnected Hpos := by
    let j : Set.Ioo (0 : ℝ) δ' → Set.Ioo (-δ) δ :=
      fun r ↦ ⟨r.1, by linarith [r.2.1], by linarith [r.2.2]⟩
    have hj_rg : Set.range j = {r : Set.Ioo (-δ) δ | 0 < r.1 ∧ r.1 < δ'} := by
      ext r; exact ⟨fun ⟨s, hs⟩ ↦ hs ▸ s.2, fun hr ↦ ⟨⟨r.1, hr⟩, rfl⟩⟩
    have hI : IsConnected {r : Set.Ioo (-δ) δ | 0 < r.1 ∧ r.1 < δ'} := by
      rw [← hj_rg]
      have : ConnectedSpace (Set.Ioo (0 : ℝ) δ') := Subtype.connectedSpace (isConnected_Ioo hδ'_pos)
      exact isConnected_range (Continuous.subtype_mk continuous_subtype_val _)
    exact (isConnected_univ.prod hI).image e' he'_oe.continuous.continuousOn
  have hHneg_conn : IsConnected Hneg := by
    let j : Set.Ioo (-δ') (0 : ℝ) → Set.Ioo (-δ) δ :=
      fun r ↦ ⟨r.1, by linarith [r.2.1], by linarith [r.2.2]⟩
    have hj_rg : Set.range j = {r : Set.Ioo (-δ) δ | -δ' < r.1 ∧ r.1 < 0} := by
      ext r; exact ⟨fun ⟨s, hs⟩ ↦ hs ▸ s.2, fun hr ↦ ⟨⟨r.1, hr⟩, rfl⟩⟩
    have hI : IsConnected {r : Set.Ioo (-δ) δ | -δ' < r.1 ∧ r.1 < 0} := by
      rw [← hj_rg]
      have : ConnectedSpace (Set.Ioo (-δ') (0 : ℝ)) :=
        Subtype.connectedSpace (isConnected_Ioo (neg_lt_zero.mpr hδ'_pos))
      exact isConnected_range (Continuous.subtype_mk continuous_subtype_val _)
    exact (isConnected_univ.prod hI).image e' he'_oe.continuous.continuousOn
  have hsub_sides : ∀ {H : Set (HyperbolicSurface g hg)}, IsConnected H →
      (∀ x ∈ H, ∃ q : Circle × Set.Ioo (-δ) δ, |q.2.1| < δ' ∧ q.2.1 ≠ 0 ∧ e' q = x) →
      H ⊆ Upos ∨ H ⊆ Uneg := by
    intro H hHc hH
    have hcov : H ⊆ Upos ∪ Uneg := by
      intro x hx
      obtain ⟨q, hq_abs, hq_ne, rfl⟩ := hH x hx
      have hmem_rg : e' q ∈ Set.range φG := hUV₁ ⟨hsubU₁ trivial, hball₁ <| by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero]
        exact lt_of_lt_of_le hq_abs hδ'_lt_δ₁.le⟩
      obtain ⟨w, hw⟩ := hmem_rg
      rcases lt_trichotomy w.2.1 0 with hlt | h0 | hgt
      · exact Or.inr ⟨w, ⟨trivial, hlt⟩, hw⟩
      · exfalso
        have hG : e' q ∈ geodesicSet hg γ := by
          rw [← hφG_core, ← hw]; exact ⟨w, ⟨trivial, Subtype.ext h0⟩, rfl⟩
        rw [← he'_core] at hG
        obtain ⟨q₀, ⟨-, hq₀⟩, heq⟩ := hG
        exact hq_ne
          ((congrArg (fun p : Circle × Set.Ioo (-δ) δ ↦ p.2.1) (he'_oe.injective heq)).symm.trans
            (congrArg Subtype.val hq₀))
      · exact Or.inl ⟨w, ⟨trivial, hgt⟩, hw⟩
    by_cases h1 : (H ∩ Upos).Nonempty
    · by_cases h2 : (H ∩ Uneg).Nonempty
      · obtain ⟨y, -, hy1, hy2⟩ := hHc.isPreconnected Upos Uneg hUpos_open hUneg_open hcov h1 h2
        exact absurd hy2 (Set.disjoint_left.mp hU_disj hy1)
      · exact Or.inl fun x hx ↦ (hcov hx).resolve_right fun h ↦ h2 ⟨x, hx, h⟩
    · exact Or.inr fun x hx ↦ (hcov hx).resolve_left fun h ↦ h1 ⟨x, hx, h⟩
  have hHpos_side : Hpos ⊆ Upos ∨ Hpos ⊆ Uneg := hsub_sides hHpos_conn <| by
    rintro _ ⟨q, ⟨-, h1, h2⟩, rfl⟩; exact ⟨q, by rw [abs_of_pos h1]; exact h2, h1.ne', rfl⟩
  have hHneg_side : Hneg ⊆ Upos ∨ Hneg ⊆ Uneg := hsub_sides hHneg_conn <| by
    rintro _ ⟨q, ⟨-, h1, h2⟩, rfl⟩; exact ⟨q, by rw [abs_of_neg h2]; linarith, h2.ne, rfl⟩
  have hnot_same : ¬ (Hpos ⊆ Upos ∧ Hneg ⊆ Upos) ∧ ¬ (Hpos ⊆ Uneg ∧ Hneg ⊆ Uneg) := by
    let N_e' : Set (HyperbolicSurface g hg) :=
      e' '' (Set.univ ×ˢ {r : Set.Ioo (-δ) δ | -δ' < r.1 ∧ r.1 < δ'})
    have hN_open : IsOpen N_e' := he'_oe.isOpenMap _ <| isOpen_univ.prod <|
      (isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const)
    have hN_sub : N_e' ⊆ Hpos ∪ Hneg ∪ geodesicSet hg γ := by
      rintro _ ⟨q, ⟨-, h1, h2⟩, rfl⟩
      rcases lt_trichotomy q.2.1 0 with hlt | h0 | hgt
      · exact Or.inl (Or.inr ⟨q, ⟨trivial, h1, hlt⟩, rfl⟩)
      · exact Or.inr (he'_core ▸ ⟨q, ⟨trivial, Subtype.ext h0⟩, rfl⟩)
      · exact Or.inl (Or.inl ⟨q, ⟨trivial, hgt, h2⟩, rfl⟩)
    have hp0_N : φG (1, ⟨0, neg_lt_zero.mpr hδG, hδG⟩) ∈ N_e' := by
      have hm : φG (1, ⟨0, neg_lt_zero.mpr hδG, hδG⟩) ∈ geodesicSet hg γ :=
        hφG_core ▸ ⟨(1, ⟨0, neg_lt_zero.mpr hδG, hδG⟩), ⟨trivial, rfl⟩, rfl⟩
      rw [← he'_core] at hm
      obtain ⟨q, ⟨-, hq⟩, heq⟩ := hm
      have hq0 : q.2.1 = 0 := congrArg Subtype.val hq
      exact ⟨q, ⟨trivial, by linarith, by linarith⟩, heq⟩
    have hmeet : ∀ (s : ℝ), s = 1 ∨ s = -1 →
        ∃ r : Set.Ioo (-δG) δG, (if s = 1 then 0 < r.1 else r.1 < 0) ∧ φG (1, r) ∈ N_e' := by
      intro s hs
      have hpre : IsOpen ((fun r : Set.Ioo (-δG) δG ↦ φG (1, r)) ⁻¹' N_e') :=
        hN_open.preimage (hφG_oe.continuous.comp (continuous_const.prodMk continuous_id))
      obtain ⟨r₀, hr₀, hbr⟩ := Metric.isOpen_iff.mp hpre ⟨0, neg_lt_zero.mpr hδG, hδG⟩ hp0_N
      set t := min (r₀ / 2) (δG / 2)
      have ht_pos : 0 < t := lt_min (half_pos hr₀) (half_pos hδG)
      have ht_lt_δG : t < δG := (min_le_right _ _).trans_lt (half_lt_self hδG)
      have ht_lt_r₀ : t < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
      rcases hs with rfl | rfl
      · refine ⟨⟨t, by linarith, ht_lt_δG⟩, by simp [ht_pos], hbr ?_⟩
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact ht_lt_r₀
      · refine ⟨⟨-t, by linarith, by linarith⟩,
          by simp [show (-1 : ℝ) ≠ 1 by norm_num, ht_pos], hbr ?_⟩
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht_pos]
        exact ht_lt_r₀
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨r, hr_neg, hrN⟩ := hmeet (-1) (Or.inr rfl)
      simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hr_neg
      have hrUneg : φG (1, r) ∈ Uneg := ⟨(1, r), ⟨trivial, hr_neg⟩, rfl⟩
      rcases hN_sub hrN with (hp | hn) | hG
      · exact Set.disjoint_left.mp hU_disj (h1 hp) hrUneg
      · exact Set.disjoint_left.mp hU_disj (h2 hn) hrUneg
      · rw [← hφG_core] at hG; obtain ⟨q, ⟨-, hq⟩, heq⟩ := hG
        have := congrArg (fun p : Circle × Set.Ioo (-δG) δG ↦ p.2.1) (hφG_oe.injective heq)
        linarith [congrArg Subtype.val hq]
    · rintro ⟨h1, h2⟩
      obtain ⟨r, hr_pos, hrN⟩ := hmeet 1 (Or.inl rfl)
      simp only [↓reduceIte] at hr_pos
      have hrUpos : φG (1, r) ∈ Upos := ⟨(1, r), ⟨trivial, hr_pos⟩, rfl⟩
      rcases hN_sub hrN with (hp | hn) | hG
      · exact Set.disjoint_left.mp hU_disj hrUpos (h1 hp)
      · exact Set.disjoint_left.mp hU_disj hrUpos (h2 hn)
      · rw [← hφG_core] at hG; obtain ⟨q, ⟨-, hq⟩, heq⟩ := hG
        have := congrArg (fun p : Circle × Set.Ioo (-δG) δG ↦ p.2.1) (hφG_oe.injective heq)
        linarith [congrArg Subtype.val hq]
  -- Shrink `η` so `ψ (ζ (exp (2πt)))` stays in `Hpos` for `t ∈ (0, η')` and `Hneg` on `(-η', 0)`.
  let N_e : Set (HyperbolicSurface g hg) :=
    e '' (Set.univ ×ˢ {r : Set.Ioo (-δ) δ | -δ' < r.1 ∧ r.1 < δ'})
  have hNe_open : IsOpen N_e := he_oe.isOpenMap _ <| isOpen_univ.prod <|
    (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hζ1_Ne : ζ 1 ∈ N_e := by
    have hmem : ζ 1 ∈ C := (hζ_inter.superset (Set.mem_singleton (ζ 1))).2
    obtain ⟨q, ⟨-, hq⟩, heq⟩ := hmem
    have hq0 : q.2.1 = 0 := congrArg Subtype.val hq
    exact ⟨q, ⟨trivial, by linarith, by linarith⟩, heq⟩
  have hcont_t : Continuous (fun t : ℝ ↦ ζ (Circle.exp (2 * Real.pi * t))) :=
    ζ.continuous.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
  obtain ⟨η₁, hη₁_pos, hball_t⟩ := Metric.isOpen_iff.mp (hNe_open.preimage hcont_t) 0
    (by simpa [mul_zero] using hζ1_Ne)
  set η' : ℝ := min η (η₁ / 2)
  have hη'_pos : 0 < η' := lt_min hη_pos (half_pos hη₁_pos)
  have hη'_lt : η' < 1 / 2 := (min_le_left _ _).trans_lt hη_lt
  let ζ' : C(Circle, HyperbolicSurface g hg) :=
    (ψ : C(HyperbolicSurface g hg, HyperbolicSurface g hg)).comp ζ
  have hζ'_inj : Function.Injective ζ' := ψ.injective.comp hζ_inj
  have hζ'_rg : Set.range ζ' = ψ '' Set.range ζ := Set.range_comp ψ ζ
  have hζ'_inter : Set.range ζ' ∩ geodesicSet hg γ = {ζ' 1} := by
    rw [hζ'_rg, ← hψC, ← Set.image_inter ψ.injective, hζ_inter, Set.image_singleton]; rfl
  have hζ'_Hpos : ∀ t ∈ Set.Ioo (0 : ℝ) η', ζ' (Circle.exp (2 * Real.pi * t)) ∈ Hpos := by
    intro t ht
    have ht_η : t ∈ Set.Ioo (0 : ℝ) η := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    have ht_Ne : ζ (Circle.exp (2 * Real.pi * t)) ∈ N_e := hball_t <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_le ((min_le_right _ _).trans (half_lt_self hη₁_pos).le)
    obtain ⟨q₁, hq₁, h1⟩ := hζ_pos t ht_η
    obtain ⟨q₂, hq₂, h2⟩ := ht_Ne
    have hq := he_oe.injective (h1.trans h2.symm)
    subst hq
    exact ⟨q₁, ⟨trivial, hq₁.2, hq₂.2.2⟩, by change ψ (e q₁) = ψ _; rw [h1]⟩
  have hζ'_Hneg : ∀ t ∈ Set.Ioo (-η') (0 : ℝ), ζ' (Circle.exp (2 * Real.pi * t)) ∈ Hneg := by
    intro t ht
    have ht_η : t ∈ Set.Ioo (-η) (0 : ℝ) := ⟨by linarith [ht.1, min_le_left η (η₁ / 2)], ht.2⟩
    have ht_Ne : ζ (Circle.exp (2 * Real.pi * t)) ∈ N_e := hball_t <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg ht.2]
      linarith [ht.1, min_le_right η (η₁ / 2), half_lt_self hη₁_pos]
    obtain ⟨q₁, hq₁, h1⟩ := hζ_neg t ht_η
    obtain ⟨q₂, hq₂, h2⟩ := ht_Ne
    have hq := he_oe.injective (h1.trans h2.symm)
    subst hq
    exact ⟨q₁, ⟨trivial, hq₂.2.1, hq₁.2⟩, by change ψ (e q₁) = ψ _; rw [h1]⟩
  -- Apply `exists_essential_and_inter_eq_one_of_collar_crossing` with the matching sign!
  have hdual_ex : ∃ (hζ'_ess : IsEssentialSimpleClosedCurve (Set.range ζ')),
      let δ_cl := EssentialCurveClass.mk (Set.range ζ') hζ'_ess
      δ_cl ≠ γ ∧ (geodesicSet hg δ_cl ∩ geodesicSet hg γ).ncard = 1 := by
    rcases hHpos_side with hP | hP
    · have hN : Hneg ⊆ Uneg := hHneg_side.resolve_left fun h ↦ hnot_same.1 ⟨hP, h⟩
      obtain ⟨h_ess, hne, hcard⟩ := exists_essential_and_inter_eq_one_of_collar_crossing hg γ hδG
        hη'_pos hη'_lt hφG_oe hζ'_inj (u₀ := 1) true hζ'_inter
        (fun t ht ↦ by rw [one_mul]; exact hP (hζ'_Hpos t ht))
        (fun t ht ↦ by rw [one_mul]; exact hN (hζ'_Hneg t ht))
      exact ⟨h_ess, hne, hcard⟩
    · have hN : Hneg ⊆ Upos := hHneg_side.resolve_right fun h ↦ hnot_same.2 ⟨hP, h⟩
      obtain ⟨h_ess, hne, hcard⟩ := exists_essential_and_inter_eq_one_of_collar_crossing hg γ hδG
        hη'_pos hη'_lt hφG_oe hζ'_inj (u₀ := 1) false hζ'_inter
        (fun t ht ↦ by rw [one_mul]; exact hP (hζ'_Hpos t ht))
        (fun t ht ↦ by rw [one_mul]; exact hN (hζ'_Hneg t ht))
      exact ⟨h_ess, hne, hcard⟩
  obtain ⟨hζ'_ess, -, hcard_δγ⟩ := hdual_ex
  set δ_cl : EssentialCurveClass (HyperbolicSurface g hg) :=
    EssentialCurveClass.mk (Set.range ζ') hζ'_ess
  have hζ_ess : IsEssentialSimpleClosedCurve (Set.range ζ) := by
    have h1 : Set.range ζ = ψ.symm '' Set.range ζ' := by
      rw [hζ'_rg]; exact (ψ.symm_image_image _).symm
    exact h1 ▸ hζ'_ess.image ψ.symm
  have hδ_eq_ζ : δ_cl = EssentialCurveClass.mk (Set.range ζ) hζ_ess := by
    rw [EssentialCurveClass.mk_eq_mk_iff]
    exact IsAmbientlyIsotopicSet.symm ⟨Φ, hζ'_rg.symm⟩
  -- Deduce `γ ∉ F` (so `Disjoint (geodesicSet hg γ) (geodesicSet hg E)` for all `E ∈ F`).
  have hγ_disjF : ∀ E ∈ F, Disjoint (geodesicSet hg γ) (geodesicSet hg E) := by
    intro E hEF
    have hγ_ne_E : γ ≠ E := by
      intro hEq
      have hcard_δE : (geodesicSet hg δ_cl ∩ geodesicSet hg E).ncard = 1 := hEq ▸ hcard_δγ
      have hδ_ne_E : δ_cl ≠ E := by
        intro hEq2
        rw [hEq2, Set.inter_self] at hcard_δE
        obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp hcard_δE
        exact not_isEssentialSimpleClosedCurve_singleton p (hp ▸ geodesicSet_isEssential hg E)
      have henc0 : (geodesicSet hg δ_cl ∩ geodesicSet hg E).encard = 0 := by
        refine le_antisymm ?_ bot_le
        calc (geodesicSet hg δ_cl ∩ geodesicSet hg E).encard
            = geomIntersectionNum δ_cl E :=
              (geomIntersectionNum_eq_encard_geodesicSet hg hδ_ne_E).symm
          _ ≤ (Set.range ζ ∩ geodesicSet hg E).encard :=
              geomIntersectionNum_le_encard hδ_eq_ζ.symm (mk_geodesicSet hg E)
          _ = 0 := by
              rw [(hζ_disjK.mono_right (Set.subset_biUnion_of_mem hEF)).inter_eq, Set.encard_empty]
      have : (geodesicSet hg δ_cl ∩ geodesicSet hg E).ncard = 0 := by
        rw [Set.ncard_def, henc0]; rfl
      omega
    have henc0 : (geodesicSet hg γ ∩ geodesicSet hg E).encard = 0 := by
      refine le_antisymm ?_ bot_le
      calc (geodesicSet hg γ ∩ geodesicSet hg E).encard
          = geomIntersectionNum γ E := (geomIntersectionNum_eq_encard_geodesicSet hg hγ_ne_E).symm
        _ ≤ (C ∩ geodesicSet hg E).encard :=
            geomIntersectionNum_le_encard rfl (mk_geodesicSet hg E)
        _ = 0 := by rw [(hC_disjF E hEF).inter_eq, Set.encard_empty]
    exact Set.disjoint_iff_inter_eq_empty.mpr (Set.encard_eq_zero.mp henc0)
  -- Deduce `Disjoint (geodesicSet hg δ_cl) (geodesicSet hg E)` for all `E ∈ F`.
  have hδ_disjF : ∀ E ∈ F, Disjoint (geodesicSet hg δ_cl) (geodesicSet hg E) := by
    intro E hEF
    have hδ_ne_E : δ_cl ≠ E := by
      intro hEq
      have h1 := hγ_disjF E hEF
      rw [hEq, h1.symm.inter_eq, Set.ncard_empty] at hcard_δγ
      omega
    have henc0 : (geodesicSet hg δ_cl ∩ geodesicSet hg E).encard = 0 := by
      refine le_antisymm ?_ bot_le
      calc (geodesicSet hg δ_cl ∩ geodesicSet hg E).encard
          = geomIntersectionNum δ_cl E :=
            (geomIntersectionNum_eq_encard_geodesicSet hg hδ_ne_E).symm
        _ ≤ (Set.range ζ ∩ geodesicSet hg E).encard :=
            geomIntersectionNum_le_encard hδ_eq_ζ.symm (mk_geodesicSet hg E)
        _ = 0 := by
            rw [(hζ_disjK.mono_right (Set.subset_biUnion_of_mem hEF)).inter_eq, Set.encard_empty]
    exact Set.disjoint_iff_inter_eq_empty.mpr (Set.encard_eq_zero.mp henc0)
  -- Apply `isNonSeparatingRel_of_inter_eq_one` to `γ` and `δ_cl`!
  refine ⟨hC_ess, hγ_disjF, isNonSeparatingRel_of_inter_eq_one hg F hK_conn hγ_disjF hδ_disjF ?_⟩
  rwa [Set.inter_comm]

end CollarDual

end TopologicalSpace
