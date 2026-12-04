module

public import PaperLib.AlgebraicTopology.SemilocallySimplyConnected.LocallySimplyConnected
public import PaperLib.Topology.GeometricManifolds.Developing
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Topology.MetricSpace.IsometricSMul

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.AlgebraicTopology.UniversalCover.Quotient
import TauCeti.Topology.Algebra.Module.LocallyContractible
import TauCeti.Topology.Homeomorph.Quotient

/-!
# Ehresmann–Thurston Completeness for Compact Metric `(G, X)`-Manifolds

Develops the Ehresmann–Thurston completeness and Kleinian uniformization theorem for compact,
connected, Hausdorff `(G, X)`-manifolds modeled on a locally simply connected, simply connected
metric space `X` equipped with an isometric, analytical action of `G`, using
`TauCeti.smulGroupoid`, `TauCeti.IsAnalyticalSMul`, `TauCeti.universalDevelopingMap`, and
`TauCeti.holonomyHom` under standard Lean axioms.

Also provides the compact circle (`AddCircle (1 : ℝ)`) positive witness and the non-compact open
interval (`Set.Ioo (0 : ℝ) 1`) sharpness witness on `(Multiplicative ℝ, ℝ)`.

## Main declarations

- `GeometricManifold.locallySimplyConnectedSpace_of_chartedSpace`: every `ChartedSpace X M`
  modeled on a locally simply connected space `X` is locally simply connected.
- `GeometricManifold.locallyCompactSpace_of_isLocalHomeomorph`: local homeomorphisms pull back
  local compactness.
- `GeometricManifold.properlyDiscontinuousSMul_of_isQuotientCoveringMap`: every quotient covering
  onto a Hausdorff space has properly discontinuous deck action.
- `GeometricManifold.isCoveringMap_universalDevelopingMap_of_compact`,
  `GeometricManifold.universalCoverEquivModelOfCompact`: surjectivity, covering property, and
  homeomorphism `TauCeti.UniversalCover x₀ ≃ₜ X` of `TauCeti.universalDevelopingMap` when `M` is
  compact, connected, and Hausdorff.
- `GeometricManifold.locallyCompactSpace_of_compact_gxManifold`: the model space `X` of a
  nonempty compact Hausdorff `(G, X)`-manifold satisfying the hypotheses above is locally compact.
- `GeometricManifold.compact_completeness`,
  `GeometricManifold.compact_completeness_stronglyLocallyContractible`: Ehresmann–Thurston
  completeness and uniformization producing a free, properly discontinuous subgroup `Γ ≤ G`, a
  `Structomorph (TauCeti.smulGroupoid G X) M (MulAction.orbitRel.Quotient Γ X)`, and
  `FundamentalGroup M x₀ ≃* Γ`.
- `GeometricManifold.intTranslationSubgroup`, `GeometricManifold.addCircle_completeness_witness`,
  `GeometricManifold.isEmpty_structomorph_ioo_quotient`: positive compact circle witness and
  non-compactness sharpness counterexample.
-/

public section

noncomputable section

open Filter Function Set Topology ChartedSpace StructureGroupoid
open scoped Manifold

namespace GeometricManifold

/-! ### 1. Local Simple Connectivity, Local Compactness, and Proper Discontinuity -/

section PointSetBridges

/-- Every `X`-charted space `M` modeled on a locally simply connected space `X` is locally simply
connected. -/
theorem locallySimplyConnectedSpace_of_chartedSpace {X M : Type*} [TopologicalSpace X]
    [TauCeti.LocallySimplyConnectedSpace X] [TopologicalSpace M] [ChartedSpace X M] :
    TauCeti.LocallySimplyConnectedSpace M := by
  refine TauCeti.LocallySimplyConnectedSpace.of_iUnion_isOpen
    (U := fun p : M ↦ (chartAt X p).source) (fun p ↦ (chartAt X p).open_source)
    (eq_univ_iff_forall.mpr fun p ↦ mem_iUnion.mpr ⟨p, mem_chart_source X p⟩) fun p ↦ ?_
  have : TauCeti.LocallySimplyConnectedSpace (chartAt X p).target :=
    (chartAt X p).open_target.locallySimplyConnectedSpace
  exact (chartAt X p).toHomeomorphSourceTarget.locallySimplyConnectedSpace_iff.mpr inferInstance

/-- If `f : E → M` is a local homeomorphism into a locally compact space `M`, then `E` is locally
compact. -/
theorem locallyCompactSpace_of_isLocalHomeomorph {E M : Type*} [TopologicalSpace E]
    [TopologicalSpace M] [LocallyCompactSpace M] {f : E → M} (hf : IsLocalHomeomorph f) :
    LocallyCompactSpace E := by
  refine LocallyCompactSpace.mk fun e n hn ↦ ?_
  obtain ⟨φ, he, hφ⟩ := hf e
  have hmem : (φ.symm ⁻¹' n) ∩ φ.target ∈ 𝓝 (φ e) :=
    Filter.inter_mem
      ((φ.continuousAt_symm (φ.map_source he)).preimage_mem_nhds
        (by rw [φ.left_inv he]; exact hn))
      (φ.open_target.mem_nhds (φ.map_source he))
  obtain ⟨K, hK_nhds, hK_sub, hK_comp⟩ := local_compact_nhds hmem
  refine ⟨φ.symm '' K, ?_, ?_, hK_comp.image_of_continuousOn
    (φ.continuousOn_invFun.mono (hK_sub.trans inter_subset_right))⟩
  · refine Filter.mem_of_superset
      (Filter.inter_mem (φ.open_source.mem_nhds he) ((φ.continuousAt he).preimage_mem_nhds hK_nhds))
      fun z ⟨hz_src, hzK⟩ ↦ ⟨φ z, hzK, φ.left_inv hz_src⟩
  · rintro _ ⟨y, hyK, rfl⟩
    exact (hK_sub hyK).1

/-- Any quotient covering map `p : E → X` onto a Hausdorff space `X` has a properly discontinuous
group action on `E`. -/
theorem properlyDiscontinuousSMul_of_isQuotientCoveringMap {E X G : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [T2Space X] [Group G] [MulAction G E] {p : E → X}
    (hp : IsQuotientCoveringMap p G) : ProperlyDiscontinuousSMul G E := by
  have _ := hp.toContinuousConstSMul
  refine ⟨fun {K L} hK hL ↦ ?_⟩
  have hcover : ∀ kl : K × L, ∃ W : Set (E × E), IsOpen W ∧ (kl.1.1, kl.2.1) ∈ W ∧
      Set.Finite {γ : G | ∃ x ∈ W, γ • x.1 = x.2} := fun ⟨⟨k₀, _⟩, ⟨l₀, _⟩⟩ ↦ by
    by_cases hpkl : p k₀ = p l₀
    · obtain ⟨γ₀, hγ₀⟩ := MulAction.mem_orbit_iff.mp (hp.apply_eq_iff_mem_orbit.mp hpkl.symm)
      obtain ⟨U, hU_nhds, hU_disj⟩ := hp.disjoint l₀
      obtain ⟨V, hVU, hVo, hl₀V⟩ := _root_.mem_nhds_iff.mp hU_nhds
      let W : Set (E × E) := ((γ₀ • · : E → E) ⁻¹' V) ×ˢ V
      have hWo : IsOpen W :=
        (hVo.preimage (continuous_const_smul γ₀)).prod hVo
      refine ⟨W, hWo, ⟨hγ₀.symm ▸ hl₀V, hl₀V⟩,
        (Set.finite_singleton γ₀).subset fun γ ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩ ↦ ?_⟩
      rw [Set.mem_singleton_iff]
      have h1 : γ * γ₀⁻¹ = 1 := hU_disj (γ * γ₀⁻¹)
        ⟨y, ⟨γ₀ • x, hVU hx, by simp [mul_smul, hxy]⟩, hVU hy⟩
      exact mul_inv_eq_one.mp h1
    · obtain ⟨A, B, hAo, hBo, hkA, hlB, hAB⟩ := t2_separation hpkl
      let W : Set (E × E) := (p ⁻¹' A) ×ˢ (p ⁻¹' B)
      have hWo : IsOpen W :=
        (hAo.preimage hp.continuous).prod (hBo.preimage hp.continuous)
      refine ⟨W, hWo, ⟨hkA, hlB⟩, Set.finite_empty.subset fun γ ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩ ↦ ?_⟩
      dsimp only at hx hy hxy
      have hpx : p x = p y := by rw [← hxy, hp.map_smul γ]
      exact hAB.le_bot ⟨hx, hpx ▸ hy⟩
  choose W hWo hmemW hfinW using hcover
  obtain ⟨F, hF_cov⟩ := (hK.prod hL).elim_finite_subcover
    (fun kl : K × L ↦ W kl) (fun kl ↦ hWo kl) fun x hx ↦
      Set.mem_iUnion.mpr ⟨⟨⟨x.1, hx.1⟩, ⟨x.2, hx.2⟩⟩, hmemW ⟨⟨x.1, hx.1⟩, ⟨x.2, hx.2⟩⟩⟩
  refine (F.finite_toSet.biUnion fun kl _ ↦ hfinW kl).subset fun γ ⟨_, ⟨k, hk, rfl⟩, hl⟩ ↦ ?_
  have hmemKL : (k, γ • k) ∈ K ×ˢ L := ⟨hk, hl⟩
  obtain ⟨kl, hklF, hkW⟩ := Set.mem_iUnion₂.mp (hF_cov hmemKL)
  exact Set.mem_biUnion hklF ⟨(k, γ • k), hkW, rfl⟩

end PointSetBridges

/-! ### 2. Uniform Ball Charts and Covering Completeness of `TauCeti.universalDevelopingMap` -/

section UniformBallCharts

private lemma exists_uniform_ball_charts_universalCover {G X M : Type*} [Group G] [MetricSpace X]
    [TauCeti.LocallySimplyConnectedSpace X] [MulAction G X] [IsIsometricSMul G X]
    [TauCeti.IsAnalyticalSMul G X] [TopologicalSpace M] [ChartedSpace X M]
    [HasGroupoid M (TauCeti.smulGroupoid G X)] [CompactSpace M] [ConnectedSpace M]
    (x₀ : M) :
    ∃ ε > 0, ∃ ballChart :
        TauCeti.UniversalCover x₀ → OpenPartialHomeomorph (TauCeti.UniversalCover x₀) X,
      (∀ qt, qt ∈ (ballChart qt).source) ∧
      (∀ qt, (ballChart qt).target = Metric.ball (TauCeti.universalDevelopingMap G X x₀ qt) ε) ∧
      (∀ qt, ∀ z ∈ (ballChart qt).source,
        ballChart qt z = TauCeti.universalDevelopingMap G X x₀ z) := by
  have _ : TauCeti.LocallySimplyConnectedSpace M :=
    locallySimplyConnectedSpace_of_chartedSpace (X := X) (M := M)
  have _ : PathConnectedSpace M := .of_locallyPathConnectedSpace
  let π : TauCeti.UniversalCover x₀ → M := TauCeti.UniversalCover.proj (x₀ := x₀)
  let D : TauCeti.UniversalCover x₀ → X := TauCeti.universalDevelopingMap G X x₀
  let ρ : FundamentalGroup M x₀ →* G := TauCeti.holonomyHom G X x₀
  have hπ_cov : IsCoveringMap π := TauCeti.UniversalCover.isCoveringMap x₀
  have hπ_loc : IsLocalHomeomorph π := hπ_cov.isLocalHomeomorph
  choose pt_c hpt_c using TauCeti.UniversalCover.proj_surjective (x₀ := x₀)
  choose e_c hpte_c he_c using fun p ↦ hπ_loc (pt_c p)
  let φ_c : M → OpenPartialHomeomorph M X := fun p ↦ chartAt X p
  let U_p : M → Set M := fun p ↦ pathComponentIn ((e_c p).target ∩ (φ_c p).source) p
  have hp_inter : ∀ p, p ∈ (e_c p).target ∩ (φ_c p).source := fun p ↦ by
    have h1 : (e_c p) (pt_c p) ∈ (e_c p).target := (e_c p).map_source (hpte_c p)
    rw [← he_c p] at h1
    change (pt_c p).proj ∈ (e_c p).target at h1
    rw [hpt_c p] at h1
    exact ⟨h1, mem_chart_source X p⟩
  have hU_p_o : ∀ p, IsOpen (U_p p) :=
    fun p ↦ ((e_c p).open_target.inter (φ_c p).open_source).pathComponentIn p
  have hp_Up : ∀ p, p ∈ U_p p := fun p ↦ mem_pathComponentIn_self (hp_inter p)
  have hU_p_conn : ∀ p, IsConnected (U_p p) :=
    fun p ↦ (isPathConnected_pathComponentIn (hp_inter p)).isConnected
  have hUp_et : ∀ p, U_p p ⊆ (e_c p).target :=
    fun _ ↦ pathComponentIn_subset.trans inter_subset_left
  have hUp_φ : ∀ p, U_p p ⊆ (φ_c p).source :=
    fun _ ↦ pathComponentIn_subset.trans inter_subset_right
  choose R hR_pos hR_sub using fun p ↦
    Metric.isOpen_iff.mp ((φ_c p).isOpen_image_of_subset_source (hU_p_o p) (hUp_φ p))
      (φ_c p p) ⟨p, hp_Up p, rfl⟩
  let rad : M → ℝ := fun p ↦ R p / 2
  have hrad_pos : ∀ p, 0 < rad p := fun p ↦ half_pos (hR_pos p)
  have hball_sub : ∀ p, Metric.ball (φ_c p p) (2 * rad p) ⊆ φ_c p '' U_p p := fun p ↦ by
    simpa [rad, mul_div_cancel₀ (R p) (two_ne_zero' ℝ)] using hR_sub p
  let W_cov : M → Set M := fun p ↦ U_p p ∩ φ_c p ⁻¹' Metric.ball (φ_c p p) (rad p)
  obtain ⟨F, -, hF_cov⟩ := isCompact_univ.elim_nhds_subcover W_cov fun p _ ↦
    (((φ_c p).continuousOn_toFun.mono (hUp_φ p)).isOpen_inter_preimage (hU_p_o p)
      Metric.isOpen_ball).mem_nhds ⟨hp_Up p, Metric.mem_ball_self (hrad_pos p)⟩
  have hF_ne : F.Nonempty := let ⟨p, hpF, _⟩ := mem_iUnion₂.mp (hF_cov (mem_univ x₀)); ⟨p, hpF⟩
  set ε : ℝ := F.inf' hF_ne rad
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hF_ne).mpr fun p _ ↦ hrad_pos p
  have hex_chart : ∀ qt : TauCeti.UniversalCover x₀,
      ∃ ψ : OpenPartialHomeomorph (TauCeti.UniversalCover x₀) X,
        qt ∈ ψ.source ∧ ψ.target = Metric.ball (D qt) ε ∧ ∀ z ∈ ψ.source, ψ z = D z := by
    classical
    intro qt
    obtain ⟨p, hpF, hπq_Up, hπq_ball⟩ := mem_iUnion₂.mp (hF_cov (mem_univ (π qt)))
    have himg_e : (e_c p).IsImage (π ⁻¹' U_p p) (U_p p) := fun _ _ ↦ by rw [mem_preimage, he_c p]
    let e_res : OpenPartialHomeomorph (TauCeti.UniversalCover x₀) M :=
      himg_e.restr ((e_c p).open_source.inter ((hU_p_o p).preimage hπ_loc.continuous))
    have he_res_tgt : e_res.target = U_p p := inter_eq_right.mpr (hUp_et p)
    let qt₀ : TauCeti.UniversalCover x₀ := e_res.symm (π qt)
    have hqt₀_src : qt₀ ∈ e_res.source := e_res.map_target (he_res_tgt.symm ▸ hπq_Up)
    have hπ_qt₀ : π qt₀ = π qt := by
      have h1 : e_res qt₀ = π qt := e_res.right_inv (he_res_tgt.symm ▸ hπq_Up)
      change e_c p qt₀ = π qt at h1
      rwa [← he_c p] at h1
    obtain ⟨δ, hδ⟩ := TauCeti.UniversalCover.proj_eq_iff_mem_orbit.mp hπ_qt₀.symm
    change δ • qt₀ = qt at hδ
    let φt := e_res.trans (φ_c p)
    have hqt₀_φt : qt₀ ∈ φt.source := ⟨hqt₀_src, by
      change e_c p qt₀ ∈ (φ_c p).source
      rw [← he_c p, hπ_qt₀]; exact hUp_φ p hπq_Up⟩
    have hφt_tgt : φt.target = φ_c p '' U_p p := by
      change (e_res.trans (φ_c p)).target = _
      rw [OpenPartialHomeomorph.trans_target'', he_res_tgt, inter_eq_right.mpr (hUp_φ p)]
    have hφt_tgt_open : IsOpen φt.target :=
      hφt_tgt ▸ (φ_c p).isOpen_image_of_subset_source (hU_p_o p) (hUp_φ p)
    have hφt_tgt_conn : IsConnected φt.target :=
      hφt_tgt ▸ (hU_p_conn p).image (φ_c p) ((φ_c p).continuousOn_toFun.mono (hUp_φ p))
    let f_loc : X → X := fun y ↦ if y ∈ φt.target then D (φt.symm y) else y
    have hf_loc_prop : (TauCeti.smulPregroupoid G X).property f_loc φt.target :=
      TauCeti.smulPregroupoid_property.mpr fun y hy ↦ by
      let u := φt.symm y
      have hu_src : u ∈ φt.source := φt.map_target hy
      have hu_proj_mem : u.proj ∈ (φ_c p).source := by
        have h1 : e_c p u ∈ (φ_c p).source := hu_src.2
        rwa [← he_c p] at h1
      obtain ⟨g₁, hg₁⟩ := TauCeti.exists_smul_eventuallyEq_chartAt (G := G)
        (chart_mem_atlas X p) hu_proj_mem
      have hD_u : D =ᶠ[𝓝 u] fun w ↦ TauCeti.pathTransport G X u.path • chartAt X u.proj (π w) := by
        filter_upwards [TauCeti.universalDevelopingMap_eventuallyEq_chartAt G X x₀ u] with w hw
        dsimp only [D]
        rw [hw, hπ_loc.chartAt_chartedSpaceComap_apply u w]
      have hcomp_cont : ContinuousAt (fun x : X ↦ π (φt.symm x)) y :=
        hπ_loc.continuous.continuousAt.comp (φt.continuousAt_symm hy)
      have hφ_symm_ev : (fun x : X ↦ π (φt.symm x)) =ᶠ[𝓝 y] (φ_c p).symm := by
        filter_upwards [hφt_tgt_open.mem_nhds hy,
          (φt.continuousOn_symm.continuousAt (hφt_tgt_open.mem_nhds hy)).preimage_mem_nhds
            (φt.open_source.mem_nhds hu_src)] with x hx_tgt hx_src
        have hright : φt (φt.symm x) = x := φt.right_inv hx_tgt
        have he_x : e_res (φt.symm x) = π (φt.symm x) := (congrFun (he_c p) (φt.symm x)).symm
        have hφx : φ_c p (π (φt.symm x)) = x := by
          change φ_c p (e_res (φt.symm x)) = x at hright
          rwa [he_x] at hright
        have hmem_φ : π (φt.symm x) ∈ (φ_c p).source := by
          have := hx_src.2; change e_c p (φt.symm x) ∈ (φ_c p).source at this
          rwa [← he_c p] at this
        conv_rhs => rw [← hφx, (φ_c p).left_inv hmem_φ]
      have hD_ev := (φt.continuousAt_symm hy).eventually hD_u
      have hg₁_ev := hcomp_cont.eventually hg₁
      have hy_φt : y ∈ (φ_c p).target := by
        obtain ⟨q, hqU, hqy⟩ := hφt_tgt ▸ hy
        rw [← hqy]
        exact (φ_c p).map_source (hUp_φ p hqU)
      refine ⟨TauCeti.pathTransport G X u.path * g₁⁻¹, ?_⟩
      filter_upwards [hφt_tgt_open.mem_nhds hy, hD_ev, hg₁_ev, hφ_symm_ev,
        (φ_c p).open_target.mem_nhds hy_φt] with x hx hDx hgx hpx hx_φt
      change (if x ∈ φt.target then D (φt.symm x) else x) =
        (TauCeti.pathTransport G X u.path * g₁⁻¹) • x
      simp only [hx, ↓reduceIte]
      rw [hDx]
      have hx_inv : g₁⁻¹ • φ_c p (π (φt.symm x)) = chartAt X u.proj (π (φt.symm x)) := by
        change g₁⁻¹ • chartAt X p (π (φt.symm x)) = _
        rw [hgx, inv_smul_smul]
      rw [← hx_inv, mul_smul]
      congr 2
      rw [show π (φt.symm x) = (φ_c p).symm x from hpx, (φ_c p).right_inv hx_φt]
    obtain ⟨g₀, hg₀_on, -⟩ :=
      TauCeti.existsUnique_smul_eqOn_of_isConnected hφt_tgt_open hφt_tgt_conn hf_loc_prop
    have hg₀_eq : ∀ u ∈ φt.source, D u = g₀ • φt u := fun u hu ↦ by
      have hy : φt u ∈ φt.target := φt.map_source hu
      have h := hg₀_on hy
      change (if φt u ∈ φt.target then D (φt.symm (φt u)) else φt u) = g₀ • φt u at h
      simp only [hy, ↓reduceIte] at h
      rwa [φt.left_inv hu] at h
    let ψ₀ := ((Homeomorph.smul δ⁻¹).toOpenPartialHomeomorph.trans φt).transHomeomorph
      (IsometryEquiv.constSMul (ρ δ * g₀)).toHomeomorph
    have hψ₀_eq : ∀ z ∈ ψ₀.source, ψ₀ z = D z := fun z hz ↦ by
      have hz_inv : δ⁻¹ • z ∈ φt.source := hz.2
      change (ρ δ * g₀) • φt (δ⁻¹ • z) = D z
      rw [mul_smul, ← hg₀_eq (δ⁻¹ • z) hz_inv]
      have hsm := TauCeti.universalDevelopingMap_smul G X x₀ δ (δ⁻¹ • z)
      change D (δ • (δ⁻¹ • z)) = ρ δ • D (δ⁻¹ • z) at hsm
      rw [← hsm, smul_inv_smul]
    have hqt_ψ₀ : qt ∈ ψ₀.source := ⟨trivial, by simpa [← hδ] using hqt₀_φt⟩
    have hball_ψ₀ : Metric.ball (D qt) ε ⊆ ψ₀.target := fun y hy ↦ by
      refine ⟨?_, trivial⟩
      change (ρ δ * g₀)⁻¹ • y ∈ φt.target; rw [hφt_tgt]
      apply hball_sub p; rw [Metric.mem_ball]
      have hDqt : D qt = (ρ δ * g₀) • φ_c p (π qt) := by
        have h1 := (hψ₀_eq qt hqt_ψ₀).symm
        change D qt = (ρ δ * g₀) • φ_c p (e_c p (δ⁻¹ • qt)) at h1
        rw [← he_c p] at h1
        change D qt = (ρ δ * g₀) • φ_c p (δ⁻¹ • qt).proj at h1
        rwa [TauCeti.UniversalCover.proj_smul] at h1
      have hd₁ : dist ((ρ δ * g₀)⁻¹ • y) (φ_c p (π qt)) < ε := by
        have hiso := (isometry_smul X (ρ δ * g₀)).dist_eq ((ρ δ * g₀)⁻¹ • y) (φ_c p (π qt))
        rw [← hiso, smul_inv_smul, ← hDqt]; exact Metric.mem_ball.mp hy
      have hεr : ε ≤ rad p := Finset.inf'_le rad hpF
      linarith [dist_triangle ((ρ δ * g₀)⁻¹ • y) (φ_c p (π qt)) (φ_c p p),
        Metric.mem_ball.mp hπq_ball]
    have himg : ψ₀.IsImage (ψ₀ ⁻¹' Metric.ball (D qt) ε) (Metric.ball (D qt) ε) :=
      fun _ _ ↦ Iff.rfl
    let ψ := himg.restr (ψ₀.continuousOn.isOpen_inter_preimage ψ₀.open_source Metric.isOpen_ball)
    exact ⟨ψ, ⟨hqt_ψ₀, by rw [mem_preimage, hψ₀_eq qt hqt_ψ₀]; exact Metric.mem_ball_self hε_pos⟩,
      inter_eq_right.mpr hball_ψ₀, fun z hz ↦ hψ₀_eq z hz.1⟩
  choose ballChart hmem htgt heq using hex_chart
  exact ⟨ε, hε_pos, ballChart, hmem, htgt, heq⟩

private lemma surjective_and_isCoveringMap_of_ball_charts {E X : Type*} [TopologicalSpace E]
    [Nonempty E] [T2Space E] [MetricSpace X] [LocallyPathConnectedSpace X] [ConnectedSpace X]
    {D : E → X} (hD_loc : IsLocalHomeomorph D) {ε : ℝ} (hε : 0 < ε)
    (ballChart : E → OpenPartialHomeomorph E X)
    (hmem : ∀ e, e ∈ (ballChart e).source)
    (htgt : ∀ e, (ballChart e).target = Metric.ball (D e) ε)
    (heq : ∀ e, ∀ z ∈ (ballChart e).source, ballChart e z = D z) :
    Surjective D ∧ IsCoveringMap D := by
  have hright_D : ∀ (e : E) {v : X}, v ∈ Metric.ball (D e) ε →
      (ballChart e).symm v ∈ (ballChart e).source ∧ D ((ballChart e).symm v) = v := fun e v hv ↦ by
    have hv' : v ∈ (ballChart e).target := (htgt e).symm ▸ hv
    have hsrc : (ballChart e).symm v ∈ (ballChart e).source := (ballChart e).map_target hv'
    exact ⟨hsrc, (heq e _ hsrc).symm.trans ((ballChart e).right_inv hv')⟩
  have hleft_D : ∀ (e z : E), z ∈ (ballChart e).source → (ballChart e).symm (D z) = z :=
    fun e z hz ↦ heq e z hz ▸ (ballChart e).left_inv hz
  have hclopen : IsClopen (range D) :=
    ⟨isClosed_of_closure_subset fun x hx ↦
      let ⟨_, ⟨e, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hx ε hε
      ⟨(ballChart e).symm x, (hright_D e (Metric.mem_ball.mpr hdist)).2⟩,
     hD_loc.isOpenMap.isOpen_range⟩
  have hsurj : Surjective D := range_eq_univ.mp (hclopen.eq_univ (range_nonempty D))
  refine ⟨hsurj, ?_⟩
  have : ∀ x : X, DiscreteTopology (D ⁻¹' {x}) :=
    fun x ↦ (hD_loc.isLocallyInjective.isDiscrete_preimage_singleton x).to_subtype
  have : Nonempty (X → E) := ⟨fun _ ↦ Classical.arbitrary E⟩
  have htriv_all : ∀ x : X, ∃ t : Bundle.Trivialization (D ⁻¹' {x}) D, x ∈ t.baseSet := fun x ↦ by
    obtain ⟨e_x, hex⟩ := hsurj x
    have : Nonempty (D ⁻¹' {x}) := ⟨⟨e_x, hex⟩⟩
    set V : Set X := pathComponentIn (Metric.ball x (ε / 2)) x
    have hx_ball : x ∈ Metric.ball x (ε / 2) := Metric.mem_ball_self (half_pos hε)
    have hVo : IsOpen V := Metric.isOpen_ball.pathComponentIn x
    have hxV : x ∈ V := mem_pathComponentIn_self hx_ball
    have hV_pre : IsPreconnected V :=
      (isPathConnected_pathComponentIn hx_ball).isConnected.isPreconnected
    have hV_tgt : ∀ y : D ⁻¹' {x}, V ⊆ Metric.ball (D y.1) ε := fun y _ hw ↦ by
      have hdy : D y.1 = x := y.2
      exact hdy.symm ▸ Metric.ball_subset_ball (by linarith) (pathComponentIn_subset hw)
    have hsec_eqOn : ∀ {a b : E}, V ⊆ Metric.ball (D a) ε → V ⊆ Metric.ball (D b) ε →
        ∀ {v : X}, v ∈ V → (ballChart a).symm v = (ballChart b).symm v →
        EqOn (ballChart a).symm (ballChart b).symm V := fun {a b} ha hb {_} hv hab ↦
      (T2Space.isSeparatedMap D).eqOn_of_leftInvOn hD_loc.isLocallyInjective hV_pre
        ((ballChart a).continuousOn_invFun.mono ((htgt a).symm ▸ ha))
        ((ballChart b).continuousOn_invFun.mono ((htgt b).symm ▸ hb))
        (fun w hw ↦ (hright_D a (ha hw)).2) (fun w hw ↦ (hright_D b (hb hw)).2) hv hab
    let sheet : D ⁻¹' {x} → Set E := fun y ↦ (ballChart y.1).source ∩ D ⁻¹' V
    have hsheet_open : ∀ y, IsOpen (sheet y) :=
      fun y ↦ (ballChart y.1).open_source.inter (hVo.preimage hD_loc.continuous)
    have hinj : ∀ y, (sheet y).InjOn D := fun y z₁ hz₁ z₂ hz₂ hDz ↦ by
      rw [← hleft_D y.1 z₁ hz₁.1, ← hleft_D y.1 z₂ hz₂.1, hDz]
    have hsurj_sheet : ∀ y, (sheet y).SurjOn D V := fun y v hv ↦
      let ⟨hsrc, hDv⟩ := hright_D y.1 (hV_tgt y hv)
      ⟨(ballChart y.1).symm v, ⟨hsrc, by simpa [hDv] using hv⟩, hDv⟩
    have hopen_iff : ∀ y, ∀ {W : Set X}, W ⊆ V → (IsOpen W ↔ IsOpen (D ⁻¹' W ∩ sheet y)) :=
      fun y W hWV ↦ ⟨fun hWo ↦ (hWo.preimage hD_loc.continuous).inter (hsheet_open y), fun hO ↦ by
        convert hD_loc.isOpenMap _ hO using 1; ext w
        refine ⟨fun hwW ↦ ?_, ?_⟩
        · obtain ⟨hsrc, hDw⟩ := hright_D y.1 (hV_tgt y (hWV hwW))
          exact ⟨(ballChart y.1).symm w, ⟨by simpa [hDw] using hwW, hsrc,
            by simpa [hDw] using hWV hwW⟩, hDw⟩
        · rintro ⟨z, ⟨hzW, _⟩, rfl⟩; exact hzW⟩
    have hdisj : Pairwise (Disjoint on sheet) := fun y₁ y₂ hne ↦
      Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne <| Subtype.ext <| by
        have heq_on := hsec_eqOn (hV_tgt y₁) (hV_tgt y₂) hz₁.2
          ((hleft_D y₁.1 z hz₁.1).trans (hleft_D y₂.1 z hz₂.1).symm)
        have hx₁ : (ballChart y₁.1).symm x = y₁.1 :=
          (congrArg _ y₁.2.symm).trans (hleft_D y₁.1 y₁.1 (hmem y₁.1))
        have hx₂ : (ballChart y₂.1).symm x = y₂.1 :=
          (congrArg _ y₂.2.symm).trans (hleft_D y₂.1 y₂.1 (hmem y₂.1))
        exact hx₁.symm.trans ((heq_on hxV).trans hx₂)
    have hexh : D ⁻¹' V ⊆ ⋃ y : D ⁻¹' {x}, sheet y := fun z hzV ↦ by
      have hV_z : V ⊆ Metric.ball (D z) ε := fun w hw ↦ Metric.mem_ball.mpr <| by
        linarith [Metric.mem_ball.mp (pathComponentIn_subset hw),
          Metric.mem_ball.mp (pathComponentIn_subset hzV), dist_triangle w x (D z),
          dist_comm x (D z)]
      obtain ⟨_, hDy₀⟩ := hright_D z (hV_z hxV)
      let y₀ : D ⁻¹' {x} := ⟨(ballChart z).symm x, hDy₀⟩
      have hx_eq : (ballChart z).symm x = (ballChart y₀.1).symm x :=
        ((congrArg _ hDy₀.symm).trans (hleft_D y₀.1 y₀.1 (hmem y₀.1))).symm
      have heq_on := hsec_eqOn hV_z (hV_tgt y₀) hxV hx_eq
      have hz_eq : z = (ballChart y₀.1).symm (D z) :=
        (hleft_D z z (hmem z)).symm.trans (heq_on hzV)
      exact mem_iUnion.mpr ⟨y₀, hz_eq.symm ▸ (hright_D y₀.1 (hV_tgt y₀ hzV)).1, hzV⟩
    exact ⟨IsOpen.trivializationDiscrete sheet V hVo hopen_iff hinj hsurj_sheet hdisj hexh, hxV⟩
  choose triv htriv using htriv_all
  exact IsCoveringMap.mk D (fun x ↦ D ⁻¹' {x}) triv htriv

end UniformBallCharts

/-! ### 3. Ehresmann–Thurston Compact Completeness and Uniformization -/

section Completeness

/-- For a compact, connected, Hausdorff `(G, X)`-manifold `M` modeled on a connected locally simply
connected metric space `X` with an analytical isometric `G`-action, `TauCeti.universalDevelopingMap`
is a surjective covering map onto `X`. -/
theorem isCoveringMap_universalDevelopingMap_of_compact {G X M : Type*} [Group G] [MetricSpace X]
    [TauCeti.LocallySimplyConnectedSpace X] [ConnectedSpace X] [MulAction G X] [IsIsometricSMul G X]
    [TauCeti.IsAnalyticalSMul G X] [TopologicalSpace M] [ChartedSpace X M]
    [HasGroupoid M (TauCeti.smulGroupoid G X)] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    (x₀ : M) :
    Function.Surjective (TauCeti.universalDevelopingMap G X x₀) ∧
      IsCoveringMap (TauCeti.universalDevelopingMap G X x₀) := by
  have _ : TauCeti.LocallySimplyConnectedSpace M :=
    locallySimplyConnectedSpace_of_chartedSpace (X := X) (M := M)
  have _ : PathConnectedSpace M := .of_locallyPathConnectedSpace
  have hπ_cov : IsCoveringMap (TauCeti.UniversalCover.proj (x₀ := x₀)) :=
    TauCeti.UniversalCover.isCoveringMap x₀
  have _ : T2Space (TauCeti.UniversalCover x₀) := hπ_cov.t2Space
  have hD_loc : IsLocalHomeomorph (TauCeti.universalDevelopingMap G X x₀) :=
    TauCeti.isLocalHomeomorph_universalDevelopingMap G X x₀
  obtain ⟨ε, hε, ballChart, hmem, htgt, heq⟩ :=
    exists_uniform_ball_charts_universalCover (G := G) (X := X) x₀
  exact surjective_and_isCoveringMap_of_ball_charts hD_loc hε ballChart hmem htgt heq

private lemma injective_universalDevelopingMap_of_compact {G X M : Type*} [Group G] [MetricSpace X]
    [TauCeti.LocallySimplyConnectedSpace X] [SimplyConnectedSpace X] [MulAction G X]
    [IsIsometricSMul G X] [TauCeti.IsAnalyticalSMul G X] [TopologicalSpace M] [ChartedSpace X M]
    [HasGroupoid M (TauCeti.smulGroupoid G X)] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    (x₀ : M) : Function.Injective (TauCeti.universalDevelopingMap G X x₀) := by
  have _ : TauCeti.LocallySimplyConnectedSpace M :=
    locallySimplyConnectedSpace_of_chartedSpace (X := X) (M := M)
  have _ : PathConnectedSpace M := .of_locallyPathConnectedSpace
  have hD_cov : IsCoveringMap (TauCeti.universalDevelopingMap G X x₀) :=
    (isCoveringMap_universalDevelopingMap_of_compact (G := G) (X := X) x₀).2
  let pt₀ : TauCeti.UniversalCover x₀ := TauCeti.UniversalCover.basepointLift x₀
  obtain ⟨F_inv, ⟨hF_pt₀, hDF⟩, -⟩ := hD_cov.existsUnique_continuousMap_lifts
    (ContinuousMap.id X) (TauCeti.universalDevelopingMap G X x₀ pt₀) pt₀ rfl
  have hFD : F_inv ∘ TauCeti.universalDevelopingMap G X x₀ = id :=
    hD_cov.eq_of_comp_eq (F_inv.continuous.comp hD_cov.continuous) continuous_id
      (funext fun qt ↦ congr_fun hDF (TauCeti.universalDevelopingMap G X x₀ qt)) pt₀ hF_pt₀
  exact LeftInverse.injective (congr_fun hFD)

/-- When `X` is simply connected in `isCoveringMap_universalDevelopingMap_of_compact`,
`TauCeti.universalDevelopingMap G X x₀` upgrades to a global homeomorphism
`TauCeti.UniversalCover x₀ ≃ₜ X`. -/
def universalCoverEquivModelOfCompact {G X M : Type*} [Group G] [MetricSpace X]
    [TauCeti.LocallySimplyConnectedSpace X] [SimplyConnectedSpace X] [MulAction G X]
    [IsIsometricSMul G X] [TauCeti.IsAnalyticalSMul G X] [TopologicalSpace M] [ChartedSpace X M]
    [HasGroupoid M (TauCeti.smulGroupoid G X)] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    (x₀ : M) : TauCeti.UniversalCover x₀ ≃ₜ X :=
  let _ : TauCeti.LocallySimplyConnectedSpace M :=
    locallySimplyConnectedSpace_of_chartedSpace (X := X) (M := M)
  let _ : PathConnectedSpace M := .of_locallyPathConnectedSpace
  (TauCeti.isLocalHomeomorph_universalDevelopingMap G X x₀).toHomeomorphOfBijective
    ⟨injective_universalDevelopingMap_of_compact (G := G) (X := X) x₀,
      (isCoveringMap_universalDevelopingMap_of_compact (G := G) (X := X) x₀).1⟩

/-- Pointwise evaluation of `universalCoverEquivModelOfCompact`. -/
@[simp, grind =]
theorem coe_universalCoverEquivModelOfCompact {G X M : Type*} [Group G] [MetricSpace X]
    [TauCeti.LocallySimplyConnectedSpace X] [SimplyConnectedSpace X] [MulAction G X]
    [IsIsometricSMul G X] [TauCeti.IsAnalyticalSMul G X] [TopologicalSpace M] [ChartedSpace X M]
    [HasGroupoid M (TauCeti.smulGroupoid G X)] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    (x₀ : M) :
    ⇑(universalCoverEquivModelOfCompact (G := G) (X := X) x₀) =
      TauCeti.universalDevelopingMap G X x₀ := by
  unfold universalCoverEquivModelOfCompact
  rfl

/-- Under the hypotheses of `universalCoverEquivModelOfCompact`, the model space `X` is locally
compact. -/
theorem locallyCompactSpace_of_compact_gxManifold {G X M : Type*} [Group G] [MetricSpace X]
    [TauCeti.LocallySimplyConnectedSpace X] [SimplyConnectedSpace X] [MulAction G X]
    [IsIsometricSMul G X] [TauCeti.IsAnalyticalSMul G X] [TopologicalSpace M] [ChartedSpace X M]
    [HasGroupoid M (TauCeti.smulGroupoid G X)] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    (x₀ : M) : LocallyCompactSpace X := by
  have _ : TauCeti.LocallySimplyConnectedSpace M :=
    locallySimplyConnectedSpace_of_chartedSpace (X := X) (M := M)
  have _ : PathConnectedSpace M := .of_locallyPathConnectedSpace
  have _ : LocallyCompactSpace (TauCeti.UniversalCover x₀) :=
    locallyCompactSpace_of_isLocalHomeomorph
      (TauCeti.UniversalCover.isCoveringMap x₀).isLocalHomeomorph
  exact (universalCoverEquivModelOfCompact (G := G) (X := X) x₀)
    |>.symm.isOpenEmbedding.locallyCompactSpace

private lemma isSMulChartedMap_quotientMk_of_properlyDiscontinuous {G X : Type*} [Group G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [T2Space X]
    [LocallyCompactSpace X] (Γ : Subgroup G) [ProperlyDiscontinuousSMul Γ X]
    [IsCancelSMul Γ X] :
    TauCeti.IsSMulChartedMap G X (Quotient.mk (MulAction.orbitRel Γ X)) := by
  have _ := TauCeti.hasGroupoid_smulGroupoid_quotient_subgroup (G := G) (X := X) Γ
  have hq_cov := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Γ) (E := X)
  refine TauCeti.isSMulChartedMap_iff.mpr fun x ↦ TauCeti.isSMulChartedMapAt_iff.mpr
    ⟨hq_cov.continuous.continuousAt, ?_⟩
  let c := chartAt X (Quotient.mk (MulAction.orbitRel Γ X) x)
  obtain ⟨z, hz⟩ := TauCeti.exists_symm_eq_quotientMk_of_mem_atlas_quotient (G := Γ) (M := X)
    (H := X) (chart_mem_atlas X (Quotient.mk (MulAction.orbitRel Γ X) x))
  have hz' : ∀ w ∈ c.target, c.symm w = Quotient.mk (MulAction.orbitRel Γ X) w := by
    intro w hw; simpa [chartAt_self_eq] using (hz w hw).2
  let y₀ : X := c (Quotient.mk (MulAction.orbitRel Γ X) x)
  have hy₀_mem : y₀ ∈ c.target := c.map_source (mem_chart_source X _)
  have hy₀_eq : Quotient.mk (MulAction.orbitRel Γ X) y₀ =
      Quotient.mk (MulAction.orbitRel Γ X) x := by
    rw [← hz' y₀ hy₀_mem, c.left_inv (mem_chart_source X _)]
  obtain ⟨γ, hγ⟩ := Quotient.exact hy₀_eq
  have hγ_eq : (γ : G) • x = y₀ := hγ
  refine ⟨(γ : G), ?_⟩
  have hev_tgt : ∀ᶠ u in 𝓝 x, ((γ : G) • u) ∈ c.target :=
    (continuous_const_smul (γ : G)).continuousAt.preimage_mem_nhds
      (c.open_target.mem_nhds (hγ_eq ▸ hy₀_mem))
  have hev_src : ∀ᶠ u in 𝓝 x, Quotient.mk (MulAction.orbitRel Γ X) u ∈ c.source :=
    hq_cov.continuous.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds (mem_chart_source X _))
  filter_upwards [hev_tgt, hev_src] with u hu_tgt hu_src
  simp only [Function.comp_apply, chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.refl_apply, id_eq]
  have hqu : Quotient.mk (MulAction.orbitRel Γ X) u = c.symm ((γ : G) • u) := by
    rw [hz' _ hu_tgt]
    exact (Quotient.sound (s := MulAction.orbitRel Γ X) ⟨γ, Subgroup.smul_def γ u⟩).symm
  rw [hqu, c.right_inv hu_tgt]

private lemma isSMulChartedMapAt_localInverseAt {G X M : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [TopologicalSpace M] [ChartedSpace X M]
    {E : Type*} [TopologicalSpace E] {p : E → M} (hp : IsLocalHomeomorph p) (pt : E) :
    let _ := hp.chartedSpaceComap (H := X)
    TauCeti.IsSMulChartedMapAt G X (hp.localInverseAt pt) (p pt) := by
  let _ := hp.chartedSpaceComap (H := X)
  let L := hp.localInverseAt pt
  have hL_src : p pt ∈ L.source := hp.apply_self_mem_localInverseAt_source
  refine TauCeti.isSMulChartedMapAt_iff.mpr ⟨L.continuousAt hL_src, (1 : G), ?_⟩
  have h_tend := (chartAt X (p pt)).tendsto_symm (mem_chart_source X (p pt))
  filter_upwards [h_tend.eventually (L.open_source.mem_nhds hL_src),
    (chartAt X (p pt)).eventually_right_inverse' (mem_chart_source X (p pt))] with x hxL hxt
  simp only [Function.comp_apply, one_smul]
  rw [hp.localInverseAt_apply_self,
    hp.chartAt_chartedSpaceComap_apply pt (L ((chartAt X (p pt)).symm x)),
    hp.apply_localInverseAt_of_mem hxL, hxt]

/-- **Ehresmann–Thurston Completeness Theorem** (under `TauCeti.LocallySimplyConnectedSpace X`):
let `X` be a locally simply connected, simply connected metric space and let `G` act on `X` by
isometries such that the action is analytical. Then every compact, connected, Hausdorff
`(G, X)`-manifold `M` with basepoint `x₀ : M` is `(TauCeti.smulGroupoid G X)`-structomorphic to
`X / Γ` for a subgroup `Γ : Subgroup G` acting freely (`IsCancelSMul Γ X`) and properly
discontinuously (`ProperlyDiscontinuousSMul Γ X`) on `X`, with `FundamentalGroup M x₀ ≃* Γ`. -/
theorem compact_completeness {G X M : Type*} [Group G] [MetricSpace X]
    [TauCeti.LocallySimplyConnectedSpace X] [SimplyConnectedSpace X] [MulAction G X]
    [IsIsometricSMul G X] [TauCeti.IsAnalyticalSMul G X] [TopologicalSpace M] [ChartedSpace X M]
    [HasGroupoid M (TauCeti.smulGroupoid G X)] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    (x₀ : M) :
    ∃ (Γ : Subgroup G) (hProp : ProperlyDiscontinuousSMul Γ X) (hFree : IsCancelSMul Γ X),
      let _ := hProp
      let _ := hFree
      have _ : LocallyCompactSpace X := locallyCompactSpace_of_compact_gxManifold (G := G) x₀
      Nonempty (Structomorph (TauCeti.smulGroupoid G X) M (MulAction.orbitRel.Quotient Γ X)) ∧
        Nonempty (FundamentalGroup M x₀ ≃* Γ) := by
  have _ : TauCeti.LocallySimplyConnectedSpace M :=
    locallySimplyConnectedSpace_of_chartedSpace (X := X) (M := M)
  have _ : PathConnectedSpace M := .of_locallyPathConnectedSpace
  have _ : LocallyCompactSpace X := locallyCompactSpace_of_compact_gxManifold (G := G) x₀
  let Mt := TauCeti.UniversalCover x₀
  let π : Mt → M := TauCeti.UniversalCover.proj (x₀ := x₀)
  let Δ := FundamentalGroup M x₀
  let D : Mt → X := TauCeti.universalDevelopingMap G X x₀
  let ρ : Δ →* G := TauCeti.holonomyHom G X x₀
  have hπ_cov : IsCoveringMap π := TauCeti.UniversalCover.isCoveringMap x₀
  have hπ_loc : IsLocalHomeomorph π := hπ_cov.isLocalHomeomorph
  let eD : Mt ≃ₜ X := universalCoverEquivModelOfCompact (G := G) (X := X) x₀
  have heD_eq : ∀ u : Mt, eD u = D u := fun u ↦
    congrFun (coe_universalCoverEquivModelOfCompact (G := G) (X := X) x₀) u
  have hD_inj : Function.Injective D := fun u v huv ↦ eD.injective (by rw [heD_eq, heD_eq, huv])
  have hρ_inj : Function.Injective ρ := fun δ₁ δ₂ hρ₁₂ ↦
    IsCancelSMul.right_cancel δ₁ δ₂ (TauCeti.UniversalCover.basepointLift x₀ : Mt)
      (hD_inj (by
        dsimp only [D]
        rw [TauCeti.universalDevelopingMap_smul, TauCeti.universalDevelopingMap_smul, hρ₁₂]))
  set Γ : Subgroup G := ρ.range
  let eGrp : Δ ≃* Γ := MulEquiv.ofBijective ρ.rangeRestrict
    ⟨fun _ _ h ↦ hρ_inj (congrArg Subtype.val h), ρ.rangeRestrict_surjective⟩
  have hρ_spec : ∀ (δ : Δ) (pt : Mt), D (δ • pt) = ρ δ • D pt :=
    TauCeti.universalDevelopingMap_smul G X x₀
  have horb_iff : ∀ p₁ p₂ : Mt,
      MulAction.orbitRel Δ Mt p₁ p₂ ↔ MulAction.orbitRel Γ X (eD p₁) (eD p₂) := fun p₁ p₂ ↦
    ⟨fun ⟨δ, h⟩ ↦ ⟨⟨ρ δ, δ, rfl⟩, by
      have h' : δ • p₂ = p₁ := h
      change (ρ δ : G) • eD p₂ = eD p₁
      rw [heD_eq, heD_eq, ← hρ_spec δ p₂, h']⟩,
     fun ⟨⟨_, δ, rfl⟩, h⟩ ↦ ⟨δ, hD_inj (by
      change (ρ δ : G) • eD p₂ = eD p₁ at h
      rw [heD_eq, heD_eq, ← hρ_spec δ p₂] at h
      exact h)⟩⟩
  let eQuot := Homeomorph.Quotient.congr eD horb_iff
  let Φ_homeo : M ≃ₜ MulAction.orbitRel.Quotient Γ X :=
    (TauCeti.UniversalCover.orbitQuotientHomeomorph x₀).symm.trans eQuot
  have hΦ_comp : Φ_homeo ∘ π = Quotient.mk (MulAction.orbitRel Γ X) ∘ D := by
    ext qt
    change eQuot ((TauCeti.UniversalCover.orbitQuotientHomeomorph x₀).symm (π qt)) = _
    rw [TauCeti.UniversalCover.orbitQuotientHomeomorph_symm_apply_proj]
    change eQuot (Quotient.mk (MulAction.orbitRel Δ Mt) qt) =
      Quotient.mk (MulAction.orbitRel Γ X) (D qt)
    rw [Homeomorph.Quotient.congr_mk eD horb_iff qt, heD_eq]
  have hT2_quot : T2Space (MulAction.orbitRel.Quotient Γ X) :=
    Φ_homeo.symm.isEmbedding.t2Space
  let _ : ContinuousConstSMul Γ X := TauCeti.Subgroup.continuousConstSMul Γ
  have hq_cov : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel Γ X)) Γ := by
    refine ⟨isQuotientMap_quotient_mk', inferInstance, fun {_ _} ↦ Quotient.eq'', fun x ↦ ?_⟩
    set pt : Mt := eD.symm x
    obtain ⟨U₀, hU₀_nhds, hU₀_disj⟩ := TauCeti.UniversalCover.exists_nhds_smul_disjoint pt
    obtain ⟨U, hUU₀, hUo, hptU⟩ := _root_.mem_nhds_iff.mp hU₀_nhds
    refine ⟨eD '' U, (eD.isOpen_image.mpr hUo).mem_nhds ⟨pt, hptU, eD.apply_symm_apply x⟩, ?_⟩
    rintro γ ⟨_, ⟨_, ⟨u₁, hu₁, rfl⟩, rfl⟩, ⟨u₂, hu₂, heq_x⟩⟩
    obtain ⟨δ, hδγ⟩ := MonoidHom.mem_range.mp γ.2
    ext; simp only [OneMemClass.coe_one]
    have heq_D : D (δ • u₁) = D u₂ := by
      rw [hρ_spec δ u₁, hδγ, ← heD_eq u₁, ← heD_eq u₂]
      exact (Subgroup.smul_def γ (eD u₁)).symm.trans heq_x.symm
    have hδ1 : δ = 1 := hU₀_disj δ ⟨u₂, ⟨u₁, hUU₀ hu₁, hD_inj heq_D⟩, hUU₀ hu₂⟩
    rw [← hδγ, hδ1, map_one]
  have hProp : ProperlyDiscontinuousSMul Γ X :=
    properlyDiscontinuousSMul_of_isQuotientCoveringMap hq_cov
  have hFree : IsCancelSMul Γ X := hq_cov.isCancelSMul
  let _ := TauCeti.hasGroupoid_smulGroupoid_quotient_subgroup (G := G) (X := X) Γ
  have hq_charted : TauCeti.IsSMulChartedMap G X (Quotient.mk (MulAction.orbitRel Γ X)) :=
    isSMulChartedMap_quotientMk_of_properlyDiscontinuous Γ
  have hΦ_charted : TauCeti.IsSMulChartedMap G X Φ_homeo :=
    TauCeti.isSMulChartedMap_iff.mpr fun p ↦ by
      obtain ⟨pt, hpt⟩ := TauCeti.UniversalCover.proj_surjective (x₀ := x₀) p
      let L := hπ_loc.localInverseAt pt
      have hL_src : p ∈ L.source := hpt ▸ hπ_loc.apply_self_mem_localInverseAt_source
      have hL_pt : L p = pt := by
        have h1 := hπ_loc.localInverseAt_apply_self (x := pt)
        change L pt.proj = pt at h1
        rwa [hpt] at h1
      have hΦ_ev : Φ_homeo =ᶠ[𝓝 p] (Quotient.mk (MulAction.orbitRel Γ X) ∘ D) ∘ L := by
        filter_upwards [L.open_source.mem_nhds hL_src] with z hz
        calc Φ_homeo z = Φ_homeo (π (L z)) := by rw [hπ_loc.apply_localInverseAt_of_mem hz]
          _ = Quotient.mk (MulAction.orbitRel Γ X) (D (L z)) := congrFun hΦ_comp (L z)
      have hL_at : TauCeti.IsSMulChartedMapAt G X L p := by
        have h := isSMulChartedMapAt_localInverseAt (G := G) (X := X) hπ_loc pt
        change TauCeti.IsSMulChartedMapAt G X L pt.proj at h
        rwa [hpt] at h
      have hqD_at := ((TauCeti.isSMulChartedMap_iff.mp hq_charted (D (L p))).comp
        (TauCeti.isSMulChartedMap_iff.mp
          (TauCeti.isSMulChartedMap_universalDevelopingMap G X x₀) (L p))).comp hL_at
      exact hqD_at.congr_of_eventuallyEq hΦ_ev
  exact ⟨Γ, hProp, hFree, ⟨hΦ_charted.toStructomorph Φ_homeo⟩, ⟨eGrp⟩⟩

/-- **Ehresmann–Thurston Completeness Theorem** specialized to strongly locally contractible,
simply connected metric model spaces `X`. -/
theorem compact_completeness_stronglyLocallyContractible {G X M : Type*} [Group G] [MetricSpace X]
    [StronglyLocallyContractibleSpace X] [SimplyConnectedSpace X] [MulAction G X]
    [IsIsometricSMul G X] [TauCeti.IsAnalyticalSMul G X] [TopologicalSpace M] [ChartedSpace X M]
    [HasGroupoid M (TauCeti.smulGroupoid G X)] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    (x₀ : M) :
    ∃ (Γ : Subgroup G) (hProp : ProperlyDiscontinuousSMul Γ X) (hFree : IsCancelSMul Γ X),
      let _ := hProp
      let _ := hFree
      have _ : LocallyCompactSpace X := locallyCompactSpace_of_compact_gxManifold (G := G) x₀
      Nonempty (Structomorph (TauCeti.smulGroupoid G X) M (MulAction.orbitRel.Quotient Γ X)) ∧
        Nonempty (FundamentalGroup M x₀ ≃* Γ) :=
  compact_completeness x₀

end Completeness

/-! ### 4. Positive Circle Witness and Non-Compact Interval Sharpness Counterexample -/

section Witnesses

private lemma real_smul_eq (g : Multiplicative ℝ) (x : ℝ) : g • x = g.toAdd + x :=
  vadd_eq_add (a := g.toAdd) (b := x)

private lemma real_isAnalyticalSMul : TauCeti.IsAnalyticalSMul (Multiplicative ℝ) ℝ :=
  TauCeti.instIsAnalyticalSMulMultiplicative

/-- The integer translation subgroup `ℤ ≤ Multiplicative ℝ`, corresponding to
`AddSubgroup.zmultiples (1 : ℝ)`. -/
def intTranslationSubgroup : Subgroup (Multiplicative ℝ) :=
  (AddSubgroup.zmultiples (1 : ℝ)).toSubgroup'

/-- Membership characterization for `intTranslationSubgroup`. -/
@[simp, grind =]
theorem mem_intTranslationSubgroup_iff {g : Multiplicative ℝ} :
    g ∈ intTranslationSubgroup ↔ ∃ n : ℤ, g = Multiplicative.ofAdd (n : ℝ) := by
  change g.toAdd ∈ AddSubgroup.zmultiples (1 : ℝ) ↔ _
  rw [AddSubgroup.mem_zmultiples_iff]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, Multiplicative.toAdd.injective (by simpa using hn.symm)⟩,
    fun ⟨n, hg⟩ ↦ ⟨n, by rw [hg]; simp⟩⟩

/-- Group isomorphism `intTranslationSubgroup ≃* Multiplicative ℤ`. -/
def intTranslationSubgroupMulEquivInt : intTranslationSubgroup ≃* Multiplicative ℤ :=
  MulEquiv.symm <| MulEquiv.ofBijective
    ({ toFun := fun m ↦ ⟨Multiplicative.ofAdd (m.toAdd : ℝ),
         mem_intTranslationSubgroup_iff.mpr ⟨m.toAdd, rfl⟩⟩
       map_one' := by ext; simp
       map_mul' := fun a b ↦ by
         ext; change (((a * b).toAdd : ℤ) : ℝ) = (a.toAdd : ℝ) + (b.toAdd : ℝ)
         rw [toAdd_mul]; push_cast; rfl } : Multiplicative ℤ →* intTranslationSubgroup)
    ⟨fun _ _ h ↦ Multiplicative.toAdd.injective <| Int.cast_injective <|
      congrArg (fun z : intTranslationSubgroup ↦ z.1.toAdd) h,
     fun ⟨_, hg⟩ ↦ let ⟨n, hn⟩ := mem_intTranslationSubgroup_iff.mp hg
      ⟨Multiplicative.ofAdd n, Subtype.ext hn.symm⟩⟩

/-- The integer translation subgroup `intTranslationSubgroup` acts freely on `ℝ`. -/
theorem isCancelSMul_intTranslationSubgroup : IsCancelSMul intTranslationSubgroup ℝ where
  right_cancel' g₁ g₂ x hx := by
    rw [Subgroup.smul_def, Subgroup.smul_def, real_smul_eq, real_smul_eq] at hx
    exact Subtype.ext (Multiplicative.toAdd.injective (add_right_cancel hx))

/-- The integer translation subgroup `intTranslationSubgroup` acts properly discontinuously on `ℝ`.
-/
theorem properlyDiscontinuousSMul_intTranslationSubgroup :
    ProperlyDiscontinuousSMul intTranslationSubgroup ℝ := by
  refine ⟨fun {K L} hK hL ↦ ?_⟩
  obtain ⟨r, hsubK⟩ := hK.isBounded.subset_ball (0 : ℝ)
  obtain ⟨s, hsubL⟩ := hL.isBounded.subset_ball (0 : ℝ)
  have hfin : Set.Finite {n : ℤ | |(n : ℝ)| < r + s} :=
    Set.finite_Ioo (⌈-(r + s)⌉ - 1) (⌊r + s⌋ + 1) |>.subset fun n hn ↦ by
      rw [Set.mem_Ioo]
      obtain ⟨hlt1, hlt2⟩ := abs_lt.mp (show |(n : ℝ)| < r + s from hn)
      refine ⟨?_, ?_⟩
      · have h1 : -(r + s) < (n : ℝ) := hlt1
        have h2 : (⌈-(r + s)⌉ : ℤ) ≤ n := Int.ceil_le.mpr h1.le
        omega
      · have h1 : (n : ℝ) < r + s := hlt2
        have h2 : n ≤ ⌊r + s⌋ := Int.le_floor.mpr h1.le
        omega
  let emb : ℤ → intTranslationSubgroup := fun n ↦
    ⟨Multiplicative.ofAdd (n : ℝ), mem_intTranslationSubgroup_iff.mpr ⟨n, rfl⟩⟩
  refine (hfin.image emb).subset fun γ ⟨_, ⟨x, hxK, rfl⟩, hxL⟩ ↦ ?_
  obtain ⟨n, hn⟩ := mem_intTranslationSubgroup_iff.mp γ.2
  refine ⟨n, ?_, Subtype.ext hn.symm⟩
  have hx' : |x| < r := by simpa [Real.dist_eq] using hsubK hxK
  have hy' : |(γ : Multiplicative ℝ).toAdd + x| < s := by
    simpa [Subgroup.smul_def, real_smul_eq, Real.dist_eq] using hsubL hxL
  have hγn : (γ : Multiplicative ℝ).toAdd = (n : ℝ) := by rw [hn, toAdd_ofAdd]
  rw [hγn] at hy'
  have htri : |(n : ℝ)| ≤ |(n : ℝ) + x| + |x| := by
    conv_lhs => rw [show (n : ℝ) = ((n : ℝ) + x) - x by ring]
    exact abs_sub _ _
  change |(n : ℝ)| < r + s
  linarith

/-- Canonical homeomorphism between `AddCircle (1 : ℝ)` and `ℝ / intTranslationSubgroup`. -/
def addCircleHomeomorphQuotient :
    AddCircle (1 : ℝ) ≃ₜ MulAction.orbitRel.Quotient intTranslationSubgroup ℝ :=
  Homeomorph.Quotient.congrRight fun x y ↦ by
    rw [QuotientAddGroup.leftRel_apply, MulAction.orbitRel_apply]
    refine ⟨fun h ↦ ?_, fun ⟨⟨g, hg⟩, hgy⟩ ↦ ?_⟩
    · obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp h
      refine ⟨⟨Multiplicative.ofAdd ((-n : ℤ) : ℝ),
        mem_intTranslationSubgroup_iff.mpr ⟨-n, rfl⟩⟩, ?_⟩
      change Multiplicative.ofAdd ((-n : ℤ) : ℝ) • y = x
      rw [real_smul_eq, toAdd_ofAdd]
      have hn' : (n : ℝ) = -x + y := by simpa using hn
      push_cast; linarith
    · obtain ⟨n, rfl⟩ := mem_intTranslationSubgroup_iff.mp hg
      change Multiplicative.ofAdd (n : ℝ) • y = x at hgy
      rw [real_smul_eq, toAdd_ofAdd] at hgy
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-n, by simp; linarith⟩

/-- Positive witness for Ehresmann–Thurston completeness on `(Multiplicative ℝ, ℝ)`: `AddCircle
(1 : ℝ)` is compact, connected, Hausdorff, and `(Multiplicative ℝ, ℝ)`-structomorphic to
`ℝ / intTranslationSubgroup`, with `π₁(AddCircle (1 : ℝ), 0) ≃* intTranslationSubgroup ≃*
Multiplicative ℤ`. -/
theorem addCircle_completeness_witness :
    let _ := properlyDiscontinuousSMul_intTranslationSubgroup
    let _ := isCancelSMul_intTranslationSubgroup
    let _ := TauCeti.hasGroupoid_smulGroupoid_quotient_subgroup
      (G := Multiplicative ℝ) (X := ℝ) intTranslationSubgroup
    CompactSpace (AddCircle (1 : ℝ)) ∧
      ConnectedSpace (AddCircle (1 : ℝ)) ∧
      T2Space (AddCircle (1 : ℝ)) ∧
      Nonempty (Structomorph (TauCeti.smulGroupoid (Multiplicative ℝ) ℝ) (AddCircle (1 : ℝ))
        (MulAction.orbitRel.Quotient intTranslationSubgroup ℝ)) ∧
      Nonempty (FundamentalGroup (AddCircle (1 : ℝ)) 0 ≃* intTranslationSubgroup) ∧
      Nonempty (FundamentalGroup (AddCircle (1 : ℝ)) 0 ≃* Multiplicative ℤ) := by
  let _ := properlyDiscontinuousSMul_intTranslationSubgroup
  let _ := isCancelSMul_intTranslationSubgroup
  let _ := TauCeti.hasGroupoid_smulGroupoid_quotient_subgroup
    (G := Multiplicative ℝ) (X := ℝ) intTranslationSubgroup
  have hT2 : T2Space (AddCircle (1 : ℝ)) := inferInstance
  have hqcov : IsQuotientCoveringMap
      (addCircleHomeomorphQuotient.symm ∘
        Quotient.mk (MulAction.orbitRel intTranslationSubgroup ℝ))
      intTranslationSubgroup :=
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
      (G := intTranslationSubgroup) (E := ℝ)).homeomorph_comp addCircleHomeomorphQuotient.symm
  have he0 : (addCircleHomeomorphQuotient.symm ∘
      Quotient.mk (MulAction.orbitRel intTranslationSubgroup ℝ)) (0 : ℝ) =
      (0 : AddCircle (1 : ℝ)) :=
    addCircleHomeomorphQuotient.injective <| by
      rw [Function.comp_apply, Homeomorph.apply_symm_apply]
      unfold addCircleHomeomorphQuotient
      exact (Homeomorph.Quotient.congrRight_mk _ (0 : ℝ)).symm
  let e_op : FundamentalGroup (AddCircle (1 : ℝ)) 0 ≃* intTranslationSubgroupᵐᵒᵖ :=
    hqcov.fundamentalGroupEquiv ⟨0, he0⟩
  let op_equiv : intTranslationSubgroupᵐᵒᵖ ≃* intTranslationSubgroup :=
    { toEquiv := MulOpposite.opEquiv.symm.trans (Equiv.inv _)
      map_mul' := fun a b ↦ by simp [mul_inv_rev] }
  let e_fg := e_op.trans op_equiv
  let hcirc_cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hcirc_charted :
      TauCeti.IsSMulChartedMap (Multiplicative ℝ) ℝ addCircleHomeomorphQuotient := by
    have _ := real_isAnalyticalSMul
    have hq_charted := isSMulChartedMap_quotientMk_of_properlyDiscontinuous
      (G := Multiplicative ℝ) (X := ℝ) intTranslationSubgroup
    refine TauCeti.isSMulChartedMap_iff.mpr fun x ↦ ?_
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective x
    let L := hcirc_cov.isLocalHomeomorph.localInverseAt t
    have hL_src : x ∈ L.source :=
      ht ▸ hcirc_cov.isLocalHomeomorph.apply_self_mem_localInverseAt_source
    have h_ev : addCircleHomeomorphQuotient =ᶠ[𝓝 x]
        Quotient.mk (MulAction.orbitRel intTranslationSubgroup ℝ) ∘ L := by
      filter_upwards [L.open_source.mem_nhds hL_src] with y hy
      have hcoe : ((L y : ℝ) : AddCircle (1 : ℝ)) = y :=
        hcirc_cov.isLocalHomeomorph.apply_localInverseAt_of_mem hy
      change addCircleHomeomorphQuotient y = Quotient.mk _ (L y)
      conv_lhs => rw [← hcoe]
      exact (Homeomorph.Quotient.congrRight_mk _ (L y))
    have hcoe_at : TauCeti.IsSMulChartedMapAt (Multiplicative ℝ) ℝ
        ((↑) : ℝ → AddCircle (1 : ℝ)) (L x) :=
      TauCeti.isSMulChartedMap_iff.mp (TauCeti.isSMulChartedMap_coe_addCircle (1 : ℝ)) (L x)
    have hL_cont : ContinuousAt L x := L.continuousAt hL_src
    have hLx : ((L x : ℝ) : AddCircle (1 : ℝ)) = x :=
      hcirc_cov.isLocalHomeomorph.apply_localInverseAt_of_mem hL_src
    obtain ⟨_, g₀, hg₀⟩ := TauCeti.isSMulChartedMapAt_iff.mp hcoe_at
    have hcoe_ev : (chartAt ℝ x ∘ ((↑) : ℝ → AddCircle (1 : ℝ))) =ᶠ[𝓝 (L x)]
        fun z : ℝ ↦ g₀ • z := by
      simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
        OpenPartialHomeomorph.refl_apply, id_eq, Function.comp_id, hLx] using hg₀
    have hL_ev : L =ᶠ[𝓝 x] fun y ↦ g₀⁻¹ • chartAt ℝ x y := by
      filter_upwards [hL_cont.eventually hcoe_ev, L.open_source.mem_nhds hL_src] with y hy1 hy2
      have hy_eq : chartAt ℝ x y = g₀ • L y := by
        simpa [Function.comp_apply,
          show ((L y : ℝ) : AddCircle (1 : ℝ)) = y from
            hcirc_cov.isLocalHomeomorph.apply_localInverseAt_of_mem hy2] using hy1
      rw [hy_eq, inv_smul_smul]
    have hL_at : TauCeti.IsSMulChartedMapAt (Multiplicative ℝ) ℝ L x :=
      TauCeti.isSMulChartedMapAt_model_iff.mpr ⟨g₀⁻¹, hL_ev⟩
    exact ((TauCeti.isSMulChartedMap_iff.mp hq_charted (L x)).comp hL_at).congr_of_eventuallyEq
      h_ev
  exact ⟨inferInstance, inferInstance, hT2,
    ⟨hcirc_charted.toStructomorph addCircleHomeomorphQuotient⟩,
    ⟨e_fg⟩, ⟨e_fg.trans intTranslationSubgroupMulEquivInt⟩⟩

/-- The open unit interval `Set.Ioo (0 : ℝ) 1` is nonempty, connected, and Hausdorff, yet not
compact. -/
theorem not_compactSpace_ioo :
    Nonempty (Set.Ioo (0 : ℝ) 1) ∧ ConnectedSpace (Set.Ioo (0 : ℝ) 1) ∧
      T2Space (Set.Ioo (0 : ℝ) 1) ∧ ¬ CompactSpace (Set.Ioo (0 : ℝ) 1) := by
  refine ⟨⟨⟨1 / 2, by norm_num, by norm_num⟩⟩,
    isConnected_iff_connectedSpace.mp (isConnected_Ioo zero_lt_one), inferInstance, fun hcomp ↦ ?_⟩
  have hcl : closure (Set.Ioo (0 : ℝ) 1) = Set.Ioo (0 : ℝ) 1 :=
    (isCompact_iff_compactSpace.mpr hcomp).isClosed.closure_eq
  rw [closure_Ioo zero_ne_one] at hcl
  have hmem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [hcl] at hmem
  exact hmem.1.false

/-- Non-compactness sharpness counterexample: with its canonical open-submanifold
`(Multiplicative ℝ, ℝ)`-structure from
`isOpen_Ioo.isOpenEmbedding_subtypeVal.singletonChartedSpace`,
`Set.Ioo (0 : ℝ) 1` is not `(Multiplicative ℝ, ℝ)`-structomorphic to `ℝ / Γ` for any subgroup
`Γ ≤ Multiplicative ℝ` acting freely and properly discontinuously on `ℝ`. -/
theorem isEmpty_structomorph_ioo_quotient (Γ : Subgroup (Multiplicative ℝ))
    [ProperlyDiscontinuousSMul Γ ℝ] [IsCancelSMul Γ ℝ] :
    let _ : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
    let _ := (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).isOpenEmbedding_subtypeVal.singletonChartedSpace
    let _ := (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).isOpenEmbedding_subtypeVal.singleton_hasGroupoid
      (TauCeti.smulGroupoid (Multiplicative ℝ) ℝ)
    let _ := TauCeti.hasGroupoid_smulGroupoid_quotient_subgroup
      (G := Multiplicative ℝ) (X := ℝ) Γ
    IsEmpty (Structomorph (TauCeti.smulGroupoid (Multiplicative ℝ) ℝ) (Set.Ioo (0 : ℝ) 1)
      (MulAction.orbitRel.Quotient Γ ℝ)) := by
  let _ : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  let _ := (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let _ := (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).isOpenEmbedding_subtypeVal.singleton_hasGroupoid
    (TauCeti.smulGroupoid (Multiplicative ℝ) ℝ)
  let _ := TauCeti.hasGroupoid_smulGroupoid_quotient_subgroup
    (G := Multiplicative ℝ) (X := ℝ) Γ
  refine ⟨fun e ↦ ?_⟩
  let q : ℝ → MulAction.orbitRel.Quotient Γ ℝ := Quotient.mk (MulAction.orbitRel Γ ℝ)
  let a₀ : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have _ : ContractibleSpace (Set.Ioo (0 : ℝ) 1) :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1 / 2, by norm_num, by norm_num⟩
  have _ : TauCeti.LocallySimplyConnectedSpace (Set.Ioo (0 : ℝ) 1) :=
    isOpen_Ioo.locallySimplyConnectedSpace
  have hq_cov : IsQuotientCoveringMap q Γ :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  obtain ⟨r₀, hr₀⟩ := Quotient.exists_rep (e.toHomeomorph a₀)
  obtain ⟨f, ⟨-, hqf⟩, -⟩ :=
    hq_cov.isCoveringMap.existsUnique_continuousMap_lifts ⟨e.toHomeomorph, e.continuous⟩ a₀ r₀ hr₀
  have hqf_pt : ∀ x : Set.Ioo (0 : ℝ) 1, q (f x) = e.toHomeomorph x := congr_fun hqf
  have hf_loc : ∀ x : Set.Ioo (0 : ℝ) 1, ∃ g : Multiplicative ℝ,
      f =ᶠ[𝓝 x] fun y : Set.Ioo (0 : ℝ) 1 ↦ g • y.1 := fun x ↦ by
    have he_at := TauCeti.isSMulChartedMap_iff.mp e.isSMulChartedMap x
    let c := chartAt ℝ (e.toHomeomorph x)
    obtain ⟨g₁, hg₁⟩ := TauCeti.isSMulChartedMapAt_iff.mp he_at |>.2
    obtain ⟨_, hz⟩ := TauCeti.exists_symm_eq_quotientMk_of_mem_atlas_quotient (G := Γ) (M := ℝ)
      (H := ℝ) (chart_mem_atlas ℝ (e.toHomeomorph x))
    have hz' : ∀ w ∈ c.target, c.symm w = q w := fun w hw ↦ by
      simpa [chartAt_self_eq] using (hz w hw).2
    have hfx_src : q (f x) ∈ c.source := (hqf_pt x).symm ▸ mem_chart_source ℝ _
    let y₀ : ℝ := c (q (f x))
    have hy₀_mem : y₀ ∈ c.target := c.map_source hfx_src
    have hy₀_eq : q y₀ = q (f x) := by
      rw [← hz' y₀ hy₀_mem, c.left_inv hfx_src]
    obtain ⟨γ, hγ⟩ := Quotient.exact hy₀_eq
    have hγ_fx : (γ : Multiplicative ℝ) • f x = y₀ := hγ
    have hf_ev_y₀ : ∀ᶠ z in 𝓝 x, ((γ : Multiplicative ℝ) • f z) ∈ c.target := by
      have h_mem : c.target ∈ 𝓝 (((fun w ↦ (γ : Multiplicative ℝ) • w) ∘ f) x) := by
        dsimp only [Function.comp_apply]
        rw [hγ_fx]
        exact c.open_target.mem_nhds hy₀_mem
      exact ((continuous_const_smul (γ : Multiplicative ℝ)).continuousAt.comp
        f.continuous.continuousAt).preimage_mem_nhds h_mem
    have hf_ev_src : ∀ᶠ z in 𝓝 x, q (f z) ∈ c.source :=
      (hq_cov.continuous.continuousAt.comp f.continuous.continuousAt).preimage_mem_nhds
        (c.open_source.mem_nhds hfx_src)
    have hchart_x : (chartAt ℝ x : Set.Ioo (0 : ℝ) 1 → ℝ) = Subtype.val := rfl
    have he_ev : (fun z : Set.Ioo (0 : ℝ) 1 ↦ c (e.toHomeomorph z)) =ᶠ[𝓝 x]
        fun z ↦ g₁ • z.1 := by
      have htx := (chartAt ℝ x).continuousAt (mem_chart_source ℝ x)
      filter_upwards [htx.eventually hg₁,
        (chartAt ℝ x).eventually_left_inverse (mem_chart_source ℝ x)] with z hz1 hz2
      have hz' : c (e.toHomeomorph ((chartAt ℝ x).symm (chartAt ℝ x z))) =
          g₁ • chartAt ℝ x z := hz1
      rw [hz2, hchart_x] at hz'
      exact hz'
    refine ⟨(γ⁻¹ : Multiplicative ℝ) * g₁, ?_⟩
    filter_upwards [hf_ev_y₀, hf_ev_src, he_ev] with z hz_tgt hz_src hze
    have hqz : q (f z) = c.symm ((γ : Multiplicative ℝ) • f z) := by
      rw [hz' _ hz_tgt]
      exact (Quotient.sound (s := MulAction.orbitRel Γ ℝ) ⟨γ, Subgroup.smul_def γ (f z)⟩).symm
    have hcz : c (e.toHomeomorph z) = (γ : Multiplicative ℝ) • f z := by
      rw [← hqf_pt z, hqz, c.right_inv hz_tgt]
    rw [mul_smul, ← hze, hcz, inv_smul_smul]
  choose locG hlocG using hf_loc
  have hconst : IsLocallyConstant locG := (IsLocallyConstant.iff_exists_open _).mpr fun x ↦ by
    obtain ⟨U, hU_eq, hU_open, hxU⟩ := eventually_nhds_iff.mp (hlocG x)
    refine ⟨U, hU_open, hxU, fun y hyU ↦ ?_⟩
    obtain ⟨V, hV_eq, hV_open, hyV⟩ := eventually_nhds_iff.mp (hlocG y)
    have hUV_open : IsOpen ((Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) '' (U ∩ V)) :=
      isOpen_Ioo.isOpenMap_subtype_val _ (hU_open.inter hV_open)
    have hUV_ne : ((Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) '' (U ∩ V)).Nonempty :=
      ⟨y.1, y, ⟨hyU, hyV⟩, rfl⟩
    exact (real_isAnalyticalSMul.eq_of_eqOn_isOpen hUV_open hUV_ne fun _ ⟨w, ⟨hwU, hwV⟩, hw⟩ ↦ by
      subst hw
      change locG x • w.1 = locG y • w.1
      exact (hU_eq w hwU).symm.trans (hV_eq w hwV)).symm
  have _ : ConnectedSpace (Set.Ioo (0 : ℝ) 1) := not_compactSpace_ioo.2.1
  let g₀ := locG a₀
  have hf_eq : ∀ x : Set.Ioo (0 : ℝ) 1, f x = g₀.toAdd + x.1 := fun x ↦ by
    have hgx : locG x = g₀ := hconst.apply_eq_of_preconnectedSpace x a₀
    have hpt := (hlocG x).eq_of_nhds
    rw [hgx, real_smul_eq] at hpt
    exact hpt
  obtain ⟨x₀, hx₀⟩ := e.toHomeomorph.surjective (q g₀.toAdd)
  obtain ⟨γ, hγc⟩ := Quotient.exact (by rw [hqf_pt, hx₀] : q (f x₀) = q g₀.toAdd)
  have hγc' : (γ : Multiplicative ℝ) • g₀.toAdd = f x₀ := hγc
  rw [real_smul_eq, hf_eq] at hγc'
  set t : ℝ := (γ : Multiplicative ℝ).toAdd
  have htx₀ : t = x₀.1 := by linarith
  have ht0 : 0 < t := htx₀ ▸ x₀.2.1
  have ht1 : t < 1 := htx₀ ▸ x₀.2.2
  set δ : ℝ := min (t / 2) ((1 - t) / 2)
  have hδ0 : 0 < δ := lt_min (half_pos ht0) (by linarith)
  have hδ_le2 : δ ≤ (1 - t) / 2 := min_le_right _ _
  let u₁ : Set.Ioo (0 : ℝ) 1 := ⟨δ, hδ0, by linarith⟩
  let u₂ : Set.Ioo (0 : ℝ) 1 := ⟨δ + t, by linarith, by linarith⟩
  have hfu : f u₂ = γ • f u₁ := by
    change f u₂ = (γ : Multiplicative ℝ) • f u₁
    rw [real_smul_eq, hf_eq, hf_eq]
    ring
  have heu : e.toHomeomorph u₂ = e.toHomeomorph u₁ := by
    rw [← hqf_pt, ← hqf_pt, hfu]
    exact Quotient.sound (s := MulAction.orbitRel Γ ℝ) ⟨γ, rfl⟩
  have hu_eq : (u₂ : ℝ) = (u₁ : ℝ) := congrArg Subtype.val (e.toHomeomorph.injective heu)
  change δ + t = δ at hu_eq
  linarith

end Witnesses

end GeometricManifold

