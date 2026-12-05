module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Manifold.ChartedSpace
public import TauCeti.Geometry.Manifold.Boundary.OneDimensional

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import PaperLib.Topology.Circle.Classification
import PaperLib.Topology.Manifold.OneManifold.Basic
import PaperLib.Topology.Manifold.OneManifold.NoncompactLine
import TauCeti.Geometry.Sphere.Circle

/-!
# Topological Classification of Connected One-Manifolds with Boundary

Under standard Lean axioms, this module classifies connected, Hausdorff, second-countable
one-dimensional manifolds modelled on `EuclideanHalfSpace 1`: the boundary is finite of
cardinality `≤ 2`, and `M` is homeomorphic to `Circle`, `Set.Icc 0 1`, `Set.Ico 0 1`, or
`Set.Ioo 0 1`, determined by compactness and boundary cardinality, with concrete witnesses and
pairwise non-homeomorphism.

## Main declarations

* `PaperLib.ModelWithCorners.finite_boundary_euclideanHalfSpace_one_of_connected`,
  `PaperLib.ModelWithCorners.ncard_boundary_le_two_of_connected`,
  `PaperLib.ModelWithCorners.homeomorph_of_connected_oneManifold`,
  `PaperLib.ModelWithCorners.homeomorph_circle_of_connected_boundary_empty_compact`,
  `PaperLib.ModelWithCorners.homeomorph_Ioo_of_connected_boundary_empty_noncompact`,
  `PaperLib.ModelWithCorners.homeomorph_Ico_of_connected_ncard_boundary_eq_one`,
  `PaperLib.ModelWithCorners.homeomorph_Icc_of_connected_ncard_boundary_eq_two`,
  `PaperLib.ModelWithCorners.exists_chartedSpace_circle_boundary_empty`,
  `PaperLib.ModelWithCorners.exists_chartedSpace_Ioo_boundary_empty`,
  `PaperLib.ModelWithCorners.exists_chartedSpace_Ico_ncard_boundary_eq_one`,
  `PaperLib.ModelWithCorners.ncard_boundary_Icc_zero_one_eq_two`,
  `PaperLib.ModelWithCorners.pairwise_not_homeomorph_oneManifold_models`.
-/

public section

noncomputable section

open Filter Module Set Topology WithLp

open scoped Manifold ModelWithCorners PaperLib.ModelWithCorners

universe u

private noncomputable def homeomorphOfOpenCover {ι : Type*} {X M : Type*}
    [TopologicalSpace X] [TopologicalSpace M] (U : ι → Set X) (hUo : ∀ i, IsOpen (U i))
    (hUcov : (⋃ i, U i) = Set.univ) (f : X → M) (hbij : Function.Bijective f)
    (hf_emb : ∀ i, IsOpenEmbedding (fun x : U i ↦ f x.1)) : X ≃ₜ M := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hUcov ▸ Set.mem_univ x)
    rw [ContinuousAt, ← (hUo i).isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x, hxi⟩,
      Filter.tendsto_map'_iff]
    exact (hf_emb i).continuous.continuousAt.tendsto
  have hf_open : IsOpenMap f := fun W hW ↦ by
    rw [show f '' W = ⋃ i : ι, (fun x : U i ↦ f x.1) '' ((Subtype.val : U i → X) ⁻¹' W) from by
      ext y; simp only [mem_image, mem_iUnion, mem_preimage]; exact ⟨fun ⟨x, hxW, hx⟩ ↦
        let ⟨i, hxi⟩ := mem_iUnion.mp (hUcov ▸ Set.mem_univ x); ⟨i, ⟨x, hxi⟩, hxW, hx⟩,
        fun ⟨_, ⟨x, _⟩, hxW, hx⟩ ↦ ⟨x, hxW, hx⟩⟩]
    exact isOpen_iUnion fun i ↦ (hf_emb i).isOpenMap _ (hW.preimage continuous_subtype_val)
  exact (Equiv.ofBijective f hbij).toHomeomorphOfContinuousOpen hf_cont hf_open


namespace PaperLib.ModelWithCorners

/-! ### 3. Classification of Connected One-Manifolds with Boundary -/

section WithBoundaryClassification

private def nhdsZeroIoo : Filter (Set.Ioo (0 : ℝ) 1) := Filter.comap Subtype.val (𝓝[>] (0 : ℝ))

private def nhdsOneIoo : Filter (Set.Ioo (0 : ℝ) 1) := Filter.comap Subtype.val (𝓝[<] (1 : ℝ))

private lemma neBot_nhdsZeroIoo : nhdsZeroIoo.NeBot :=
  Filter.comap_neBot_iff.mpr fun _ hS ↦
    let ⟨ε, hε, hIoc⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hS
    ⟨⟨min ε (1 / 2), lt_min hε (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
      hIoc ⟨lt_min hε (by norm_num), min_le_left _ _⟩⟩

private lemma neBot_nhdsOneIoo : nhdsOneIoo.NeBot :=
  Filter.comap_neBot_iff.mpr fun _ hS ↦
    let ⟨ε, hε, hIco⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp hS
    ⟨⟨max ε (1 / 2), lt_of_lt_of_le (by norm_num) (le_max_right _ _), max_lt hε (by norm_num)⟩,
      hIco ⟨le_max_left _ _, max_lt hε (by norm_num)⟩⟩

private lemma mem_nhdsZeroIoo_iff {S : Set (Set.Ioo (0 : ℝ) 1)} :
    S ∈ nhdsZeroIoo ↔ ∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ u : Set.Ioo (0 : ℝ) 1, (u : ℝ) < ε → u ∈ S := by
  refine ⟨fun hS ↦ ?_, fun ⟨ε, hε, hS⟩ ↦ Filter.mem_comap.mpr
    ⟨Set.Iio ε, nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hε.1), fun u hu ↦ hS u hu⟩⟩
  obtain ⟨T, hT, hTS⟩ := Filter.mem_comap.mp hS
  obtain ⟨δ, hδ, hIoc⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hT
  exact ⟨min δ (1 / 2), ⟨lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
    fun u hu ↦ hTS (hIoc ⟨u.2.1, hu.le.trans (min_le_left _ _)⟩)⟩

private lemma mem_nhdsOneIoo_iff {S : Set (Set.Ioo (0 : ℝ) 1)} :
    S ∈ nhdsOneIoo ↔ ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∀ u : Set.Ioo (0 : ℝ) 1, s < (u : ℝ) → u ∈ S := by
  refine ⟨fun hS ↦ ?_, fun ⟨s, hs, hS⟩ ↦ Filter.mem_comap.mpr
    ⟨Set.Ioi s, nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hs.2), fun u hu ↦ hS u hu⟩⟩
  obtain ⟨T, hT, hTS⟩ := Filter.mem_comap.mp hS
  obtain ⟨δ, hδ, hIco⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp hT
  exact ⟨max δ (1 / 2), ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _), max_lt hδ (by norm_num)⟩,
    fun u hu ↦ hTS (hIco ⟨(le_max_left _ _).trans hu.le, u.2.2⟩)⟩

private def homeomorphIooFlip : Set.Ioo (0 : ℝ) 1 ≃ₜ Set.Ioo (0 : ℝ) 1 where
  toFun t := ⟨1 - t.1, by linarith [t.2.2], by linarith [t.2.1]⟩
  invFun t := ⟨1 - t.1, by linarith [t.2.2], by linarith [t.2.1]⟩
  left_inv _ := Subtype.ext (by ring)
  right_inv _ := Subtype.ext (by ring)
  continuous_toFun := (continuous_const.sub continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.sub continuous_subtype_val).subtype_mk _

private lemma coe_homeomorphIooFlip (t : Set.Ioo (0 : ℝ) 1) :
    (homeomorphIooFlip t : ℝ) = 1 - t.1 := rfl

private lemma isOpen_ordConnected_eq_Ioo {V : Set ℝ} (hV : IsOpen V) (hV_ne : V.Nonempty)
    (hV_ord : V.OrdConnected) (hbb : BddBelow V) (hba : BddAbove V) :
    V = Set.Ioo (sInf V) (sSup V) := by
  ext y
  refine ⟨fun hy ↦ ?_, fun ⟨hly, hyu⟩ ↦ ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV y hy
    refine ⟨lt_of_le_of_lt (csInf_le hbb (hball (show y - δ / 2 ∈ Metric.ball y δ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))) (by linarith),
      lt_of_lt_of_le (by linarith) (le_csSup hba (hball (show y + δ / 2 ∈ Metric.ball y δ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)))⟩
  · obtain ⟨_, haV, hay⟩ := exists_lt_of_csInf_lt hV_ne hly
    obtain ⟨_, hbV, hyb⟩ := exists_lt_of_lt_csSup hV_ne hyu
    exact hV_ord.out haV hbV ⟨hay.le, hyb.le⟩

private lemma tendsto_nhdsZeroIoo_flip :
    Tendsto homeomorphIooFlip nhdsZeroIoo nhdsOneIoo := by
  dsimp only [nhdsZeroIoo, nhdsOneIoo]; rw [Filter.tendsto_comap_iff]
  refine Filter.tendsto_iff_forall_eventually_mem.mpr fun T hT ↦ ?_
  obtain ⟨δ, hδ, hIco⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp hT
  refine Filter.Eventually.mono (mem_nhdsZeroIoo_iff.mpr ⟨1 - max δ (1 / 2),
    ⟨by linarith [max_lt (mem_Iio.mp hδ) (by norm_num : (1 / 2 : ℝ) < 1)],
      by linarith [le_max_right δ (1 / 2)]⟩, fun _ hu ↦ hu⟩) fun u hu ↦ hIco ⟨?_, ?_⟩
  · dsimp only [Function.comp_apply]; rw [coe_homeomorphIooFlip]
    have hu' : (u : ℝ) < 1 - max δ (1 / 2) := hu; linarith [le_max_left δ (1 / 2)]
  · dsimp only [Function.comp_apply]; rw [coe_homeomorphIooFlip]; linarith [u.2.1]

private lemma boundary_shrunk_half_nbhd {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] {x : M} (hx : x ∈ (𝓡∂ 1).boundary M)
    {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ V' ⊆ U, IsOpen V' ∧ x ∈ V' ∧
      (∃ e' : Set.Ico (0 : ℝ) 1 ≃ₜ V', (e' ⟨0, left_mem_Ico.2 zero_lt_one⟩ : M) = x) ∧
      ((V' \ {x}).Nonempty ∧ IsConnected (V' \ {x}) ∧ IsOpen (V' \ {x})) ∧
      (x ∈ closure (V' \ {x})) ∧ (∃ y ∈ ((𝓡∂ 1).boundary M)ᶜ, y ∉ V') := by
  obtain ⟨W, hWo, hWB⟩ :=
    isDiscrete_iff_forall_mem_exists_isOpen.mp isDiscrete_boundary_euclideanHalfSpace_one x hx
  have hxW : x ∈ W := (hWB.symm ▸ mem_singleton x : x ∈ W ∩ (𝓡∂ 1).boundary M).1
  obtain ⟨V, hVUW, hVo, _, e, he0⟩ :=
    exists_open_homeomorph_Ico_of_mem_boundary hx (Filter.inter_mem hU (hWo.mem_nhds hxW))
  let S : Set (Set.Ico (0 : ℝ) 1) := {t : Set.Ico (0 : ℝ) 1 | (t : ℝ) < 1 / 2}
  let V' : Set M := Subtype.val '' (e '' S)
  have hV'_sub : V' ⊆ V := by rintro _ ⟨⟨y, hyV⟩, _, rfl⟩; exact hyV
  have hV'_open : IsOpen V' := hVo.isOpenEmbedding_subtypeVal.isOpenMap _
    (e.isOpenMap _ (isOpen_Iio.preimage continuous_subtype_val))
  let scale : Set.Ico (0 : ℝ) 1 ≃ₜ S :=
    { toFun := fun t ↦ ⟨⟨t.1 / 2, by linarith [t.2.1], by linarith [t.2.2]⟩,
        by change t.1 / 2 < 1 / 2; linarith [t.2.2]⟩
      invFun := fun s ↦ ⟨2 * s.1.1, by linarith [s.1.2.1],
        by have h2 : (s.1 : ℝ) < 1 / 2 := s.2; linarith⟩
      left_inv := fun _ ↦ Subtype.ext (by ring)
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext (by ring))
      continuous_toFun := ((continuous_subtype_val.div_const 2).subtype_mk _).subtype_mk
        fun t ↦ by change t.1 / 2 < 1 / 2; linarith [t.2.2]
      continuous_invFun := (continuous_const.mul
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _ }
  have heS_inv : ∀ y : V', e.symm ⟨y.1, hV'_sub y.2⟩ ∈ S := fun y ↦ by
    rcases y.2 with ⟨_, ⟨t, htS, hte⟩, hwy⟩
    have hty : e t = ⟨y.1, hV'_sub y.2⟩ := Subtype.ext ((congrArg Subtype.val hte).trans hwy)
    simpa only [e.symm_apply_eq.mpr hty.symm] using htS
  let e_S : S ≃ₜ V' :=
    { toFun := fun s ↦ ⟨(e s.1 : M), e s.1, ⟨s.1, s.2, rfl⟩, rfl⟩
      invFun := fun y ↦ ⟨e.symm ⟨y.1, hV'_sub y.2⟩, heS_inv y⟩
      left_inv := fun s ↦ by dsimp only; exact Subtype.ext (e.symm_apply_apply s.1)
      right_inv := fun y ↦ by
        dsimp only
        exact Subtype.ext (congrArg (Subtype.val : ↥V → M) (e.apply_symm_apply ⟨y.1, hV'_sub y.2⟩))
      continuous_toFun :=
        (continuous_subtype_val.comp (e.continuous.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun :=
        (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk heS_inv }
  let e' : Set.Ico (0 : ℝ) 1 ≃ₜ V' := scale.trans e_S
  have he'0 : (e' ⟨0, left_mem_Ico.2 zero_lt_one⟩ : M) = x := by
    have h0 : (⟨0 / 2, by norm_num, by norm_num⟩ : Set.Ico (0 : ℝ) 1) =
        ⟨0, left_mem_Ico.2 zero_lt_one⟩ := Subtype.ext (zero_div 2)
    change (e ⟨0 / 2, by norm_num, by norm_num⟩ : M) = x; rw [h0]; exact he0
  have hV'_conn := TopologicalSpace.isConnected_sdiff_singleton_of_homeomorph_Ico e' he'0
  have hx_closure : x ∈ closure (V' \ {x}) := by
    rw [mem_closure_iff_nhds]; intro N hN
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      ((continuous_subtype_val.comp e'.continuous).continuousAt.preimage_mem_nhds
        (by change N ∈ 𝓝 (e' ⟨0, left_mem_Ico.2 zero_lt_one⟩ : M); rw [he'0]; exact hN))
    let r := min (δ / 2) (1 / 2); have hr_pos : 0 < r := lt_min (half_pos hδ) (by norm_num)
    refine ⟨(e' ⟨r, hr_pos.le, lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩ : M), hball (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)), (e' _).2, fun heq ↦
      hr_pos.ne' (congrArg Subtype.val (e'.injective (Subtype.ext (heq.trans he'0.symm))))⟩
  let y₀ : M := (e ⟨1 / 2, by norm_num, by norm_num⟩ : M)
  have hy₀_ne : y₀ ≠ x := fun h ↦ by
    have : (1 / 2 : ℝ) = 0 := congrArg Subtype.val (e.injective (Subtype.ext (h.trans he0.symm)))
    norm_num at this
  refine ⟨V', fun _ hz ↦ (hVUW (hV'_sub hz)).1, hV'_open, he'0 ▸ (e' _).2, ⟨e', he'0⟩,
    ⟨hV'_conn.nonempty, hV'_conn,
      TopologicalSpace.isOpen_sdiff_singleton_of_homeomorph_Ico hV'_open e' he'0⟩,
    hx_closure, y₀, fun hyB ↦ hy₀_ne (mem_singleton_iff.mp (hWB ▸ ⟨(hVUW (e _).2).2, hyB⟩)), ?_⟩
  rintro ⟨⟨z, hz⟩, ⟨t, htS, hte⟩, hzy⟩
  have ht_eq : (t : ℝ) = 1 / 2 := congrArg Subtype.val
    (e.injective (Subtype.ext ((congrArg Subtype.val hte).trans hzy)))
  have ht_lt : (t : ℝ) < 1 / 2 := htS; linarith

private lemma boundary_end_dichotomy {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 1) M] {ψ : Set.Ioo (0 : ℝ) 1 → M}
    (hψ_emb : IsOpenEmbedding ψ) (hψ_range : Set.range ψ = ((𝓡∂ 1).boundary M)ᶜ)
    {x : M} (hx : x ∈ (𝓡∂ 1).boundary M) {U : Set M} (hU : U ∈ 𝓝 x) :
    (∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ V' ⊆ U, IsOpen V' ∧ x ∈ V' ∧
      (∃ e' : Set.Ico (0 : ℝ) 1 ≃ₜ V', (e' ⟨0, left_mem_Ico.2 zero_lt_one⟩ : M) = x) ∧
      V' \ {x} = ψ '' {u : Set.Ioo (0 : ℝ) 1 | (u : ℝ) < t}) ∨
    (∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ V' ⊆ U, IsOpen V' ∧ x ∈ V' ∧
      (∃ e' : Set.Ico (0 : ℝ) 1 ≃ₜ V', (e' ⟨0, left_mem_Ico.2 zero_lt_one⟩ : M) = x) ∧
      V' \ {x} = ψ '' {u : Set.Ioo (0 : ℝ) 1 | s < (u : ℝ)}) := by
  obtain ⟨W, hWo, hWB⟩ :=
    isDiscrete_iff_forall_mem_exists_isOpen.mp isDiscrete_boundary_euclideanHalfSpace_one x hx
  have hxW : x ∈ W := (hWB.symm ▸ mem_singleton x : x ∈ W ∩ (𝓡∂ 1).boundary M).1
  obtain ⟨V', hV'UW, hV'_open, hxV', he', ⟨hdiff_ne, hdiff_conn, hdiff_open⟩, hx_cl,
      y₀, hy₀_int, hy₀_notV'⟩ :=
    boundary_shrunk_half_nbhd hx (Filter.inter_mem hU (hWo.mem_nhds hxW))
  have hdiff_sub_range : V' \ {x} ⊆ Set.range ψ := by
    rw [hψ_range]
    exact fun _ ⟨hzV', hzx⟩ hzB ↦ hzx (mem_singleton_iff.mp (hWB ▸ ⟨(hV'UW hzV').2, hzB⟩))
  let A : Set ℝ := Subtype.val '' (ψ ⁻¹' (V' \ {x}))
  have hA_ne : A.Nonempty := by
    obtain ⟨_, hz⟩ := hdiff_ne; obtain ⟨u, hu⟩ := hdiff_sub_range hz
    exact ⟨u.1, u, by simpa [hu] using hz, rfl⟩
  have hA_ord : A.OrdConnected := ((hψ_emb.isInducing.isPreconnected_image.mp
    ((Set.image_preimage_eq_iff.mpr hdiff_sub_range).symm ▸ hdiff_conn.isPreconnected)).image
    Subtype.val continuous_subtype_val.continuousOn).ordConnected
  let s := sInf A; let t := sSup A
  have hA_Ioo : A = Set.Ioo s t := isOpen_ordConnected_eq_Ioo
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap _ (hdiff_open.preimage hψ_emb.continuous))
    hA_ne hA_ord ⟨0, by rintro _ ⟨u, _, rfl⟩; exact u.2.1.le⟩
    ⟨1, by rintro _ ⟨u, _, rfl⟩; exact u.2.2.le⟩
  let ⟨r₀, hr₀A⟩ := hA_ne; have hst : s < t := let h := hA_Ioo ▸ hr₀A; h.1.trans h.2
  have hs_ge0 : 0 ≤ s := le_csInf hA_ne (by rintro _ ⟨u, _, rfl⟩; exact u.2.1.le)
  have ht_le1 : t ≤ 1 := csSup_le hA_ne (by rintro _ ⟨u, _, rfl⟩; exact u.2.2.le)
  have hdiff_eq : V' \ {x} = ψ '' {u : Set.Ioo (0 : ℝ) 1 | (u : ℝ) ∈ Set.Ioo s t} := by
    ext z; refine ⟨fun hz ↦ ?_, ?_⟩
    · obtain ⟨u, hu⟩ := hdiff_sub_range hz; exact ⟨u, hA_Ioo ▸ ⟨u, by simpa [hu] using hz, rfl⟩, hu⟩
    · rintro ⟨u, hu, rfl⟩; obtain ⟨u', hu', h_eq⟩ := hA_Ioo ▸ hu; exact Subtype.ext h_eq ▸ hu'
  have h_not_both : ¬ (0 < s ∧ t < 1) := by
    rintro ⟨hs_pos, ht_lt1⟩
    let K : Set M := ψ '' {u : Set.Ioo (0 : ℝ) 1 | (u : ℝ) ∈ Set.Icc s t}
    let ιK : Set.Icc s t → Set.Ioo (0 : ℝ) 1 :=
      fun r ↦ ⟨r.1, hs_pos.trans_le r.2.1, r.2.2.trans_lt ht_lt1⟩
    have hK_eq : K = (ψ ∘ ιK) '' Set.univ :=
      Set.ext fun _ ↦ ⟨fun ⟨u, hu, h⟩ ↦ ⟨⟨u.1, hu⟩, trivial, h⟩, fun ⟨r, _, h⟩ ↦ ⟨ιK r, r.2, h⟩⟩
    have : CompactSpace (Set.Icc s t) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hK_closed : IsClosed K := (hK_eq ▸ isCompact_univ.image
      (hψ_emb.continuous.comp (continuous_subtype_val.subtype_mk _))).isClosed
    have hx_notK : x ∉ K := fun ⟨u, _, h⟩ ↦ (hψ_range ▸ Set.mem_range_self u) (h.symm ▸ hx)
    obtain ⟨_, ⟨_, hz_notK⟩, hz_diff⟩ :=
      (mem_closure_iff_nhds.mp hx_cl) (V' \ K) ((hV'_open.sdiff hK_closed).mem_nhds ⟨hxV', hx_notK⟩)
    obtain ⟨u, hu, rfl⟩ := hdiff_eq ▸ hz_diff; exact hz_notK ⟨u, Set.Ioo_subset_Icc_self hu, rfl⟩
  have h_not_full : ¬ (s = 0 ∧ t = 1) := fun ⟨hs0, ht1⟩ ↦ by
    obtain ⟨u₀, hu₀⟩ := (hψ_range ▸ hy₀_int : y₀ ∈ Set.range ψ)
    exact hy₀_notV' ((by rw [hdiff_eq, hs0, ht1]; exact ⟨u₀, u₀.2, hu₀⟩ : y₀ ∈ V' \ {x}).1)
  rcases eq_or_lt_of_le hs_ge0 with hs0 | hs_pos
  · have ht_lt1 : t < 1 := lt_of_le_of_ne ht_le1 fun ht1 ↦ h_not_full ⟨hs0.symm, ht1⟩
    refine Or.inl ⟨t, ⟨hs0.symm ▸ hst, ht_lt1⟩, V',
      fun _ hz ↦ (hV'UW hz).1, hV'_open, hxV', he', ?_⟩
    rw [hdiff_eq]; congr 1; ext u; simp [← hs0, u.2.1]
  · have ht1 : t = 1 := by by_contra hne; exact h_not_both ⟨hs_pos, lt_of_le_of_ne ht_le1 hne⟩
    refine Or.inr ⟨s, ⟨hs_pos, ht1 ▸ hst⟩, V', fun _ hz ↦ (hV'UW hz).1, hV'_open, hxV', he', ?_⟩
    rw [hdiff_eq]; congr 1; ext u; simp [ht1, u.2.2]

private lemma absurd_Iio_Ioi_ends {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] {ψ : Set.Ioo (0 : ℝ) 1 → M}
    (hψ_emb : IsOpenEmbedding ψ) (hψ_range : Set.range ψ = ((𝓡∂ 1).boundary M)ᶜ)
    {x : M} (hx : x ∈ (𝓡∂ 1).boundary M) {t s' : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hs' : s' ∈ Set.Ioo (0 : ℝ) 1) {V' : Set M}
    (hV'_diff : V' \ {x} = ψ '' {u : Set.Ioo (0 : ℝ) 1 | (u : ℝ) < t})
    (hV's' : ∀ u : Set.Ioo (0 : ℝ) 1, s' < (u : ℝ) → ψ u ∈ V') : False := by
  have hmax : max t s' < 1 := max_lt ht.2 hs'.2
  let r := (max t s' + 1) / 2
  have hrm : r ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [r]; linarith [ht.1, le_max_left t s'], by dsimp [r]; linarith⟩
  have hdiff : ψ ⟨r, hrm⟩ ∈ V' \ {x} :=
    ⟨hV's' ⟨r, hrm⟩ (by dsimp [r]; linarith [le_max_right t s']),
      fun h ↦ (hψ_range ▸ Set.mem_range_self _) (h.symm ▸ hx)⟩
  rw [hV'_diff] at hdiff; obtain ⟨u, hu, hu_eq⟩ := hdiff
  have h_eq : (u : ℝ) = r := congrArg Subtype.val (hψ_emb.injective hu_eq)
  rw [Set.mem_ofPred_eq] at hu; dsimp [r] at h_eq; linarith [le_max_left t s']

private lemma tendsto_nhdsZeroIoo_of_dichotomy {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 1) M] {ψ : Set.Ioo (0 : ℝ) 1 → M}
    (hψ_emb : IsOpenEmbedding ψ) (hψ_range : Set.range ψ = ((𝓡∂ 1).boundary M)ᶜ)
    {x : M} (hx : x ∈ (𝓡∂ 1).boundary M) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {V' : Set M} (hV'_open : IsOpen V') (hxV' : x ∈ V')
    (hV'_diff : V' \ {x} = ψ '' {u : Set.Ioo (0 : ℝ) 1 | (u : ℝ) < t}) :
    Tendsto ψ nhdsZeroIoo (𝓝 x) := by
  rw [Filter.tendsto_iff_forall_eventually_mem]; intro U hU
  rcases boundary_end_dichotomy hψ_emb hψ_range hx
      (Filter.inter_mem hU (hV'_open.mem_nhds hxV')) with
    ⟨t', ht', V'', hV''_sub, -, -, -, hV''_diff⟩ | ⟨s', hs', V'', hV''_sub, -, -, -, hV''_diff⟩
  · exact Filter.Eventually.mono (mem_nhdsZeroIoo_iff.mpr ⟨t', ht', fun _ hu ↦ hu⟩) fun u hu ↦
      (hV''_sub (hV''_diff.symm ▸ ⟨u, hu, rfl⟩ : ψ u ∈ V'' \ {x}).1).1
  · exact False.elim (absurd_Iio_Ioi_ends hψ_emb hψ_range hx ht hs' hV'_diff fun u hu ↦
      (hV''_sub (hV''_diff.symm ▸ ⟨u, hu, rfl⟩ : ψ u ∈ V'' \ {x}).1).2)

private lemma tendsto_of_boundary_end {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 1) M] {ψ : Set.Ioo (0 : ℝ) 1 → M}
    (hψ_emb : IsOpenEmbedding ψ) (hψ_range : Set.range ψ = ((𝓡∂ 1).boundary M)ᶜ)
    {x : M} (hx : x ∈ (𝓡∂ 1).boundary M) :
    Tendsto ψ nhdsZeroIoo (𝓝 x) ∨ Tendsto ψ nhdsOneIoo (𝓝 x) := by
  rcases boundary_end_dichotomy hψ_emb hψ_range hx Filter.univ_mem with
    ⟨t, ht, V', -, hV'_open, hxV', -, hV'_diff⟩ | ⟨s, hs, V', -, hV'_open, hxV', -, hV'_diff⟩
  · exact Or.inl (tendsto_nhdsZeroIoo_of_dichotomy hψ_emb hψ_range hx ht hV'_open hxV' hV'_diff)
  · right; let ψ' := ψ ∘ homeomorphIooFlip
    have hψ'_range : Set.range ψ' = ((𝓡∂ 1).boundary M)ᶜ := by
      rw [Set.range_comp, homeomorphIooFlip.surjective.range_eq,
        Set.image_univ, hψ_range]
    have hV'_diff' : V' \ {x} = ψ' '' {u : Set.Ioo (0 : ℝ) 1 | (u : ℝ) < 1 - s} := by
      rw [hV'_diff]; ext z; simp only [mem_image, Set.mem_ofPred_eq, Function.comp_apply, ψ']
      refine ⟨fun ⟨u, hu, h⟩ ↦ ⟨homeomorphIooFlip u, ?_, by
          rw [show homeomorphIooFlip (homeomorphIooFlip u) = u
            from Subtype.ext (by simp only [coe_homeomorphIooFlip]; ring)]
          exact h⟩, fun ⟨u, hu, h⟩ ↦ ⟨homeomorphIooFlip u, ?_, h⟩⟩
      · rw [coe_homeomorphIooFlip]; linarith
      · rw [coe_homeomorphIooFlip]; linarith
    have hlim' : Tendsto ψ' nhdsZeroIoo (𝓝 x) := tendsto_nhdsZeroIoo_of_dichotomy
      (hψ_emb.comp homeomorphIooFlip.isOpenEmbedding) hψ'_range hx
      ⟨by linarith [hs.2], by linarith [hs.1]⟩ hV'_open hxV' hV'_diff'
    have hflip_one : Tendsto homeomorphIooFlip nhdsOneIoo nhdsZeroIoo := by
      dsimp only [nhdsZeroIoo, nhdsOneIoo]; rw [Filter.tendsto_comap_iff]
      refine Filter.tendsto_iff_forall_eventually_mem.mpr fun T hT ↦ ?_
      obtain ⟨ε, hε, hIoc⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hT
      have hε0 : 0 < ε := mem_Ioi.mp hε
      have hmem : {u : Set.Ioo (0 : ℝ) 1 | 1 - min ε (1 / 2) < (u : ℝ)} ∈ nhdsOneIoo :=
        Filter.mem_comap.mpr ⟨Set.Ioi (1 - min ε (1 / 2)), nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds
          (mem_Ioi.mpr (by linarith [lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)]))), fun _ hu ↦ hu⟩
      refine Filter.Eventually.mono hmem fun u hu ↦ hIoc ⟨?_, ?_⟩
      · dsimp only [Function.comp_apply]; rw [coe_homeomorphIooFlip]
        linarith [u.2.2]
      · have hu1 : 1 - min ε (1 / 2) < u.1 := hu
        dsimp only [Function.comp_apply]; rw [coe_homeomorphIooFlip]
        linarith [hu1, min_le_left ε (1 / 2)]
    exact (hlim'.comp hflip_one).congr fun u ↦ by simp [ψ', homeomorphIooFlip]

private lemma absurd_nhdsZero_of_Ioi_end {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 1) M] {ψ : Set.Ioo (0 : ℝ) 1 → M}
    (hψ_emb : IsOpenEmbedding ψ) (hψ_range : Set.range ψ = ((𝓡∂ 1).boundary M)ᶜ)
    {x : M} (hx : x ∈ (𝓡∂ 1).boundary M) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    {V' : Set M} (hV'_open : IsOpen V') (hxV' : x ∈ V')
    (hV'_diff : V' \ {x} = ψ '' {u : Set.Ioo (0 : ℝ) 1 | s < (u : ℝ)})
    (h0 : Tendsto ψ nhdsZeroIoo (𝓝 x)) : False := by
  obtain ⟨ε, hε, hV'ε⟩ := mem_nhdsZeroIoo_iff.mp (h0 (hV'_open.mem_nhds hxV'))
  let r := min ε s / 2; have hr_pos : 0 < r := half_pos (lt_min hε.1 hs.1)
  have hr_lt1 : r < 1 := ((half_lt_self (lt_min hε.1 hs.1)).trans_le (min_le_right ε s)).trans hs.2
  have hdiff : ψ ⟨r, hr_pos, hr_lt1⟩ ∈ V' \ {x} :=
    ⟨hV'ε ⟨r, hr_pos, hr_lt1⟩ ((half_lt_self (lt_min hε.1 hs.1)).trans_le (min_le_left ε s)),
      fun h ↦ (hψ_range ▸ Set.mem_range_self _) (h ▸ hx)⟩
  rw [hV'_diff] at hdiff; obtain ⟨w, hw, hw_eq⟩ := hdiff
  have h_eq : (w : ℝ) = r := congrArg Subtype.val (hψ_emb.injective hw_eq)
  rw [Set.mem_ofPred_eq] at hw; dsimp [r] at h_eq
  linarith [half_lt_self (lt_min hε.1 hs.1), min_le_right ε s]

private lemma not_tendsto_both_ends {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 1) M] {ψ : Set.Ioo (0 : ℝ) 1 → M}
    (hψ_emb : IsOpenEmbedding ψ) (hψ_range : Set.range ψ = ((𝓡∂ 1).boundary M)ᶜ)
    {x : M} (hx : x ∈ (𝓡∂ 1).boundary M)
    (h0 : Tendsto ψ nhdsZeroIoo (𝓝 x)) (h1 : Tendsto ψ nhdsOneIoo (𝓝 x)) : False := by
  rcases boundary_end_dichotomy hψ_emb hψ_range hx Filter.univ_mem with
    ⟨t, ht, V', -, hV'_open, hxV', -, hV'_diff⟩ | ⟨s, hs, V', -, hV'_open, hxV', -, hV'_diff⟩
  · obtain ⟨s', hs', hV's'⟩ := mem_nhdsOneIoo_iff.mp (h1 (hV'_open.mem_nhds hxV'))
    exact absurd_Iio_Ioi_ends hψ_emb hψ_range hx ht hs' hV'_diff fun u hu ↦ hV's' u hu
  · exact absurd_nhdsZero_of_Ioi_end hψ_emb hψ_range hx hs hV'_open hxV' hV'_diff h0

private lemma isOpenEmbedding_extend_left {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 1) M] {ψ : Set.Ioo (0 : ℝ) 1 → M}
    (hψ_emb : IsOpenEmbedding ψ) (hψ_range : Set.range ψ = ((𝓡∂ 1).boundary M)ᶜ)
    {x₀ : M} (hx₀ : x₀ ∈ (𝓡∂ 1).boundary M) (hlim : Tendsto ψ nhdsZeroIoo (𝓝 x₀)) :
    ∃ (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1),
      IsOpenEmbedding (fun u : Set.Ico (0 : ℝ) t ↦
        if hu : u.1 = 0 then x₀
        else ψ ⟨u.1, lt_of_le_of_ne (mem_Ico.mp u.2).1 (Ne.symm hu),
          lt_trans (mem_Ico.mp u.2).2 (mem_Ioo.mp ht).2⟩) := by
  rcases boundary_end_dichotomy hψ_emb hψ_range hx₀ Filter.univ_mem with
    ⟨t, ht, V', -, hV'_open, hxV', ⟨e', he'0⟩, hV'_diff⟩ |
    ⟨s, hs, V', -, hV'_open, hxV', -, hV'_diff⟩
  · have ht1 := (mem_Ioo.mp ht).1; have ht2 := (mem_Ioo.mp ht).2; refine ⟨t, ht, ?_⟩
    let Φ₀ : Set.Ico (0 : ℝ) t → M := fun u ↦ if hu : u.1 = 0 then x₀
      else ψ ⟨u.1, lt_of_le_of_ne (mem_Ico.mp u.2).1 (Ne.symm hu), lt_trans (mem_Ico.mp u.2).2 ht2⟩
    have hΦ₀_mem : ∀ u : Set.Ico (0 : ℝ) t, Φ₀ u ∈ V' := fun u ↦ by
      dsimp only [Φ₀]; split_ifs with hu
      · exact hxV'
      · exact (hV'_diff ▸ ⟨_, (mem_Ico.mp u.2).2, rfl⟩ :
          ψ ⟨u.1, lt_of_le_of_ne (mem_Ico.mp u.2).1 (Ne.symm hu),
            lt_trans (mem_Ico.mp u.2).2 ht2⟩ ∈ V' \ {x₀}).1
    have hΦ₀_cont : Continuous Φ₀ := continuous_iff_continuousAt.mpr fun u ↦ by
      by_cases hu : u.1 = 0
      · have hΦ₀u : Φ₀ u = x₀ := by dsimp only [Φ₀]; rw [dite_eq_left hu]
        rw [ContinuousAt, hΦ₀u, Filter.tendsto_iff_forall_eventually_mem]; intro U hU
        obtain ⟨ε, hε, hUε⟩ := mem_nhdsZeroIoo_iff.mp (hlim hU)
        refine Filter.Eventually.mono ((isOpen_Iio.preimage continuous_subtype_val).mem_nhds
          (by simpa [hu] using (mem_Ioo.mp hε).1)) fun w hw ↦ ?_
        dsimp only [Φ₀]; split_ifs; exacts [mem_of_mem_nhds hU, hUε _ hw]
      · have hu_pos : 0 < u.1 := lt_of_le_of_ne (mem_Ico.mp u.2).1 (Ne.symm hu)
        let f_pos : Set.Ico (0 : ℝ) t → M := fun w ↦
          ψ ⟨max w.1 (u.1 / 2), lt_of_lt_of_le (half_pos hu_pos) (le_max_right _ _),
            max_lt (lt_trans (mem_Ico.mp w.2).2 ht2)
              ((half_lt_self hu_pos).trans (lt_trans (mem_Ico.mp u.2).2 ht2))⟩
        have hev : f_pos =ᶠ[𝓝 u] Φ₀ := by
          filter_upwards [(isOpen_Ioi.preimage continuous_subtype_val).mem_nhds
            (half_lt_self hu_pos)] with w hw
          have hw_gt : u.1 / 2 < w.1 := hw; dsimp only [f_pos, Φ₀]
          rw [dite_eq_right (ne_of_gt ((half_pos hu_pos).trans hw_gt))]
          exact congrArg ψ (Subtype.ext (max_eq_left hw_gt.le))
        exact (hψ_emb.continuous.comp ((continuous_subtype_val.max continuous_const).subtype_mk
          _)).continuousAt.congr hev
    let σ : Set.Ico (0 : ℝ) t → Set.Ico (0 : ℝ) 1 := fun u ↦ e'.symm ⟨Φ₀ u, hΦ₀_mem u⟩
    have hσ_cont : Continuous σ := e'.symm.continuous.comp (Continuous.subtype_mk hΦ₀_cont _)
    have hσ_inj : Function.Injective σ := fun u₁ u₂ h ↦ by
      have hΦ := congrArg (fun z : V' ↦ (z : M)) (e'.symm.injective h)
      dsimp only [Φ₀] at hΦ; split_ifs at hΦ with h1 h2 h2
      · exact Subtype.ext (h1.trans h2.symm)
      · exact False.elim ((hψ_range ▸ Set.mem_range_self _) (hΦ ▸ hx₀))
      · exact False.elim ((hψ_range ▸ Set.mem_range_self _) (hΦ.symm ▸ hx₀))
      · exact Subtype.ext (congrArg (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) (hψ_emb.injective hΦ))
    have hσ_surj : Function.Surjective σ := fun z ↦ by
      by_cases hz : (e' z : M) = x₀
      · exact ⟨⟨0, le_rfl, ht1⟩, e'.symm_apply_eq.mpr (Subtype.ext (by simpa [Φ₀] using hz.symm))⟩
      · obtain ⟨u, hu, hu_eq⟩ := (hV'_diff ▸ ⟨(e' z).2, hz⟩ :
          (e' z : M) ∈ ψ '' {u : Set.Ioo (0 : ℝ) 1 | (u : ℝ) < t})
        exact ⟨⟨u.1, u.2.1.le, hu⟩, e'.symm_apply_eq.mpr
          (Subtype.ext (by simpa [Φ₀, dite_eq_right u.2.1.ne'] using hu_eq))⟩
    have hσ0 : σ ⟨0, le_rfl, ht1⟩ = ⟨0, left_mem_Ico.2 zero_lt_one⟩ :=
      e'.symm_apply_eq.mpr (Subtype.ext (by simpa [Φ₀] using he'0.symm))
    let σ₁ : ℝ → ℝ := fun r ↦ if hr : r ∈ Set.Ico (0 : ℝ) t then (σ ⟨r, hr⟩ : ℝ) else 0
    have hσ₁_cont : ContinuousOn σ₁ (Set.Ioo 0 t) := continuousOn_iff_continuous_domRestrict.mpr
      ((continuous_subtype_val.comp (hσ_cont.comp (continuous_subtype_val.subtype_mk _))).congr
        fun r ↦ by
          dsimp only [Set.domRestrict, Function.comp_apply, σ₁]
          rw [dite_eq_left (show r.1 ∈ Set.Ico (0 : ℝ) t from ⟨r.2.1.le, r.2.2⟩)])
    have hσ₁_inj : Set.InjOn σ₁ (Set.Ioo 0 t) := fun r₁ hr₁ r₂ hr₂ h ↦ by
      dsimp only [σ₁] at h
      rw [dite_eq_left (show r₁ ∈ Set.Ico (0 : ℝ) t from ⟨hr₁.1.le, hr₁.2⟩),
        dite_eq_left (show r₂ ∈ Set.Ico (0 : ℝ) t from ⟨hr₂.1.le, hr₂.2⟩)] at h
      exact congrArg Subtype.val (hσ_inj (Subtype.ext h))
    have hσ_mono : StrictMono σ := by
      rcases hσ₁_cont.strictMonoOn_of_injOn_Ioo ht1 hσ₁_inj with hm | ha_m
      · intro u₁ u₂ hu₁₂; by_cases h1 : u₁.1 = 0
        · have hu₁0 : u₁ = ⟨0, le_rfl, ht1⟩ := Subtype.ext h1
          have h2 : u₂ ≠ ⟨0, le_rfl, ht1⟩ := fun h ↦ absurd (hu₁0 ▸ h ▸ hu₁₂) (lt_irrefl _)
          rw [hu₁0, hσ0]
          exact lt_of_le_of_ne (σ u₂).2.1 fun h ↦ h2 (hσ_inj (h.symm.trans hσ0.symm))
        · have h1_pos : 0 < u₁.1 := lt_of_le_of_ne u₁.2.1 (Ne.symm h1)
          have hlt := hm ⟨h1_pos, u₁.2.2⟩ ⟨h1_pos.trans hu₁₂, u₂.2.2⟩ hu₁₂
          dsimp only [σ₁] at hlt; rwa [dite_eq_left u₁.2, dite_eq_left u₂.2] at hlt
      · exfalso; have ht4 : t / 4 ∈ Set.Ioo (0 : ℝ) t := ⟨by linarith, by linarith⟩
        have h_pos4 : 0 < (σ ⟨t / 4, ht4.1.le, ht4.2⟩ : ℝ) :=
          lt_of_le_of_ne (σ _).2.1 fun heq ↦ by
            have hσ4 : σ ⟨t / 4, ht4.1.le, ht4.2⟩ = ⟨0, left_mem_Ico.2 zero_lt_one⟩ :=
              Subtype.ext heq.symm
            have := congrArg Subtype.val (hσ_inj (hσ4.trans hσ0.symm)); linarith
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hσ_cont.continuousAt.preimage_mem_nhds
          ((isOpen_Iio.preimage continuous_subtype_val).mem_nhds
            (by change (σ ⟨0, le_rfl, ht1⟩ : ℝ) < _; rw [hσ0]; exact h_pos4)))
        let r := min (δ / 2) (t / 8); have hr_pos : 0 < r := lt_min (half_pos hδ) (by linarith)
        have hr_lt_t4 : r < t / 4 := (min_le_right _ _).trans_lt (by linarith)
        have hlt_val : (σ ⟨r, hr_pos.le, hr_lt_t4.trans ht4.2⟩ : ℝ) <
            (σ ⟨t / 4, ht4.1.le, ht4.2⟩ : ℝ) := hball (by
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hr_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ))
        have hgt_val := ha_m ⟨hr_pos, hr_lt_t4.trans ht4.2⟩ ht4 hr_lt_t4
        dsimp only [σ₁] at hgt_val
        rw [dite_eq_left (show r ∈ Set.Ico (0 : ℝ) t from ⟨hr_pos.le, hr_lt_t4.trans ht4.2⟩),
          dite_eq_left (show t / 4 ∈ Set.Ico (0 : ℝ) t from ⟨ht4.1.le, ht4.2⟩)] at hgt_val
        linarith
    let σ_homeo := (hσ_mono.orderIsoOfSurjective σ hσ_surj).toHomeomorph
    have hΦ₀_eq : Φ₀ = Subtype.val ∘ e' ∘ σ_homeo := by
      ext u; exact (congrArg Subtype.val (e'.apply_symm_apply ⟨Φ₀ u, hΦ₀_mem u⟩)).symm
    change IsOpenEmbedding Φ₀; rw [hΦ₀_eq]
    exact hV'_open.isOpenEmbedding_subtypeVal.comp (e'.isOpenEmbedding.comp σ_homeo.isOpenEmbedding)
  · exact False.elim (absurd_nhdsZero_of_Ioi_end hψ_emb hψ_range hx₀ hs hV'_open hxV' hV'_diff hlim)

private lemma homeomorph_Ico_of_left_boundary {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 1) M] {ψ : Set.Ioo (0 : ℝ) 1 → M}
    (hψ_emb : IsOpenEmbedding ψ) (hψ_range : Set.range ψ = ((𝓡∂ 1).boundary M)ᶜ)
    {x₀ : M} (hx₀ : x₀ ∈ (𝓡∂ 1).boundary M) (hB_eq : (𝓡∂ 1).boundary M = {x₀})
    (hlim : Tendsto ψ nhdsZeroIoo (𝓝 x₀)) : Nonempty (M ≃ₜ Set.Ico (0 : ℝ) 1) := by
  obtain ⟨t, ht, hΦ₀_emb⟩ := isOpenEmbedding_extend_left hψ_emb hψ_range hx₀ hlim
  have ht2 := ht.2
  let Φ : Set.Ico (0 : ℝ) 1 → M := fun u ↦
    if hu : u.1 = 0 then x₀ else ψ ⟨u.1, lt_of_le_of_ne u.2.1 (Ne.symm hu), u.2.2⟩
  have hΦ_inj : Function.Injective Φ := fun u₁ u₂ h ↦ by
    dsimp only [Φ] at h; by_cases h1 : u₁.1 = 0 <;> by_cases h2 : u₂.1 = 0
    · exact Subtype.ext (h1.trans h2.symm)
    · rw [dite_eq_left h1, dite_eq_right h2] at h
      exact False.elim ((hψ_range ▸ Set.mem_range_self _) (h ▸ hx₀))
    · rw [dite_eq_right h1, dite_eq_left h2] at h
      exact False.elim ((hψ_range ▸ Set.mem_range_self _) (h.symm ▸ hx₀))
    · rw [dite_eq_right h1, dite_eq_right h2] at h
      exact Subtype.ext (congrArg (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) (hψ_emb.injective h))
  have hΦ_surj : Function.Surjective Φ := fun y ↦ by
    by_cases hyB : y ∈ (𝓡∂ 1).boundary M
    · exact ⟨⟨0, left_mem_Ico.2 zero_lt_one⟩,
        by dsimp only [Φ]; rw [dite_eq_left rfl]; exact (mem_singleton_iff.mp (hB_eq ▸ hyB)).symm⟩
    · obtain ⟨u, hu⟩ := (hψ_range ▸ hyB : y ∈ Set.range ψ)
      exact ⟨⟨u.1, u.2.1.le, u.2.2⟩, by dsimp only [Φ]; rw [dite_eq_right u.2.1.ne', hu]⟩
  let U : Fin 2 → Set (Set.Ico (0 : ℝ) 1) :=
    ![{u : Set.Ico (0 : ℝ) 1 | u.1 < t}, {u : Set.Ico (0 : ℝ) 1 | 0 < u.1}]
  refine ⟨(homeomorphOfOpenCover U (fun i ↦ by
      fin_cases i <;> [exact isOpen_Iio.preimage continuous_subtype_val;
        exact isOpen_Ioi.preimage continuous_subtype_val])
    (eq_univ_iff_forall.mpr fun u ↦ (eq_or_lt_of_le u.2.1).elim
      (fun _ ↦ mem_iUnion.mpr ⟨0, by change u.1 < t; linarith [ht.1]⟩)
      (fun h ↦ mem_iUnion.mpr ⟨1, h⟩)) Φ ⟨hΦ_inj, hΦ_surj⟩ fun i ↦ ?_).symm⟩
  fin_cases i
  · let e₀ : U 0 ≃ₜ Set.Ico (0 : ℝ) t :=
      { toFun := fun u ↦ ⟨u.1.1, u.1.2.1, u.2⟩
        invFun := fun w ↦ ⟨⟨w.1, w.2.1, w.2.2.trans ht2⟩, w.2.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    change IsOpenEmbedding (fun x : U 0 ↦ Φ x.1)
    rw [show (fun x : U 0 ↦ Φ x.1) = (fun u : Set.Ico (0 : ℝ) t ↦
        if hu : u.1 = 0 then x₀
        else ψ ⟨u.1, lt_of_le_of_ne u.2.1 (Ne.symm hu), u.2.2.trans ht2⟩) ∘ e₀ by ext u; rfl]
    exact hΦ₀_emb.comp e₀.isOpenEmbedding
  · let e₁ : U 1 ≃ₜ Set.Ioo (0 : ℝ) 1 :=
      { toFun := fun u ↦ ⟨u.1.1, u.2, u.1.2.2⟩, invFun := fun w ↦ ⟨⟨w.1, w.2.1.le, w.2.2⟩, w.2.1⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    change IsOpenEmbedding (fun x : U 1 ↦ Φ x.1)
    rw [show (fun x : U 1 ↦ Φ x.1) = ψ ∘ e₁ by
      ext u; dsimp only [Φ, Function.comp_apply, e₁]
      rw [dite_eq_right (ne_of_gt (u.2 : 0 < u.1.1))]; exact congrArg ψ (Subtype.ext rfl)]
    exact hψ_emb.comp e₁.isOpenEmbedding

private lemma homeomorph_Icc_of_both_boundaries {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 1) M] {ψ : Set.Ioo (0 : ℝ) 1 → M}
    (hψ_emb : IsOpenEmbedding ψ) (hψ_range : Set.range ψ = ((𝓡∂ 1).boundary M)ᶜ)
    {x₀ x₁ : M} (hx₀ : x₀ ∈ (𝓡∂ 1).boundary M) (hx₁ : x₁ ∈ (𝓡∂ 1).boundary M)
    (hne : x₀ ≠ x₁) (hB_eq : (𝓡∂ 1).boundary M = {x₀, x₁})
    (hlim0 : Tendsto ψ nhdsZeroIoo (𝓝 x₀)) (hlim1 : Tendsto ψ nhdsOneIoo (𝓝 x₁)) :
    Nonempty (M ≃ₜ Set.Icc (0 : ℝ) 1) := by
  let Φ : Set.Icc (0 : ℝ) 1 → M := fun u ↦
    if h0 : u.1 = 0 then x₀ else if h1 : u.1 = 1 then x₁
    else ψ ⟨u.1, lt_of_le_of_ne u.2.1 (Ne.symm h0), lt_of_le_of_ne u.2.2 h1⟩
  have hΦ_inj : Function.Injective Φ := fun u₁ u₂ h ↦ by
    dsimp only [Φ] at h; by_cases h10 : u₁.1 = 0 <;> by_cases h20 : u₂.1 = 0
    · exact Subtype.ext (h10.trans h20.symm)
    · rw [dite_eq_left h10, dite_eq_right h20] at h; split_ifs at h
      · exact False.elim (hne h)
      · exact False.elim ((hψ_range ▸ Set.mem_range_self _) (h ▸ hx₀))
    · rw [dite_eq_right h10, dite_eq_left h20] at h; split_ifs at h
      · exact False.elim (hne h.symm)
      · exact False.elim ((hψ_range ▸ Set.mem_range_self _) (h.symm ▸ hx₀))
    · rw [dite_eq_right h10, dite_eq_right h20] at h
      by_cases h11 : u₁.1 = 1 <;> by_cases h21 : u₂.1 = 1
      · exact Subtype.ext (h11.trans h21.symm)
      · rw [dite_eq_left h11, dite_eq_right h21] at h
        exact False.elim ((hψ_range ▸ Set.mem_range_self _) (h ▸ hx₁))
      · rw [dite_eq_right h11, dite_eq_left h21] at h
        exact False.elim ((hψ_range ▸ Set.mem_range_self _) (h.symm ▸ hx₁))
      · rw [dite_eq_right h11, dite_eq_right h21] at h
        exact Subtype.ext (congrArg (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) (hψ_emb.injective h))
  have hΦ_surj : Function.Surjective Φ := fun y ↦ by
    by_cases hyB : y ∈ (𝓡∂ 1).boundary M
    · rcases mem_insert_iff.mp (hB_eq ▸ hyB) with rfl | hy1
      · exact ⟨⟨0, le_rfl, zero_le_one⟩, by dsimp only [Φ]; rw [dite_eq_left rfl]⟩
      · rw [mem_singleton_iff.mp hy1]; exact ⟨⟨1, zero_le_one, le_rfl⟩,
          by dsimp only [Φ]; rw [dite_eq_right one_ne_zero, dite_eq_left rfl]⟩
    · obtain ⟨u, hu⟩ := (hψ_range ▸ hyB : y ∈ Set.range ψ)
      exact ⟨⟨u.1, u.2.1.le, u.2.2.le⟩,
        by dsimp only [Φ]; rw [dite_eq_right u.2.1.ne', dite_eq_right u.2.2.ne, hu]⟩
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun u ↦ by
    by_cases h0 : u.1 = 0
    · rw [ContinuousAt, show Φ u = x₀ by dsimp only [Φ]; rw [dite_eq_left h0],
        Filter.tendsto_iff_forall_eventually_mem]; intro U hU
      obtain ⟨ε, hε, hUε⟩ := mem_nhdsZeroIoo_iff.mp (hlim0 hU)
      refine Filter.Eventually.mono ((isOpen_Iio.preimage continuous_subtype_val).mem_nhds
        (by simpa [h0] using hε.1)) fun w hw ↦ ?_
      have hw1 : w.1 ≠ 1 := ne_of_lt ((hw : w.1 < ε).trans hε.2); dsimp only [Φ]
      by_cases hw0 : w.1 = 0
      · rw [dite_eq_left hw0]; exact mem_of_mem_nhds hU
      · rw [dite_eq_right hw0, dite_eq_right hw1]; exact hUε _ hw
    · by_cases h1 : u.1 = 1
      · rw [ContinuousAt, show Φ u = x₁ by dsimp only [Φ]; rw [dite_eq_right h0, dite_eq_left h1],
          Filter.tendsto_iff_forall_eventually_mem]; intro U hU
        obtain ⟨s, hs, hUs⟩ := mem_nhdsOneIoo_iff.mp (hlim1 hU)
        refine Filter.Eventually.mono ((isOpen_Ioi.preimage continuous_subtype_val).mem_nhds
          (by simpa [h1] using hs.2)) fun w hw ↦ ?_
        have hw0 : w.1 ≠ 0 := ne_of_gt (hs.1.trans (hw : s < w.1)); dsimp only [Φ]
        rw [dite_eq_right hw0]; by_cases hw1 : w.1 = 1
        · rw [dite_eq_left hw1]; exact mem_of_mem_nhds hU
        · rw [dite_eq_right hw1]; exact hUs _ hw
      · have hu_pos : 0 < u.1 := lt_of_le_of_ne u.2.1 (Ne.symm h0)
        have hu_lt1 : u.1 < 1 := lt_of_le_of_ne u.2.2 h1
        let lo := u.1 / 2; let hi := (u.1 + 1) / 2
        let f_mid : Set.Icc (0 : ℝ) 1 → M := fun w ↦
          ψ ⟨min (max w.1 lo) hi, mem_Ioo.mpr
            ⟨lt_min (lt_of_lt_of_le (half_pos hu_pos) (le_max_right _ _)) (by dsimp [hi]; linarith),
              (min_le_right _ _).trans_lt (by dsimp [hi]; linarith)⟩⟩
        have hev : f_mid =ᶠ[𝓝 u] Φ := by
          filter_upwards [((isOpen_Ioo (a := lo) (b := hi)).preimage
            continuous_subtype_val).mem_nhds ⟨by dsimp [lo]; linarith, by dsimp [hi]; linarith⟩]
            with w hw
          have hw0 : w.1 ≠ 0 := ne_of_gt ((half_pos hu_pos).trans hw.1)
          have hw1 : w.1 ≠ 1 := ne_of_lt (hw.2.trans (by dsimp [hi]; linarith))
          dsimp only [f_mid, Φ]; rw [dite_eq_right hw0, dite_eq_right hw1]
          exact congrArg ψ (Subtype.ext (by simp [max_eq_left hw.1.le, min_eq_left hw.2.le]))
        exact (hψ_emb.continuous.comp (((continuous_subtype_val.max continuous_const).min
          continuous_const).subtype_mk _)).continuousAt.congr hev
  have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact ⟨((Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩).toHomeomorphOfContinuousClosed
    hΦ_cont hΦ_cont.isClosedMap).symm⟩

private lemma connected_oneManifold_cases {M : Type u} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 1) M] :
    ((𝓡∂ 1).boundary M).Finite ∧
      ((Nonempty (M ≃ₜ Circle) ∧ (𝓡∂ 1).boundary M = ∅ ∧ CompactSpace M) ∨
       (Nonempty (M ≃ₜ Set.Ioo (0 : ℝ) 1) ∧ (𝓡∂ 1).boundary M = ∅ ∧ ¬ CompactSpace M) ∨
       (Nonempty (M ≃ₜ Set.Ico (0 : ℝ) 1) ∧ ((𝓡∂ 1).boundary M).ncard = 1) ∨
       (Nonempty (M ≃ₜ Set.Icc (0 : ℝ) 1) ∧ ((𝓡∂ 1).boundary M).ncard = 2)) := by
  let IntM := ((𝓡∂ 1).boundary M)ᶜ
  by_cases hInt_cmp : CompactSpace ↥IntM
  · obtain ⟨eC⟩ := _root_.TopologicalSpace.homeomorph_circle_of_compact_connected_openArcCover
      (M := ↥IntM) exists_isOpenEmbedding_real_compl_boundary
    have hInt_univ : IntM = Set.univ := IsClopen.eq_univ
      ⟨(isCompact_iff_compactSpace.mpr hInt_cmp).isClosed,
        isOpen_compl_boundary_euclideanHalfSpace_one⟩
      nonempty_compl_boundary_euclideanHalfSpace_one
    have hB_empty : (𝓡∂ 1).boundary M = ∅ := by
      rw [← compl_compl ((𝓡∂ 1).boundary M),
        show ((𝓡∂ 1).boundary M)ᶜ = Set.univ from hInt_univ, compl_univ]
    have hM_cmp : CompactSpace M :=
      ((Homeomorph.Set.univ M).symm.trans (Homeomorph.setCongr hInt_univ).symm).symm.compactSpace
    exact ⟨hB_empty ▸ Set.finite_empty, Or.inl
      ⟨⟨((Homeomorph.Set.univ M).symm.trans (Homeomorph.setCongr hInt_univ).symm).trans eC⟩,
        hB_empty, hM_cmp⟩⟩
  · obtain ⟨eIoo⟩ := TopologicalSpace.homeomorph_Ioo_of_noncompact_connected_openArcCover
      (M := ↥IntM) hInt_cmp exists_isOpenEmbedding_real_compl_boundary
    let ψ : Set.Ioo (0 : ℝ) 1 → M := Subtype.val ∘ eIoo.symm
    have hψ_emb : IsOpenEmbedding ψ :=
      isOpenEmbedding_val_compl_boundary.comp eIoo.symm.isOpenEmbedding
    have hψ_range : Set.range ψ = IntM := by
      rw [Set.range_comp, eIoo.symm.surjective.range_eq, Set.image_univ, Subtype.range_coe]
    let Z : Set M := {x ∈ (𝓡∂ 1).boundary M | Tendsto ψ nhdsZeroIoo (𝓝 x)}
    let O : Set M := {x ∈ (𝓡∂ 1).boundary M | Tendsto ψ nhdsOneIoo (𝓝 x)}
    have hZ_sub : Z.Subsingleton := fun _ hx _ hy ↦
      have := neBot_nhdsZeroIoo; tendsto_nhds_unique hx.2 hy.2
    have hO_sub : O.Subsingleton := fun _ hx _ hy ↦
      have := neBot_nhdsOneIoo; tendsto_nhds_unique hx.2 hy.2
    have hB_eq : (𝓡∂ 1).boundary M = Z ∪ O := Set.ext fun x ↦
      ⟨fun hx ↦ (tendsto_of_boundary_end hψ_emb hψ_range hx).imp
        (fun h0 ↦ ⟨hx, h0⟩) (fun h1 ↦ ⟨hx, h1⟩), fun h ↦ h.elim (fun h' ↦ h'.1) (fun h' ↦ h'.1)⟩
    refine ⟨hB_eq ▸ hZ_sub.finite.union hO_sub.finite, ?_⟩
    rcases Set.Subsingleton.eq_empty_or_singleton hZ_sub with hZ0 | ⟨x₀, hZ0⟩ <;>
      rcases Set.Subsingleton.eq_empty_or_singleton hO_sub with hO0 | ⟨x₁, hO0⟩
    · have hB_empty : (𝓡∂ 1).boundary M = ∅ := by rw [hB_eq, hZ0, hO0, Set.union_empty]
      have hM_nc : ¬ CompactSpace M := fun hc ↦ hInt_cmp (((Homeomorph.Set.univ M).symm.trans
        (Homeomorph.setCongr (by simp [IntM, hB_empty] : IntM = Set.univ)).symm).compactSpace)
      exact Or.inr (Or.inl ⟨⟨(hψ_emb.toHomeomorphOfSurjective
        (Set.range_eq_univ.mp (by rw [hψ_range]; simp [IntM, hB_empty]))).symm⟩,
        hB_empty, hM_nc⟩)
    · have hx₁_mem : x₁ ∈ O := hO0 ▸ Set.mem_singleton x₁
      have hB1 : (𝓡∂ 1).boundary M = {x₁} := by rw [hB_eq, hZ0, hO0, Set.empty_union]
      have hψ'_range : Set.range (ψ ∘ homeomorphIooFlip) = IntM := by
        rw [Set.range_comp, homeomorphIooFlip.surjective.range_eq,
          Set.image_univ, hψ_range]
      obtain ⟨eM⟩ := homeomorph_Ico_of_left_boundary
        (hψ_emb.comp homeomorphIooFlip.isOpenEmbedding)
        hψ'_range hx₁_mem.1 hB1 (hx₁_mem.2.comp tendsto_nhdsZeroIoo_flip)
      exact Or.inr (Or.inr (Or.inl ⟨⟨eM⟩, by rw [hB1, Set.ncard_singleton]⟩))
    · have hx₀_mem : x₀ ∈ Z := hZ0 ▸ Set.mem_singleton x₀
      have hB0 : (𝓡∂ 1).boundary M = {x₀} := by rw [hB_eq, hZ0, hO0, Set.union_empty]
      obtain ⟨eM⟩ := homeomorph_Ico_of_left_boundary hψ_emb hψ_range hx₀_mem.1 hB0 hx₀_mem.2
      exact Or.inr (Or.inr (Or.inl ⟨⟨eM⟩, by rw [hB0, Set.ncard_singleton]⟩))
    · have hx₀_mem : x₀ ∈ Z := hZ0 ▸ Set.mem_singleton x₀
      have hx₁_mem : x₁ ∈ O := hO0 ▸ Set.mem_singleton x₁
      have hne : x₀ ≠ x₁ := fun heq ↦
        not_tendsto_both_ends hψ_emb hψ_range hx₀_mem.1 hx₀_mem.2 (heq ▸ hx₁_mem.2)
      have hB01 : (𝓡∂ 1).boundary M = {x₀, x₁} := by rw [hB_eq, hZ0, hO0]; rfl
      obtain ⟨eM⟩ := homeomorph_Icc_of_both_boundaries hψ_emb hψ_range hx₀_mem.1 hx₁_mem.1
        hne hB01 hx₀_mem.2 hx₁_mem.2
      exact Or.inr (Or.inr (Or.inr ⟨⟨eM⟩, by rw [hB01, Set.ncard_pair hne]⟩))

/-- The boundary of any connected, Hausdorff, second-countable topological manifold modelled on
`EuclideanHalfSpace 1` is finite (even without compactness). -/
theorem finite_boundary_euclideanHalfSpace_one_of_connected {M : Type u} [TopologicalSpace M]
    [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 1) M] : ((𝓡∂ 1).boundary M).Finite :=
  (connected_oneManifold_cases (M := M)).1

/-- The boundary of any connected, Hausdorff, second-countable topological manifold modelled on
`EuclideanHalfSpace 1` has at most two points. -/
theorem ncard_boundary_le_two_of_connected {M : Type u} [TopologicalSpace M]
    [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 1) M] : ((𝓡∂ 1).boundary M).ncard ≤ 2 := by
  rcases (connected_oneManifold_cases (M := M)).2 with
    ⟨_, hB, _⟩ | ⟨_, hB, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> [simp [hB]; simp [hB]; omega; omega]

/-- **Classification of connected one-manifolds with boundary**: every connected, Hausdorff,
second-countable topological manifold modelled on `EuclideanHalfSpace 1` is homeomorphic to at
least one of `Circle`, `Set.Icc (0 : ℝ) 1`, `Set.Ico (0 : ℝ) 1`, or `Set.Ioo (0 : ℝ) 1`. -/
theorem homeomorph_of_connected_oneManifold {M : Type u} [TopologicalSpace M]
    [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 1) M] :
    Nonempty (M ≃ₜ Circle) ∨ Nonempty (M ≃ₜ Set.Icc (0 : ℝ) 1) ∨
      Nonempty (M ≃ₜ Set.Ico (0 : ℝ) 1) ∨ Nonempty (M ≃ₜ Set.Ioo (0 : ℝ) 1) := by
  rcases (connected_oneManifold_cases (M := M)).2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
    [exact Or.inl h; exact Or.inr (Or.inr (Or.inr h));
      exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inl h)]

/-- A compact, connected, Hausdorff topological manifold modelled on `EuclideanHalfSpace 1` with
empty boundary is homeomorphic to `Circle`. -/
theorem homeomorph_circle_of_connected_boundary_empty_compact {M : Type u} [TopologicalSpace M]
    [T2Space M] [ConnectedSpace M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    (hB : (𝓡∂ 1).boundary M = ∅) : Nonempty (M ≃ₜ Circle) :=
  _root_.TopologicalSpace.homeomorph_circle_of_compact_connected_openArcCover
    (TopologicalSpace.open_arc_covered_of_boundary_empty hB)

/-- A noncompact, connected, Hausdorff, second-countable topological manifold modelled on
`EuclideanHalfSpace 1` with empty boundary is homeomorphic to `Set.Ioo (0 : ℝ) 1`. -/
theorem homeomorph_Ioo_of_connected_boundary_empty_noncompact {M : Type u} [TopologicalSpace M]
    [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (hB : (𝓡∂ 1).boundary M = ∅)
    (hnc : ¬ CompactSpace M) : Nonempty (M ≃ₜ Set.Ioo (0 : ℝ) 1) := by
  rcases (connected_oneManifold_cases (M := M)).2 with
    ⟨_, _, hc⟩ | ⟨hIoo, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
    [exact False.elim (hnc hc); exact hIoo; simp [hB] at h; simp [hB] at h]

/-- A connected, Hausdorff, second-countable topological manifold modelled on
`EuclideanHalfSpace 1` whose boundary has one point is homeomorphic to `Set.Ico (0 : ℝ) 1`. -/
theorem homeomorph_Ico_of_connected_ncard_boundary_eq_one {M : Type u} [TopologicalSpace M]
    [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (hB : ((𝓡∂ 1).boundary M).ncard = 1) :
    Nonempty (M ≃ₜ Set.Ico (0 : ℝ) 1) := by
  rcases (connected_oneManifold_cases (M := M)).2 with
    ⟨_, hB0, _⟩ | ⟨_, hB0, _⟩ | ⟨hIco, _⟩ | ⟨_, h⟩ <;>
    [simp [hB0] at hB; simp [hB0] at hB; exact hIco; omega]

/-- A connected, Hausdorff, second-countable topological manifold modelled on
`EuclideanHalfSpace 1` whose boundary has two points is homeomorphic to `Set.Icc (0 : ℝ) 1`. -/
theorem homeomorph_Icc_of_connected_ncard_boundary_eq_two {M : Type u} [TopologicalSpace M]
    [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 1) M] (hB : ((𝓡∂ 1).boundary M).ncard = 2) :
    Nonempty (M ≃ₜ Set.Icc (0 : ℝ) 1) := by
  rcases (connected_oneManifold_cases (M := M)).2 with
    ⟨_, hB0, _⟩ | ⟨_, hB0, _⟩ | ⟨_, h⟩ | ⟨hIcc, _⟩ <;>
    [simp [hB0] at hB; simp [hB0] at hB; omega; exact hIcc]

private noncomputable def realToEuclideanHalfSpace : ℝ → EuclideanHalfSpace 1 :=
  TauCeti.EuclideanHalfSpace.interiorEmbedding 0 ∘ fun t ↦ toLp 2 fun _ ↦ t

private lemma isOpenEmbedding_realToEuclideanHalfSpace :
    IsOpenEmbedding realToEuclideanHalfSpace := by
  let eR : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun t ↦ toLp 2 fun _ ↦ t, invFun := fun v ↦ v 0
      left_inv := fun _ ↦ rfl, right_inv := fun v ↦ by ext i; simp [Subsingleton.elim i 0]
      continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
      continuous_invFun := PiLp.continuous_apply 2 _ 0 }
  exact (TauCeti.EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding 0).comp eR.isOpenEmbedding

/-- Witness for case (a): `Circle` admits a `ChartedSpace (EuclideanHalfSpace 1)` structure with
empty boundary and compact total space. -/
theorem exists_chartedSpace_circle_boundary_empty :
    ∃ C : ChartedSpace (EuclideanHalfSpace 1) Circle,
      @_root_.ModelWithCorners.boundary ℝ _ (EuclideanSpace ℝ (Fin 1)) _ _ (EuclideanHalfSpace 1) _
        (𝓡∂ 1) Circle _ C = ∅ ∧ CompactSpace Circle := by
  let S1 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hcov : ∀ z : Circle, ∃ e : ℝ → Circle, IsOpenEmbedding e ∧ z ∈ Set.range e := fun z ↦ by
    let φ := TauCeti.EuclideanSpace.sphereHomeomorphCircle
    obtain ⟨e, he, ⟨t₀, ht₀⟩, _⟩ := TopologicalSpace.exists_isOpenEmbedding_real_of_finrank_one
      (M := S1) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) (φ.symm z) Filter.univ_mem
    exact ⟨φ ∘ e, φ.isOpenEmbedding.comp he, t₀, by simp [ht₀]⟩
  have hc : ∀ z : Circle,
      ∃ c : OpenPartialHomeomorph Circle (EuclideanHalfSpace 1), z ∈ c.source := fun z ↦ by
    obtain ⟨e, he, hz⟩ := hcov z
    exact ⟨(he.toOpenPartialHomeomorph e).symm.trans
      (isOpenEmbedding_realToEuclideanHalfSpace.toOpenPartialHomeomorph _), by simpa using hz⟩
  choose c hc using hc
  let C : ChartedSpace (EuclideanHalfSpace 1) Circle :=
    { atlas := Set.range c, chartAt := c, mem_chart_source := hc,
      chart_mem_atlas := Set.mem_range_self }
  exact ⟨C, (@boundary_eq_empty_iff_open_arc_covered Circle _ C).mpr hcov,
    inferInstance⟩

/-- Witness for case (b): `Set.Ioo (0 : ℝ) 1` admits a `ChartedSpace (EuclideanHalfSpace 1)`
structure with empty boundary and noncompact total space. -/
theorem exists_chartedSpace_Ioo_boundary_empty :
    ∃ C : ChartedSpace (EuclideanHalfSpace 1) (Set.Ioo (0 : ℝ) 1),
      @_root_.ModelWithCorners.boundary ℝ _ (EuclideanSpace ℝ (Fin 1)) _ _ (EuclideanHalfSpace 1) _
        (𝓡∂ 1) (Set.Ioo (0 : ℝ) 1) _ C = ∅ ∧ ¬ CompactSpace (Set.Ioo (0 : ℝ) 1) := by
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  let g := realToEuclideanHalfSpace ∘ TopologicalSpace.homeomorphIooReal.symm
  let c := (isOpenEmbedding_realToEuclideanHalfSpace.comp
    TopologicalSpace.homeomorphIooReal.symm.isOpenEmbedding).toOpenPartialHomeomorph g
  let C : ChartedSpace (EuclideanHalfSpace 1) (Set.Ioo (0 : ℝ) 1) :=
    { atlas := {c}, chartAt := fun _ ↦ c, mem_chart_source := fun _ ↦ by simp [c],
      chart_mem_atlas := fun _ ↦ Set.mem_singleton c }
  have hnc : ¬ CompactSpace (Set.Ioo (0 : ℝ) 1) := fun _ ↦ by
    have : CompactSpace ℝ := TopologicalSpace.homeomorphIooReal.symm.compactSpace
    obtain ⟨M, hM⟩ := isCompact_univ (X := ℝ).bddAbove; linarith [hM (Set.mem_univ (M + 1))]
  exact ⟨C, (@boundary_eq_empty_iff_open_arc_covered _ _ C).mpr fun u ↦
    ⟨TopologicalSpace.homeomorphIooReal, TopologicalSpace.homeomorphIooReal.isOpenEmbedding,
      TopologicalSpace.homeomorphIooReal.symm u, by simp⟩, hnc⟩

/-- Witness for case (c): `Set.Ico (0 : ℝ) 1` admits a `ChartedSpace (EuclideanHalfSpace 1)`
structure whose boundary has cardinality `1`. -/
theorem exists_chartedSpace_Ico_ncard_boundary_eq_one :
    ∃ C : ChartedSpace (EuclideanHalfSpace 1) (Set.Ico (0 : ℝ) 1),
      (@_root_.ModelWithCorners.boundary ℝ _ (EuclideanSpace ℝ (Fin 1)) _ _ (EuclideanHalfSpace 1) _
        (𝓡∂ 1) (Set.Ico (0 : ℝ) 1) _ C).ncard = 1 := by
  let g : Set.Ico (0 : ℝ) 1 → EuclideanHalfSpace 1 :=
    Subtype.val ∘ (TauCeti.EuclideanHalfSpace.homeomorphNormalIio 1).symm
  let c := ((TauCeti.EuclideanHalfSpace.isOpen_normalIio 1).isOpenEmbedding_subtypeVal.comp
    (TauCeti.EuclideanHalfSpace.homeomorphNormalIio 1).symm.isOpenEmbedding).toOpenPartialHomeomorph
      g
  let C : ChartedSpace (EuclideanHalfSpace 1) (Set.Ico (0 : ℝ) 1) :=
    { atlas := {c}, chartAt := fun _ ↦ c, mem_chart_source := fun _ ↦ by simp [c],
      chart_mem_atlas := fun _ ↦ Set.mem_singleton c }
  refine ⟨C, ?_⟩
  have hB : @_root_.ModelWithCorners.boundary ℝ _ (EuclideanSpace ℝ (Fin 1)) _ _
      (EuclideanHalfSpace 1) _ (𝓡∂ 1) (Set.Ico (0 : ℝ) 1) _ C =
      {⟨0, left_mem_Ico.2 zero_lt_one⟩} := by
    ext u; have hu_src : u ∈ (@chartAt _ _ _ _ C u).source := by simp [C, c]
    rw [@TauCeti.ModelWithCorners.mem_boundary_euclideanHalfSpace_one_iff _ _ C _ _ hu_src]
    have hval : ((@chartAt _ _ _ _ C u) u).1 0 = u.1 := by
      change (g u).1 0 = u.1; simpa [g] using (TauCeti.EuclideanHalfSpace.coe_homeomorphNormalIio
        (ε := 1) ((TauCeti.EuclideanHalfSpace.homeomorphNormalIio 1).symm u)).symm
    rw [hval, mem_singleton_iff, Subtype.ext_iff]
  rw [hB, Set.ncard_singleton]

/-- Witness for case (d): the standard `ChartedSpace (EuclideanHalfSpace 1)` structure on
`Set.Icc (0 : ℝ) 1` has boundary cardinality `2`. -/
theorem ncard_boundary_Icc_zero_one_eq_two : ((𝓡∂ 1).boundary (Set.Icc (0 : ℝ) 1)).ncard = 2 := by
  rw [boundary_Icc]
  exact Set.ncard_pair (by intro h; have := congrArg Subtype.val h; norm_num at this)

private lemma not_compactSpace_Ico : ¬ CompactSpace (Set.Ico (0 : ℝ) 1) := fun hc ↦ by
  have hcmp : IsCompact (Set.Ico (0 : ℝ) 1) := isCompact_iff_compactSpace.mpr hc
  have h1 : (1 : ℝ) ∈ closure (Set.Ico (0 : ℝ) 1) := by
    rw [mem_closure_iff_nhds]; intro U hU
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.isOpen_iff.mp isOpen_interior 1 (mem_interior_iff_mem_nhds.mpr hU)
    refine ⟨max (1 - δ / 2) (1 / 2), interior_subset (hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_left (1 - δ / 2) (1 / 2)],
        by linarith [max_lt (by linarith : 1 - δ / 2 < 1) (by norm_num : (1 / 2 : ℝ) < 1)]⟩)),
      ⟨by linarith [le_max_right (1 - δ / 2) (1 / 2)], max_lt (by linarith) (by norm_num)⟩⟩
  rw [hcmp.isClosed.closure_eq] at h1; exact lt_irrefl 1 h1.2

private lemma isConnected_compl_singleton_circle (z : Circle) :
    IsConnected ((Set.univ : Set Circle) \ {z}) := by
  let f : Set.Ioo (-Real.pi) Real.pi → Circle := fun t ↦ (-z) * Circle.exp t.1
  have hexp_pi : Circle.exp Real.pi = -1 :=
    Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])
  have hf_range : Set.range f = (Set.univ : Set Circle) \ {z} := by
    ext w; constructor
    · rintro ⟨t, rfl⟩; refine ⟨Set.mem_univ _, fun heq ↦ ?_⟩
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp (mul_left_cancel
        (by simpa [f, hexp_pi] using heq : (-z) * Circle.exp t.1 = (-z) * Circle.exp Real.pi))
      have ht1 := t.2.1; have ht2 := t.2.2
      have hk1 : (-1 : ℤ) < k := by exact_mod_cast (by nlinarith [Real.pi_pos] : (-1 : ℝ) < k)
      have hk2 : k < (0 : ℤ) := by exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < 0)
      omega
    · rintro ⟨-, hwz⟩
      have hne_neg1 : -(w / z) ≠ -1 := fun h ↦ hwz (eq_of_div_eq_one (neg_inj.mp h))
      have hθ_lt : Complex.arg ((-(w / z) : Circle) : ℂ) < Real.pi :=
        lt_of_le_of_ne (Complex.arg_le_pi _) fun hπ ↦ hne_neg1 (by
          have h := Circle.exp_arg (-(w / z)); rw [hπ, hexp_pi] at h; exact h.symm)
      refine ⟨⟨_, Complex.neg_pi_lt_arg _, hθ_lt⟩, ?_⟩
      dsimp only [f]; rw [Circle.exp_arg]; exact Circle.ext (by simp)
  have : ConnectedSpace (Set.Ioo (-Real.pi) Real.pi) :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioo (by linarith [Real.pi_pos]))
  rw [← hf_range]
  exact isConnected_range (continuous_const.mul (Circle.exp.continuous.comp continuous_subtype_val))

private lemma not_isConnected_sdiff_of_real_split (S : Set ℝ) {x a b : S}
    (ha : a.1 < x.1) (hb : x.1 < b.1) : ¬ IsConnected ((Set.univ : Set S) \ {x}) := by
  intro hc
  let A : Set S := {t | t.1 < x.1}; let B : Set S := {t | x.1 < t.1}
  have hsub : (Set.univ : Set S) \ {x} ⊆ A ∪ B := fun _ ⟨_, htx⟩ ↦
    lt_or_gt_of_ne fun h ↦ htx (Subtype.ext h)
  have hdisj : ((Set.univ : Set S) \ {x}) ∩ (A ∩ B) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ ⟨_, htA, htB⟩ ↦ by
      have h1 : _ < x.1 := htA; have h2 : x.1 < _ := htB; exact lt_asymm h1 h2
  rcases isPreconnected_iff_subset_of_disjoint.mp hc.isPreconnected A B
      (isOpen_Iio.preimage continuous_subtype_val) (isOpen_Ioi.preimage continuous_subtype_val)
      hsub hdisj with hL | hR
  · exact lt_asymm (hL ⟨Set.mem_univ _, fun h ↦ lt_irrefl x.1 (congrArg Subtype.val h ▸ hb)⟩ :
      b.1 < x.1) hb
  · exact lt_asymm ha (hR ⟨Set.mem_univ _, fun h ↦ lt_irrefl x.1 (congrArg Subtype.val h ▸ ha)⟩ :
      x.1 < a.1)

/-- All four connected `1`-manifold models (`Circle`, `Set.Icc 0 1`, `Set.Ico 0 1`, and
`Set.Ioo 0 1`) are pairwise non-homeomorphic. -/
theorem pairwise_not_homeomorph_oneManifold_models :
    (¬ Nonempty (Circle ≃ₜ Set.Icc (0 : ℝ) 1)) ∧ (¬ Nonempty (Circle ≃ₜ Set.Ico (0 : ℝ) 1)) ∧
    (¬ Nonempty (Circle ≃ₜ Set.Ioo (0 : ℝ) 1)) ∧
    (¬ Nonempty (Set.Icc (0 : ℝ) 1 ≃ₜ Set.Ico (0 : ℝ) 1)) ∧
    (¬ Nonempty (Set.Icc (0 : ℝ) 1 ≃ₜ Set.Ioo (0 : ℝ) 1)) ∧
    (¬ Nonempty (Set.Ico (0 : ℝ) 1 ≃ₜ Set.Ioo (0 : ℝ) 1)) := by
  have hnc_Ioo : ¬ CompactSpace (Set.Ioo (0 : ℝ) 1) :=
    let ⟨_, _, hnc⟩ := exists_chartedSpace_Ioo_boundary_empty; hnc
  have himg_sdiff : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) (a : A),
      e '' ((Set.univ : Set A) \ {a}) = (Set.univ : Set B) \ {e a} := fun e a ↦ by
    ext y; refine ⟨fun ⟨z, ⟨_, hz⟩, hy⟩ ↦ ⟨Set.mem_univ _, fun h ↦ hz (e.injective (hy ▸ h))⟩,
      fun ⟨_, hy⟩ ↦ ⟨e.symm y, ⟨Set.mem_univ _, fun h ↦ hy (by simpa using congrArg e h)⟩, by simp⟩⟩
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ not_compactSpace_Ico e.compactSpace,
    fun ⟨e⟩ ↦ hnc_Ioo e.compactSpace, fun ⟨e⟩ ↦ not_compactSpace_Ico e.compactSpace,
    fun ⟨e⟩ ↦ hnc_Ioo e.compactSpace, fun ⟨e⟩ ↦ ?_⟩
  · let x₀ : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    have himg : e '' ((Set.univ : Set Circle) \ {e.symm x₀}) =
        (Set.univ : Set (Set.Icc (0 : ℝ) 1)) \ {x₀} := by simpa using himg_sdiff e (e.symm x₀)
    exact not_isConnected_sdiff_of_real_split (Set.Icc (0 : ℝ) 1) (x := x₀)
      (a := ⟨0, le_rfl, zero_le_one⟩) (b := ⟨1, zero_le_one, le_rfl⟩) (by norm_num) (by norm_num)
      (himg ▸ (isConnected_compl_singleton_circle (e.symm x₀)).image e e.continuous.continuousOn)
  · let x₀ : Set.Ico (0 : ℝ) 1 := ⟨0, left_mem_Ico.2 zero_lt_one⟩
    have hc := TopologicalSpace.isConnected_sdiff_singleton_of_homeomorph_Ico
      (Homeomorph.Set.univ (Set.Ico (0 : ℝ) 1)).symm rfl
    change IsConnected ((Set.univ : Set (Set.Ico (0 : ℝ) 1)) \ {x₀}) at hc
    let y := e x₀; have hy1 := y.2.1; have hy2 := y.2.2
    exact not_isConnected_sdiff_of_real_split (Set.Ioo (0 : ℝ) 1) (x := y)
      (a := ⟨y.1 / 2, by linarith, by linarith⟩) (b := ⟨(y.1 + 1) / 2, by linarith, by linarith⟩)
      (by dsimp; linarith) (by dsimp; linarith)
      ((himg_sdiff e x₀) ▸ hc.image e e.continuous.continuousOn)

end WithBoundaryClassification

end PaperLib.ModelWithCorners
