module

public import Mathlib.Topology.MetricSpace.Polish
public import PaperLib.Topology.Algebra.Group.RaikovCompletion
public import PaperLib.Topology.TopologicalGroup.PolishIsometryGroup.Basic

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.Completion
import PaperLib.Topology.TopologicalGroup.BirkhoffKakutaniHaarDiscrete.BirkhoffKakutaniProfinite

/-!
# Raïkov Completeness, Bounded Coset Metrics, and Universe Transfer

This module provides three foundational ingredients for the sufficiency direction of the
Kwiatkowska–Solecki characterization of Polish isometry groups:

1. `PaperLib.TopologicalGroup.isRaikovComplete_of_polishSpace`: every Polish topological group is
   Raïkov-complete (complete in its two-sided uniformity), proved via Baire category inside
   `RaikovCompletion G`.
2. `PaperLib.TopologicalGroup.exists_leftInvariant_bounded_metricSpace_quotient`: for any
   Kwiatkowska–Solecki subgroup $H \le G$ of a Polish group $G$, the coset space $G / H$ admits a
   compatible left-$G$-invariant metric of diameter at most $1 / 10$.
3. `PaperLib.Metric.exists_isometryEquiv_in_universe_of_separableSpace`: every separable metric
   space in universe `u` is isometrically equivalent to a metric space in any prescribed universe
   `v`.

## References

* A. Kwiatkowska and S. Solecki, *Spatial models of Boolean actions and groups of isometries*,
  *Ergodic Theory Dynam. Systems* **31** (2011), no. 2, 405–421,
  DOI `10.1017/S0143385709001138`.
* S. Gao, *Invariant Descriptive Set Theory*, Chapman and Hall/CRC (2008),
  DOI `10.1201/9781584887942`.
* A. S. Kechris, *Classical Descriptive Set Theory*, Springer-Verlag, New York (1995),
  DOI `10.1007/978-1-4612-4190-4`.
-/

public section

open Filter Set Topology Function TopologicalSpace Subgroup
open scoped Uniformity

namespace PaperLib

/-! ### Section 1: Raïkov Completeness of Polish Topological Groups -/

section PolishRaikovComplete

/-- Every completely metrizable subspace embedded densely into a Hausdorff space is $G_\delta$. -/
private theorem isGδ_range_of_isDenseInducing_of_completeSpace
    {X Y : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} (hf : IsDenseInducing f) :
    IsGδ (range f) := by
  let U : ℕ → Set Y := fun n ↦
    {y : Y | ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧
      ∀ a b : X, f a ∈ V → f b ∈ V → dist a b < 1 / ((n : ℝ) + 1)}
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦ by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨V, hVo, hyV, hVdiam⟩
    exact Filter.mem_of_superset (hVo.mem_nhds hyV) fun z hz ↦ ⟨V, hVo, hz, hVdiam⟩
  have hEq : range f = ⋂ n : ℕ, U n := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      rw [mem_iInter]
      intro n
      have hpos : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
      have hball : Metric.ball x (1 / (2 * ((n : ℝ) + 1))) ∈ 𝓝 x :=
        Metric.ball_mem_nhds x hpos
      rw [hf.nhds_eq_comap, Filter.mem_comap] at hball
      obtain ⟨W, hW, hWf⟩ := hball
      obtain ⟨V, hVW, hVo, hyV⟩ := mem_nhds_iff.mp hW
      refine ⟨V, hVo, hyV, fun a b ha hb ↦ ?_⟩
      have ha' : dist a x < 1 / (2 * ((n : ℝ) + 1)) := hWf (hVW ha)
      have hb' : dist b x < 1 / (2 * ((n : ℝ) + 1)) := hWf (hVW hb)
      have htri : dist a b ≤ dist a x + dist b x := dist_triangle_right a b x
      have hsum : 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) := by
        have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hne]
        ring
      linarith
    · intro hy
      rw [mem_iInter] at hy
      let ℱ : Filter X := comap f (𝓝 y)
      have hℱ_ne : ℱ.NeBot := hf.comap_nhds_neBot y
      have hℱ_cauchy : Cauchy ℱ := by
        refine ⟨hℱ_ne, ?_⟩
        rw [Filter.le_def]
        intro s hs
        obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.mp hs
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        obtain ⟨V, hVo, hyV, hVdiam⟩ := hy n
        refine Filter.mem_prod_iff.mpr
          ⟨f ⁻¹' V, Filter.preimage_mem_comap (hVo.mem_nhds hyV),
           f ⁻¹' V, Filter.preimage_mem_comap (hVo.mem_nhds hyV), ?_⟩
        rintro ⟨a, b⟩ ⟨ha, hb⟩
        exact hsub (lt_trans (hVdiam a b ha hb) hn)
      obtain ⟨x, hx⟩ := CompleteSpace.complete hℱ_cauchy
      have hfx : Tendsto f ℱ (𝓝 (f x)) := hf.continuous.continuousAt.tendsto.comp hx
      have hfy : Tendsto f ℱ (𝓝 y) := tendsto_comap
      exact ⟨x, tendsto_nhds_unique hfx hfy⟩
  rw [hEq]
  exact IsGδ.iInter_of_isOpen hU_open

/-- **Raïkov completeness of Polish topological groups**: every Polish topological group is
complete in its two-sided uniformity. -/
theorem TopologicalGroup.isRaikovComplete_of_polishSpace (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] :
    _root_.TopologicalGroup.IsRaikovComplete G := by
  let K := RaikovCompletion G
  have hnhds1_cg : (𝓝 (1 : K)).IsCountablyGenerated := by
    obtain ⟨U, hU⟩ := Filter.exists_antitone_basis (𝓝 (1 : G))
    have hbasisK := hU.toHasBasis.hasBasis_of_isDenseInducing
      (RaikovCompletion.isDenseInducing_coeHom G)
    rw [map_one] at hbasisK
    exact hbasisK.isCountablyGenerated
  have hunif_cg : (𝓤 K).IsCountablyGenerated := by
    have heq : (inferInstance : UniformSpace K) = IsTopologicalGroup.twoSidedUniformSpace K :=
      (RaikovCompletion.twoSidedUniformSpace_eq G).symm
    change (@uniformity K (inferInstance : UniformSpace K)).IsCountablyGenerated
    rw [heq]
    change (comap (fun p : K × K ↦ p.1⁻¹ * p.2) (𝓝 1) ⊓
      comap (fun p : K × K ↦ p.2 * p.1⁻¹) (𝓝 1)).IsCountablyGenerated
    infer_instance
  have hBaire : BaireSpace K := by
    have hcm : IsCompletelyMetrizableSpace K :=
      IsCompletelyMetrizableSpace.of_completeSpace_metrizable
    obtain ⟨mK, hmK_top, hmK_comp⟩ := hcm.complete
    rw [← hmK_top]
    let _ : MetricSpace K := mK
    infer_instance
  have hGδ : IsGδ (range (RaikovCompletion.coeHom G)) := by
    obtain ⟨mC, hmC_top, hmC_comp⟩ :=
      (inferInstance : IsCompletelyMetrizableSpace G).complete
    let _ : MetricSpace G := mC
    have hf_di : @IsDenseInducing G K mC.toUniformSpace.toTopologicalSpace _
        (RaikovCompletion.coeHom G) := by
      rw [hmC_top]
      exact RaikovCompletion.isDenseInducing_coeHom G
    exact isGδ_range_of_isDenseInducing_of_completeSpace hf_di
  have hdense : Dense (range (RaikovCompletion.coeHom G)) := RaikovCompletion.denseRange_coeHom G
  have hsurj : Surjective (RaikovCompletion.coeHom G) := fun x ↦ by
    let S : Set K := range (RaikovCompletion.coeHom G)
    let T : Set K := (fun y : K ↦ x * y) '' S
    have hT_eq : T = (fun y : K ↦ x⁻¹ * y) ⁻¹' S := by
      ext y
      simp only [T, mem_image, mem_preimage]
      exact ⟨fun ⟨z, hz, hy⟩ ↦ by simpa [← hy] using hz,
        fun hy ↦ ⟨x⁻¹ * y, hy, by simp⟩⟩
    have hT_Gδ : IsGδ T := hT_eq ▸ hGδ.preimage (continuous_const_mul x⁻¹)
    have hT_dense : Dense T :=
      hT_eq ▸ hdense.preimage (Homeomorph.mulLeft x⁻¹).isOpenMap
    have hres : S ∩ T ∈ residual K :=
      Filter.inter_mem (residual_of_dense_Gδ hGδ hdense) (residual_of_dense_Gδ hT_Gδ hT_dense)
    obtain ⟨y, ⟨g₁, hg₁⟩, ⟨z, ⟨g₂, hg₂⟩, hyz⟩⟩ := (dense_of_mem_residual hres).nonempty
    refine ⟨g₁ * g₂⁻¹, ?_⟩
    rw [map_mul, map_inv, hg₁, hg₂, ← hyz]
    group
  let _ : UniformSpace G := IsTopologicalGroup.twoSidedUniformSpace G
  refine ⟨?_⟩
  have hcompK : CompleteSpace K := RaikovCompletion.instCompleteSpace
  have hue : IsUniformEmbedding (RaikovCompletion.coeHom G) :=
    RaikovCompletion.isUniformEmbedding_coeHom G
  let e : G ≃ᵤ K := Equiv.ofBijective (RaikovCompletion.coeHom G)
    ⟨RaikovCompletion.coeHom_injective G, hsurj⟩ |>.toUniformEquivOfIsUniformInducing
    hue.isUniformInducing
  exact (UniformEquiv.completeSpace_iff e).mpr hcompK

end PolishRaikovComplete

/-! ### Section 2: Bounded Left-Invariant Metrics on Locally Compact Coset Spaces -/

section CosetMetric

variable {G : Type*} [Group G]

/-- Auxiliary coset metric on `G ⧸ H` induced by a left-invariant metric `mN` on
`N_G(H) ⧸ H`, truncated at `1 / 10` outside `N_G(H)`. -/
private noncomputable def cosetDist {H : Subgroup G}
    (mN : MetricSpace (PaperLib.Subgroup.NormalizerQuotient H)) : G ⧸ H → G ⧸ H → ℝ :=
  let _ := Classical.propDecidable
  Quotient.lift₂
    (fun x y : G ↦
      if h : x⁻¹ * y ∈ normalizer (H : Set G) then
        min (1 / 10 : ℝ) (@dist _ mN.toDist 1 (QuotientGroup.mk ⟨x⁻¹ * y, h⟩))
      else (1 / 10 : ℝ))
    (fun x₁ y₁ x₂ y₂ hx hy ↦ by
      have hxH : x₁⁻¹ * x₂ ∈ H := QuotientGroup.leftRel_apply.mp hx
      have hyH : y₁⁻¹ * y₂ ∈ H := QuotientGroup.leftRel_apply.mp hy
      have hH_le : H ≤ normalizer (H : Set G) := Subgroup.le_normalizer
      have hmul : x₂⁻¹ * y₂ = (x₁⁻¹ * x₂)⁻¹ * (x₁⁻¹ * y₁) * (y₁⁻¹ * y₂) := by group
      have hiff : x₁⁻¹ * y₁ ∈ normalizer (H : Set G) ↔ x₂⁻¹ * y₂ ∈ normalizer (H : Set G) := by
        rw [hmul]
        constructor
        · intro h1
          exact (normalizer (H : Set G)).mul_mem
            ((normalizer (H : Set G)).mul_mem ((normalizer (H : Set G)).inv_mem (hH_le hxH)) h1)
            (hH_le hyH)
        · intro h2
          have h1' : x₁⁻¹ * y₁ = (x₁⁻¹ * x₂) * ((x₁⁻¹ * x₂)⁻¹ * (x₁⁻¹ * y₁) * (y₁⁻¹ * y₂)) *
              (y₁⁻¹ * y₂)⁻¹ := by group
          rw [h1']
          exact (normalizer (H : Set G)).mul_mem
            ((normalizer (H : Set G)).mul_mem (hH_le hxH) h2)
            ((normalizer (H : Set G)).inv_mem (hH_le hyH))
      by_cases h1 : x₁⁻¹ * y₁ ∈ normalizer (H : Set G)
      · have h2 : x₂⁻¹ * y₂ ∈ normalizer (H : Set G) := hiff.mp h1
        rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
        have hqeq : (QuotientGroup.mk ⟨x₁⁻¹ * y₁, h1⟩ :
            PaperLib.Subgroup.NormalizerQuotient H) =
            QuotientGroup.mk ⟨x₂⁻¹ * y₂, h2⟩ := by
          rw [QuotientGroup.eq]
          have hcalc : (x₁⁻¹ * y₁)⁻¹ * (x₂⁻¹ * y₂) =
              ((x₁⁻¹ * y₁)⁻¹ * (x₁⁻¹ * x₂)⁻¹ * (x₁⁻¹ * y₁)) * (y₁⁻¹ * y₂) := by group
          change (x₁⁻¹ * y₁)⁻¹ * (x₂⁻¹ * y₂) ∈ H
          rw [hcalc]
          refine H.mul_mem ?_ hyH
          have hconj := (Subgroup.mem_normalizer_iff.mp
            ((normalizer (H : Set G)).inv_mem h1) (x₁⁻¹ * x₂)⁻¹).mp (H.inv_mem hxH)
          simpa [inv_inv] using hconj
        rw [hqeq]
      · have h2 : x₂⁻¹ * y₂ ∉ normalizer (H : Set G) := mt hiff.mpr h1
        rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)])

private theorem cosetDist_mk {H : Subgroup G}
    (mN : MetricSpace (PaperLib.Subgroup.NormalizerQuotient H)) (x y : G) :
    let _ := Classical.propDecidable
    cosetDist mN (QuotientGroup.mk x : G ⧸ H) (QuotientGroup.mk y : G ⧸ H) =
      if h : x⁻¹ * y ∈ normalizer (H : Set G) then
        min (1 / 10 : ℝ) (@dist _ mN.toDist 1 (QuotientGroup.mk ⟨x⁻¹ * y, h⟩))
      else (1 / 10 : ℝ) := rfl

/-- Given a Kwiatkowska–Solecki subgroup `H` of a Polish topological group `G`, there exists a
compatible left-`G`-invariant metric on `G ⧸ H` of diameter at most `1 / 10`. -/
theorem TopologicalGroup.exists_leftInvariant_bounded_metricSpace_quotient
    [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] {H : Subgroup G}
    (hH : PaperLib.TopologicalGroup.IsKwiatkowskaSoleckiSubgroup H) :
    ∃ m : MetricSpace (G ⧸ H),
      m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (G ⧸ H)) ∧
      (∀ g : G, ∀ x y : G ⧸ H, @dist _ m.toDist (g • x) (g • y) = @dist _ m.toDist x y) ∧
      (∀ x y : G ⧸ H, @dist _ m.toDist x y ≤ 1 / 10) := by
  classical
  have _ : PolishSpace (PaperLib.Subgroup.NormalizerQuotient H) :=
    hH.polishSpace_normalizerQuotient
  have _ : T2Space (PaperLib.Subgroup.NormalizerQuotient H) :=
    PaperLib.Subgroup.NormalizerQuotient.t2Space hH.isClosed
  obtain ⟨mN, -, hmN_top, hmN_inv⟩ :=
    PaperLib.Topology.TopologicalGroup.birkhoffKakutani_firstCountable_leftInvariantMetric_of_t2
      (PaperLib.Subgroup.NormalizerQuotient H)
  let d := cosetDist mN
  have hd_mk : ∀ a b : G, d (QuotientGroup.mk a) (QuotientGroup.mk b) =
      if h : a⁻¹ * b ∈ normalizer (H : Set G) then
        min (1 / 10 : ℝ) (@dist _ mN.toDist 1 (QuotientGroup.mk ⟨a⁻¹ * b, h⟩))
      else (1 / 10 : ℝ) := fun a b ↦ cosetDist_mk mN a b
  have hd_le : ∀ x y : G ⧸ H, d x y ≤ 1 / 10 := fun x y ↦ by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    rw [hd_mk]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hd_nonneg : ∀ x y : G ⧸ H, 0 ≤ d x y := fun x y ↦ by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    rw [hd_mk]
    split_ifs
    · exact le_min (by norm_num) (@dist_nonneg _ mN.toPseudoMetricSpace _ _)
    · norm_num
  have hd_self : ∀ x : G ⧸ H, d x x = 0 := fun x ↦ by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    rw [hd_mk]
    have h1 : a⁻¹ * a ∈ normalizer (H : Set G) := by simp
    rw [dite_eq_left_of_eq_true (eq_true h1)]
    have hmk : (QuotientGroup.mk ⟨a⁻¹ * a, h1⟩ :
        PaperLib.Subgroup.NormalizerQuotient H) = 1 := by
      rw [QuotientGroup.eq_one_iff]
      change a⁻¹ * a ∈ H
      simp
    rw [hmk, @dist_self _ mN.toPseudoMetricSpace]
    norm_num
  have hd_comm : ∀ x y : G ⧸ H, d x y = d y x := fun x y ↦ by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    rw [hd_mk, hd_mk]
    have hiff : a⁻¹ * b ∈ normalizer (H : Set G) ↔ b⁻¹ * a ∈ normalizer (H : Set G) := by
      have : (a⁻¹ * b)⁻¹ = b⁻¹ * a := by group
      rw [← this]
      exact (normalizer (H : Set G)).inv_mem_iff.symm
    by_cases h1 : a⁻¹ * b ∈ normalizer (H : Set G)
    · have h2 : b⁻¹ * a ∈ normalizer (H : Set G) := hiff.mp h1
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
      let q : PaperLib.Subgroup.NormalizerQuotient H := QuotientGroup.mk ⟨a⁻¹ * b, h1⟩
      have hqinv : (QuotientGroup.mk ⟨b⁻¹ * a, h2⟩ :
          PaperLib.Subgroup.NormalizerQuotient H) = q⁻¹ := by
        change (QuotientGroup.mk (⟨b⁻¹ * a, h2⟩ : normalizer (H : Set G)) :
          PaperLib.Subgroup.NormalizerQuotient H) =
          QuotientGroup.mk ((⟨a⁻¹ * b, h1⟩ : normalizer (H : Set G))⁻¹)
        congr 1; ext; simp only [Subgroup.coe_inv]; group
      rw [hqinv]
      have hdist : @dist _ mN.toDist 1 q⁻¹ = @dist _ mN.toDist 1 q := by
        have := hmN_inv 1 q⁻¹ q
        rw [mul_one, mul_inv_cancel, @dist_comm _ mN.toPseudoMetricSpace] at this
        exact this.symm
      rw [hdist]
    · have h2 : b⁻¹ * a ∉ normalizer (H : Set G) := mt hiff.mpr h1
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
  have hd_tri : ∀ x y z : G ⧸ H, d x z ≤ d x y + d y z := fun x y z ↦ by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective z
    rw [hd_mk, hd_mk, hd_mk]
    by_cases hab : a⁻¹ * b ∈ normalizer (H : Set G)
    · by_cases hbc : b⁻¹ * c ∈ normalizer (H : Set G)
      · have hac : a⁻¹ * c ∈ normalizer (H : Set G) := by
          have heq : a⁻¹ * c = (a⁻¹ * b) * (b⁻¹ * c) := by group
          rw [heq]
          exact (normalizer (H : Set G)).mul_mem hab hbc
        rw [dite_eq_left_of_eq_true (eq_true hab), dite_eq_left_of_eq_true (eq_true hbc),
          dite_eq_left_of_eq_true (eq_true hac)]
        let qa : PaperLib.Subgroup.NormalizerQuotient H := QuotientGroup.mk ⟨a⁻¹ * b, hab⟩
        let qb : PaperLib.Subgroup.NormalizerQuotient H := QuotientGroup.mk ⟨b⁻¹ * c, hbc⟩
        have hmul : (QuotientGroup.mk ⟨a⁻¹ * c, hac⟩ :
            PaperLib.Subgroup.NormalizerQuotient H) = qa * qb := by
          change (QuotientGroup.mk (⟨a⁻¹ * c, hac⟩ : normalizer (H : Set G)) :
            PaperLib.Subgroup.NormalizerQuotient H) =
            QuotientGroup.mk ((⟨a⁻¹ * b, hab⟩ : normalizer (H : Set G)) *
              (⟨b⁻¹ * c, hbc⟩ : normalizer (H : Set G)))
          congr 1; ext; simp only [Subgroup.coe_mul]; group
        rw [hmul]
        have htriN : @dist _ mN.toDist 1 (qa * qb) ≤
            @dist _ mN.toDist 1 qa + @dist _ mN.toDist 1 qb := by
          calc @dist _ mN.toDist 1 (qa * qb)
              ≤ @dist _ mN.toDist 1 qa + @dist _ mN.toDist qa (qa * qb) :=
                @dist_triangle _ mN.toPseudoMetricSpace _ _ _
            _ = @dist _ mN.toDist 1 qa + @dist _ mN.toDist 1 qb := by
                have := hmN_inv 1 qb qa
                rw [mul_one] at this
                rw [this]
        have hda := @dist_nonneg _ mN.toPseudoMetricSpace 1 qa
        have hdb := @dist_nonneg _ mN.toPseudoMetricSpace 1 qb
        rcases le_total (1 / 10 : ℝ) (@dist _ mN.toDist 1 qa) with ha1 | ha2
        · rw [min_eq_left ha1]
          exact le_trans (min_le_left _ _) (le_add_of_nonneg_right (le_min (by norm_num) hdb))
        · rcases le_total (1 / 10 : ℝ) (@dist _ mN.toDist 1 qb) with hb1 | hb2
          · rw [min_eq_left hb1]
            exact le_trans (min_le_left _ _) (le_add_of_nonneg_left (le_min (by norm_num) hda))
          · rw [min_eq_right ha2, min_eq_right hb2]
            exact le_trans (min_le_right _ _) htriN
      · rw [dite_eq_right_of_eq_false (eq_false hbc), dite_eq_left_of_eq_true (eq_true hab)]
        exact le_trans (by split_ifs <;> [exact min_le_left _ _; exact le_rfl])
          (le_add_of_nonneg_left
            (le_min (by norm_num) (@dist_nonneg _ mN.toPseudoMetricSpace _ _)))
    · rw [dite_eq_right_of_eq_false (eq_false hab)]
      exact le_trans (by split_ifs <;> [exact min_le_left _ _; exact le_rfl])
        (le_add_of_nonneg_right (by
          split_ifs
          · exact le_min (by norm_num) (@dist_nonneg _ mN.toPseudoMetricSpace _ _)
          · norm_num))
  have hd_eq : ∀ x y : G ⧸ H, d x y = 0 → x = y := fun x y hxy ↦ by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    rw [hd_mk] at hxy
    by_cases hN : a⁻¹ * b ∈ normalizer (H : Set G)
    · rw [dite_eq_left_of_eq_true (eq_true hN)] at hxy
      have h0 : @dist _ mN.toDist 1 (QuotientGroup.mk ⟨a⁻¹ * b, hN⟩) = 0 := by
        rcases min_cases (1 / 10 : ℝ) (@dist _ mN.toDist 1 (QuotientGroup.mk ⟨a⁻¹ * b, hN⟩))
          with ⟨h1, _⟩ | ⟨h2, _⟩
        · linarith
        · linarith
      have hq1 : (QuotientGroup.mk ⟨a⁻¹ * b, hN⟩ :
          PaperLib.Subgroup.NormalizerQuotient H) = 1 :=
        (@eq_of_dist_eq_zero _ mN _ _ h0).symm
      rw [QuotientGroup.eq_one_iff] at hq1
      exact QuotientGroup.eq.mpr hq1
    · rw [dite_eq_right_of_eq_false (eq_false hN)] at hxy
      norm_num at hxy
  have hd_smul : ∀ g : G, ∀ x y : G ⧸ H, d (g • x) (g • y) = d x y := fun g x y ↦ by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    change d (QuotientGroup.mk (g * a)) (QuotientGroup.mk (g * b)) =
      d (QuotientGroup.mk a) (QuotientGroup.mk b)
    rw [hd_mk, hd_mk]
    have heq : (g * a)⁻¹ * (g * b) = a⁻¹ * b := by group
    simp only [heq]
  have hoe : IsOpenEmbedding (PaperLib.Subgroup.NormalizerQuotient.toQuotient H) :=
    PaperLib.Subgroup.NormalizerQuotient.isOpenEmbedding_toQuotient hH.isOpen_normalizer
  have hball_one : ∀ ε : ℝ, 0 < ε → ε < 1 / 10 →
      {y : G ⧸ H | d y (QuotientGroup.mk (1 : G)) < ε} =
        PaperLib.Subgroup.NormalizerQuotient.toQuotient H ''
          @Metric.ball _ mN.toPseudoMetricSpace 1 ε := fun ε hε hε10 ↦ by
    ext y
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    simp only [mem_ofPred_eq, mem_image, Metric.mem_ball]
    rw [hd_comm, hd_mk]
    simp only [inv_one, one_mul]
    constructor
    · intro hb
      by_cases hN : b ∈ normalizer (H : Set G)
      · rw [dite_eq_left_of_eq_true (eq_true hN)] at hb
        refine ⟨QuotientGroup.mk ⟨b, hN⟩, ?_,
          PaperLib.Subgroup.NormalizerQuotient.toQuotient_mk H ⟨b, hN⟩⟩
        rw [@dist_comm _ mN.toPseudoMetricSpace]
        rcases min_cases (1 / 10 : ℝ) (@dist _ mN.toDist 1 (QuotientGroup.mk ⟨b, hN⟩))
          with ⟨h1, _⟩ | ⟨h2, _⟩
        · linarith
        · linarith
      · rw [dite_eq_right_of_eq_false (eq_false hN)] at hb
        linarith
    · rintro ⟨q, hq, hqy⟩
      obtain ⟨⟨n, hn⟩, rfl⟩ := QuotientGroup.mk_surjective q
      rw [PaperLib.Subgroup.NormalizerQuotient.toQuotient_mk] at hqy
      have hnb : n⁻¹ * b ∈ H := QuotientGroup.eq.mp hqy
      have hbN : b ∈ normalizer (H : Set G) := by
        have : b = n * (n⁻¹ * b) := by group
        rw [this]
        exact (normalizer (H : Set G)).mul_mem hn (Subgroup.le_normalizer hnb)
      rw [dite_eq_left_of_eq_true (eq_true hbN)]
      have hqeq : (QuotientGroup.mk ⟨b, hbN⟩ : PaperLib.Subgroup.NormalizerQuotient H) =
          QuotientGroup.mk ⟨n, hn⟩ := by
        rw [QuotientGroup.eq]
        change b⁻¹ * n ∈ H
        have : b⁻¹ * n = (n⁻¹ * b)⁻¹ := by group
        rw [this]
        exact H.inv_mem hnb
      rw [hqeq]
      refine lt_of_le_of_lt (min_le_right _ _) ?_
      rw [@dist_comm _ mN.toPseudoMetricSpace]
      exact hq
  let m : MetricSpace (G ⧸ H) :=
    MetricSpace.ofDistTopology d hd_self hd_comm hd_tri
      (fun s ↦ by
        rw [isOpen_iff_mem_nhds]
        constructor
        · intro hs x hx
          obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
          have hgs_nhds : s ∈ 𝓝 (g • QuotientGroup.mk (1 : G)) := by
            simpa [QuotientGroup.mk_one] using hs (QuotientGroup.mk g) hx
          have hpre_nhds : (fun y : G ⧸ H ↦ g • y) ⁻¹' s ∈ 𝓝 (QuotientGroup.mk (1 : G)) :=
            (continuous_const_smul g).continuousAt.preimage_mem_nhds hgs_nhds
          have hN_nhds : PaperLib.Subgroup.NormalizerQuotient.toQuotient H ⁻¹'
              ((fun y : G ⧸ H ↦ g • y) ⁻¹' s) ∈
              @nhds _ mN.toUniformSpace.toTopologicalSpace 1 := by
            rw [hmN_top]
            exact hoe.continuous.continuousAt.preimage_mem_nhds (by simpa using hpre_nhds)
          obtain ⟨δ, hδ, hδball⟩ :=
            (@Metric.mem_nhds_iff _ mN.toPseudoMetricSpace 1 _).mp hN_nhds
          let ε := min (δ / 2) (1 / 20)
          have hε : 0 < ε := lt_min (half_pos hδ) (by norm_num)
          have hε10 : ε < 1 / 10 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
          refine ⟨ε, hε, fun y hy ↦ ?_⟩
          have hy' : d (g⁻¹ • y) (QuotientGroup.mk (1 : G)) < ε := by
            have h1 := hd_smul g⁻¹ y (QuotientGroup.mk g)
            have hgg : g⁻¹ • (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk (1 : G) := by
              change QuotientGroup.mk (g⁻¹ * g) = QuotientGroup.mk (1 : G)
              simp
            rw [hgg] at h1
            rw [h1, hd_comm]
            exact hy
          have hmem_img : g⁻¹ • y ∈ PaperLib.Subgroup.NormalizerQuotient.toQuotient H ''
              @Metric.ball _ mN.toPseudoMetricSpace 1 ε := by
            rw [← hball_one ε hε hε10]
            exact hy'
          obtain ⟨q, hq, hqy⟩ := hmem_img
          have hqδ : q ∈ @Metric.ball _ mN.toPseudoMetricSpace 1 δ :=
            lt_trans hq (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
          have hgs : g • PaperLib.Subgroup.NormalizerQuotient.toQuotient H q ∈ s := hδball hqδ
          rwa [hqy, smul_inv_smul] at hgs
        · intro h x hx
          obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
          obtain ⟨δ, hδ, hδball⟩ := h (QuotientGroup.mk g) hx
          let ε := min (δ / 2) (1 / 20)
          have hε : 0 < ε := lt_min (half_pos hδ) (by norm_num)
          have hε10 : ε < 1 / 10 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
          have hopenN : IsOpen (@Metric.ball _ mN.toPseudoMetricSpace 1 ε) := by
            rw [← hmN_top]
            exact @Metric.isOpen_ball _ mN.toPseudoMetricSpace 1 ε
          have hopen1 : IsOpen {y : G ⧸ H | d y (QuotientGroup.mk (1 : G)) < ε} := by
            rw [hball_one ε hε hε10]
            exact hoe.isOpenMap _ hopenN
          have hopenG : IsOpen ((fun y : G ⧸ H ↦ g⁻¹ • y) ⁻¹'
              {y : G ⧸ H | d y (QuotientGroup.mk (1 : G)) < ε}) :=
            hopen1.preimage (continuous_const_smul g⁻¹)
          have hg_mem : QuotientGroup.mk g ∈ (fun y : G ⧸ H ↦ g⁻¹ • y) ⁻¹'
              {y : G ⧸ H | d y (QuotientGroup.mk (1 : G)) < ε} := by
            change d (g⁻¹ • QuotientGroup.mk g) (QuotientGroup.mk (1 : G)) < ε
            have hgg : g⁻¹ • (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk (1 : G) := by
              change QuotientGroup.mk (g⁻¹ * g) = QuotientGroup.mk (1 : G)
              simp
            rw [hgg, hd_self]
            exact hε
          refine Filter.mem_of_superset (hopenG.mem_nhds hg_mem) fun y hy ↦ hδball y ?_
          have h1 : d (QuotientGroup.mk g) y = d (g⁻¹ • y) (QuotientGroup.mk (1 : G)) := by
            rw [hd_comm]
            have := hd_smul g⁻¹ y (QuotientGroup.mk g)
            have hgg : g⁻¹ • (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk (1 : G) := by
              change QuotientGroup.mk (g⁻¹ * g) = QuotientGroup.mk (1 : G)
              simp
            rw [hgg] at this
            exact this.symm
          rw [h1]
          exact lt_trans hy (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)))
      hd_eq
  exact ⟨m, rfl, hd_smul, hd_le⟩

end CosetMetric

/-! ### Section 3: Cross-Universe Isometric Transfer for Separable Metric Spaces -/

section UniverseTransfer

/-- Every separable metric space `M : Type u` is `Small.{0}` via the Kuratowski distance map
into `ℕ → ℝ`. -/
private theorem small_of_separableSpace_metricSpace.{u} (M : Type u) [MetricSpace M]
    [SeparableSpace M] : Small.{0} M := by
  by_cases hne : Nonempty M
  · let seq := TopologicalSpace.denseSeq M
    let f : M → (ℕ → ℝ) := fun x n ↦ dist x (seq n)
    have hfinj : Injective f := fun x y hxy ↦ by
      by_contra hne_xy
      have hpos : 0 < dist x y / 2 := half_pos (dist_pos.mpr hne_xy)
      obtain ⟨z, hzB, ⟨n, rfl⟩⟩ :=
        Metric.dense_iff.mp (TopologicalSpace.denseRange_denseSeq M) x (dist x y / 2) hpos
      have heq : dist x (seq n) = dist y (seq n) := congrFun hxy n
      have htri : dist x y ≤ dist x (seq n) + dist (seq n) y := dist_triangle x (seq n) y
      rw [dist_comm (seq n) y, ← heq] at htri
      rw [Metric.mem_ball, dist_comm] at hzB
      linarith
    exact small_of_injective hfinj
  · rw [not_nonempty_iff] at hne
    exact small_of_injective (f := fun x : M ↦ (False.elim (IsEmpty.false x) : PEmpty.{1}))
      fun x _ ↦ False.elim (IsEmpty.false x)

/-- Every separable metric space `M : Type u` is isometrically equivalent to a metric space in any
prescribed universe `v`. -/
theorem Metric.exists_isometryEquiv_in_universe_of_separableSpace.{u, v} (M : Type u)
    [MetricSpace M] [SeparableSpace M] :
    ∃ (N : Type v) (_ : MetricSpace N), Nonempty (M ≃ᵢ N) := by
  have _ : Small.{0} M := small_of_separableSpace_metricSpace M
  let N : Type v := ULift.{v, 0} (Shrink.{0, u} M)
  let e : N ≃ M := (Equiv.ulift).trans (equivShrink M).symm
  let mN : MetricSpace N := MetricSpace.induced e e.injective inferInstance
  let ie : M ≃ᵢ N :=
    { toEquiv := e.symm
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        change dist (e (e.symm x)) (e (e.symm y)) = dist x y
        simp }
  exact ⟨N, mN, ⟨ie⟩⟩

end UniverseTransfer

end PaperLib
