module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SphericalNeighborhood.Basic

import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Neighborhood

/-!
# Homotopy Equivalence Between Metric and Combinatorial Spheres

Constructs an explicit homotopy equivalence (`ContinuousMap.HomotopyEquiv`)
`K.metricSphere σ ≃ₕ (K.combSphere σ).Realization` for any flag-no-square abstract simplicial
complex `K` on a finite vertex type `ι` and any face `σ ∈ K`, via radial projection and
barycentric-subdivision slicing.

## Main declarations

- `AbstractSimplicialComplex.metricSphereHomotopyEquivCombSphere`:
  homotopy equivalence between the metric `1/2`-sphere `S(σ, K)` and the geometric realization
  `|Ŝ(σ, K)|` of the combinatorial `1`-sphere under `IsFlagNoSquare` and `[Finite ι]`.
-/

public section
noncomputable section

open Set Topology TauCeti TauCeti.SetLike
open scoped BigOperators

namespace AbstractSimplicialComplex
section MetricToCombSphere

private lemma continuous_to_preRealization_iff {ι X : Type*} [Finite ι] [TopologicalSpace X]
    {P : PreAbstractSimplicialComplex ι} {f : X → P.Realization} :
    Continuous f ↔ ∀ v : ι, Continuous (fun x ↦ (f x).1.1 v) := by
  let : Fintype ι := Fintype.ofFinite ι
  have h := (⊤ : AbstractSimplicialComplex ι).isClosedEmbedding_realization_coe (Set.toFinite _)
  rw [continuous_induced_rng, h.isEmbedding.continuous_iff, continuous_pi_iff]; rfl

private lemma continuous_to_metricSphere_iff {ι X : Type*} [Finite ι] [TopologicalSpace X]
    {K : AbstractSimplicialComplex ι} {σ : Finset ι} {f : X → K.metricSphere σ} :
    Continuous f ↔ ∀ v : ι, Continuous (fun x ↦ (f x).1.1.1 v) :=
  ⟨fun h v ↦ (continuous_to_preRealization_iff (P := K.combBall σ)).mp
    (continuous_subtype_val.comp h) v,
   fun h ↦ Continuous.subtype_mk
    ((continuous_to_preRealization_iff (P := K.combBall σ)).mpr h) _⟩

private lemma support_nonempty_of_sum_one {ι : Type*} [Fintype ι] (g : ι → ℝ)
    (hsum : ∑ v : ι, g v = 1) :
    (Finsupp.ofSupportFinite g (Set.toFinite _)).support.Nonempty := by
  by_contra h
  have h0 : ∀ v, g v = 0 := fun v ↦ by_contra fun hv ↦
    Finset.notMem_empty v (Finset.not_nonempty_iff_eq_empty.mp h ▸ Finsupp.mem_support_iff.mpr hv)
  simp [h0] at hsum

private lemma mem_realization_top_of_nonneg_sum_one {ι : Type*}
    (y : ι →₀ ℝ) (hnn : ∀ v, 0 ≤ y v) (hsum : ∑ v ∈ y.support, y v = 1) :
    y ∈ (standardGeometricComplex (⊤ : AbstractSimplicialComplex ι)).space := by
  classical
  have hne : y.support.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  refine mem_realization_iff.mpr
    ⟨y.support, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr hne, ?_⟩
  have hy_eq : ∑ v ∈ y.support, y v • Finsupp.single v (1 : ℝ) = y := by
    ext u; rw [Finset.sum_apply']
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq']
    split_ifs with hu <;> [rfl; exact (Finsupp.notMem_support_iff.mp hu).symm]
  convert (convex_convexHull ℝ _).sum_mem (fun v _ ↦ hnn v) hsum fun v hv ↦
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, hv, rfl⟩)) using 1
  exact hy_eq.symm

private lemma sum_twice_compl_σ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {σ : Finset ι} (x : K.metricSphere σ) :
    ∑ v : ι, (if v ∈ σ then (0 : ℝ) else 2 * x.1.1.1 v) = 1 := by
  calc ∑ v : ι, (if v ∈ σ then (0 : ℝ) else 2 * x.1.1.1 v)
      = ∑ v : ι, (2 * x.1.1.1 v - if v ∈ σ then 2 * x.1.1.1 v else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    _ = 2 * (∑ v : ι, x.1.1.1 v) - 2 * (∑ v ∈ σ, x.1.1.1 v) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
            ← Finset.mul_sum]
    _ = 1 := by
          rw [← Finsupp.sum_of_support_subset x.1.1.1 (Finset.subset_univ _) (fun _ r ↦ r)
            (fun _ _ ↦ rfl), Realization.sum_eq_one _ x.1.1, metricSphere_sum_eq x]; norm_num

private lemma sum_telescope_monotone_weight {κ : Type*} (S : Finset κ) (deg : κ → ℕ)
    (hinj : Set.InjOn deg S) (w : κ → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x) (g : ℝ → ℝ) :
    let p := fun x ↦ ∑ y ∈ S, if deg y < deg x then w y else 0
    ∑ x ∈ S, (g (p x + w x) - g (p x)) = g (∑ x ∈ S, w x) - g 0 := by
  classical
  intro p
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    · obtain ⟨m, hmS, hmmax⟩ := Finset.exists_max_image S deg hSne; let S' := S.erase m
      have hp_eq : ∀ x ∈ S', (∑ y ∈ S, if deg y < deg x then w y else 0) =
          ∑ y ∈ S', if deg y < deg x then w y else 0 := fun x hx ↦ by
        rw [← Finset.add_sum_erase S _ hmS]
        simp [not_lt.mpr (hmmax x (Finset.mem_of_mem_erase hx)), S']
      have hpm : (∑ y ∈ S, if deg y < deg m then w y else 0) = ∑ y ∈ S', w y := by
        rw [← Finset.add_sum_erase S _ hmS]; simp only [lt_irrefl, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hyS := Finset.mem_of_mem_erase hy
        simp [lt_of_le_of_ne (hmmax y hyS) (fun h ↦ (Finset.mem_erase.mp hy).1 (hinj hyS hmS h))]
      have ihS' := ih S'.card (hcard ▸ Finset.card_erase_lt_of_mem hmS) S'
        (hinj.mono (Finset.erase_subset m S)) (fun x hx ↦ hw x (Finset.mem_of_mem_erase hx)) rfl
      rw [← Finset.add_sum_erase S _ hmS]
      have hrest : (∑ x ∈ S', (g (p x + w x) - g (p x))) = g (∑ x ∈ S', w x) - g 0 :=
        Eq.trans (Finset.sum_congr rfl fun x hx ↦ by dsimp only [p]; rw [hp_eq x hx]) ihS'
      dsimp only [p]; rw [hrest, hpm, ← Finset.add_sum_erase S w hmS, add_comm (w m)]; ring

private def linComb {ι : Type*} (t : ℝ) (a b : ι → ℝ) (v : ι) : ℝ :=
  (1 - t) * a v + t * b v

private lemma linComb_nonneg {ι : Type*} {t : unitInterval} {a b : ι → ℝ}
    (ha : ∀ v, 0 ≤ a v) (hb : ∀ v, 0 ≤ b v) (v : ι) : 0 ≤ linComb t a b v :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (ha v)) (mul_nonneg t.2.1 (hb v))

private lemma sum_linComb {ι : Type*} (s : Finset ι) (t : ℝ) (a b : ι → ℝ) :
    ∑ v ∈ s, linComb t a b v = (1 - t) * (∑ v ∈ s, a v) + t * (∑ v ∈ s, b v) := by
  simp only [linComb, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma continuous_linComb {ι X : Type*} [TopologicalSpace X] {a b : X → ι → ℝ}
    (ha : ∀ v, Continuous (fun x ↦ a x v))
    (hb : ∀ v, Continuous (fun x ↦ b x v)) (v : ι) :
    Continuous (fun p : unitInterval × X ↦ linComb p.1 (a p.2) (b p.2) v) :=
  (((continuous_const.sub continuous_subtype_val).comp continuous_fst).mul
    ((ha v).comp continuous_snd)).add
    ((continuous_subtype_val.comp continuous_fst).mul ((hb v).comp continuous_snd))

private def combSphereProj {ι : Type*} [Finite ι] (K : AbstractSimplicialComplex ι)
    (σ : Finset ι) : C(K.metricSphere σ, (K.combSphere σ).Realization) where
  toFun x := by
    classical
    let F := Finsupp.ofSupportFinite (fun v ↦ if v ∈ σ then (0 : ℝ) else 2 * x.1.1.1 v)
      (Set.toFinite _)
    have hnn : ∀ v, 0 ≤ F v := fun v ↦ by
      dsimp [F]; split_ifs
      exacts [le_rfl, mul_nonneg (by norm_num) (Realization.nonneg _ x.1.1 v)]
    have hsub : F.support ⊆ x.1.1.1.support \ σ := fun v hv ↦ by
      rw [Finsupp.mem_support_iff] at hv; dsimp [F] at hv; split_ifs at hv with hσ
      · exact (hv rfl).elim
      · exact Finset.mem_sdiff.mpr
          ⟨Finsupp.mem_support_iff.mpr fun h0 ↦ hv (by simp [h0]), hσ⟩
    let : Fintype ι := Fintype.ofFinite ι
    have hsum : ∑ v ∈ F.support, F v = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ _) fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv]
      exact sum_twice_compl_σ x
    have hne : F.support.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum
      exact zero_ne_one hsum
    exact ⟨⟨F, mem_realization_top_of_nonneg_sum_one F hnn hsum⟩,
      ((K.combSphere σ).isRelLowerSet_faces
        (sdiff_mem_combSphere_of_mem_combBall x.1.2 (hne.mono hsub))).2 hsub hne⟩
  continuous_toFun := by
    classical
    rw [continuous_to_preRealization_iff]; intro v
    change Continuous (fun x : K.metricSphere σ ↦ if v ∈ σ then (0 : ℝ) else 2 * x.1.1.1 v)
    split_ifs
    · exact continuous_const
    · exact continuous_const.mul (((continuous_apply v).comp (continuous_realization_coe _)).comp
        (continuous_subtype_val.comp continuous_subtype_val))

private abbrev CombSub {ι : Type*} (K : AbstractSimplicialComplex ι) (σ : Finset ι) :=
  K.restrict (K.combSphereVertices σ)

private abbrev CombSD {ι : Type*} (K : AbstractSimplicialComplex ι) (σ : Finset ι) :=
  AbstractSimplicialComplex.Realization
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      (CombSub K σ).toPreAbstractSimplicialComplex)

private def sdHomeo {ι : Type*} (K : AbstractSimplicialComplex ι) (σ : Finset ι) :
    CombSD K σ ≃ₜ (K.combSphere σ).Realization := by
  classical
  have hmap : (CombSub K σ).toPreAbstractSimplicialComplex.map
      (⟨Subtype.val, Subtype.val_injective⟩ : K.combSphereVertices σ ↪ ι) = K.combSphere σ :=
    SetLike.ext fun τ ↦ by
      change τ ∈ (CombSub K σ).toPreAbstractSimplicialComplex.map (Subtype.val : _ → ι) ↔ _
      rw [mem_map_restrict_iff, mem_combSphere_iff]
      exact ⟨fun ⟨hτ, h⟩ ↦ ⟨hτ, fun _ hv ↦ mem_combSphereVertices_iff.mp (h hv)⟩,
        fun ⟨hτ, h⟩ ↦ ⟨hτ, fun v hv ↦ mem_combSphereVertices_iff.mpr (h v hv)⟩⟩
  exact (barycentricSubdivisionRealizationHomeomorph (CombSub K σ)).trans
    ((CombSub K σ).toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
      ⟨Subtype.val, Subtype.val_injective⟩ hmap rfl (PreAbstractSimplicialComplex.le_top _))

private lemma sdHomeo_apply {ι : Type*} (K : AbstractSimplicialComplex ι) (σ : Finset ι)
    (y : CombSD K σ) {v : ι} (hv : v ∈ K.combSphereVertices σ) :
    (sdHomeo K σ y).1.1 v =
      (barycentricSubdivisionRealizationMap (CombSub K σ) y).1 ⟨v, hv⟩ := by
  simp only [sdHomeo, Homeomorph.trans_apply,
    PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val,
    barycentricSubdivisionRealizationHomeomorph_apply]
  exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ ⟨v, hv⟩

private def sPrev {ι : Type*} {K : AbstractSimplicialComplex ι} {σ : Finset ι}
    [Fintype (SetLike.Face (CombSub K σ))] (y : CombSD K σ) (τ : SetLike.Face (CombSub K σ)) :
    ℝ := ∑ τ' : SetLike.Face (CombSub K σ), if τ'.1.card < τ.1.card then y.1 τ' else 0

private def sliceWt {ι : Type*} {K : AbstractSimplicialComplex ι} {σ : Finset ι}
    [Fintype (SetLike.Face (CombSub K σ))] (g : ℝ → ℝ) (y : CombSD K σ)
    (τ : SetLike.Face (CombSub K σ)) : ℝ := 2 * (g (sPrev y τ + y.1 τ) - g (sPrev y τ))

private lemma continuous_sliceWt {ι : Type*} {K : AbstractSimplicialComplex ι}
    {σ : Finset ι} [Fintype (SetLike.Face (CombSub K σ))] {g : ℝ → ℝ} (hg : Continuous g)
    (τ : SetLike.Face (CombSub K σ)) : Continuous (fun y : CombSD K σ ↦ sliceWt g y τ) := by
  have hs : Continuous (fun y : CombSD K σ ↦ sPrev y τ) :=
    continuous_finsetSum _ fun τ' _ ↦ by
      by_cases hlt : τ'.1.card < τ.1.card <;> simp only [hlt, ↓reduceIte]
      exacts [(continuous_apply τ').comp (continuous_realization_coe _), continuous_const]
  exact continuous_const.mul ((hg.comp (hs.add
    ((continuous_apply τ).comp (continuous_realization_coe _)))).sub (hg.comp hs))

private lemma sliceWt_nonneg {ι : Type*} {K : AbstractSimplicialComplex ι} {σ : Finset ι}
    [Fintype (SetLike.Face (CombSub K σ))] {g : ℝ → ℝ} (hg : Monotone g) (y : CombSD K σ)
    (τ : SetLike.Face (CombSub K σ)) : 0 ≤ sliceWt g y τ := by
  have hm := hg (le_add_of_nonneg_right (a := sPrev y τ) (Realization.nonneg _ y τ))
  dsimp [sliceWt]; linarith

private lemma sum_sliceWt_eq_one {ι : Type*} {K : AbstractSimplicialComplex ι} {σ : Finset ι}
    [Fintype (SetLike.Face (CombSub K σ))] {g : ℝ → ℝ} (hg : g 1 - g 0 = 1 / 2)
    (y : CombSD K σ) : ∑ τ : SetLike.Face (CombSub K σ), sliceWt g y τ = 1 := by
  classical
  have hsub : (∑ τ : SetLike.Face (CombSub K σ), sliceWt g y τ) =
      ∑ τ ∈ y.1.support, sliceWt g y τ := (Finset.sum_subset (Finset.subset_univ _) fun _ _ hτ ↦
        by simp [sliceWt, Finsupp.notMem_support_iff.mp hτ]).symm
  have hinj : Set.InjOn (fun τ : SetLike.Face (CombSub K σ) ↦ τ.1.card) y.1.support := by
    intro τ₁ hτ₁ τ₂ hτ₂ hc
    have hm := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp
      (support_mem _ y)
    rcases hm.2.total (Finset.mem_coe.mpr hτ₁) (Finset.mem_coe.mpr hτ₂) with h | h
    exacts [Subtype.ext (Finset.eq_of_subset_of_card_le h hc.ge),
      Subtype.ext (Finset.eq_of_subset_of_card_le h hc.le).symm]
  have htel := sum_telescope_monotone_weight y.1.support
    (fun τ : SetLike.Face (CombSub K σ) ↦ τ.1.card) hinj y.1
    (fun τ _ ↦ Realization.nonneg _ y τ) g
  have hsPrev : ∀ τ, sPrev y τ =
      ∑ τ' ∈ y.1.support, if τ'.1.card < τ.1.card then y.1 τ' else 0 := fun τ ↦
    (Finset.sum_subset (Finset.subset_univ _) fun τ' _ hτ' ↦ by
      simp [Finsupp.notMem_support_iff.mp hτ']).symm
  have hsum_y : ∑ x ∈ y.1.support, y.1 x = 1 := Realization.sum_eq_one _ y
  rw [hsub, show (∑ τ ∈ y.1.support, sliceWt g y τ) = 2 * ∑ τ ∈ y.1.support,
      (g (sPrev y τ + y.1 τ) - g (sPrev y τ)) by rw [Finset.mul_sum]; rfl]
  simp only [← hsPrev] at htel; rw [htel, hsum_y, hg]; norm_num

private lemma alphaWt_le_betaWt {ι : Type*} {K : AbstractSimplicialComplex ι} {σ : Finset ι}
    [Fintype (SetLike.Face (CombSub K σ))] (y : CombSD K σ)
    {τ₁ τ₂ : SetLike.Face (CombSub K σ)}
    (hα : 0 < sliceWt (fun t ↦ min t (1 / 2)) y τ₁)
    (hβ : 0 < sliceWt (fun t ↦ max t (1 / 2)) y τ₂) : τ₁ ≤ τ₂ := by
  classical
  have hτ₁ : τ₁ ∈ y.1.support :=
    by_contra fun h ↦ by simp [sliceWt, Finsupp.notMem_support_iff.mp h] at hα
  have hτ₂ : τ₂ ∈ y.1.support :=
    by_contra fun h ↦ by simp [sliceWt, Finsupp.notMem_support_iff.mp h] at hβ
  have hs₁ : sPrev y τ₁ < 1 / 2 := by
    by_contra h; push Not at h
    rw [sliceWt, min_eq_right h, min_eq_right
      (h.trans (le_add_of_nonneg_right (Realization.nonneg _ y τ₁)))] at hα; linarith
  have hs₂ : 1 / 2 < sPrev y τ₂ + y.1 τ₂ := by
    by_contra h; push Not at h
    rw [sliceWt, max_eq_right h, max_eq_right
      ((le_add_of_nonneg_right (Realization.nonneg _ y τ₂)).trans h)] at hβ; linarith
  have hcard : τ₁.1.card ≤ τ₂.1.card := by
    by_contra hlt; push Not at hlt
    have hle_sum : sPrev y τ₂ + y.1 τ₂ ≤ sPrev y τ₁ := by
      rw [sPrev, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ τ₂)]
      have h1 : y.1 τ₂ ≤ if τ₂.1.card < τ₁.1.card then y.1 τ₂ else 0 := by simp [hlt]
      have h2 : (∑ x ∈ Finset.univ.erase τ₂, if x.1.card < τ₂.1.card then y.1 x else 0) ≤
          ∑ x ∈ Finset.univ.erase τ₂, if x.1.card < τ₁.1.card then y.1 x else 0 :=
        Finset.sum_le_sum fun x _ ↦ by
          split_ifs with hxt2 hxt1 hxt1
          exacts [le_rfl, (hxt1 (hxt2.trans hlt)).elim, Realization.nonneg _ y x, le_rfl]
      have hU₁ : sPrev y τ₁ = (if τ₂.1.card < τ₁.1.card then y.1 τ₂ else 0) +
          ∑ x ∈ Finset.univ.erase τ₂, if x.1.card < τ₁.1.card then y.1 x else 0 :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ τ₂)).symm
      rw [hU₁]; simpa [add_comm (y.1 τ₂)] using add_le_add h1 h2
    linarith
  have hm := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp
    (support_mem _ y)
  exact (hm.2.total (Finset.mem_coe.mpr hτ₁) (Finset.mem_coe.mpr hτ₂)).elim id
    fun h ↦ (Finset.eq_of_subset_of_card_le h hcard).ge

private abbrev mkJoinMetricPoint {ι : Type*} [Fintype ι] {K : AbstractSimplicialComplex ι}
    {σ : Finset ι} (a b : ι → ℝ) (ha_nn : ∀ v, 0 ≤ a v) (hb_nn : ∀ v, 0 ≤ b v)
    (ha_sum : ∑ v : ι, a v = 1) (hb_sum : ∑ v : ι, b v = 1)
    (ha_σ : ∀ v ∈ σ, a v = 0) (hb_σ : ∑ v ∈ σ, b v = 1)
    (hball : (Finsupp.ofSupportFinite (fun v ↦ (1 / 2) * a v + (1 / 2) * b v)
      (Set.toFinite _)).support ∈ K.combBall σ) : K.metricSphere σ :=
  ⟨⟨⟨Finsupp.ofSupportFinite (fun v ↦ (1 / 2) * a v + (1 / 2) * b v) (Set.toFinite _),
    mem_realization_top_of_nonneg_sum_one _
      (fun v ↦ add_nonneg (mul_nonneg (by norm_num) (ha_nn v))
        (mul_nonneg (by norm_num) (hb_nn v)))
      (by rw [Finset.sum_subset (Finset.subset_univ _)]
          · simp only [Finsupp.ofSupportFinite_coe, Finset.sum_add_distrib, ← Finset.mul_sum,
              ha_sum, hb_sum]; norm_num
          · intro _ _ hv; exact Finsupp.notMem_support_iff.mp hv)⟩, hball⟩,
    by simp only [Finsupp.ofSupportFinite_coe, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_eq_zero ha_σ, hb_σ]; norm_num⟩

private abbrev mkJoinOfSub {ι : Type*} [Fintype ι] {K : AbstractSimplicialComplex ι}
    {σ : Finset ι} (x : K.metricSphere σ) (a b : ι → ℝ) (ha_nn : ∀ v, 0 ≤ a v)
    (hb_nn : ∀ v, 0 ≤ b v) (ha_sum : ∑ v : ι, a v = 1) (hb_sum : ∑ v : ι, b v = 1)
    (ha_σ : ∀ v ∈ σ, a v = 0) (hb_σ : ∑ v ∈ σ, b v = 1)
    (hsub : ∀ v, (1 / 2) * a v + (1 / 2) * b v ≠ 0 → x.1.1.1 v ≠ 0) : K.metricSphere σ :=
  mkJoinMetricPoint a b ha_nn hb_nn ha_sum hb_sum ha_σ hb_σ
    (((K.combBall σ).isRelLowerSet_faces x.1.2).2
      (fun v hv ↦ Finsupp.mem_support_iff.mpr (hsub v (Finsupp.mem_support_iff.mp hv)))
      (support_nonempty_of_sum_one _ (by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ha_sum, hb_sum]; norm_num)))

private abbrev mkJoinOfClique {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} (hflag : K.IsFlag) {σ : Finset ι} (a b : ι → ℝ)
    (ha_nn : ∀ v, 0 ≤ a v) (hb_nn : ∀ v, 0 ≤ b v) (ha_sum : ∑ v : ι, a v = 1)
    (hb_sum : ∑ v : ι, b v = 1) (ha_σ : ∀ v ∈ σ, a v = 0) (hb_σ : ∑ v ∈ σ, b v = 1)
    (hcliq : ∀ u, (1 / 2) * a u + (1 / 2) * b u ≠ 0 →
      ∀ w, (1 / 2) * a w + (1 / 2) * b w ≠ 0 → u ≠ w → K.oneSkeleton.Adj u w) :
    K.metricSphere σ :=
  mkJoinMetricPoint a b ha_nn hb_nn ha_sum hb_sum ha_σ hb_σ (by
    let g := fun v ↦ (1 / 2) * a v + (1 / 2) * b v
    have hsum : ∑ v : ι, g v = 1 := by
      simp only [g, Finset.sum_add_distrib, ← Finset.mul_sum, ha_sum, hb_sum]; norm_num
    have hσs : ∑ v ∈ σ, g v = 1 / 2 := by
      simp only [g, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_eq_zero ha_σ, hb_σ]
      norm_num
    let S := (Finsupp.ofSupportFinite g (Set.toFinite _)).support
    have hSK : S ∈ K := isFlag_mem_of_clique hflag (support_nonempty_of_sum_one g hsum)
      fun u hu w hw ↦ hcliq u (Finsupp.mem_support_iff.mp hu) w (Finsupp.mem_support_iff.mp hw)
    have hm : ∃ w ∈ S, w ∈ σ := by
      by_contra h; push Not at h
      have h0 : ∑ v ∈ σ, g v = 0 := Finset.sum_eq_zero fun v hv ↦
        by_contra fun hgv ↦ h v (Finsupp.mem_support_iff.mpr hgv) hv
      linarith [hσs]
    obtain ⟨w, hwS, hwσ⟩ := hm
    exact mem_combBall_iff.mpr ⟨hSK, S, hSK, Subset.rfl, w, hwS, hwσ⟩)

private def metricSphere_homotopyEquiv_combSphere_aux {ι : Type*} [Fintype ι]
    (K : AbstractSimplicialComplex ι) (σ : Finset ι) [Fintype (SetLike.Face (CombSub K σ))]
    (hK : K.IsFlagNoSquare) (hσ : σ ∈ K) :
    ContinuousMap.HomotopyEquiv (K.metricSphere σ) (K.combSphere σ).Realization := by
  classical
  let V := K.combSphereVertices σ; let S_sub := CombSub K σ; let e_sd := sdHomeo K σ
  let α : CombSD K σ → SetLike.Face S_sub → ℝ := sliceWt (fun t ↦ min t (1 / 2))
  let β : CombSD K σ → SetLike.Face S_sub → ℝ := sliceWt (fun t ↦ max t (1 / 2))
  have hαc : ∀ τ, Continuous (fun y ↦ α y τ) :=
    continuous_sliceWt (continuous_id.min continuous_const)
  have hβc : ∀ τ, Continuous (fun y ↦ β y τ) :=
    continuous_sliceWt (continuous_id.max continuous_const)
  have hα_nn : ∀ y τ, 0 ≤ α y τ := sliceWt_nonneg fun _ _ h ↦ min_le_min_right _ h
  have hβ_nn : ∀ y τ, 0 ≤ β y τ := sliceWt_nonneg fun _ _ h ↦ max_le_max_right _ h
  have hα_sum : ∀ y, ∑ τ, α y τ = 1 := sum_sliceWt_eq_one (by norm_num)
  have hβ_sum : ∀ y, ∑ τ, β y τ = 1 := sum_sliceWt_eq_one (by norm_num)
  let desc : ∀ τ : SetLike.Face S_sub, ∃ w ∈ σ, insert w (τ.1.image Subtype.val) ∈ K :=
    fun τ ↦ describe_combSphere hK hσ (mem_combSphere_iff.mpr ⟨(mem_restrict_iff K V τ.1).mp τ.2,
      fun _ hv ↦ let ⟨u, _, hu⟩ := Finset.mem_image.mp hv
        hu ▸ mem_combSphereVertices_iff.mp u.2⟩)
  let wFace : SetLike.Face S_sub → ι := fun τ ↦ (desc τ).choose
  have hwFace : ∀ τ, wFace τ ∈ σ ∧ insert (wFace τ) (τ.1.image Subtype.val) ∈ K :=
    fun τ ↦ (desc τ).choose_spec
  let bS : CombSD K σ → ι → ℝ := fun y v ↦
    ∑ τ, α y τ * if hv : v ∈ V then faceBarycenter S_sub τ ⟨v, hv⟩ else 0
  let bσ : CombSD K σ → ι → ℝ := fun y v ↦ ∑ τ, β y τ * if v = wFace τ then 1 else 0
  have hbS_nn : ∀ y v, 0 ≤ bS y v := fun y v ↦ Finset.sum_nonneg fun τ _ ↦
    mul_nonneg (hα_nn y τ) (by split_ifs <;>
      [(rw [faceBarycenter_apply]; split_ifs <;> positivity); exact le_rfl])
  have hbσ_nn : ∀ y v, 0 ≤ bσ y v := fun y v ↦
    Finset.sum_nonneg fun τ _ ↦ mul_nonneg (hβ_nn y τ) (by split_ifs <;> norm_num)
  have hbS_σ : ∀ y, ∀ v ∈ σ, bS y v = 0 := fun y v hv ↦
    Finset.sum_eq_zero fun _ _ ↦ by
      have hvV : v ∉ V := fun h ↦ (mem_combSphereVertices_iff.mp h).1 hv
      simp [hvV]
  have hbσ_nσ : ∀ y v, v ∉ σ → bσ y v = 0 := fun y v hv ↦
    Finset.sum_eq_zero fun τ _ ↦ by simp [show v ≠ wFace τ from fun h ↦ hv (h ▸ (hwFace τ).1)]
  have hbS_sum : ∀ y, ∑ v : ι, bS y v = 1 := fun y ↦ by
    rw [show (∑ v : ι, bS y v) = ∑ τ, α y τ *
      ∑ v : ι, if hv : v ∈ V then faceBarycenter S_sub τ ⟨v, hv⟩ else 0 by
      simp only [bS, Finset.mul_sum]; exact Finset.sum_comm]
    have h1 : ∀ τ : SetLike.Face S_sub,
        (∑ v : ι, if hv : v ∈ V then faceBarycenter S_sub τ ⟨v, hv⟩ else 0) = 1 := fun τ ↦ by
      have hite : (∑ v : ι, if hv : v ∈ V then faceBarycenter S_sub τ ⟨v, hv⟩ else 0) =
          ∑ v : ι, if v ∈ τ.1.image Subtype.val then (τ.1.card : ℝ)⁻¹ else 0 :=
        Finset.sum_congr rfl fun v _ ↦ by
          by_cases hv : v ∈ V
          · simp only [hv, ↓reduceDIte, faceBarycenter_apply]
            by_cases hvt : ⟨v, hv⟩ ∈ τ.1
            · simp only [hvt, ↓reduceIte, Finset.mem_image_of_mem _ hvt]
            · have him : v ∉ τ.1.image Subtype.val := fun h ↦
                let ⟨u, hu, he⟩ := Finset.mem_image.mp h
                hvt ((show u = ⟨v, hv⟩ from Subtype.ext he) ▸ hu)
              simp only [hvt, ↓reduceIte, him]
          · have him : v ∉ τ.1.image Subtype.val := fun h ↦
              let ⟨u, _, he⟩ := Finset.mem_image.mp h; hv (he ▸ u.2)
            simp only [hv, ↓reduceDIte, him, ↓reduceIte]
      rw [hite, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        Finset.card_image_of_injective _ Subtype.val_injective, nsmul_eq_mul, mul_inv_cancel₀
          (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
            (S_sub.isRelLowerSet_faces.prop_of_mem τ.2)).ne')]
    simp only [h1, mul_one, hα_sum]
  have hbσ_sumσ : ∀ y, ∑ v ∈ σ, bσ y v = 1 := fun y ↦ by
    rw [show (∑ v ∈ σ, bσ y v) = ∑ τ, β y τ * ∑ v ∈ σ, if v = wFace τ then (1 : ℝ) else 0 by
      simp only [bσ, Finset.mul_sum]; exact Finset.sum_comm]
    simp [Finset.sum_ite_eq', hwFace, hβ_sum]
  have hbσ_sum : ∀ y, ∑ v : ι, bσ y v = 1 := fun y ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ σ) (fun v _ hv ↦ hbσ_nσ y v hv), hbσ_sumσ]
  have ex_τ₁ : ∀ y z, bS y z ≠ 0 → ∃ τ₁, 0 < α y τ₁ ∧ z ∈ τ₁.1.image Subtype.val :=
    fun y z hz ↦ by
      obtain ⟨τ₁, _, hτ₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
      refine ⟨τ₁, lt_of_le_of_ne (hα_nn y τ₁) (left_ne_zero_of_mul hτ₁).symm, ?_⟩
      by_cases hzV : z ∈ V
      · simp only [hzV, ↓reduceDIte, faceBarycenter_apply] at hτ₁
        split_ifs at hτ₁ with hzm
        exacts [Finset.mem_image_of_mem _ hzm, (hτ₁ (mul_zero _)).elim]
      · simp [hzV] at hτ₁
  have ex_τ₂ : ∀ y z, bσ y z ≠ 0 → ∃ τ₂, 0 < β y τ₂ ∧ z = wFace τ₂ := fun y z hz ↦ by
    obtain ⟨τ₂, _, hτ₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    exact ⟨τ₂, lt_of_le_of_ne (hβ_nn y τ₂) (left_ne_zero_of_mul hτ₂).symm,
      by_contra fun h ↦ by simp [h] at hτ₂⟩
  have hb_cliq : ∀ y u w, (bS y u ≠ 0 ∨ bσ y u ≠ 0) → (bS y w ≠ 0 ∨ bσ y w ≠ 0) →
      u ≠ w → K.oneSkeleton.Adj u w := fun y u w hu hw hne ↦ by
    have hm := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp
      (support_mem _ y)
    have in_sup : ∀ τ, 0 < α y τ → τ ∈ y.1.support := fun τ hα ↦
      by_contra fun h ↦ by simp [α, sliceWt, Finsupp.notMem_support_iff.mp h] at hα
    rcases hu with huS | huσ <;> rcases hw with hwS | hwσ
    · obtain ⟨τ₁, hα₁, hu₁⟩ := ex_τ₁ y u huS; obtain ⟨τ₂, hα₂, hw₂⟩ := ex_τ₁ y w hwS
      rcases hm.2.total (Finset.mem_coe.mpr (in_sup τ₁ hα₁))
          (Finset.mem_coe.mpr (in_sup τ₂ hα₂)) with hle | hle
      · exact oneSkeleton_adj_of_mem ((mem_restrict_iff K V τ₂.1).mp τ₂.2)
          (Finset.image_mono _ hle hu₁) hw₂ hne
      · exact oneSkeleton_adj_of_mem ((mem_restrict_iff K V τ₁.1).mp τ₁.2)
          hu₁ (Finset.image_mono _ hle hw₂) hne
    · obtain ⟨τ₁, hα₁, hu₁⟩ := ex_τ₁ y u huS; obtain ⟨τ₂, hβ₂, rfl⟩ := ex_τ₂ y w hwσ
      exact oneSkeleton_adj_of_mem (hwFace τ₂).2 (Finset.mem_insert_of_mem
        (Finset.image_mono _ (alphaWt_le_betaWt y hα₁ hβ₂) hu₁)) (Finset.mem_insert_self _ _) hne
    · obtain ⟨τ₁, hβ₁, rfl⟩ := ex_τ₂ y u huσ; obtain ⟨τ₂, hα₂, hw₂⟩ := ex_τ₁ y w hwS
      exact oneSkeleton_adj_of_mem (hwFace τ₁).2 (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.image_mono _ (alphaWt_le_betaWt y hα₂ hβ₁) hw₂)) hne
    · obtain ⟨τ₁, _, rfl⟩ := ex_τ₂ y u huσ; obtain ⟨τ₂, _, rfl⟩ := ex_τ₂ y w hwσ
      exact oneSkeleton_adj_of_mem hσ (hwFace τ₁).1 (hwFace τ₂).1 hne
  have hsupp_sd : ∀ (y : CombSD K σ) (v : ι), bS y v ≠ 0 → (e_sd y).1.1 v ≠ 0 :=
    fun y v hbv ↦ by
      obtain ⟨τ₁, hα₁, hv₁⟩ := ex_τ₁ y v hbv; obtain ⟨u, huτ₁, rfl⟩ := Finset.mem_image.mp hv₁
      have hτ₁sup : τ₁ ∈ y.1.support :=
        by_contra fun h ↦ by simp [α, sliceWt, Finsupp.notMem_support_iff.mp h] at hα₁
      have hm := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp
        (support_mem _ y)
      obtain ⟨τm, hτm_sup, hτm_c⟩ := Finset.exists_max_image y.1.support (fun τ ↦ τ.1.card) hm.1
      have hτm_ge : ∀ τ ∈ y.1.support, τ ≤ τm := fun τ hτ ↦
        (hm.2.total (Finset.mem_coe.mpr hτ) (Finset.mem_coe.mpr hτm_sup)).elim id
          fun h ↦ (Finset.eq_of_subset_of_card_le h (hτm_c τ hτ)).ge
      rw [sdHomeo_apply K σ y u.2, ← Finsupp.mem_support_iff,
        barycentricSubdivisionRealizationMap_val,
        support_barycentricSubdivisionLinearMap_eq_greatest S_sub (Realization.nonneg _ y)
          hτm_sup hτm_ge]
      exact hτm_ge τ₁ hτ₁sup huτ₁
  have hbSc0 : ∀ v, Continuous (fun y ↦ bS y v) := fun _ ↦
    continuous_finsetSum _ fun τ _ ↦ (hαc τ).mul continuous_const
  let ι₀ : C(CombSD K σ, K.metricSphere σ) := {
    toFun y := mkJoinOfClique hK.isFlag (bS y) (bσ y) (hbS_nn y) (hbσ_nn y)
      (hbS_sum y) (hbσ_sum y) (hbS_σ y) (hbσ_sumσ y) fun u hu w hw hne ↦ hb_cliq y u w
        (by_contra fun h ↦ by push Not at h; simp [h.1, h.2] at hu)
        (by_contra fun h ↦ by push Not at h; simp [h.1, h.2] at hw) hne
    continuous_toFun := by
      rw [continuous_to_metricSphere_iff]; intro v
      exact (continuous_const.mul (hbSc0 v)).add (continuous_const.mul
        (continuous_finsetSum _ fun τ _ ↦ (hβc τ).mul continuous_const)) }
  let e_sd_c : C(CombSD K σ, (K.combSphere σ).Realization) := ⟨e_sd, e_sd.continuous⟩
  let e_sd_symm : C((K.combSphere σ).Realization, CombSD K σ) :=
    ⟨e_sd.symm, e_sd.symm.continuous⟩
  let ι_map : C((K.combSphere σ).Realization, K.metricSphere σ) := ι₀.comp e_sd_symm
  have hH1 : ContinuousMap.Homotopy ((combSphereProj K σ).comp ι_map)
      (ContinuousMap.id (K.combSphere σ).Realization) := by
    let hsub : ContinuousMap.Homotopy ((combSphereProj K σ).comp ι₀) e_sd_c := {
      toFun p := by
        let g := linComb (p.1 : ℝ) (bS p.2) (fun v ↦ (e_sd p.2).1.1 v)
        have hes : ∑ v : ι, (e_sd p.2).1.1 v = 1 := by
          rw [← Finsupp.sum_of_support_subset (e_sd p.2).1.1 (Finset.subset_univ _)
            (fun _ r ↦ r) (fun _ _ ↦ rfl), Realization.sum_eq_one _ (e_sd p.2).1]
        have hsum : ∑ v : ι, g v = 1 := by
          change ∑ v ∈ Finset.univ, linComb (p.1 : ℝ) (bS p.2) (fun v ↦ (e_sd p.2).1.1 v) v = 1
          rw [sum_linComb, hbS_sum, hes]; ring
        have hsupp : (Finsupp.ofSupportFinite g (Set.toFinite _)).support ∈ K.combSphere σ :=
          ((K.combSphere σ).isRelLowerSet_faces (e_sd p.2).2).2 (fun v hv ↦ by
            rw [Finsupp.mem_support_iff] at hv ⊢
            by_cases hes0 : (e_sd p.2).1.1 v ≠ 0
            · exact hes0
            · rw [not_not] at hes0
              exact ((hsupp_sd p.2 v fun h0 ↦ hv (by simp [g, linComb, h0, hes0])) hes0).elim)
            (support_nonempty_of_sum_one g hsum)
        exact ⟨⟨Finsupp.ofSupportFinite g (Set.toFinite _),
          mem_realization_top_of_nonneg_sum_one _
            (linComb_nonneg (hbS_nn p.2) (fun v ↦ Realization.nonneg _ (e_sd p.2).1 v))
            (by simpa [Finset.sum_subset (Finset.subset_univ _)] using hsum)⟩, hsupp⟩
      continuous_toFun := by
        rw [continuous_to_preRealization_iff]; intro v
        exact continuous_linComb hbSc0 (fun w ↦ ((continuous_apply w).comp
          (continuous_realization_coe _)).comp (continuous_subtype_val.comp e_sd.continuous)) v
      map_zero_left y := by
        ext v; change linComb (0 : ℝ) (bS y) (fun w ↦ (e_sd y).1.1 w) v =
          if v ∈ σ then 0 else 2 * ((1 / 2) * bS y v + (1 / 2) * bσ y v)
        by_cases hv : v ∈ σ <;> [simp only [linComb, hv, ↓reduceIte, hbS_σ y v hv];
          simp only [linComb, hv, ↓reduceIte, hbσ_nσ y v hv]] <;> ring
      map_one_left y := by
        ext v; change linComb (1 : ℝ) (bS y) (fun w ↦ (e_sd y).1.1 w) v = (e_sd y).1.1 v
        simp only [linComb]; ring }
    exact (hsub.compContinuousMap e_sd_symm).cast rfl
      (ContinuousMap.ext fun x ↦ by simp [e_sd_c, e_sd_symm])
  have hH2 : ContinuousMap.Homotopy (ι_map.comp (combSphereProj K σ))
      (ContinuousMap.id (K.metricSphere σ)) := by
    let yOf : K.metricSphere σ → CombSD K σ := fun x ↦ e_sd.symm (combSphereProj K σ x)
    have hyOf : Continuous yOf := e_sd.symm.continuous.comp (combSphereProj K σ).continuous
    have hsupp_x : ∀ (x : K.metricSphere σ) (v : ι), bS (yOf x) v ≠ 0 →
        v ∈ x.1.1.1.support \ σ := fun x v hbv ↦ by
      have h1 := hsupp_sd (yOf x) v hbv
      rw [show (e_sd (yOf x)).1.1 v = (combSphereProj K σ x).1.1 v by simp [yOf]] at h1
      change (if v ∈ σ then (0 : ℝ) else 2 * x.1.1.1 v) ≠ 0 at h1
      by_cases hvσ : v ∈ σ
      · simp [hvσ] at h1
      · rw [ite_eq_right hvσ] at h1
        exact Finset.mem_sdiff.mpr ⟨Finsupp.mem_support_iff.mpr fun h0 ↦ h1 (by simp [h0]), hvσ⟩
    let xσ : K.metricSphere σ → ι → ℝ := fun x v ↦ if v ∈ σ then 2 * x.1.1.1 v else 0
    let xS : K.metricSphere σ → ι → ℝ := fun x v ↦ if v ∈ σ then 0 else 2 * x.1.1.1 v
    have hxσ_nn : ∀ x v, 0 ≤ xσ x v := fun x v ↦ by
      dsimp [xσ]; split_ifs
      exacts [mul_nonneg (by norm_num) (Realization.nonneg _ x.1.1 v), le_rfl]
    have hxS_nn : ∀ x v, 0 ≤ xS x v := fun x v ↦ by
      dsimp [xS]; split_ifs
      exacts [le_rfl, mul_nonneg (by norm_num) (Realization.nonneg _ x.1.1 v)]
    have hxσ_sumσ : ∀ x, ∑ v ∈ σ, xσ x v = 1 := fun x ↦ by
      dsimp [xσ]; rw [Finset.sum_congr rfl (fun v hv ↦ ite_eq_left hv), ← Finset.mul_sum,
        metricSphere_sum_eq x]; norm_num
    have hxσ_sum : ∀ x, ∑ v : ι, xσ x v = 1 := fun x ↦ by
      rw [← Finset.sum_subset (Finset.subset_univ σ) (fun _ _ hv ↦ ite_eq_right hv), hxσ_sumσ x]
    have hxS_sum : ∀ x, ∑ v : ι, xS x v = 1 := fun x ↦ sum_twice_compl_σ x
    have hcoord : ∀ v, Continuous (fun x : K.metricSphere σ ↦ x.1.1.1 v) := fun v ↦
      ((continuous_apply v).comp (continuous_realization_coe _)).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    have hxσ_c : ∀ v, Continuous (fun x : K.metricSphere σ ↦ xσ x v) := fun v ↦ by
      dsimp [xσ]; split_ifs; exacts [continuous_const.mul (hcoord v), continuous_const]
    have hxS_c : ∀ v, Continuous (fun x : K.metricSphere σ ↦ xS x v) := fun v ↦ by
      dsimp [xS]; split_ifs; exacts [continuous_const, continuous_const.mul (hcoord v)]
    have hbSc : ∀ v, Continuous (fun x : K.metricSphere σ ↦ bS (yOf x) v) :=
      fun v ↦ (hbSc0 v).comp hyOf
    have hbσc : ∀ v, Continuous (fun x : K.metricSphere σ ↦ bσ (yOf x) v) := fun _ ↦
      continuous_finsetSum _ fun τ _ ↦ ((hβc τ).comp hyOf).mul continuous_const
    let mid : C(K.metricSphere σ, K.metricSphere σ) := {
      toFun x := mkJoinOfSub x (bS (yOf x)) (xσ x) (hbS_nn _) (hxσ_nn x) (hbS_sum _)
        (hxσ_sum x) (hbS_σ _) (hxσ_sumσ x) fun v hv ↦ by
          by_cases hvσ : v ∈ σ
          · by_contra hx0; simp [xσ, hvσ, hx0, hbS_σ (yOf x) v hvσ] at hv
          · exact Finsupp.mem_support_iff.mp (Finset.mem_sdiff.mp
              (hsupp_x x v fun h ↦ hv (by simp [xσ, hvσ, h]))).1
      continuous_toFun := by
        rw [continuous_to_metricSphere_iff]; intro v
        exact (continuous_const.mul (hbSc v)).add (continuous_const.mul (hxσ_c v)) }
    let hH2a : ContinuousMap.Homotopy (ι_map.comp (combSphereProj K σ)) mid := {
      toFun p :=
        let x := p.2; let cσ := linComb (p.1 : ℝ) (bσ (yOf x)) (xσ x)
        have hcσ_sumσ : ∑ v ∈ σ, cσ v = 1 := by
          dsimp [cσ]; rw [sum_linComb, hbσ_sumσ, hxσ_sumσ]; ring
        have hcσ_sum : ∑ v : ι, cσ v = 1 := by
          dsimp [cσ]; rw [sum_linComb, hbσ_sum, hxσ_sum]; ring
        have hcliq : ∀ u, (1 / 2) * bS (yOf x) u + (1 / 2) * cσ u ≠ 0 →
            ∀ w, (1 / 2) * bS (yOf x) w + (1 / 2) * cσ w ≠ 0 →
              u ≠ w → K.oneSkeleton.Adj u w := by
          have hdec : ∀ z, (1 / 2) * bS (yOf x) z + (1 / 2) * cσ z ≠ 0 →
              bS (yOf x) z ≠ 0 ∨ bσ (yOf x) z ≠ 0 ∨ (z ∈ σ ∧ x.1.1.1 z ≠ 0) := fun z hz ↦ by
            by_contra h; push Not at h
            have hx0 : xσ x z = 0 := by by_cases hzσ : z ∈ σ <;> simp [xσ, hzσ, h.2.2]
            exact hz (by simp [cσ, linComb, h.1, h.2.1, hx0])
          intro u hu w hw hne
          rcases hdec u hu with huS | huσ | ⟨huσ, hux⟩ <;>
            rcases hdec w hw with hwS | hwσ | ⟨hwσ, hwx⟩
          exacts [hb_cliq (yOf x) u w (Or.inl huS) (Or.inl hwS) hne,
            hb_cliq (yOf x) u w (Or.inl huS) (Or.inr hwσ) hne,
            oneSkeleton_adj_of_mem (mem_combBall_iff.mp x.1.2).1
              (Finset.mem_sdiff.mp (hsupp_x x u huS)).1
              (Finsupp.mem_support_iff.mpr hwx) hne,
            hb_cliq (yOf x) u w (Or.inr huσ) (Or.inl hwS) hne,
            hb_cliq (yOf x) u w (Or.inr huσ) (Or.inr hwσ) hne,
            oneSkeleton_adj_of_mem hσ (by_contra fun h ↦ huσ (hbσ_nσ (yOf x) u h)) hwσ hne,
            oneSkeleton_adj_of_mem (mem_combBall_iff.mp x.1.2).1
              (Finsupp.mem_support_iff.mpr hux)
              (Finset.mem_sdiff.mp (hsupp_x x w hwS)).1 hne,
            oneSkeleton_adj_of_mem hσ huσ (by_contra fun h ↦ hwσ (hbσ_nσ (yOf x) w h)) hne,
            oneSkeleton_adj_of_mem hσ huσ hwσ hne]
        mkJoinOfClique hK.isFlag (bS (yOf x)) cσ (hbS_nn _)
          (linComb_nonneg (hbσ_nn _) (hxσ_nn x)) (hbS_sum _) hcσ_sum (hbS_σ _) hcσ_sumσ hcliq
      continuous_toFun := by
        rw [continuous_to_metricSphere_iff]; intro v
        exact (continuous_const.mul ((hbSc v).comp continuous_snd)).add
          (continuous_const.mul (continuous_linComb hbσc hxσ_c v))
      map_zero_left x := by
        ext v; change (1 / 2) * bS (yOf x) v +
          (1 / 2) * linComb (0 : ℝ) (bσ (yOf x)) (xσ x) v =
          (1 / 2) * bS (yOf x) v + (1 / 2) * bσ (yOf x) v; simp only [linComb]; ring
      map_one_left x := by
        ext v; change (1 / 2) * bS (yOf x) v +
          (1 / 2) * linComb (1 : ℝ) (bσ (yOf x)) (xσ x) v =
          (1 / 2) * bS (yOf x) v + (1 / 2) * xσ x v; simp only [linComb]; ring }
    let hH2b : ContinuousMap.Homotopy mid (ContinuousMap.id (K.metricSphere σ)) := {
      toFun p :=
        let x := p.2; let cS := linComb (p.1 : ℝ) (bS (yOf x)) (xS x)
        have hcS_sum : ∑ v : ι, cS v = 1 := by
          dsimp [cS]; rw [sum_linComb, hbS_sum, hxS_sum]; ring
        have hcS_σ : ∀ v ∈ σ, cS v = 0 := fun v hv ↦ by
          have : xS x v = 0 := by dsimp [xS]; exact ite_eq_left hv
          simp [cS, linComb, hbS_σ _ v hv, this]
        mkJoinOfSub x cS (xσ x) (linComb_nonneg (hbS_nn _) (hxS_nn x)) (hxσ_nn x)
          hcS_sum (hxσ_sum x) hcS_σ (hxσ_sumσ x) fun v hv hx0 ↦ by
            have hb0 : bS (yOf x) v = 0 := by_contra fun hb ↦
              Finsupp.mem_support_iff.mp (Finset.mem_sdiff.mp (hsupp_x x v hb)).1 hx0
            have hS0 : xS x v = 0 := by dsimp [xS]; split_ifs <;> simp [hx0]
            have hσ0 : xσ x v = 0 := by dsimp [xσ]; split_ifs <;> simp [hx0]
            exact hv (by simp [cS, linComb, hb0, hS0, hσ0])
      continuous_toFun := by
        rw [continuous_to_metricSphere_iff]; intro v
        exact (continuous_const.mul (continuous_linComb hbSc hxS_c v)).add
          (continuous_const.mul ((hxσ_c v).comp continuous_snd))
      map_zero_left x := by
        ext v; change (1 / 2) * linComb (0 : ℝ) (bS (yOf x)) (xS x) v + (1 / 2) * xσ x v =
          (1 / 2) * bS (yOf x) v + (1 / 2) * xσ x v; simp only [linComb]; ring
      map_one_left x := by
        ext v; change (1 / 2) * linComb (1 : ℝ) (bS (yOf x)) (xS x) v + (1 / 2) * xσ x v =
          x.1.1.1 v
        by_cases hv : v ∈ σ <;> simp [linComb, xS, xσ, hv] }
    exact hH2a.trans hH2b
  exact { toFun := combSphereProj K σ, invFun := ι_map, left_inv := ⟨hH2⟩, right_inv := ⟨hH1⟩ }

/-- **Homotopy equivalence `S(σ, K) ≃ₕ |Ŝ(σ, K)|`**: for any flag-no-square complex `K` on a
finite vertex type `ι` and `σ ∈ K`, constructs a `ContinuousMap.HomotopyEquiv` between
`K.metricSphere σ` and `(K.combSphere σ).Realization`. -/
def metricSphereHomotopyEquivCombSphere {ι : Type*} [Finite ι]
    {K : AbstractSimplicialComplex ι} (hK : K.IsFlagNoSquare) {σ : Finset ι} (hσ : σ ∈ K) :
    ContinuousMap.HomotopyEquiv (K.metricSphere σ) (K.combSphere σ).Realization := by
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype (K.combSphereVertices σ) := Fintype.ofFinite _
  let : Fintype (SetLike.Face (CombSub K σ)) := Fintype.ofFinite _
  exact metricSphere_homotopyEquiv_combSphere_aux K σ hK hσ

end MetricToCombSphere
end AbstractSimplicialComplex
