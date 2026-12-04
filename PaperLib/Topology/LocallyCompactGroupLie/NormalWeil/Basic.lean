module

public import PaperLib.Topology.LocallyCompactGroupLie.DixmierMalliavin
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Regular

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# Normal-Subgroup Weil Quotient Averaging and Unimodularity Permanence

This module develops Weil's quotient integral formula for closed normal subgroups
$H \trianglelefteq G$ of a locally compact topological group $G$, constructs the induced regular
left Haar measure via Riesz–Markov–Kakutani representation, establishes uniqueness and product
calibration of the Weil normalization factor, and proves unimodularity permanence for closed normal
subgroups.

## Main declarations

- `MeasureTheory.normalWeilAvg`, `MeasureTheory.normalWeilAvg_mk`: fiberwise Haar integral
  $q = xH \mapsto \int_H f(xy)\,d\mu_H(y)$ on the quotient group $G / H$.
- `Continuous.normalWeilAvg`, `HasCompactSupport.normalWeilAvg`: preservation of continuity and
  compact support under normal-coset averaging when $H$ is closed.
- `MeasureTheory.normalWeilAvg_mul_left`: left-translation equivariance of `normalWeilAvg`.
- `MeasureTheory.normalWeilLinearMap`, `MeasureTheory.normalWeilMeasure`,
  `MeasureTheory.isHaarMeasure_normalWeilMeasure`: Riesz–Markov–Kakutani construction of the
  regular left Haar measure on $G$ associated with $\mu_H$ and $\mu_{G/H}$ when $G$ is Hausdorff.
- `MeasureTheory.normalWeilFactor`, `MeasureTheory.normalWeilFactor_pos`,
  `MeasureTheory.integral_eq_normalWeilFactor_mul_integral_normalWeilAvg`,
  `MeasureTheory.normalWeilFactor_unique`, `MeasureTheory.normalWeilFactor_prod`: Weil's
  quotient integral identity, positivity and uniqueness of the normalization constant, and
  calibration $c = 1$ on direct products.
- `MeasureTheory.IsUnimodularGroup.subgroup_of_normal`: every closed normal subgroup of a locally
  compact unimodular topological group is unimodular.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology TauCeti
open scoped CompactlySupported ENNReal NNReal Pointwise

namespace MeasureTheory

section NormalWeilAvg

private lemma exists_isCompact_subset_image_of_isOpenQuotientMap {X Y : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsOpenQuotientMap f) {K : Set Y} (hK : IsCompact K) :
    ∃ C : Set X, IsCompact C ∧ K ⊆ f '' C := by
  have hcov (y : Y) : ∃ C : Set X, IsCompact C ∧ y ∈ interior (f '' C) := by
    obtain ⟨x, rfl⟩ := hf.surjective y
    obtain ⟨C, hC, hnhds⟩ := exists_compact_mem_nhds x
    obtain ⟨U, hUC, hUo, hxU⟩ := mem_nhds_iff.mp hnhds
    exact ⟨C, hC, mem_interior.mpr ⟨f '' U, Set.image_mono hUC, hf.isOpenMap U hUo, ⟨x, hxU, rfl⟩⟩⟩
  choose C hCc hCi using hcov
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun y ↦ interior (f '' C y))
    (fun _ ↦ isOpen_interior) (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hCi y⟩)
  refine ⟨⋃ y ∈ s, C y, s.isCompact_biUnion fun y _ ↦ hCc y, fun y hy ↦ ?_⟩
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hs hy)
  obtain ⟨hzs, hyz⟩ := Set.mem_iUnion.mp hz
  obtain ⟨x, hxC, rfl⟩ := interior_subset hyz
  exact ⟨x, Set.mem_biUnion hzs hxC, rfl⟩

private lemma isCompact_topologicalClosure_bot {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] :
    IsCompact (((⊥ : Subgroup G).topologicalClosure : Subgroup G) : Set G) := by
  let N₀ : Subgroup G := (⊥ : Subgroup G).topologicalClosure
  have hN₀_cl : IsClosed (N₀ : Set G) := Subgroup.isClosed_topologicalClosure (⊥ : Subgroup G)
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
  have hKinv : K⁻¹ ∈ 𝓝 (1 : G) :=
    continuous_inv.continuousAt.preimage_mem_nhds (by simpa using hK_nhds)
  let U : Set G := interior K⁻¹
  have hUo : IsOpen U := isOpen_interior
  have h1U : (1 : G) ∈ U := mem_interior_iff_mem_nhds.mpr hKinv
  refine hK_comp.of_isClosed_subset hN₀_cl fun z hz ↦ ?_
  have hz_cl : z ∈ _root_.closure ({1} : Set G) := by
    simpa [N₀, Subgroup.coe_topologicalClosure_bot] using hz
  have hVz : (fun x : G ↦ x * z⁻¹) ⁻¹' U ∈ 𝓝 z :=
    (hUo.preimage (continuous_id.mul continuous_const)).mem_nhds (by simpa using h1U)
  obtain ⟨w, hwV, hw1⟩ := mem_closure_iff_nhds.mp hz_cl _ hVz
  rw [Set.mem_singleton_iff] at hw1
  subst hw1
  have : z⁻¹ ∈ K⁻¹ := interior_subset (by simpa using hwV)
  simpa using this

/-- Fiberwise Haar average of $f : G \to \mathbb{R}$ along the left cosets of a subgroup
$H \le G$, defined via `Quotient.lift` when $\mu_H$ is left-invariant and zero otherwise. -/
noncomputable def normalWeilAvg {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} (μH : Measure H) (f : G → ℝ) : (G ⧸ H) → ℝ := by
  classical
  exact if hμ : μH.IsMulLeftInvariant then
    Quotient.lift (fun x : G ↦ ∫ y : H, f (x * y.1) ∂μH) fun x₁ x₂ hrel ↦ by
      have : μH.IsMulLeftInvariant := hμ
      let h : H := ⟨x₁⁻¹ * x₂, QuotientGroup.leftRel_apply.mp hrel⟩
      have heq : (fun y : H ↦ f (x₂ * y.1)) = fun y : H ↦ f (x₁ * (h * y).1) := by
        ext y
        congr 1
        change x₂ * y.1 = x₁ * ((x₁⁻¹ * x₂) * y.1)
        group
      rw [heq, integral_mul_left_eq_self (fun y : H ↦ f (x₁ * y.1)) h]
  else 0

/-- Evaluation of `normalWeilAvg` on a quotient class `QuotientGroup.mk x`. -/
@[simp, grind =]
theorem normalWeilAvg_mk {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} (μH : Measure H) [μH.IsMulLeftInvariant] (f : G → ℝ) (x : G) :
    normalWeilAvg μH f (QuotientGroup.mk x) = ∫ y : H, f (x * y.1) ∂μH := by
  classical
  simp [normalWeilAvg, ‹μH.IsMulLeftInvariant›]

private lemma normalWeilAvg_of_not_isMulLeftInvariant {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} {μH : Measure H} (hμ : ¬ μH.IsMulLeftInvariant) (f : G → ℝ) :
    normalWeilAvg μH f = 0 := by
  classical
  simp [normalWeilAvg, hμ]

private lemma integrable_normalWeilAvg_slice {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} (hH : IsClosed (H : Set G))
    {μH : Measure H} [IsFiniteMeasureOnCompacts μH]
    {f : G → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (x : G) :
    Integrable (fun y : H ↦ f (x * y.1)) μH := by
  refine (hf.comp (continuous_const.mul continuous_subtype_val)).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact
    (hH.isClosedEmbedding_subtypeVal.isCompact_preimage
      ((isCompact_singleton (x := x⁻¹)).mul hfc)) fun y hy ↦ ?_
  exact ⟨x⁻¹, rfl, x * y.1, subset_tsupport f hy, by group⟩

private lemma continuous_normalWeilAvg_of_r1Space {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} {f : G → ℝ} (hf : Continuous f) (μH : Measure H)
    [IsFiniteMeasureOnCompacts μH] (hfc : HasCompactSupport f) (hH : IsClosed (H : Set G)) :
    Continuous (normalWeilAvg μH f) := by
  by_cases hμ : μH.IsMulLeftInvariant
  · have : μH.IsMulLeftInvariant := hμ
    refine QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr ?_
    refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
    obtain ⟨S, hS_comp, hS_nhds⟩ := exists_compact_mem_nhds x₀
    let K : Set H := Subtype.val ⁻¹' (S⁻¹ * tsupport f)
    have hK : IsCompact K :=
      hH.isClosedEmbedding_subtypeVal.isCompact_preimage (hS_comp.inv.mul hfc)
    have hcont : ContinuousOn (Function.uncurry fun (x : G) (y : H) ↦ f (x * y.1))
        (S ×ˢ Set.univ) :=
      (hf.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))).continuousOn
    have hsupp : ∀ (x : G) (y : H), x ∈ S → y ∉ K → f (x * y.1) = 0 := fun x y hx hy ↦ by
      by_contra hne
      exact hy ⟨x⁻¹, Set.inv_mem_inv.mpr hx, x * y.1, subset_tsupport f hne, by group⟩
    have hcont_at : ContinuousAt (fun x : G ↦ ∫ y : H, f (x * y.1) ∂μH) x₀ :=
      (continuousOn_integral_of_compact_support (μ := μH)
        (f := fun (x : G) (y : H) ↦ f (x * y.1)) hK hcont hsupp).continuousAt hS_nhds
    exact hcont_at.congr (Filter.Eventually.of_forall fun x ↦ (normalWeilAvg_mk μH f x).symm)
  · rw [normalWeilAvg_of_not_isMulLeftInvariant hμ]
    exact continuous_zero

/-- Normal-coset averaging preserves continuity for compactly supported continuous functions
along a closed normal subgroup $H \trianglelefteq G$. -/
theorem _root_.Continuous.normalWeilAvg {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} [H.Normal] {f : G → ℝ} (hf : Continuous f) (μH : Measure H)
    [IsFiniteMeasureOnCompacts μH] (hfc : HasCompactSupport f) (hH : IsClosed (H : Set G)) :
    Continuous (normalWeilAvg μH f) := by
  by_cases hμ : μH.IsMulLeftInvariant
  · have : μH.IsMulLeftInvariant := hμ
    let N₀ : Subgroup G := (⊥ : Subgroup G).topologicalClosure
    have hN₀_norm : N₀.Normal := Subgroup.is_normal_topologicalClosure (⊥ : Subgroup G)
    have hN₀_cl : IsClosed (N₀ : Set G) := Subgroup.isClosed_topologicalClosure (⊥ : Subgroup G)
    have hN₀_comp : IsCompact (N₀ : Set G) := isCompact_topologicalClosure_bot
    let G₀ := G ⧸ N₀
    let π : G →* G₀ := QuotientGroup.mk' N₀
    have hπ_oq : IsOpenQuotientMap (π : G → G₀) := QuotientGroup.isOpenQuotientMap_mk
    have _ : T3Space G₀ := QuotientGroup.instT3Space N₀
    have hN₀_le_H : N₀ ≤ H :=
      Subgroup.topologicalClosure_minimal (⊥ : Subgroup G) bot_le hH
    let H₀ : Subgroup G₀ := H.map π
    have hH₀_norm : H₀.Normal :=
      Subgroup.Normal.map ‹H.Normal› (f := π) (QuotientGroup.mk'_surjective N₀)
    have hH₀_cl : IsClosed (H₀ : Set G₀) := by
      rw [← hπ_oq.isQuotientMap.isClosed_preimage]
      have hpre : (π : G → G₀) ⁻¹' (H₀ : Set G₀) = (H : Set G) := by
        ext x
        simp only [Set.mem_preimage, SetLike.mem_coe, H₀, Subgroup.mem_map, π]
        refine ⟨fun ⟨y, hyH, hyx⟩ ↦ ?_, fun hxH ↦ ⟨x, hxH, rfl⟩⟩
        have hmem : y⁻¹ * x ∈ H := hN₀_le_H (QuotientGroup.eq.mp hyx)
        simpa using H.mul_mem hyH hmem
      rwa [hpre]
    let πH : H →* H₀ :=
      { toFun := fun x ↦ ⟨π x.1, x.1, x.2, rfl⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun a b ↦ Subtype.ext (map_mul π a.1 b.1) }
    have hπH_surj : Function.Surjective πH := fun ⟨_, x, hxH, rfl⟩ ↦ ⟨⟨x, hxH⟩, rfl⟩
    have hπH_cont : Continuous πH :=
      continuous_induced_rng.mpr (hπ_oq.continuous.comp continuous_subtype_val)
    have hπH_open : IsOpenMap πH := by
      intro U hUo
      obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
      rw [isOpen_induced_iff]
      refine ⟨(π : G → G₀) '' V, hπ_oq.isOpenMap V hVo, ?_⟩
      ext ⟨y, hyH₀⟩
      simp only [Set.mem_preimage, Set.mem_image, Subtype.exists, exists_and_left]
      refine ⟨fun ⟨v, hvV, hvy⟩ ↦ ?_,
        fun ⟨x, hxV, hxH, hxy⟩ ↦ ⟨x, hxV, congrArg Subtype.val hxy⟩⟩
      obtain ⟨h, hhH, rfl⟩ := hyH₀
      have hvh : v⁻¹ * h ∈ H := hN₀_le_H (QuotientGroup.eq.mp hvy)
      have hvH : v ∈ H := by simpa using H.mul_mem hhH (H.inv_mem hvh)
      exact ⟨v, hvV, hvH, Subtype.ext hvy⟩
    have : LocallyCompactSpace ↥H := hH.locallyCompactSpace
    borelize G₀
    let μH₀ : Measure H₀ := μH.map πH
    have hμH₀_inv : μH₀.IsMulLeftInvariant := ⟨fun h₀ ↦ by
      obtain ⟨h, rfl⟩ := hπH_surj h₀
      rw [Measure.map_map (by fun_prop) hπH_cont.measurable]
      have hcomp : ((πH h * ·) ∘ (πH : H → H₀)) = ((πH : H → H₀) ∘ (h * ·)) :=
        funext fun x ↦ by simp [map_mul]
      rw [hcomp, ← Measure.map_map hπH_cont.measurable (by fun_prop), map_mul_left_eq_self]⟩
    have hμH₀_fin : IsFiniteMeasureOnCompacts μH₀ := ⟨fun K₀ hK₀ ↦ by
      obtain ⟨C, hC_comp, hC_cov⟩ :=
        exists_isCompact_subset_image_of_isOpenQuotientMap ⟨hπH_surj, hπH_cont, hπH_open⟩ hK₀
      rw [Measure.map_apply hπH_cont.measurable hK₀.measurableSet]
      let K_H : Set H := Subtype.val ⁻¹' ((Subtype.val '' C) * (N₀ : Set G))
      have hKH_comp : IsCompact K_H :=
        hH.isClosedEmbedding_subtypeVal.isCompact_preimage
          ((hC_comp.image continuous_subtype_val).mul hN₀_comp)
      refine lt_of_le_of_lt (measure_mono fun y hy ↦ ?_) hKH_comp.measure_lt_top
      obtain ⟨c, hcC, hcy⟩ := hC_cov hy
      have hcy' : π c.1 = π y.1 := congrArg Subtype.val hcy
      exact ⟨c.1, ⟨c, hcC, rfl⟩, c.1⁻¹ * y.1, QuotientGroup.eq.mp hcy', by group⟩⟩
    have hconst : ∀ x₁ x₂ : G, QuotientGroup.leftRel N₀ x₁ x₂ → f x₁ = f x₂ := by
      intro x₁ x₂ hrel
      have hrel' : x₁⁻¹ * x₂ ∈ (N₀ : Set G) := QuotientGroup.leftRel_apply.mp hrel
      have hmem : x₁⁻¹ * x₂ ∈ _root_.closure ({1} : Set G) := by
        rwa [Subgroup.coe_topologicalClosure_bot] at hrel'
      have hcl_set : IsClosed {z : G | f (x₁ * z) = f x₁} :=
        isClosed_eq (hf.comp (continuous_const.mul continuous_id)) continuous_const
      have hsub : _root_.closure ({1} : Set G) ⊆ {z : G | f (x₁ * z) = f x₁} :=
        closure_minimal (Set.singleton_subset_iff.mpr (by simp)) hcl_set
      have heq1 : f (x₁ * (x₁⁻¹ * x₂)) = f x₁ := hsub hmem
      simpa [mul_inv_cancel_left] using heq1.symm
    let φ : G₀ → ℝ := Quotient.lift f hconst
    have hφ_cont : Continuous φ := hπ_oq.isQuotientMap.continuous_iff.mpr hf
    have hφ_comp : HasCompactSupport φ :=
      HasCompactSupport.of_support_subset_isCompact (hfc.image hπ_oq.continuous) fun y hy ↦ by
        obtain ⟨x, rfl⟩ := hπ_oq.surjective y
        exact ⟨x, subset_tsupport f hy, rfl⟩
    have hcont₀ : Continuous (MeasureTheory.normalWeilAvg μH₀ φ) :=
      continuous_normalWeilAvg_of_r1Space hφ_cont μH₀ hφ_comp hH₀_cl
    let qMap : G ⧸ H → G₀ ⧸ H₀ :=
      QuotientGroup.map H H₀ π (fun _ hx ↦ ⟨_, hx, rfl⟩)
    have hqMap_cont : Continuous qMap :=
      QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr
        (QuotientGroup.continuous_mk.comp hπ_oq.continuous)
    have heq : MeasureTheory.normalWeilAvg μH f = MeasureTheory.normalWeilAvg μH₀ φ ∘ qMap := by
      ext q
      induction q using QuotientGroup.induction_on with
      | H x =>
        change MeasureTheory.normalWeilAvg μH f (QuotientGroup.mk x) =
          MeasureTheory.normalWeilAvg μH₀ φ (QuotientGroup.mk (π x))
        rw [normalWeilAvg_mk, normalWeilAvg_mk]
        exact (integral_map (μ := μH) hπH_cont.aemeasurable
          (hφ_cont.comp
            ((continuous_const (y := π x)).mul continuous_subtype_val)).aestronglyMeasurable).symm
    rw [heq]
    exact hcont₀.comp hqMap_cont
  · rw [normalWeilAvg_of_not_isMulLeftInvariant hμ]
    exact continuous_zero

/-- Normal-coset averaging preserves compact support for a closed normal subgroup
$H \trianglelefteq G$. -/
theorem _root_.HasCompactSupport.normalWeilAvg {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} [H.Normal] {f : G → ℝ} (hfc : HasCompactSupport f)
    (μH : Measure H) (hH : IsClosed (H : Set G)) :
    HasCompactSupport (normalWeilAvg μH f) := by
  have : T3Space (G ⧸ H) := QuotientGroup.instT3Space H
  by_cases hμ : μH.IsMulLeftInvariant
  · have : μH.IsMulLeftInvariant := hμ
    refine HasCompactSupport.of_support_subset_isCompact
      (hfc.image QuotientGroup.continuous_mk) fun q hq ↦ ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [Function.mem_support, normalWeilAvg_mk] at hq
    have hex : ∃ y : H, f (x * y.1) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hq (by simp [hall])
    obtain ⟨y, hy⟩ := hex
    refine ⟨x * y.1, subset_tsupport f hy, QuotientGroup.eq.mpr ?_⟩
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact H.inv_mem y.2
  · rw [normalWeilAvg_of_not_isMulLeftInvariant hμ]
    exact HasCompactSupport.zero

/-- Left-translation equivariance of `normalWeilAvg`. -/
theorem normalWeilAvg_mul_left {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} [H.Normal] (μH : Measure H) (f : G → ℝ) (g : G) (q : G ⧸ H) :
    normalWeilAvg μH (fun x ↦ f (g⁻¹ * x)) q =
      normalWeilAvg μH f ((QuotientGroup.mk g)⁻¹ * q) := by
  by_cases hμ : μH.IsMulLeftInvariant
  · have : μH.IsMulLeftInvariant := hμ
    induction q using QuotientGroup.induction_on with
    | H x =>
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, normalWeilAvg_mk, normalWeilAvg_mk]
      simp_rw [mul_assoc]
  · simp [normalWeilAvg_of_not_isMulLeftInvariant hμ]

private lemma normalWeilAvg_add {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {H : Subgroup G} (hH : IsClosed (H : Set G))
    (μH : Measure H) [IsFiniteMeasureOnCompacts μH]
    {f₁ f₂ : G → ℝ} (hf₁ : Continuous f₁) (hc₁ : HasCompactSupport f₁)
    (hf₂ : Continuous f₂) (hc₂ : HasCompactSupport f₂) :
    normalWeilAvg μH (f₁ + f₂) = normalWeilAvg μH f₁ + normalWeilAvg μH f₂ := by
  by_cases hμ : μH.IsMulLeftInvariant
  · have : μH.IsMulLeftInvariant := hμ
    ext q
    induction q using QuotientGroup.induction_on with
    | H x =>
      simp only [Pi.add_apply, normalWeilAvg_mk]
      exact integral_add (integrable_normalWeilAvg_slice hH hf₁ hc₁ x)
        (integrable_normalWeilAvg_slice hH hf₂ hc₂ x)
  · simp [normalWeilAvg_of_not_isMulLeftInvariant hμ]

private lemma normalWeilAvg_smul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} (μH : Measure H) (c : ℝ) (f : G → ℝ) :
    normalWeilAvg μH (c • f) = c • normalWeilAvg μH f := by
  by_cases hμ : μH.IsMulLeftInvariant
  · have : μH.IsMulLeftInvariant := hμ
    ext q
    induction q using QuotientGroup.induction_on with
    | H x =>
      simp only [Pi.smul_apply, smul_eq_mul, normalWeilAvg_mk]
      exact integral_const_mul c _
  · simp [normalWeilAvg_of_not_isMulLeftInvariant hμ]

private lemma normalWeilAvg_nonneg {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} (μH : Measure H) {f : G → ℝ} (hf : 0 ≤ f) (q : G ⧸ H) :
    0 ≤ normalWeilAvg μH f q := by
  by_cases hμ : μH.IsMulLeftInvariant
  · have : μH.IsMulLeftInvariant := hμ
    induction q using QuotientGroup.induction_on with
    | H x =>
      rw [normalWeilAvg_mk]
      exact integral_nonneg fun y ↦ hf (x * y.1)
  · simp [normalWeilAvg_of_not_isMulLeftInvariant hμ]

private lemma normalWeilAvg_mono {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {H : Subgroup G} (hH : IsClosed (H : Set G))
    (μH : Measure H) [IsFiniteMeasureOnCompacts μH]
    {f₁ f₂ : G → ℝ} (hf₁ : Continuous f₁) (hc₁ : HasCompactSupport f₁)
    (hf₂ : Continuous f₂) (hc₂ : HasCompactSupport f₂) (hle : f₁ ≤ f₂) (q : G ⧸ H) :
    normalWeilAvg μH f₁ q ≤ normalWeilAvg μH f₂ q := by
  by_cases hμ : μH.IsMulLeftInvariant
  · have : μH.IsMulLeftInvariant := hμ
    induction q using QuotientGroup.induction_on with
    | H x =>
      rw [normalWeilAvg_mk, normalWeilAvg_mk]
      exact integral_mono (integrable_normalWeilAvg_slice hH hf₁ hc₁ x)
        (integrable_normalWeilAvg_slice hH hf₂ hc₂ x) fun y ↦ hle (x * y.1)
  · simp [normalWeilAvg_of_not_isMulLeftInvariant hμ]

end NormalWeilAvg

section RieszMarkovConstruction

/-- Positive linear functional $f \mapsto \int_{G/H} \mathrm{avg}_H(f)\,d\mu_{G/H}$ on
$C_c(G, \mathbb{R})$ induced by a closed normal subgroup $H \trianglelefteq G$. -/
noncomputable def normalWeilLinearMap {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} [H.Normal] (μH : Measure H) [IsFiniteMeasureOnCompacts μH]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (μQ : Measure (G ⧸ H)) [IsFiniteMeasureOnCompacts μQ]
    (hH : IsClosed (H : Set G)) : C_c(G, ℝ) →ₚ[ℝ] ℝ where
  toFun f := ∫ q, normalWeilAvg μH f q ∂μQ
  map_add' f₁ f₂ := by
    have h1 :=
      (f₁.continuous.normalWeilAvg μH f₁.hasCompactSupport hH).integrable_of_hasCompactSupport
        (μ := μQ) (f₁.hasCompactSupport.normalWeilAvg μH hH)
    have h2 :=
      (f₂.continuous.normalWeilAvg μH f₂.hasCompactSupport hH).integrable_of_hasCompactSupport
        (μ := μQ) (f₂.hasCompactSupport.normalWeilAvg μH hH)
    have heq : normalWeilAvg μH (⇑(f₁ + f₂)) = normalWeilAvg μH f₁ + normalWeilAvg μH f₂ :=
      normalWeilAvg_add hH μH f₁.continuous f₁.hasCompactSupport f₂.continuous f₂.hasCompactSupport
    rw [heq]
    exact integral_add h1 h2
  map_smul' c f := by
    have heq : normalWeilAvg μH (⇑(c • f)) = c • normalWeilAvg μH f := normalWeilAvg_smul μH c f
    rw [heq, RingHom.id_apply, smul_eq_mul]
    exact integral_const_mul c _
  monotone' f₁ f₂ hle := by
    dsimp only
    have h1 :=
      (f₁.continuous.normalWeilAvg μH f₁.hasCompactSupport hH).integrable_of_hasCompactSupport
        (μ := μQ) (f₁.hasCompactSupport.normalWeilAvg μH hH)
    have h2 :=
      (f₂.continuous.normalWeilAvg μH f₂.hasCompactSupport hH).integrable_of_hasCompactSupport
        (μ := μQ) (f₂.hasCompactSupport.normalWeilAvg μH hH)
    exact integral_mono h1 h2 fun q ↦
      normalWeilAvg_mono hH μH f₁.continuous f₁.hasCompactSupport
        f₂.continuous f₂.hasCompactSupport hle q

/-- Riesz–Markov–Kakutani Borel measure on a locally compact Hausdorff group $G$ representing
`normalWeilLinearMap μH μQ hH`. -/
noncomputable def normalWeilMeasure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} [H.Normal] (μH : Measure H) [IsFiniteMeasureOnCompacts μH]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (μQ : Measure (G ⧸ H)) [IsFiniteMeasureOnCompacts μQ]
    (hH : IsClosed (H : Set G)) : Measure G :=
  RealRMK.rieszMeasure (normalWeilLinearMap μH μQ hH)

/-- `normalWeilMeasure` is a regular Borel measure on $G$. -/
instance regular_normalWeilMeasure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} [H.Normal] (μH : Measure H) [IsFiniteMeasureOnCompacts μH]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (μQ : Measure (G ⧸ H)) [IsFiniteMeasureOnCompacts μQ]
    (hH : IsClosed (H : Set G)) : (normalWeilMeasure μH μQ hH).Regular :=
  RealRMK.regular_rieszMeasure (normalWeilLinearMap μH μQ hH)

/-- Integration of $f \in C_c(G, \mathbb{R})$ against `normalWeilMeasure` equals the iterated
integral $\int_{G/H} \mathrm{avg}_H(f)\,d\mu_{G/H}$. -/
theorem integral_normalWeilMeasure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} [H.Normal] (μH : Measure H) [IsFiniteMeasureOnCompacts μH]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (μQ : Measure (G ⧸ H)) [IsFiniteMeasureOnCompacts μQ]
    (hH : IsClosed (H : Set G)) (f : C_c(G, ℝ)) :
    ∫ x, f x ∂(normalWeilMeasure μH μQ hH) = ∫ q, normalWeilAvg μH f q ∂μQ :=
  RealRMK.integral_rieszMeasure (normalWeilLinearMap μH μQ hH) f

/-- `normalWeilMeasure` is a left Haar measure on $G$ whenever $H \trianglelefteq G$ is a closed
normal subgroup and $\mu_H, \mu_{G/H}$ are Haar measures. -/
instance isHaarMeasure_normalWeilMeasure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} [H.Normal] (μH : Measure H) [μH.IsHaarMeasure]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (μQ : Measure (G ⧸ H)) [μQ.IsHaarMeasure]
    (hH : IsClosed (H : Set G)) : (normalWeilMeasure μH μQ hH).IsHaarMeasure := by
  let ν : Measure G := normalWeilMeasure μH μQ hH
  have hinv : ν.IsMulLeftInvariant := by
    refine ⟨fun g ↦ ?_⟩
    have hreg : (ν.map (g * ·)).Regular :=
      Measure.Regular.map (μ := ν) (Homeomorph.mulLeft g)
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    have hmap : ∫ x, f x ∂(ν.map (g * ·)) = ∫ x, f (g * x) ∂ν :=
      (Homeomorph.mulLeft g).measurableEmbedding.integral_map (μ := ν) (g := f)
    let fg : C_c(G, ℝ) :=
      ⟨⟨fun x ↦ f (g * x), f.continuous.comp (continuous_const.mul continuous_id)⟩,
        f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft g)⟩
    rw [hmap, show ∫ x, f (g * x) ∂ν = ∫ x, fg x ∂ν from rfl,
      integral_normalWeilMeasure μH μQ hH fg, integral_normalWeilMeasure μH μQ hH f]
    have havg : normalWeilAvg μH (⇑fg) = fun q ↦ normalWeilAvg μH f (QuotientGroup.mk g * q) := by
      ext q
      change normalWeilAvg μH (fun x ↦ f (g * x)) q = normalWeilAvg μH f (QuotientGroup.mk g * q)
      simpa using normalWeilAvg_mul_left μH f g⁻¹ q
    rw [havg]
    exact integral_mul_left_eq_self (μ := μQ) (normalWeilAvg μH f) (QuotientGroup.mk g)
  refine { toIsMulLeftInvariant := hinv, toIsOpenPosMeasure := ⟨fun U hU ⟨x₀, hx₀⟩ hU0 ↦ ?_⟩ }
  obtain ⟨⟨φ, hφ_cont⟩, hφ_one, hφ_zero, hφ_comp, hφ_Icc⟩ :=
    exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := x₀)) hU.isClosed_compl
      (Set.disjoint_singleton_left.mpr (Set.notMem_compl_iff.mpr hx₀))
  have hφ_nn : 0 ≤ φ := fun x ↦ (hφ_Icc x).1
  have hφ_x₀ : φ x₀ ≠ 0 := by
    have h1 : φ x₀ = 1 := hφ_one rfl
    simp [h1]
  have hφ_avg_pos : 0 < normalWeilAvg μH φ (QuotientGroup.mk x₀) := by
    rw [normalWeilAvg_mk]
    have hslice_cont : Continuous fun y : H ↦ φ (x₀ * y.1) :=
      hφ_cont.comp (continuous_const.mul continuous_subtype_val)
    refine hslice_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := (1 : H))
      (HasCompactSupport.of_support_subset_isCompact
        (hH.isClosedEmbedding_subtypeVal.isCompact_preimage
          ((isCompact_singleton (x := x₀⁻¹)).mul hφ_comp))
        fun y hy ↦ ⟨x₀⁻¹, rfl, x₀ * y.1, subset_tsupport φ hy, by group⟩)
      (fun y ↦ hφ_nn _) (by simpa using hφ_x₀)
  have hΛ_pos : 0 < ∫ q, normalWeilAvg μH φ q ∂μQ :=
    (hφ_cont.normalWeilAvg μH hφ_comp hH).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (hφ_comp.normalWeilAvg μH hH) (normalWeilAvg_nonneg μH hφ_nn) hφ_avg_pos.ne'
  have hν_eq : ∫ x, φ x ∂ν = ∫ q, normalWeilAvg μH φ q ∂μQ :=
    integral_normalWeilMeasure μH μQ hH ⟨⟨φ, hφ_cont⟩, hφ_comp⟩
  have hle : ∫ x, φ x ∂ν ≤ 0 := by
    have h0 : ∀ᵐ x ∂ν, φ x = 0 := by
      refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) hU0)
      by_contra hxU
      exact hx (hφ_zero (Set.mem_compl hxU))
    rw [integral_eq_zero_of_ae h0]
  linarith

end RieszMarkovConstruction

section WeilFactor

/-- Canonical Weil quotient normalization factor $c(\mu_G, \mu_H, \mu_{G/H})$ defined via the
fixed compactly supported test function from `exists_continuous_nonneg_pos (1 : G)` so that
$\int_G f\,d\mu_G = c \int_{G/H} \mathrm{avg}_H(f)\,d\mu_{G/H}$
for all $f \in C_c(G, \mathbb{R})$. -/
noncomputable def normalWeilFactor {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} [MeasurableSpace (G ⧸ H)]
    (μG : Measure G) (μH : Measure H) (μQ : Measure (G ⧸ H)) : ℝ :=
  let g₀ : C(G, ℝ) := (exists_continuous_nonneg_pos (1 : G)).choose
  (∫ x, g₀ x ∂μG) / (∫ q, normalWeilAvg μH g₀ q ∂μQ)

private lemma exists_proportional_normalWeilAvg_t2 {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} [H.Normal] (hH : IsClosed (H : Set G))
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (μG : Measure G) [μG.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure]
    (μQ : Measure (G ⧸ H)) [μQ.IsHaarMeasure] :
    ∃ c : ℝ, ∀ f : G → ℝ, Continuous f → HasCompactSupport f →
      ∫ x, f x ∂μG = c * ∫ q, normalWeilAvg μH f q ∂μQ := by
  let ν : Measure G := normalWeilMeasure μH μQ hH
  obtain ⟨c₀, hc₀⟩ := Measure.exists_integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport μG ν
  refine ⟨(c₀ : ℝ), fun f hf hfc ↦ ?_⟩
  have h1 := hc₀ f hf hfc
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul] at h1
  have h2 : ∫ x, f x ∂ν = ∫ q, normalWeilAvg μH f q ∂μQ :=
    integral_normalWeilMeasure μH μQ hH ⟨⟨f, hf⟩, hfc⟩
  rwa [h2] at h1

private lemma exists_proportional_normalWeilAvg {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} [H.Normal] (hH : IsClosed (H : Set G))
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (μG : Measure G) [μG.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure]
    (μQ : Measure (G ⧸ H)) [μQ.IsHaarMeasure] :
    ∃ c : ℝ, ∀ f : G → ℝ, Continuous f → HasCompactSupport f →
      ∫ x, f x ∂μG = c * ∫ q, normalWeilAvg μH f q ∂μQ := by
  let N₀ : Subgroup G := (⊥ : Subgroup G).topologicalClosure
  have hN₀_norm : N₀.Normal := Subgroup.is_normal_topologicalClosure (⊥ : Subgroup G)
  have hN₀_cl : IsClosed (N₀ : Set G) := Subgroup.isClosed_topologicalClosure (⊥ : Subgroup G)
  have hN₀_comp : IsCompact (N₀ : Set G) := isCompact_topologicalClosure_bot
  let G₀ := G ⧸ N₀
  let π : G →* G₀ := QuotientGroup.mk' N₀
  have hπ_oq : IsOpenQuotientMap (π : G → G₀) := QuotientGroup.isOpenQuotientMap_mk
  have _ : T3Space G₀ := QuotientGroup.instT3Space N₀
  have hN₀_le_H : N₀ ≤ H :=
    Subgroup.topologicalClosure_minimal (⊥ : Subgroup G) bot_le hH
  let H₀ : Subgroup G₀ := H.map π
  have hH₀_norm : H₀.Normal :=
    Subgroup.Normal.map ‹H.Normal› (f := π) (QuotientGroup.mk'_surjective N₀)
  have hH₀_cl : IsClosed (H₀ : Set G₀) := by
    rw [← hπ_oq.isQuotientMap.isClosed_preimage]
    have hpre : (π : G → G₀) ⁻¹' (H₀ : Set G₀) = (H : Set G) := by
      ext x
      simp only [Set.mem_preimage, SetLike.mem_coe, H₀, Subgroup.mem_map, π]
      refine ⟨fun ⟨y, hyH, hyx⟩ ↦ ?_, fun hxH ↦ ⟨x, hxH, rfl⟩⟩
      have hmem : y⁻¹ * x ∈ H := hN₀_le_H (QuotientGroup.eq.mp hyx)
      simpa using H.mul_mem hyH hmem
    rwa [hpre]
  let πH : H →* H₀ :=
    { toFun := fun x ↦ ⟨π x.1, x.1, x.2, rfl⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun a b ↦ Subtype.ext (map_mul π a.1 b.1) }
  have hπH_surj : Function.Surjective πH := fun ⟨_, x, hxH, rfl⟩ ↦ ⟨⟨x, hxH⟩, rfl⟩
  have hπH_cont : Continuous πH :=
    continuous_induced_rng.mpr (hπ_oq.continuous.comp continuous_subtype_val)
  have hπH_open : IsOpenMap πH := by
    intro U hUo
    obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
    rw [isOpen_induced_iff]
    refine ⟨(π : G → G₀) '' V, hπ_oq.isOpenMap V hVo, ?_⟩
    ext ⟨y, hyH₀⟩
    simp only [Set.mem_preimage, Set.mem_image, Subtype.exists, exists_and_left]
    refine ⟨fun ⟨v, hvV, hvy⟩ ↦ ?_,
      fun ⟨x, hxV, hxH, hxy⟩ ↦ ⟨x, hxV, congrArg Subtype.val hxy⟩⟩
    obtain ⟨h, hhH, rfl⟩ := hyH₀
    have hvh : v⁻¹ * h ∈ H := hN₀_le_H (QuotientGroup.eq.mp hvy)
    have hvH : v ∈ H := by simpa using H.mul_mem hhH (H.inv_mem hvh)
    exact ⟨v, hvV, hvH, Subtype.ext hvy⟩
  let eQ : (G₀ ⧸ H₀) ≃* (G ⧸ H) :=
    QuotientGroup.quotientQuotientEquivQuotient N₀ H hN₀_le_H
  have hq₀ : IsOpenQuotientMap (QuotientGroup.mk : G₀ → G₀ ⧸ H₀) :=
    QuotientGroup.isOpenQuotientMap_mk
  have heQ_cont : Continuous eQ :=
    (hq₀.comp hπ_oq).isQuotientMap.continuous_iff.mpr QuotientGroup.continuous_mk
  have heQ_symm_cont : Continuous eQ.symm :=
    (QuotientGroup.isOpenQuotientMap_mk (N := H)).isQuotientMap.continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp hπ_oq.continuous)
  let heQ : (G₀ ⧸ H₀) ≃ₜ* (G ⧸ H) :=
    { eQ with
      continuous_toFun := heQ_cont
      continuous_invFun := heQ_symm_cont }
  have : LocallyCompactSpace ↥H := hH.locallyCompactSpace
  borelize G₀ (G₀ ⧸ H₀)
  let μG₀ : Measure G₀ := μG.map π
  let μH₀ : Measure H₀ := μH.map πH
  let μQ₀ : Measure (G₀ ⧸ H₀) := μQ.map heQ.symm
  have hμG₀_inv : μG₀.IsMulLeftInvariant := ⟨fun g₀ ↦ by
    obtain ⟨g, rfl⟩ := hπ_oq.surjective g₀
    rw [Measure.map_map (by fun_prop) hπ_oq.continuous.measurable]
    have hcomp : ((π g * ·) ∘ (π : G → G₀)) = ((π : G → G₀) ∘ (g * ·)) :=
      funext fun x ↦ by simp [map_mul]
    rw [hcomp, ← Measure.map_map hπ_oq.continuous.measurable (by fun_prop),
      map_mul_left_eq_self]⟩
  have hμG₀_fin : IsFiniteMeasureOnCompacts μG₀ := ⟨fun K₀ hK₀ ↦ by
    obtain ⟨C, hC_comp, hC_cov⟩ :=
      exists_isCompact_subset_image_of_isOpenQuotientMap hπ_oq hK₀
    rw [Measure.map_apply hπ_oq.continuous.measurable hK₀.measurableSet]
    refine lt_of_le_of_lt (measure_mono fun x hx ↦ ?_)
      (hC_comp.mul hN₀_comp).measure_lt_top
    obtain ⟨c, hcC, hcx⟩ := hC_cov hx
    exact ⟨c, hcC, c⁻¹ * x, QuotientGroup.eq.mp hcx, by group⟩⟩
  have hμG₀_pos : μG₀.IsOpenPosMeasure := ⟨fun U₀ hU₀ hU₀ne ↦ by
    rw [Measure.map_apply hπ_oq.continuous.measurable hU₀.measurableSet]
    obtain ⟨y₀, hy₀⟩ := hU₀ne
    obtain ⟨x₀, rfl⟩ := hπ_oq.surjective y₀
    exact ((hU₀.preimage hπ_oq.continuous).measure_pos μG ⟨x₀, hy₀⟩).ne'⟩
  have hμG₀ : μG₀.IsHaarMeasure :=
    { toIsMulLeftInvariant := hμG₀_inv
      toIsFiniteMeasureOnCompacts := hμG₀_fin
      toIsOpenPosMeasure := hμG₀_pos }
  have hμH₀_inv : μH₀.IsMulLeftInvariant := ⟨fun h₀ ↦ by
    obtain ⟨h, rfl⟩ := hπH_surj h₀
    rw [Measure.map_map (by fun_prop) hπH_cont.measurable]
    have hcomp : ((πH h * ·) ∘ (πH : H → H₀)) = ((πH : H → H₀) ∘ (h * ·)) :=
      funext fun x ↦ by simp [map_mul]
    rw [hcomp, ← Measure.map_map hπH_cont.measurable (by fun_prop),
      map_mul_left_eq_self]⟩
  have hμH₀_fin : IsFiniteMeasureOnCompacts μH₀ := ⟨fun K₀ hK₀ ↦ by
    obtain ⟨C, hC_comp, hC_cov⟩ :=
      exists_isCompact_subset_image_of_isOpenQuotientMap ⟨hπH_surj, hπH_cont, hπH_open⟩ hK₀
    rw [Measure.map_apply hπH_cont.measurable hK₀.measurableSet]
    let K_H : Set H := Subtype.val ⁻¹' ((Subtype.val '' C) * (N₀ : Set G))
    have hKH_comp : IsCompact K_H :=
      hH.isClosedEmbedding_subtypeVal.isCompact_preimage
        ((hC_comp.image continuous_subtype_val).mul hN₀_comp)
    refine lt_of_le_of_lt (measure_mono fun y hy ↦ ?_) hKH_comp.measure_lt_top
    obtain ⟨c, hcC, hcy⟩ := hC_cov hy
    have hcy' : π c.1 = π y.1 := congrArg Subtype.val hcy
    exact ⟨c.1, ⟨c, hcC, rfl⟩, c.1⁻¹ * y.1, QuotientGroup.eq.mp hcy', by group⟩⟩
  have hμH₀_pos : μH₀.IsOpenPosMeasure := ⟨fun U₀ hU₀ hU₀ne ↦ by
    rw [Measure.map_apply hπH_cont.measurable hU₀.measurableSet]
    obtain ⟨y₀, hy₀⟩ := hU₀ne
    obtain ⟨x₀, rfl⟩ := hπH_surj y₀
    exact ((hU₀.preimage hπH_cont).measure_pos μH ⟨x₀, hy₀⟩).ne'⟩
  have hμH₀ : μH₀.IsHaarMeasure :=
    { toIsMulLeftInvariant := hμH₀_inv
      toIsFiniteMeasureOnCompacts := hμH₀_fin
      toIsOpenPosMeasure := hμH₀_pos }
  have hμQ₀ : μQ₀.IsHaarMeasure := heQ.symm.isHaarMeasure_map μQ
  obtain ⟨c, hc⟩ := exists_proportional_normalWeilAvg_t2 hH₀_cl μG₀ μH₀ μQ₀
  refine ⟨c, fun f hf hfc ↦ ?_⟩
  have hconst : ∀ x₁ x₂ : G, QuotientGroup.leftRel N₀ x₁ x₂ → f x₁ = f x₂ := by
    intro x₁ x₂ hrel
    have hrel' : x₁⁻¹ * x₂ ∈ (N₀ : Set G) := QuotientGroup.leftRel_apply.mp hrel
    have hmem : x₁⁻¹ * x₂ ∈ _root_.closure ({1} : Set G) := by
      rwa [Subgroup.coe_topologicalClosure_bot] at hrel'
    have hcl_set : IsClosed {z : G | f (x₁ * z) = f x₁} :=
      isClosed_eq (hf.comp (continuous_const.mul continuous_id)) continuous_const
    have hsub : _root_.closure ({1} : Set G) ⊆ {z : G | f (x₁ * z) = f x₁} :=
      closure_minimal (Set.singleton_subset_iff.mpr (by simp)) hcl_set
    have heq1 : f (x₁ * (x₁⁻¹ * x₂)) = f x₁ := hsub hmem
    simpa [mul_inv_cancel_left] using heq1.symm
  let φ : G₀ → ℝ := Quotient.lift f hconst
  have hφ_cont : Continuous φ := hπ_oq.isQuotientMap.continuous_iff.mpr hf
  have hφ_comp : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (hfc.image hπ_oq.continuous) fun y hy ↦ by
      obtain ⟨x, rfl⟩ := hπ_oq.surjective y
      exact ⟨x, subset_tsupport f hy, rfl⟩
  have hLHS : ∫ x, f x ∂μG = ∫ y, φ y ∂μG₀ :=
    (integral_map hπ_oq.continuous.aemeasurable hφ_cont.aestronglyMeasurable).symm
  have havg_eq : ∀ q₀ : G₀ ⧸ H₀,
      normalWeilAvg μH₀ φ q₀ = normalWeilAvg μH f (heQ q₀) := by
    intro q₀
    induction q₀ using QuotientGroup.induction_on with
    | H y =>
      obtain ⟨x, rfl⟩ := hπ_oq.surjective y
      have heQ_mk : heQ (QuotientGroup.mk (π x)) = QuotientGroup.mk x := rfl
      rw [heQ_mk, normalWeilAvg_mk, normalWeilAvg_mk]
      exact integral_map hπH_cont.aemeasurable
        (hφ_cont.comp (continuous_const.mul continuous_subtype_val)).aestronglyMeasurable
  have hRHS : ∫ q, normalWeilAvg μH f q ∂μQ = ∫ q₀, normalWeilAvg μH₀ φ q₀ ∂μQ₀ := by
    have hm : ∫ q₀, normalWeilAvg μH₀ φ q₀ ∂μQ₀ =
        ∫ q, normalWeilAvg μH₀ φ (heQ.symm q) ∂μQ :=
      integral_map heQ.symm.continuous.aemeasurable
        (hφ_cont.normalWeilAvg μH₀ hφ_comp hH₀_cl).aestronglyMeasurable
    rw [hm]
    congr with q
    rw [havg_eq, ContinuousMulEquiv.apply_symm_apply]
  rw [hLHS, hRHS, hc φ hφ_cont hφ_comp]

private lemma integral_normalWeilAvg_default_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} [H.Normal]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (μH : Measure H) [μH.IsHaarMeasure]
    (μQ : Measure (G ⧸ H)) [μQ.IsHaarMeasure]
    (hH : IsClosed (H : Set G)) :
    0 < ∫ q, normalWeilAvg μH (exists_continuous_nonneg_pos (1 : G)).choose q ∂μQ := by
  let g₀ : C(G, ℝ) := (exists_continuous_nonneg_pos (1 : G)).choose
  obtain ⟨hg₀_comp, hg₀_nn, hg₀_one⟩ := (exists_continuous_nonneg_pos (1 : G)).choose_spec
  have havg_pos : 0 < normalWeilAvg μH g₀ (QuotientGroup.mk 1) := by
    rw [normalWeilAvg_mk]
    have hslice_cont : Continuous fun y : H ↦ g₀ (1 * y.1) :=
      g₀.continuous.comp (continuous_const.mul continuous_subtype_val)
    refine hslice_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := (1 : H))
      (HasCompactSupport.of_support_subset_isCompact
        (hH.isClosedEmbedding_subtypeVal.isCompact_preimage
          ((isCompact_singleton (x := (1 : G)⁻¹)).mul hg₀_comp))
        fun y hy ↦ ⟨(1 : G)⁻¹, rfl, 1 * y.1, subset_tsupport g₀ hy, by group⟩)
      (fun y ↦ hg₀_nn _) (by simpa using hg₀_one)
  exact (g₀.continuous.normalWeilAvg μH
    hg₀_comp hH).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (hg₀_comp.normalWeilAvg μH hH) (normalWeilAvg_nonneg μH hg₀_nn) havg_pos.ne'

/-- **Weil's quotient integral formula** for a closed normal subgroup $H \trianglelefteq G$:
for every compactly supported continuous function $f : G \to \mathbb{R}$,
$\int_G f(x)\,d\mu_G(x) = c(\mu_G, \mu_H, \mu_{G/H})
\int_{G/H} \mathrm{avg}_H(f)(q)\,d\mu_{G/H}(q)$. -/
theorem integral_eq_normalWeilFactor_mul_integral_normalWeilAvg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} [H.Normal]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (μG : Measure G) [μG.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure]
    (μQ : Measure (G ⧸ H)) [μQ.IsHaarMeasure]
    (hH : IsClosed (H : Set G))
    {f : G → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∫ x, f x ∂μG = normalWeilFactor μG μH μQ * ∫ q, normalWeilAvg μH f q ∂μQ := by
  obtain ⟨c, hc⟩ := exists_proportional_normalWeilAvg hH μG μH μQ
  let g₀ : C(G, ℝ) := (exists_continuous_nonneg_pos (1 : G)).choose
  obtain ⟨hg₀_comp, -, -⟩ := (exists_continuous_nonneg_pos (1 : G)).choose_spec
  have hQ_pos : 0 < ∫ q, normalWeilAvg μH g₀ q ∂μQ :=
    integral_normalWeilAvg_default_pos μH μQ hH
  have hc_eq : normalWeilFactor μG μH μQ = c := by
    dsimp only [normalWeilFactor]
    change (∫ x, g₀ x ∂μG) / (∫ q, normalWeilAvg μH g₀ q ∂μQ) = c
    rw [hc g₀ g₀.continuous hg₀_comp, mul_div_cancel_right₀ _ hQ_pos.ne']
  rw [hc_eq]
  exact hc f hf hfc

/-- The Weil normalization factor $c(\mu_G, \mu_H, \mu_{G/H})$ is strictly positive. -/
theorem normalWeilFactor_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} [H.Normal]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (μG : Measure G) [μG.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure]
    (μQ : Measure (G ⧸ H)) [μQ.IsHaarMeasure]
    (hH : IsClosed (H : Set G)) :
    0 < normalWeilFactor μG μH μQ := by
  let g₀ : C(G, ℝ) := (exists_continuous_nonneg_pos (1 : G)).choose
  obtain ⟨hg₀_comp, hg₀_nn, hg₀_one⟩ := (exists_continuous_nonneg_pos (1 : G)).choose_spec
  have hG_pos : 0 < ∫ x, g₀ x ∂μG :=
    g₀.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hg₀_comp hg₀_nn hg₀_one
  exact div_pos hG_pos (integral_normalWeilAvg_default_pos μH μQ hH)

/-- Uniqueness of the Weil normalization factor in Weil's quotient integral formula. -/
theorem normalWeilFactor_unique
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} [H.Normal]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (μG : Measure G) [μG.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure]
    (μQ : Measure (G ⧸ H)) [μQ.IsHaarMeasure]
    (hH : IsClosed (H : Set G)) {c : ℝ}
    (hc : ∀ f : G → ℝ, Continuous f → HasCompactSupport f →
      ∫ x, f x ∂μG = c * ∫ q, normalWeilAvg μH f q ∂μQ) :
    c = normalWeilFactor μG μH μQ := by
  let g₀ : C(G, ℝ) := (exists_continuous_nonneg_pos (1 : G)).choose
  obtain ⟨hg₀_comp, -, -⟩ := (exists_continuous_nonneg_pos (1 : G)).choose_spec
  have hQ_pos : 0 < ∫ q, normalWeilAvg μH g₀ q ∂μQ :=
    integral_normalWeilAvg_default_pos μH μQ hH
  have h1 := hc g₀ g₀.continuous hg₀_comp
  have h2 := integral_eq_normalWeilFactor_mul_integral_normalWeilAvg μG μH μQ hH
    g₀.continuous hg₀_comp
  exact mul_right_cancel₀ hQ_pos.ne' (h1.symm.trans h2)

/-- The normal factor subgroup $H \times \{1\}$ inside a direct product $H \times Q$. -/
abbrev prodFstSubgroup (H Q : Type*) [Group H] [Group Q] : Subgroup (H × Q) :=
  Subgroup.prod ⊤ ⊥

/-- Canonical topological group isomorphism $H \times \{1\} \simeq_t^* H$ inside $H \times Q$. -/
noncomputable def prodFstSubgroupEquiv (H Q : Type*) [Group H] [TopologicalSpace H]
    [Group Q] [TopologicalSpace Q] :
    ↥(prodFstSubgroup H Q) ≃ₜ* H where
  toFun x := x.1.1
  invFun h := ⟨(h, 1), ⟨trivial, rfl⟩⟩
  left_inv x := by
    rcases x with ⟨⟨h, q⟩, ⟨_, hq⟩⟩
    change q ∈ (⊥ : Subgroup Q) at hq
    rw [Subgroup.mem_bot] at hq
    subst hq
    rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := continuous_induced_rng.mpr (continuous_id.prodMk continuous_const)

/-- Canonical topological group isomorphism $(H \times Q) / (H \times \{1\}) \simeq_t^* Q$. -/
noncomputable def prodQuotSndEquiv (H Q : Type*) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] :
    ((H × Q) ⧸ prodFstSubgroup H Q) ≃ₜ* Q where
  toFun := Quotient.lift (fun p : H × Q ↦ p.2) fun a b hab ↦ by
    change QuotientGroup.leftRel _ a b at hab
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_prod] at hab
    simpa [inv_mul_eq_one] using hab.2
  invFun q := QuotientGroup.mk (1, q)
  left_inv r := by
    induction r using QuotientGroup.induction_on with
    | H p =>
      refine QuotientGroup.eq.mpr ?_
      rw [Subgroup.mem_prod]
      exact ⟨trivial, by simp⟩
  right_inv _ := rfl
  map_mul' r₁ r₂ := by
    induction r₁ using QuotientGroup.induction_on with
    | H p₁ =>
      induction r₂ using QuotientGroup.induction_on with
      | H p₂ =>
        rw [← QuotientGroup.mk_mul]
        rfl
  continuous_toFun :=
    QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr continuous_snd
  continuous_invFun :=
    QuotientGroup.continuous_mk.comp (continuous_const.prodMk continuous_id)

/-- On a direct product $H \times Q$ equipped with product Haar measure $\mu_H \otimes \mu_Q$, the
Weil normalization factor equals $1$. -/
theorem normalWeilFactor_prod
    {H Q : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [LocallyCompactSpace Q]
    [T1Space Q] [SecondCountableTopology Q] [MeasurableSpace Q] [BorelSpace Q]
    [MeasurableSpace ((H × Q) ⧸ prodFstSubgroup H Q)]
    [BorelSpace ((H × Q) ⧸ prodFstSubgroup H Q)]
    (μH : Measure H) [μH.IsHaarMeasure]
    (μQ : Measure Q) [μQ.IsHaarMeasure] :
    normalWeilFactor (μH.prod μQ) (μH.map (prodFstSubgroupEquiv H Q).symm)
      (μQ.map (prodQuotSndEquiv H Q).symm) = 1 := by
  let N : Subgroup (H × Q) := prodFstSubgroup H Q
  have hN_norm : N.Normal := by
    refine ⟨fun n hn g ↦ ?_⟩
    rw [Subgroup.mem_prod] at hn ⊢
    have hn2 : n.2 = 1 := Subgroup.mem_bot.mp hn.2
    exact ⟨trivial, Subgroup.mem_bot.mpr (by simp [hn2])⟩
  have hN_cl : IsClosed (N : Set (H × Q)) := by
    have : (N : Set (H × Q)) = Set.univ ×ˢ ({1} : Set Q) := by
      ext ⟨h, q⟩
      simp [N, Subgroup.mem_prod]
    rw [this]
    exact isClosed_univ.prod isClosed_singleton
  have hμH' : (μH.map (prodFstSubgroupEquiv H Q).symm).IsHaarMeasure :=
    (prodFstSubgroupEquiv H Q).symm.isHaarMeasure_map μH
  have hμQ' : (μQ.map (prodQuotSndEquiv H Q).symm).IsHaarMeasure :=
    (prodQuotSndEquiv H Q).symm.isHaarMeasure_map μQ
  symm
  refine normalWeilFactor_unique (μH.prod μQ) _ _ hN_cl fun f hf hfc ↦ ?_
  rw [one_mul]
  have hf_int : Integrable f (μH.prod μQ) := hf.integrable_of_hasCompactSupport hfc
  rw [integral_prod f hf_int, integral_integral_swap (f := fun h q ↦ f (h, q)) hf_int]
  have hQ_map : ∫ r, normalWeilAvg (μH.map (prodFstSubgroupEquiv H Q).symm) f r
      ∂(μQ.map (prodQuotSndEquiv H Q).symm) =
      ∫ q : Q, normalWeilAvg (μH.map (prodFstSubgroupEquiv H Q).symm) f
        ((prodQuotSndEquiv H Q).symm q) ∂μQ :=
    integral_map (prodQuotSndEquiv H Q).symm.continuous.aemeasurable
      (hf.normalWeilAvg _ hfc hN_cl).aestronglyMeasurable
  rw [hQ_map]
  congr with q
  symm
  change normalWeilAvg (μH.map (prodFstSubgroupEquiv H Q).symm) f (QuotientGroup.mk (1, q)) =
    ∫ h : H, f (h, q) ∂μH
  rw [normalWeilAvg_mk]
  have hH_map : ∫ y : N, f ((1, q) * y.1) ∂(μH.map (prodFstSubgroupEquiv H Q).symm) =
      ∫ h : H, f ((1, q) * ((prodFstSubgroupEquiv H Q).symm h).1) ∂μH :=
    integral_map (prodFstSubgroupEquiv H Q).symm.continuous.aemeasurable
      (hf.comp (continuous_const.mul continuous_subtype_val)).aestronglyMeasurable
  rw [hH_map]
  congr with h
  change f ((1, q) * (h, 1)) = f (h, q)
  simp

end WeilFactor

section NormalUnimodular

/-- **Unimodularity of closed normal subgroups**: every closed normal subgroup $H \trianglelefteq G$
of a locally compact unimodular topological group $G$ is unimodular. -/
theorem IsUnimodularGroup.subgroup_of_normal
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (hG : IsUnimodularGroup G) {H : Subgroup G} [H.Normal] (hH : IsClosed (H : Set G)) :
    @IsUnimodularGroup ↥H _ _ _ hH.locallyCompactSpace := by
  have : LocallyCompactSpace ↥H := hH.locallyCompactSpace
  borelize G (G ⧸ H)
  let μG : Measure G := Measure.haar
  let μH : Measure H := Measure.haar
  let μQ : Measure (G ⧸ H) := Measure.haar
  obtain ⟨⟨f, hf_cont⟩, hf_comp, hf_nn, hf_one⟩ := exists_continuous_nonneg_pos (1 : G)
  have hf_pos : 0 < ∫ x, f x ∂μG :=
    hf_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hf_comp hf_nn hf_one
  intro h₀
  let fh₀ : G → ℝ := fun x ↦ f (x * h₀.1)
  have hfh₀_cont : Continuous fh₀ := hf_cont.comp (continuous_id.mul continuous_const)
  have hfh₀_comp : HasCompactSupport fh₀ := hf_comp.comp_homeomorph (Homeomorph.mulRight h₀.1)
  have havg_eq : ∀ q : G ⧸ H,
      normalWeilAvg μH fh₀ q = (Measure.modularCharacter h₀ : ℝ) * normalWeilAvg μH f q := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      rw [normalWeilAvg_mk, normalWeilAvg_mk]
      have hslice_cont : Continuous fun y : H ↦ f (x * y.1) :=
        hf_cont.comp (continuous_const.mul continuous_subtype_val)
      have hslice_comp : HasCompactSupport fun y : H ↦ f (x * y.1) :=
        HasCompactSupport.of_support_subset_isCompact
          (hH.isClosedEmbedding_subtypeVal.isCompact_preimage
            ((isCompact_singleton (x := x⁻¹)).mul hf_comp))
          fun y hy ↦ ⟨x⁻¹, rfl, x * y.1, subset_tsupport f hy, by group⟩
      have htr := TauCeti.integral_mul_right_eq_modularCharacter_smul (μ := μH)
        hslice_cont hslice_comp h₀
      rw [smul_eq_mul] at htr
      simpa [fh₀, mul_assoc] using htr
  have hG_tr : ∫ x, fh₀ x ∂μG = ∫ x, f x ∂μG := by
    have htr := TauCeti.integral_mul_right_eq_modularCharacter_smul (μ := μG)
      hf_cont hf_comp h₀.1
    rw [hG h₀.1, NNReal.coe_one, one_smul] at htr
    exact htr
  have h1 := integral_eq_normalWeilFactor_mul_integral_normalWeilAvg μG μH μQ hH hf_cont hf_comp
  have h2 := integral_eq_normalWeilFactor_mul_integral_normalWeilAvg μG μH μQ hH
    hfh₀_cont hfh₀_comp
  have hQ_eq : ∫ q, normalWeilAvg μH fh₀ q ∂μQ =
      (Measure.modularCharacter h₀ : ℝ) * ∫ q, normalWeilAvg μH f q ∂μQ := by
    simp_rw [havg_eq, integral_const_mul]
  rw [hG_tr, hQ_eq] at h2
  have hcalc : (Measure.modularCharacter h₀ : ℝ) * ∫ x, f x ∂μG = 1 * ∫ x, f x ∂μG := by
    calc (Measure.modularCharacter h₀ : ℝ) * ∫ x, f x ∂μG
        = (Measure.modularCharacter h₀ : ℝ) *
            (normalWeilFactor μG μH μQ * ∫ q, normalWeilAvg μH f q ∂μQ) := by rw [h1]
      _ = normalWeilFactor μG μH μQ *
            ((Measure.modularCharacter h₀ : ℝ) * ∫ q, normalWeilAvg μH f q ∂μQ) := by ring
      _ = ∫ x, f x ∂μG := h2.symm
      _ = 1 * ∫ x, f x ∂μG := (one_mul _).symm
  exact NNReal.eq (mul_right_cancel₀ hf_pos.ne' hcalc)

end NormalUnimodular

end MeasureTheory
