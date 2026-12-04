module

public import PaperLib.Dynamics.Homogeneous.Mautner
public import PaperLib.Dynamics.Homogeneous.QuotientMeasure
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.HyperbolicBruhat

/-!
# Mautner Geodesic Ergodicity and Double Ergodicity on the Hyperbolic Boundary

Building on `HyperbolicBruhat.lean`, this module establishes:

1. **Quotient Borel structure & measurable fundamental domain** (`lorentzBoostSubgroup`,
   `borelSpace_quotientGroup_of_discrete`, `exists_measurable_fundamentalDomain_op`).
2. **Mautner geodesic ergodicity** (`ergodicSMul_lorentzBoostCycle_quotientProbMeasure`,
   `ergodicSMul_lorentzBoostSubgroup_quotientProbMeasure`,
   `measure_eq_zero_or_compl_eq_zero_of_left_lattice_right_boost`).
3. **Boundary and double ergodicity for lattices** (`ergodic_sphere_prod`, `ergodic_sphere`):
   for every lattice `Γ ≤ SO⁺(n, 1)` (`n ≥ 2`), `Γ` acts ergodically on
   `(S × S, sphereMeasure × sphereMeasure)` and `(S, sphereMeasure)`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Pointwise Topology RealInnerProductSpace
open Filter Function MeasureTheory Set TopologicalSpace

namespace TauCeti

section MautnerErgodicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "V" => WithLp 2 (E × ℝ)
local notation "G" => SpecialOrthochronousLorentz (WithLp 2 (E × ℝ))
local notation "S" => Metric.sphere (0 : WithLp 2 (E × ℝ)) 1

variable (E) in
/-- The 1-parameter geodesic boost subgroup `A = {lorentzBoostSO t | t ∈ ℝ}` of `SO⁺(n, 1)`. -/
def lorentzBoostSubgroup : Subgroup G where
  carrier := Set.range (lorentzBoostSO (E := E))
  mul_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨s + t, lorentzBoostSO_add s t⟩
  one_mem' := ⟨0, Subtype.ext lorentzBoost_zero⟩
  inv_mem' := by
    rintro _ ⟨t, rfl⟩
    exact ⟨-t, Subtype.ext (lorentzBoost_inv t).symm⟩

/-- Every discrete subgroup of a `T2` locally compact second-countable Borel topological group
induces the Borel `σ`-algebra as its quotient `σ`-algebra on `H ⧸ Γ`. -/
theorem borelSpace_quotientGroup_of_discrete {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (Γ : Subgroup H) [DiscreteTopology Γ] :
    @BorelSpace (H ⧸ Γ) _ Quotient.instMeasurableSpace := by
  have hopen : IsOpenQuotientMap (QuotientGroup.mk : H → H ⧸ Γ) :=
    QuotientGroup.isOpenQuotientMap_mk
  have h1_open : IsOpen ({(1 : Γ)} : Set Γ) := isOpen_discrete _
  obtain ⟨W₀, hW₀_open, hW₀_eq⟩ := isOpen_induced_iff.mp h1_open
  have h1W₀ : (1 : H) ∈ W₀ := by
    have : (1 : Γ) ∈ Subtype.val ⁻¹' W₀ := hW₀_eq.symm ▸ rfl
    exact this
  obtain ⟨U, hU_open, h1U, hU_sub⟩ : ∃ U : Set H, IsOpen U ∧ (1 : H) ∈ U ∧
      ∀ x ∈ U, ∀ y ∈ U, x⁻¹ * y ∈ W₀ := by
    have hcont : Continuous (fun p : H × H ↦ p.1⁻¹ * p.2) :=
      continuous_fst.inv.mul continuous_snd
    have hpre : ((1 : H), (1 : H)) ∈ (fun p : H × H ↦ p.1⁻¹ * p.2) ⁻¹' W₀ := by
      simpa using h1W₀
    obtain ⟨U₁, U₂, hU₁, hU₂, h1U₁, h1U₂, hsub⟩ :=
      isOpen_prod_iff.mp (hW₀_open.preimage hcont) 1 1 hpre
    refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨h1U₁, h1U₂⟩, fun x hx y hy ↦ ?_⟩
    exact hsub (show (x, y) ∈ U₁ ×ˢ U₂ from ⟨hx.1, hy.2⟩)
  have hinj_on : ∀ g : H, InjOn (QuotientGroup.mk : H → H ⧸ Γ) ((g * ·) '' U) := by
    rintro g _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hmk
    have hmem : (g * u₁)⁻¹ * (g * u₂) ∈ Γ := QuotientGroup.eq.mp hmk
    have hsimp : (g * u₁)⁻¹ * (g * u₂) = u₁⁻¹ * u₂ := by group
    rw [hsimp] at hmem
    have hW : (⟨u₁⁻¹ * u₂, hmem⟩ : Γ) ∈ Subtype.val ⁻¹' W₀ := hU_sub u₁ hu₁ u₂ hu₂
    rw [hW₀_eq] at hW
    rw [inv_mul_eq_one.mp (congrArg Subtype.val hW)]
  obtain ⟨t, ht_cnt, hcover⟩ :=
    LindelofSpace.elim_nhds_subcover (fun g : H ↦ (g * ·) '' U) fun g ↦
      ((isOpenMap_mul_left g _ hU_open).mem_nhds ⟨1, h1U, mul_one g⟩)
  refine ⟨le_antisymm ?_ ?_⟩
  · intro A hA
    have hA_pre : @MeasurableSet H _ (QuotientGroup.mk ⁻¹' A) := measurableSet_quotient.mp hA
    have hdecomp : A = ⋃ g ∈ t, A ∩ QuotientGroup.mk '' ((g * ·) '' U) := by
      ext x
      constructor
      · intro hx
        obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
        have hmem : h ∈ ⋃ g ∈ t, (g * ·) '' U := hcover.symm ▸ trivial
        obtain ⟨g, hg, hhg⟩ := mem_iUnion₂.mp hmem
        exact mem_iUnion₂.mpr ⟨g, hg, hx, h, hhg, rfl⟩
      · intro hx
        obtain ⟨_, _, hxA, _⟩ := mem_iUnion₂.mp hx
        exact hxA
    rw [hdecomp]
    refine @MeasurableSet.biUnion _ _ (borel (H ⧸ Γ)) _ _ ht_cnt fun g _ ↦ ?_
    let Og : Set H := (g * ·) '' U
    have hOg_open : IsOpen Og := isOpenMap_mul_left g _ hU_open
    let Vg : Set (H ⧸ Γ) := QuotientGroup.mk '' Og
    have hVg_open : IsOpen Vg := hopen.isOpenMap _ hOg_open
    let e : Og ≃ₜ Vg :=
      { toFun := fun x ↦ ⟨QuotientGroup.mk x.1, x.1, x.2, rfl⟩
        invFun := fun y ↦ ⟨y.2.choose, y.2.choose_spec.1⟩
        left_inv := fun x ↦ by
          apply Subtype.ext
          let y : Vg := ⟨QuotientGroup.mk x.1, x.1, x.2, rfl⟩
          exact hinj_on g y.2.choose_spec.1 x.2 y.2.choose_spec.2
        right_inv := fun y ↦ Subtype.ext y.2.choose_spec.2
        continuous_toFun := (hopen.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := by
          rw [continuous_def]
          intro W hW
          obtain ⟨W', hW'_open, hWW'⟩ := isOpen_induced_iff.mp hW
          have himg : ((fun y : Vg ↦ (⟨y.2.choose, y.2.choose_spec.1⟩ : Og)) ⁻¹' W) =
              Subtype.val ⁻¹' (QuotientGroup.mk '' (Og ∩ W')) := by
            ext ⟨y, hy⟩
            simp only [mem_preimage, ← hWW']
            constructor
            · intro hW''
              exact ⟨hy.choose, ⟨hy.choose_spec.1, hW''⟩, hy.choose_spec.2⟩
            · rintro ⟨z, ⟨hzO, hzW⟩, hzy⟩
              have heq : hy.choose = z :=
                hinj_on g hy.choose_spec.1 hzO (hy.choose_spec.2.trans hzy.symm)
              rwa [heq]
          rw [himg]
          exact (hopen.isOpenMap _ (hOg_open.inter hW'_open)).preimage continuous_subtype_val }
    have hpre_borel : @MeasurableSet Og (borel Og)
        ((Subtype.val : Og → H) ⁻¹' (QuotientGroup.mk ⁻¹' A)) := by
      let _ : MeasurableSpace Og := borel Og
      have _ : BorelSpace Og := ⟨rfl⟩
      exact continuous_subtype_val.measurable hA_pre
    have hVg_borel : @MeasurableSet Vg (borel Vg)
        (e.symm ⁻¹' ((Subtype.val : Og → H) ⁻¹' (QuotientGroup.mk ⁻¹' A))) := by
      let _ : MeasurableSpace Vg := borel Vg
      let _ : MeasurableSpace Og := borel Og
      have _ : BorelSpace Vg := ⟨rfl⟩
      have _ : BorelSpace Og := ⟨rfl⟩
      exact e.symm.continuous.measurable hpre_borel
    have himg_eq : (Subtype.val : Vg → H ⧸ Γ) ''
        (e.symm ⁻¹' ((Subtype.val : Og → H) ⁻¹' (QuotientGroup.mk ⁻¹' A))) = A ∩ Vg := by
      ext y
      constructor
      · rintro ⟨⟨z, hz⟩, hmem, rfl⟩
        have hmem' : QuotientGroup.mk hz.choose ∈ A := hmem
        rw [hz.choose_spec.2] at hmem'
        exact ⟨hmem', hz⟩
      · rintro ⟨hyA, hyV⟩
        refine ⟨⟨y, hyV⟩, ?_, rfl⟩
        change QuotientGroup.mk hyV.choose ∈ A
        rwa [hyV.choose_spec.2]
    rw [← himg_eq]
    let _ : MeasurableSpace (H ⧸ Γ) := borel (H ⧸ Γ)
    let _ : MeasurableSpace Vg := borel Vg
    have _ : BorelSpace (H ⧸ Γ) := ⟨rfl⟩
    have _ : BorelSpace Vg := ⟨rfl⟩
    exact ((IsOpen.isOpenEmbedding_subtypeVal hVg_open).measurableEmbedding).measurableSet_image.mpr
      hVg_borel
  · refine MeasurableSpace.generateFrom_le fun s hs ↦ ?_
    rw [measurableSet_quotient]
    exact (hs.preimage hopen.continuous).measurableSet

/-- For any discrete subgroup `Γ` of a `T2` topological group `H`, `H ⧸ Γ` is `T2`. -/
private theorem t2Space_quotientGroup_of_discrete {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] (Γ : Subgroup H) [DiscreteTopology Γ] :
    T2Space (H ⧸ Γ) := by
  have hΓ_closed : IsClosed (Γ : Set H) := Subgroup.isClosed_of_discreteTopology
  have hopen := QuotientGroup.isOpenQuotientMap_mk (N := Γ)
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective y
  have hnotmem : g₁⁻¹ * g₂ ∉ (Γ : Set H) := fun hmem ↦ hxy (QuotientGroup.eq.mpr hmem)
  have hnhds : (Γ : Set H)ᶜ ∈ nhds (g₁⁻¹ * g₂) := hΓ_closed.isOpen_compl.mem_nhds hnotmem
  have hcont : Continuous (fun p : H × H ↦ p.1⁻¹ * p.2) := continuous_fst.inv.mul continuous_snd
  obtain ⟨U₁, hU₁_nhds, U₂, hU₂_nhds, hU_sub⟩ :=
    mem_nhds_prod_iff.mp (hcont.continuousAt.preimage_mem_nhds hnhds)
  obtain ⟨O₁, hO₁_sub, hO₁_open, hg₁⟩ := mem_nhds_iff.mp hU₁_nhds
  obtain ⟨O₂, hO₂_sub, hO₂_open, hg₂⟩ := mem_nhds_iff.mp hU₂_nhds
  refine ⟨QuotientGroup.mk '' O₁, QuotientGroup.mk '' O₂,
    hopen.isOpenMap _ hO₁_open, hopen.isOpenMap _ hO₂_open,
    ⟨g₁, hg₁, rfl⟩, ⟨g₂, hg₂, rfl⟩, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  exact hU_sub (show (a, b) ∈ U₁ ×ˢ U₂ from ⟨hO₁_sub ha, hO₂_sub hb⟩)
    (QuotientGroup.eq.mp hab.symm)

/-- From a measure lattice `Γ.IsMeasureLattice μG`, extract a measurable right-`Γ`-fundamental
domain `𝓕` (`IsFundamentalDomain Γ.op 𝓕 μG`) with `0 < μG 𝓕 < ∞`. -/
theorem exists_measurable_fundamentalDomain_op
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    [MeasurableSpace G] [BorelSpace G]
    (hdim : 1 ≤ Module.finrank ℝ E)
    (Γ : Subgroup G) (hlat : Γ.IsMeasureLattice (specialLorentzHaarMeasure (E' := E))) :
    ∃ 𝓕 : Set G, MeasurableSet 𝓕 ∧
      IsFundamentalDomain Γ.op 𝓕 (specialLorentzHaarMeasure (E' := E)) ∧
      specialLorentzHaarMeasure (E' := E) 𝓕 ≠ 0 ∧
      specialLorentzHaarMeasure (E' := E) 𝓕 ≠ ⊤ := by
  let μG := specialLorentzHaarMeasure (E' := E)
  have _ : μG.IsMulRightInvariant := isMulRightInvariant_specialLorentzHaarMeasure (E := E) hdim
  have _ : μG.IsInvInvariant := isInvInvariant_specialLorentzHaarMeasure (E := E) hdim
  rw [Subgroup.isMeasureLattice_iff] at hlat
  obtain ⟨_, hcnt, ⟨F, hF⟩, hcov0, hcovT⟩ := hlat
  obtain ⟨F₀, hF₀_sub, hF₀_meas, hF₀_ae⟩ := hF.nullMeasurableSet.exists_measurable_subset_ae_eq
  have hF₀ : IsFundamentalDomain Γ F₀ μG := by
    refine
      { nullMeasurableSet := hF₀_meas.nullMeasurableSet
        ae_covers := ?_
        aedisjoint := fun g₁ g₂ hne ↦
          (hF.aedisjoint hne).mono (smul_set_mono hF₀_sub) (smul_set_mono hF₀_sub) }
    have hnull_all : ∀ᵐ x ∂μG, ∀ γ : Γ, γ • x ∈ F ↔ γ • x ∈ F₀ := by
      rw [ae_all_iff]
      intro γ
      exact eventuallyEqSet_iff.mp
        ((measurePreserving_smul γ μG).quasiMeasurePreserving.preimage_ae_eq hF₀_ae.symm)
    filter_upwards [hF.ae_covers, hnull_all] with x ⟨γ, hγ⟩ hall
    exact ⟨γ, (hall γ).mp hγ⟩
  let 𝓕 : Set G := Inv.inv ⁻¹' F₀
  have h𝓕_meas : MeasurableSet 𝓕 := hF₀_meas.preimage measurable_inv
  have h𝓕_fund : IsFundamentalDomain Γ.op 𝓕 μG := by
    refine
      { nullMeasurableSet := h𝓕_meas.nullMeasurableSet
        ae_covers := ?_
        aedisjoint := fun γ₁ γ₂ hne ↦ ?_ }
    · have hinv_cov := (Measure.measurePreserving_inv μG).quasiMeasurePreserving.ae hF₀.ae_covers
      filter_upwards [hinv_cov] with x ⟨γ, hγ⟩
      refine ⟨⟨MulOpposite.op γ.1⁻¹, by simp⟩, ?_⟩
      change (x * γ.1⁻¹)⁻¹ ∈ F₀
      rw [mul_inv_rev, inv_inv]
      exact hγ
    · let u₁ : Γ := ⟨(MulOpposite.unop γ₁.1)⁻¹, inv_mem γ₁.2⟩
      let u₂ : Γ := ⟨(MulOpposite.unop γ₂.1)⁻¹, inv_mem γ₂.2⟩
      have hne' : u₁ ≠ u₂ := fun h ↦ hne <| Subtype.ext <| MulOpposite.unop_injective <|
        inv_injective (congrArg Subtype.val h)
      have hdisj := hF₀.aedisjoint hne'
      have hsmul : ∀ (γ : Γ.op), γ • 𝓕 =
          Inv.inv ⁻¹' ((⟨(MulOpposite.unop γ.1)⁻¹, inv_mem γ.2⟩ : Γ) • F₀) := fun γ ↦ by
        ext x
        simp only [Set.mem_smul_set, mem_preimage, 𝓕]
        constructor
        · rintro ⟨y, hy, rfl⟩
          refine ⟨y⁻¹, hy, ?_⟩
          change (MulOpposite.unop γ.1)⁻¹ * y⁻¹ = (y * MulOpposite.unop γ.1)⁻¹
          rw [mul_inv_rev]
        · rintro ⟨z, hz, hzx⟩
          refine ⟨z⁻¹, by simpa using hz, ?_⟩
          have hinv : ((MulOpposite.unop γ.1)⁻¹ * z)⁻¹ = x⁻¹⁻¹ := congrArg Inv.inv hzx
          rw [mul_inv_rev, inv_inv, inv_inv] at hinv
          exact hinv
      change μG ((γ₁ • 𝓕) ∩ (γ₂ • 𝓕)) = 0
      rw [hsmul γ₁, hsmul γ₂, ← preimage_inter, Measure.measure_preimage_inv]
      exact hdisj
  have h𝓕_vol : μG 𝓕 = covolume Γ G μG := by
    rw [Measure.measure_preimage_inv, ← hF₀.covolume_eq_volume]
  exact ⟨𝓕, h𝓕_meas, h𝓕_fund, h𝓕_vol ▸ hcov0, h𝓕_vol ▸ hcovT⟩

/-- Inner regularity of `QuotientGroup.quotientProbMeasure` on `H ⧸ Γ`. -/
private theorem innerRegularCompactLTTop_quotientProbMeasure {H : Type*} [Group H]
    [TopologicalSpace H] [MeasurableSpace H] (Γ : Subgroup H) (μ : Measure H) [μ.Regular]
    {𝓕 : Set H} (hzero : μ 𝓕 ≠ 0) (htop : μ 𝓕 ≠ ⊤) :
    (QuotientGroup.quotientProbMeasure Γ μ 𝓕).InnerRegularCompactLTTop := by
  have hν_eq : QuotientGroup.quotientProbMeasure Γ μ 𝓕 =
      (μ 𝓕)⁻¹ • Measure.map (QuotientGroup.mk : H → H ⧸ Γ) (μ.restrict 𝓕) := by
    rw [QuotientGroup.quotientProbMeasure_of_ne_zero_ne_top hzero htop,
      QuotientGroup.quotientMeasure_def]
  refine ⟨fun {A} hA r hr ↦ ?_⟩
  have hA_meas : MeasurableSet A := hA.1
  have hA_pre : MeasurableSet (QuotientGroup.mk ⁻¹' A) := measurableSet_quotient.mp hA_meas
  have hpos_inv : (μ 𝓕)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr htop
  have hlt_inv : (μ 𝓕)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hzero
  have hr' : r * μ 𝓕 < (μ.restrict 𝓕) (QuotientGroup.mk ⁻¹' A) := by
    rw [hν_eq, smul_apply, Measure.map_apply QuotientGroup.measurable_coe hA_meas,
      smul_eq_mul] at hr
    calc r * μ 𝓕 < ((μ 𝓕)⁻¹ * (μ.restrict 𝓕) (QuotientGroup.mk ⁻¹' A)) * μ 𝓕 :=
          ENNReal.mul_lt_mul_left hzero htop hr
      _ = ((μ 𝓕)⁻¹ * μ 𝓕) * (μ.restrict 𝓕) (QuotientGroup.mk ⁻¹' A) := by ring
      _ = (μ.restrict 𝓕) (QuotientGroup.mk ⁻¹' A) := by
          rw [ENNReal.inv_mul_cancel hzero htop, one_mul]
  have hfin_pre : (μ.restrict 𝓕) (QuotientGroup.mk ⁻¹' A) ≠ ⊤ :=
    ne_top_of_le_ne_top htop
      (by rw [Measure.restrict_apply hA_pre]; exact measure_mono inter_subset_right)
  obtain ⟨K, hK_sub, hK_comp, hK_gt⟩ :=
    hA_pre.exists_lt_isCompact_of_ne_top (μ := μ.restrict 𝓕) hfin_pre hr'
  refine ⟨QuotientGroup.mk '' K, image_subset_iff.mpr hK_sub,
    hK_comp.image QuotientGroup.continuous_mk, ?_⟩
  have hle : (μ.restrict 𝓕) K ≤ Measure.map (QuotientGroup.mk : H → H ⧸ Γ) (μ.restrict 𝓕)
      (QuotientGroup.mk '' K) :=
    (measure_mono (subset_preimage_image _ _)).trans
      (Measure.le_map_apply QuotientGroup.measurable_coe.aemeasurable _)
  rw [hν_eq, smul_apply, smul_eq_mul]
  calc r = (r * μ 𝓕) * (μ 𝓕)⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hzero htop, mul_one]
    _ < (μ.restrict 𝓕) K * (μ 𝓕)⁻¹ := ENNReal.mul_lt_mul_left hpos_inv hlt_inv hK_gt
    _ = (μ 𝓕)⁻¹ * (μ.restrict 𝓕) K := mul_comm _ _
    _ ≤ (μ 𝓕)⁻¹ * Measure.map (QuotientGroup.mk : H → H ⧸ Γ) (μ.restrict 𝓕)
        (QuotientGroup.mk '' K) := by gcongr

/-- **Mautner geodesic ergodicity on `G ⧸ Γ` (single boost `lorentzBoostSO 1`)**. -/
theorem ergodicSMul_lorentzBoostCycle_quotientProbMeasure
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    [MeasurableSpace G] [BorelSpace G]
    (hdim : 1 ≤ Module.finrank ℝ E)
    (Γ : Subgroup G) [DiscreteTopology Γ] [Countable Γ]
    {𝓕 : Set G} (h𝓕 : IsFundamentalDomain Γ.op 𝓕 (specialLorentzHaarMeasure (E' := E)))
    (hzero : specialLorentzHaarMeasure (E' := E) 𝓕 ≠ 0)
    (htop : specialLorentzHaarMeasure (E' := E) 𝓕 ≠ ⊤) :
    ErgodicSMul (Subgroup.zpowers (lorentzBoostSO (E := E) 1)) (G ⧸ Γ)
      (QuotientGroup.quotientProbMeasure Γ (specialLorentzHaarMeasure (E' := E)) 𝓕) := by
  let μG := specialLorentzHaarMeasure (E' := E)
  have _ : μG.IsMulRightInvariant := isMulRightInvariant_specialLorentzHaarMeasure (E := E) hdim
  let ν := QuotientGroup.quotientProbMeasure Γ μG 𝓕
  have _ : T2Space (G ⧸ Γ) := t2Space_quotientGroup_of_discrete Γ
  have _ : BorelSpace (G ⧸ Γ) := borelSpace_quotientGroup_of_discrete Γ
  have _ : IsProbabilityMeasure ν :=
    QuotientGroup.isProbabilityMeasure_quotientProbMeasure hzero htop
  have _ : SMulInvariantMeasure G (G ⧸ Γ) ν :=
    QuotientGroup.smulInvariantMeasure_quotientProbMeasure h𝓕
  have _ : ErgodicSMul G (G ⧸ Γ) ν := QuotientGroup.ergodicSMul_quotientProbMeasure h𝓕
  have _ : ν.InnerRegularCompactLTTop :=
    innerRegularCompactLTTop_quotientProbMeasure Γ μG hzero htop
  have hunit : (koopmanMeanZeroRep ℂ ν G).IsUnitary := isUnitary_koopmanMeanZeroRep ℂ ν G
  have hsc : (koopmanMeanZeroRep ℂ ν G).IsJointlyContinuous :=
    hunit.isJointlyContinuous_iff_forall_continuous_apply.mpr fun u ↦
      Topology.IsInducing.subtypeVal.continuous_iff.mpr <|
        ((isJointlyContinuous_koopmanRep G ν ℂ ℂ).continuous_apply u.1).congr fun g ↦
          (coe_koopmanMeanZeroRep_apply ℂ ν g u).symm
  rw [ergodicSMul_subgroup_iff_invariants_meanZeroLp_eq_bot ℂ ν, eq_bot_iff]
  intro u hu
  rw [Submodule.mem_bot]
  have hu_a : koopmanMeanZeroRep ℂ ν G (lorentzBoostSO (E := E) 1) u = u :=
    (ContRepresentation.mem_invariants u).mp hu ⟨lorentzBoostSO (E := E) 1, Subgroup.mem_zpowers _⟩
  have hu_G : ∀ g : G, koopmanMeanZeroRep ℂ ν G g u = u := fun g ↦ by
    have hg : g ∈ Dynamics.mautnerSubgroup (lorentzBoostSO (E := E) 1) := by
      rw [mautnerSubgroup_lorentzBoostSO_eq_top (E := E) hdim]; exact Subgroup.mem_top g
    exact hunit.apply_eq_self_of_mem_mautnerSubgroup hsc hg hu_a
  have htop_erg : ErgodicSMul (⊤ : Subgroup G) (G ⧸ Γ) ν :=
    ⟨fun {A} hA hinv ↦ aeconst_of_forall_preimage_smul_ae_eq G hA.nullMeasurableSet
      fun g ↦ hinv ⟨g, trivial⟩⟩
  have hbot : ((koopmanMeanZeroRep ℂ ν G).restrict (⊤ : Subgroup G).subtype).invariants = ⊥ :=
    (ergodicSMul_subgroup_iff_invariants_meanZeroLp_eq_bot ℂ ν (⊤ : Subgroup G)).mp htop_erg
  have hu_top : u ∈ ((koopmanMeanZeroRep ℂ ν G).restrict (⊤ : Subgroup G).subtype).invariants :=
    (ContRepresentation.mem_invariants u).mpr fun g ↦ hu_G g.1
  rw [hbot, Submodule.mem_bot] at hu_top
  exact hu_top

/-- **Mautner geodesic ergodicity on `G ⧸ Γ` (full 1-parameter geodesic boost subgroup `A`)**. -/
theorem ergodicSMul_lorentzBoostSubgroup_quotientProbMeasure
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    [MeasurableSpace G] [BorelSpace G]
    (hdim : 1 ≤ Module.finrank ℝ E)
    (Γ : Subgroup G) [DiscreteTopology Γ] [Countable Γ]
    {𝓕 : Set G} (h𝓕 : IsFundamentalDomain Γ.op 𝓕 (specialLorentzHaarMeasure (E' := E)))
    (hzero : specialLorentzHaarMeasure (E' := E) 𝓕 ≠ 0)
    (htop : specialLorentzHaarMeasure (E' := E) 𝓕 ≠ ⊤) :
    ErgodicSMul (lorentzBoostSubgroup E) (G ⧸ Γ)
      (QuotientGroup.quotientProbMeasure Γ (specialLorentzHaarMeasure (E' := E)) 𝓕) := by
  let μG := specialLorentzHaarMeasure (E' := E)
  have _ : μG.IsMulRightInvariant := isMulRightInvariant_specialLorentzHaarMeasure (E := E) hdim
  let ν := QuotientGroup.quotientProbMeasure Γ μG 𝓕
  have _ : SMulInvariantMeasure G (G ⧸ Γ) ν :=
    QuotientGroup.smulInvariantMeasure_quotientProbMeasure h𝓕
  have herg := ergodicSMul_lorentzBoostCycle_quotientProbMeasure hdim Γ h𝓕 hzero htop
  refine ⟨fun {A} hA hinv ↦ herg.aeconst_of_forall_preimage_smul_ae_eq hA fun g ↦ ?_⟩
  have hg_mem : g.1 ∈ lorentzBoostSubgroup E := by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp g.2
    refine ⟨(n : ℝ), ?_⟩
    rw [← hn]
    cases n with
    | ofNat m =>
      simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
      apply Subtype.ext
      rw [Subgroup.coe_pow]
      change lorentzBoost (m : ℝ) = (lorentzBoost (E := E) 1) ^ m
      rw [lorentzBoost_pow, mul_one]
    | negSucc m =>
      simp only [zpow_negSucc, Int.cast_negSucc]
      apply Subtype.ext
      rw [Subgroup.coe_inv, Subgroup.coe_pow]
      change lorentzBoost (-(↑(m + 1) : ℝ)) = ((lorentzBoost (E := E) 1) ^ (m + 1))⁻¹
      rw [lorentzBoost_pow, mul_one, lorentzBoost_inv]
  exact hinv ⟨g.1, hg_mem⟩

/-- **Left-`Γ` / right-`A` ergodicity on `SO⁺(n, 1)`**: any measurable subset `B ⊆ G` that is
a.e. invariant under left multiplication by a lattice `Γ` and a.e. invariant under right
multiplication by `lorentzBoostSO 1` is either Haar-null or Haar-conull. -/
theorem measure_eq_zero_or_compl_eq_zero_of_left_lattice_right_boost
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    [MeasurableSpace G] [BorelSpace G]
    (hdim : 1 ≤ Module.finrank ℝ E)
    (Γ : Subgroup G) (hlat : Γ.IsMeasureLattice (specialLorentzHaarMeasure (E' := E)))
    {B : Set G} (hB : MeasurableSet B)
    (hΓ : ∀ γ : Γ, (γ.1 * ·) ⁻¹' B =ᵐ[specialLorentzHaarMeasure (E' := E)] B)
    (hA : (· * lorentzBoostSO (E := E) 1) ⁻¹' B =ᵐ[specialLorentzHaarMeasure (E' := E)] B) :
    specialLorentzHaarMeasure (E' := E) B = 0 ∨ specialLorentzHaarMeasure (E' := E) Bᶜ = 0 := by
  let μG := specialLorentzHaarMeasure (E' := E)
  have _ : μG.IsMulRightInvariant := isMulRightInvariant_specialLorentzHaarMeasure (E := E) hdim
  have _ : μG.IsInvInvariant := isInvInvariant_specialLorentzHaarMeasure (E := E) hdim
  have hlat' := hlat
  rw [Subgroup.isMeasureLattice_iff] at hlat'
  obtain ⟨hdisc, hcnt, -, -, -⟩ := hlat'
  obtain ⟨𝓕, h𝓕_meas, h𝓕, hzero, htop⟩ := exists_measurable_fundamentalDomain_op hdim Γ hlat
  let B₀ : Set G := ⋂ γ : Γ, (γ.1 * ·) ⁻¹' B
  have hB₀_meas : MeasurableSet B₀ :=
    MeasurableSet.iInter fun γ ↦ hB.preimage (measurable_const_mul γ.1)
  have hB₀_ae : B₀ =ᵐ[μG] B := by
    have hall : ∀ᵐ x ∂μG, ∀ γ : Γ, (x ∈ (γ.1 * ·) ⁻¹' B ↔ x ∈ B) := by
      rw [ae_all_iff]
      exact fun γ ↦ eventuallyEqSet_iff.mp (hΓ γ)
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [hall] with x hx
    simp only [B₀, mem_iInter]
    exact ⟨fun h ↦ (hx 1).mp (h 1), fun hxB γ ↦ (hx γ).mpr hxB⟩
  have hB₀_inv : ∀ γ : Γ, (γ.1 * ·) ⁻¹' B₀ = B₀ := fun γ ↦ by
    ext x
    simp only [B₀, mem_preimage, mem_iInter]
    exact ⟨fun h δ ↦ by simpa [mul_assoc] using h (δ * γ⁻¹),
      fun h δ ↦ by simpa [mul_assoc] using h (δ * γ)⟩
  let C : Set G := Inv.inv ⁻¹' B₀
  have hC_meas : MeasurableSet C := hB₀_meas.preimage measurable_inv
  have hC_right : ∀ γ : Γ, (· * γ.1) ⁻¹' C = C := fun γ ↦ by
    ext x
    change (x * γ.1)⁻¹ ∈ B₀ ↔ x⁻¹ ∈ B₀
    rw [mul_inv_rev]
    have hmem := Set.ext_iff.mp (hB₀_inv γ⁻¹) x⁻¹
    simpa [mem_preimage] using hmem
  let Q : Set (G ⧸ Γ) := QuotientGroup.mk '' C
  have hQ_pre : QuotientGroup.mk ⁻¹' Q = C := by
    ext x
    constructor
    · rintro ⟨y, hyC, hxy⟩
      obtain ⟨γ, rfl⟩ : ∃ γ : Γ, x = y * γ.1 :=
        ⟨⟨y⁻¹ * x, QuotientGroup.eq.mp hxy⟩, by group⟩
      have hmem := Set.ext_iff.mp (hC_right γ) y
      exact hmem.mpr hyC
    · intro hxC; exact ⟨x, hxC, rfl⟩
  have hQ_meas : MeasurableSet Q := by
    rw [measurableSet_quotient, hQ_pre]; exact hC_meas
  let ν := QuotientGroup.quotientProbMeasure Γ μG 𝓕
  have _ : SMulInvariantMeasure G (G ⧸ Γ) ν :=
    QuotientGroup.smulInvariantMeasure_quotientProbMeasure h𝓕
  have hC_boost : ((lorentzBoostSO (E := E) 1)⁻¹ * ·) ⁻¹' C =ᵐ[μG] C := by
    have h1 : (· * lorentzBoostSO (E := E) 1) ⁻¹' B₀ =ᵐ[μG] B₀ := by
      have hmp := measurePreserving_mul_right μG (lorentzBoostSO (E := E) 1)
      exact (hmp.quasiMeasurePreserving.preimage_ae_eq hB₀_ae).trans (hA.trans hB₀_ae.symm)
    have h2 := (Measure.measurePreserving_inv μG).quasiMeasurePreserving.preimage_ae_eq h1
    have hpre_eq : Inv.inv ⁻¹' ((· * lorentzBoostSO (E := E) 1) ⁻¹' B₀) =
        ((lorentzBoostSO (E := E) 1)⁻¹ * ·) ⁻¹' C := by
      ext x; simp only [C, mem_preimage, mul_inv_rev, inv_inv]
    rwa [hpre_eq] at h2
  have hQ_boost1 : ((lorentzBoostSO (E := E) 1)⁻¹ • ·) ⁻¹' Q =ᵐ[ν] Q := by
    have hpre_Q : QuotientGroup.mk ⁻¹' (((lorentzBoostSO (E := E) 1)⁻¹ • ·) ⁻¹' Q) =
        ((lorentzBoostSO (E := E) 1)⁻¹ * ·) ⁻¹' C := by
      ext x
      change QuotientGroup.mk ((lorentzBoostSO (E := E) 1)⁻¹ * x) ∈ Q ↔ _
      rw [← mem_preimage, hQ_pre]; rfl
    have hsymm : ν (symmDiff (((lorentzBoostSO (E := E) 1)⁻¹ • ·) ⁻¹' Q) Q) = 0 := by
      rw [QuotientGroup.quotientProbMeasure_apply_of_ne_zero_ne_top hzero htop
        ((hQ_meas.preimage (QuotientGroup.measurable_const_smul_quotient _)).symmDiff hQ_meas)]
      have hpre_sd : QuotientGroup.mk ⁻¹'
          (symmDiff (((lorentzBoostSO (E := E) 1)⁻¹ • ·) ⁻¹' Q) Q) =
          symmDiff (((lorentzBoostSO (E := E) 1)⁻¹ * ·) ⁻¹' C) C := by
        rw [preimage_symmDiff, hpre_Q, hQ_pre]
      rw [hpre_sd]
      have h0 : μG (symmDiff (((lorentzBoostSO (E := E) 1)⁻¹ * ·) ⁻¹' C) C) = 0 := by
        have h := MeasureTheory.ae_eq_set.mp hC_boost
        rw [Set.symmDiff_def, measure_union_null_iff]; exact h
      rw [measure_mono_null inter_subset_left h0, mul_zero]
    rw [Set.symmDiff_def, measure_union_null_iff] at hsymm
    exact MeasureTheory.ae_eq_set.mpr hsymm
  have hQ_inv : ∀ g : Subgroup.zpowers (lorentzBoostSO (E := E) 1), (g • ·) ⁻¹' Q =ᵐ[ν] Q := by
    let a : G := lorentzBoostSO (E := E) 1
    have ha : (a • ·) ⁻¹' Q =ᵐ[ν] Q := by
      have h1 := (measurePreserving_smul a ν).quasiMeasurePreserving.preimage_ae_eq hQ_boost1
      have heq : (a • ·) ⁻¹' ((a⁻¹ • ·) ⁻¹' Q) = Q := by ext x; simp [smul_smul]
      rw [heq] at h1; exact h1.symm
    have hpow : ∀ n : ℕ, (a ^ n • ·) ⁻¹' Q =ᵐ[ν] Q := fun n ↦ by
      induction n with
      | zero => simp
      | succ m ih =>
        have h1 := (measurePreserving_smul a ν).quasiMeasurePreserving.preimage_ae_eq ih
        have heq : (a • ·) ⁻¹' ((a ^ m • ·) ⁻¹' Q) = (a ^ (m + 1) • ·) ⁻¹' Q := by
          ext x; simp [pow_succ, smul_smul]
        rw [heq] at h1; exact h1.trans ha
    intro g
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp g.2
    change (g.1 • ·) ⁻¹' Q =ᵐ[ν] Q
    rw [← hn]
    cases n with
    | ofNat m => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpow m
    | negSucc m =>
      have h1 := (measurePreserving_smul (a ^ (m + 1))⁻¹ ν).quasiMeasurePreserving.preimage_ae_eq
        (hpow (m + 1))
      have heq : ((a ^ (m + 1))⁻¹ • ·) ⁻¹' ((a ^ (m + 1) • ·) ⁻¹' Q) = Q := by
        ext x; simp [smul_smul]
      rw [heq] at h1
      simpa only [zpow_negSucc] using h1.symm
  have herg := ergodicSMul_lorentzBoostCycle_quotientProbMeasure hdim Γ h𝓕 hzero htop
  have h01 := eventuallyEmptyOrUniv_iff'.mp
    (herg.aeconst_of_forall_preimage_smul_ae_eq hQ_meas hQ_inv)
  have hQ_iff : ∀ {T : Set (G ⧸ Γ)}, MeasurableSet T →
      (ν T = 0 ↔ μG (QuotientGroup.mk ⁻¹' T) = 0) := fun {T} hT ↦ by
    rw [QuotientGroup.quotientProbMeasure_apply_of_ne_zero_ne_top hzero htop hT,
      mul_eq_zero, ENNReal.inv_eq_zero]
    simp only [htop, false_or]
    constructor
    · intro hT𝓕
      have hsub : ∀ᵐ g ∂μG, g ∈ QuotientGroup.mk ⁻¹' T →
          ∃ γ : Γ.op, g ∈ (γ • ·) ⁻¹' (QuotientGroup.mk ⁻¹' T ∩ 𝓕) := by
        filter_upwards [h𝓕.ae_covers] with g ⟨γ, hγ⟩ hgT
        refine ⟨γ, ?_, hγ⟩
        change QuotientGroup.mk (g * MulOpposite.unop γ.1) ∈ T
        rwa [QuotientGroup.mk_mul_of_mem g γ.2]
      have hnull_u : μG (⋃ γ : Γ.op, (γ • ·) ⁻¹' (QuotientGroup.mk ⁻¹' T ∩ 𝓕)) = 0 := by
        refine measure_iUnion_null fun γ ↦ ?_
        have hmp := measurePreserving_mul_right μG (MulOpposite.unop γ.1)
        change μG ((· * MulOpposite.unop γ.1) ⁻¹' (QuotientGroup.mk ⁻¹' T ∩ 𝓕)) = 0
        rw [hmp.measure_preimage ((measurableSet_quotient.mp hT).inter h𝓕_meas).nullMeasurableSet]
        exact hT𝓕
      have hsub_ae : (QuotientGroup.mk ⁻¹' T : Set G) ≤ᵐ[μG]
          ⋃ γ : Γ.op, (γ • ·) ⁻¹' (QuotientGroup.mk ⁻¹' T ∩ 𝓕) := by
        filter_upwards [hsub] with g hg hgT
        exact mem_iUnion.mpr (hg hgT)
      exact measure_mono_null_ae hsub_ae hnull_u
    · exact measure_mono_null inter_subset_left
  rcases h01 with hQ0 | hQ1
  · refine Or.inl ?_
    have hν0 : ν Q = 0 := ae_eq_empty.mp hQ0
    have hC0 : μG C = 0 := by rwa [← hQ_pre, ← hQ_iff hQ_meas]
    have hB₀0 : μG B₀ = 0 := by rwa [Measure.measure_preimage_inv] at hC0
    exact (measure_congr hB₀_ae).symm.trans hB₀0
  · refine Or.inr ?_
    have hνc0 : ν Qᶜ = 0 := ae_eq_univ.mp hQ1
    have hCc0 : μG Cᶜ = 0 := by
      have := (hQ_iff hQ_meas.compl).mp hνc0
      rwa [preimage_compl, hQ_pre] at this
    have hB₀c0 : μG B₀ᶜ = 0 := by
      rwa [show Cᶜ = Inv.inv ⁻¹' B₀ᶜ from rfl, Measure.measure_preimage_inv] at hCc0
    exact (measure_congr hB₀_ae.compl).symm.trans hB₀c0

/-- **Double ergodicity of lattices on `∂∞ ℍⁿ × ∂∞ ℍⁿ`**: for any lattice `Γ ≤ SO⁺(n, 1)` (`n ≥ 2`),
every measurable `Γ`-a.e.-invariant subset of `S × S` is either null or conull for
`sphereMeasure.prod sphereMeasure`. -/
theorem ergodic_sphere_prod
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace S] [BorelSpace S]
    (hdim : 1 ≤ Module.finrank ℝ E)
    (Γ : Subgroup G) (hlat : Γ.IsMeasureLattice (specialLorentzHaarMeasure (E' := E)))
    {B : Set (S × S)} (hB : MeasurableSet B)
    (hΓ : ∀ γ : Γ, (fun p : S × S ↦ (γ.1.1 • p.1, γ.1.1 • p.2)) ⁻¹' B
      =ᵐ[(sphereMeasure E).prod (sphereMeasure E)] B) :
    (sphereMeasure E).prod (sphereMeasure E) B = 0 ∨
      (sphereMeasure E).prod (sphereMeasure E) Bᶜ = 0 := by
  let μG := specialLorentzHaarMeasure (E' := E)
  let π₂ : G → S × S := fun g ↦ (g.1 • sphereInfinity, g.1 • sphereZero)
  have hπ₂_cont : Continuous π₂ :=
    (continuous_smul.comp (continuous_subtype_val.prodMk continuous_const)).prodMk
      (continuous_smul.comp (continuous_subtype_val.prodMk continuous_const))
  have hB_pre : MeasurableSet (π₂ ⁻¹' B) := hB.preimage hπ₂_cont.measurable
  have hΓ_G : ∀ γ : Γ, (γ.1 * ·) ⁻¹' (π₂ ⁻¹' B) =ᵐ[μG] π₂ ⁻¹' B := fun γ ↦ by
    let Tγ : S × S → S × S := fun p ↦ (γ.1.1 • p.1, γ.1.1 • p.2)
    have hTγ_cont : Continuous Tγ :=
      ((continuous_const_smul γ.1.1).comp continuous_fst).prodMk
        ((continuous_const_smul γ.1.1).comp continuous_snd)
    have hsd0 : (sphereMeasure E).prod (sphereMeasure E) (symmDiff (Tγ ⁻¹' B) B) = 0 := by
      have h := MeasureTheory.ae_eq_set.mp (hΓ γ)
      rw [Set.symmDiff_def, measure_union_null_iff]; exact h
    have hsd_G : μG (π₂ ⁻¹' symmDiff (Tγ ⁻¹' B) B) = 0 :=
      (sphereMeasure_prod_eq_zero_iff_haar_preimage_pair hdim
        ((hB.preimage hTγ_cont.measurable).symmDiff hB)).mp hsd0
    have hpre_eq : π₂ ⁻¹' symmDiff (Tγ ⁻¹' B) B =
        symmDiff ((γ.1 * ·) ⁻¹' (π₂ ⁻¹' B)) (π₂ ⁻¹' B) := by
      rw [preimage_symmDiff]
      congr 1
      ext g
      simp only [mem_preimage, Tγ, π₂, Subgroup.coe_mul, mul_smul]
    rw [hpre_eq, Set.symmDiff_def, measure_union_null_iff] at hsd_G
    exact MeasureTheory.ae_eq_set.mpr hsd_G
  have hA_G : (· * lorentzBoostSO (E := E) 1) ⁻¹' (π₂ ⁻¹' B) =ᵐ[μG] π₂ ⁻¹' B := by
    have heq : (· * lorentzBoostSO (E := E) 1) ⁻¹' (π₂ ⁻¹' B) = π₂ ⁻¹' B := by
      ext g
      have h0 : (lorentzBoostSO (E := E) 1).1 • (sphereZero (E := E)) = sphereZero :=
        lorentzBoostSO_mem_lowerParabolic 1
      simp only [mem_preimage, π₂, Subgroup.coe_mul, mul_smul,
        lorentzBoostSO_smul_sphereInfinity, h0]
    rw [heq]
  rcases measure_eq_zero_or_compl_eq_zero_of_left_lattice_right_boost hdim Γ hlat hB_pre hΓ_G hA_G
    with h0 | hc0
  · exact Or.inl ((sphereMeasure_prod_eq_zero_iff_haar_preimage_pair hdim hB).mpr h0)
  · refine Or.inr ?_
    rw [sphereMeasure_prod_eq_zero_iff_haar_preimage_pair hdim hB.compl]
    exact hc0

/-- **Boundary ergodicity of lattices on `∂∞ ℍⁿ`**: for any lattice `Γ ≤ SO⁺(n, 1)` (`n ≥ 2`),
every measurable `Γ`-a.e.-invariant subset of `S` is either null or conull for `sphereMeasure`. -/
theorem ergodic_sphere
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace S] [BorelSpace S]
    (hdim : 1 ≤ Module.finrank ℝ E)
    (Γ : Subgroup G) (hlat : Γ.IsMeasureLattice (specialLorentzHaarMeasure (E' := E)))
    {B : Set S} (hB : MeasurableSet B)
    (hΓ : ∀ γ : Γ, (γ.1.1 • ·) ⁻¹' B =ᵐ[sphereMeasure E] B) :
    sphereMeasure E B = 0 ∨ sphereMeasure E Bᶜ = 0 := by
  have hprod_inv : ∀ γ : Γ,
      (fun p : S × S ↦ (γ.1.1 • p.1, γ.1.1 • p.2)) ⁻¹' (B ×ˢ Set.univ)
        =ᵐ[(sphereMeasure E).prod (sphereMeasure E)] B ×ˢ Set.univ := fun γ ↦ by
    have hpre : (fun p : S × S ↦ (γ.1.1 • p.1, γ.1.1 • p.2)) ⁻¹' (B ×ˢ Set.univ) =
        ((γ.1.1 • ·) ⁻¹' B) ×ˢ Set.univ := by ext ⟨x, y⟩; simp
    rw [hpre]
    have hsd : symmDiff (((γ.1.1 • ·) ⁻¹' B) ×ˢ (Set.univ : Set S)) (B ×ˢ Set.univ) =
        symmDiff ((γ.1.1 • ·) ⁻¹' B) B ×ˢ Set.univ := by
      ext ⟨x, y⟩; simp [Set.mem_symmDiff]
    have hsd0 : (sphereMeasure E).prod (sphereMeasure E)
        (symmDiff (((γ.1.1 • ·) ⁻¹' B) ×ˢ (Set.univ : Set S)) (B ×ˢ Set.univ)) = 0 := by
      rw [hsd, Measure.prod_prod, measure_univ, mul_one]
      have h := MeasureTheory.ae_eq_set.mp (hΓ γ)
      rw [Set.symmDiff_def, measure_union_null_iff]; exact h
    rw [Set.symmDiff_def, measure_union_null_iff] at hsd0
    exact MeasureTheory.ae_eq_set.mpr hsd0
  rcases ergodic_sphere_prod hdim Γ hlat (hB.prod MeasurableSet.univ) hprod_inv with h0 | hc0
  · refine Or.inl ?_
    rw [Measure.prod_prod, measure_univ, mul_one] at h0; exact h0
  · refine Or.inr ?_
    have hceq : (B ×ˢ (Set.univ : Set S))ᶜ = Bᶜ ×ˢ Set.univ := by ext ⟨x, y⟩; simp
    rw [hceq, Measure.prod_prod, measure_univ, mul_one] at hc0; exact hc0

end MautnerErgodicity

end TauCeti
