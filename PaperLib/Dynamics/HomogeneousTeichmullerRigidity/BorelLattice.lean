module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SArithmeticSiegel

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.RingTheory.DedekindDomain.SInteger.ClassGroup

/-!
# Borel's $S$-Arithmetic Lattice Theorem for $\mathrm{PGL}_n$

This module completes the pure-proof under standard Lean axioms of Borel's $S$-arithmetic lattice
theorem for
$\mathrm{PGL}_n$ over an arbitrary number field $F$ and any finite set of places $S$ containing
all archimedean places ($n \ge 1$):

1. **Product lattice descent (`isMeasureLattice_projSubgroupOfCompactOpen`)**: given a measure
   lattice $\Lambda \le G \times H$ and a compact open subgroup $U \le H$ meeting
   $\{1\} \times H \cap \Lambda$ trivially, the projected subgroup
   $\Gamma_0 = \{g \in G \mid \exists h \in U,\; (g, h) \in \Lambda\}$ is a measure lattice in $G$.
2. **PID superset and class-group index bound**: enlarging $S$ to a finite superset $S' \supseteq S$
   whose $S'$-integers $\mathcal{O}_{F, S'}$ form a principal ideal domain, the PID theorem from
   `SArithmeticSiegel` shows that $\mathrm{PGL}_n(\mathcal{O}_{F, S'})$ is a measure lattice in
   $\mathrm{PGL}_n(F_{S'}) \simeq \mathrm{PGL}_n(F_S) \times \prod_{p \in S' \setminus S}
   \mathrm{PGL}_n(F_p)$. Descending along the compact open subgroup
   $\prod_{p \in S' \setminus S} K_p$ gives a measure lattice $\Gamma_0 \le \mathrm{PGL}_n(F_S)$
   containing $\mathrm{PGL}_n(\mathcal{O}_{F, S})$, and the fractional-ideal valuation homomorphism
   into the finite $S$-class group proves that $[\Gamma_0 : \mathrm{PGL}_n(\mathcal{O}_{F, S})] <
   \infty$.
3. **General theorem (`isSArithmeticLatticePGL_sIntegralPGLSubgroup`)**: by finite-index
   inheritance (`Subgroup.IsMeasureLattice.of_isFiniteRelIndex`),
   $\mathrm{PGL}_n(\mathcal{O}_{F, S})$ is a finite-covolume $S$-arithmetic lattice in
   $\mathrm{PGL}_n(F_S)$.
-/

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology ValuativeRel
open scoped ENNReal Matrix MatrixGroups Pointwise nonZeroDivisors

namespace Dynamics

@[expose] public section

/-! ### 1. Projection of a product measure lattice along a compact open subgroup -/

section ProductLatticeProjection

/-- Subgroup of $G$ obtained by intersecting a subgroup $\Lambda \le G \times H$ with $G \times U$
and projecting to $G$. -/
def projSubgroupOfCompactOpen {G H : Type*} [Group G] [Group H]
    (Λ : Subgroup (G × H)) (U : Subgroup H) : Subgroup G where
  carrier := { g : G | ∃ h ∈ U, (g, h) ∈ Λ }
  one_mem' := ⟨1, one_mem U, one_mem Λ⟩
  mul_mem' := by
    rintro a b ⟨ha, haU, haΛ⟩ ⟨hb, hbU, hbΛ⟩
    exact ⟨ha * hb, mul_mem haU hbU, mul_mem haΛ hbΛ⟩
  inv_mem' := by
    rintro a ⟨ha, haU, haΛ⟩
    exact ⟨ha⁻¹, inv_mem haU, inv_mem haΛ⟩

@[simp] lemma mem_projSubgroupOfCompactOpen_iff {G H : Type*} [Group G] [Group H]
    {Λ : Subgroup (G × H)} {U : Subgroup H} {g : G} :
    g ∈ projSubgroupOfCompactOpen Λ U ↔ ∃ h ∈ U, (g, h) ∈ Λ := Iff.rfl

private lemma discreteTopology_projSubgroupOfCompactOpen {G H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    {Λ : Subgroup (G × H)} [DiscreteTopology Λ]
    {U : Subgroup H} (hU_comp : IsCompact (U : Set H))
    (hinj : ∀ h ∈ U, ((1 : G), h) ∈ Λ → h = 1) :
    DiscreteTopology (projSubgroupOfCompactOpen Λ U) := by
  have hΛ_closed : IsClosed (Λ : Set (G × H)) := Subgroup.isClosed_of_discreteTopology
  obtain ⟨W, hW_open, hW_pre⟩ :=
    isOpen_induced_iff.mp (isOpen_discrete ({(1 : Λ)} : Set Λ))
  have hdiff_eq : (Λ : Set (G × H)) \ {(1 : G × H)} = (Λ : Set (G × H)) ∩ Wᶜ := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_compl_iff]
    constructor
    · rintro ⟨hxΛ, hxne⟩
      refine ⟨hxΛ, fun hxW ↦ hxne ?_⟩
      have hmem : (⟨x, hxΛ⟩ : Λ) ∈ Subtype.val ⁻¹' W := hxW
      rw [hW_pre, Set.mem_singleton_iff] at hmem
      exact congrArg Subtype.val hmem
    · rintro ⟨hxΛ, hxW⟩
      refine ⟨hxΛ, fun hx1 ↦ hxW ?_⟩
      have h1W : (1 : Λ) ∈ Subtype.val ⁻¹' W := by
        rw [hW_pre]
        exact Set.mem_singleton 1
      exact hx1.symm ▸ h1W
  have hO_open : IsOpen (((Λ : Set (G × H)) \ {(1 : G × H)})ᶜ) := by
    rw [hdiff_eq]
    exact (hΛ_closed.inter hW_open.isClosed_compl).isOpen_compl
  have hsub : ({(1 : G)} : Set G) ×ˢ (U : Set H) ⊆ ((Λ : Set (G × H)) \ {(1 : G × H)})ᶜ := by
    rintro ⟨g, h⟩ ⟨hg, hh⟩ ⟨hghΛ, hghne⟩
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact hghne (Prod.ext rfl (hinj h hh hghΛ))
  obtain ⟨V_G, V_H, hVG_open, _, h1VG, hVH_sub, hprod_sub⟩ :=
    generalized_tube_lemma isCompact_singleton hU_comp hO_open hsub
  have h1G : (1 : G) ∈ V_G := h1VG (Set.mem_singleton 1)
  have hpre : (Subtype.val : projSubgroupOfCompactOpen Λ U → G) ⁻¹' V_G = {1} := by
    ext ⟨g, h, hhU, hghΛ⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
    constructor
    · intro hgV
      have hmem : (g, h) ∈ ((Λ : Set (G × H)) \ {(1 : G × H)})ᶜ :=
        hprod_sub ⟨hgV, hVH_sub hhU⟩
      by_contra hg1
      exact hmem ⟨hghΛ, fun hpair ↦ hg1 (congrArg Prod.fst hpair)⟩
    · rintro rfl
      exact h1G
  refine discreteTopology_of_isOpen_singleton_one ?_
  rw [← hpre]
  exact hVG_open.preimage continuous_subtype_val

/-- **Product lattice descent along a compact open subgroup**: if $\Lambda \le G \times H$ is a
measure lattice for $\mu_G \times \mu_H$, $U \le H$ is compact open, and
$\Lambda \cap (\{1\} \times U) = \{(1, 1)\}$, then `projSubgroupOfCompactOpen Λ U` is a measure
lattice in $(G, \mu_G)$. -/
theorem isMeasureLattice_projSubgroupOfCompactOpen {G H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (μG : Measure G) [μG.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure]
    {Λ : Subgroup (G × H)} (hΛ : Λ.IsMeasureLattice (μG.prod μH))
    {U : Subgroup H} (hU_open : IsOpen (U : Set H)) (hU_comp : IsCompact (U : Set H))
    (hinj : ∀ h ∈ U, ((1 : G), h) ∈ Λ → h = 1) :
    (projSubgroupOfCompactOpen Λ U).IsMeasureLattice μG := by
  let Γ₀ := projSubgroupOfCompactOpen Λ U
  have _ : DiscreteTopology Λ := hΛ.discreteTopology
  have _ : Countable Λ := hΛ.countable
  have _ : DiscreteTopology Γ₀ := discreteTopology_projSubgroupOfCompactOpen hU_comp hinj
  have _ : Countable Γ₀ := Γ₀.countable_of_discreteTopology
  obtain ⟨F₀, hF₀_meas, hF₀_uniq, _, _, hF₀_fd⟩ :=
    Γ₀.exists_borel_fundamentalDomain_of_discreteTopology
  obtain ⟨D, hD_meas, _, _, hD_cov, hD_fd⟩ :=
    Λ.exists_borel_fundamentalDomain_of_discreteTopology
  let P : Set (G × H) := F₀ ×ˢ (U : Set H)
  have hP_meas : MeasurableSet P := hF₀_meas.prod hU_open.measurableSet
  have hP_disj : Pairwise fun γ₁ γ₂ : Λ ↦
      Disjoint ((γ₁ : G × H) • P) ((γ₂ : G × H) • P) := by
    intro γ₁ γ₂ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    rcases hx₁ with ⟨⟨a₁, b₁⟩, ⟨ha₁, hb₁⟩, h₁⟩
    rcases hx₂ with ⟨⟨a₂, b₂⟩, ⟨ha₂, hb₂⟩, h₂⟩
    have hEq : (γ₁ : G × H) * (a₁, b₁) = (γ₂ : G × H) * (a₂, b₂) := h₁.trans h₂.symm
    have hg_eq : (γ₁ : G × H).1 * a₁ = (γ₂ : G × H).1 * a₂ := congrArg Prod.fst hEq
    have hh_eq : (γ₁ : G × H).2 * b₁ = (γ₂ : G × H).2 * b₂ := congrArg Prod.snd hEq
    have hh_mem : (γ₂ : G × H).2⁻¹ * (γ₁ : G × H).2 ∈ U := by
      have hrel : (γ₂ : G × H).2⁻¹ * (γ₁ : G × H).2 = b₂ * b₁⁻¹ := by
        calc (γ₂ : G × H).2⁻¹ * (γ₁ : G × H).2
            = (γ₂ : G × H).2⁻¹ * ((γ₁ : G × H).2 * b₁) * b₁⁻¹ := by group
          _ = (γ₂ : G × H).2⁻¹ * ((γ₂ : G × H).2 * b₂) * b₁⁻¹ := by rw [hh_eq]
          _ = b₂ * b₁⁻¹ := by group
      rw [hrel]
      exact mul_mem hb₂ (inv_mem hb₁)
    have hprod_mem : ((γ₂ : G × H).1⁻¹ * (γ₁ : G × H).1,
        (γ₂ : G × H).2⁻¹ * (γ₁ : G × H).2) ∈ Λ :=
      mul_mem (inv_mem γ₂.2) γ₁.2
    let δ : Γ₀ := ⟨(γ₂ : G × H).1⁻¹ * (γ₁ : G × H).1, _, hh_mem, hprod_mem⟩
    have hδ_smul : δ • a₁ = a₂ := by
      change (γ₂ : G × H).1⁻¹ * (γ₁ : G × H).1 * a₁ = a₂
      rw [mul_assoc, hg_eq, inv_mul_cancel_left]
    have hδ_eq : δ = 1 := (hF₀_uniq a₁).unique (hδ_smul ▸ ha₂) (by simpa using ha₁)
    have hg12 : (γ₁ : G × H).1 = (γ₂ : G × H).1 := by
      have h1 : (γ₂ : G × H).1⁻¹ * (γ₁ : G × H).1 = 1 := congrArg Subtype.val hδ_eq
      exact (inv_mul_eq_one.mp h1).symm
    have hh12 : (γ₁ : G × H).2 = (γ₂ : G × H).2 := by
      have hmem1 : ((1 : G), (γ₂ : G × H).2⁻¹ * (γ₁ : G × H).2) ∈ Λ := by
        simpa [hg12] using hprod_mem
      have h1 : (γ₂ : G × H).2⁻¹ * (γ₁ : G × H).2 = 1 := hinj _ hh_mem hmem1
      exact (inv_mul_eq_one.mp h1).symm
    exact Subtype.ext (Prod.ext hg12 hh12)
  have hP_le_D : (μG.prod μH) P ≤ (μG.prod μH) D := by
    have hP_sub : P ⊆ ⋃ γ : Λ, ((γ : G × H)⁻¹ • D) ∩ P := by
      intro x hx
      have hx_univ : x ∈ ⋃ γ : Λ, γ • D := hD_cov.symm ▸ Set.mem_univ x
      obtain ⟨γ, hγ⟩ := Set.mem_iUnion.mp hx_univ
      rw [Set.mem_smul_set_iff_inv_smul_mem] at hγ
      refine Set.mem_iUnion.mpr ⟨γ⁻¹, ?_, hx⟩
      rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv]
      exact hγ
    have hstep1 : (μG.prod μH) P ≤ ∑' γ : Λ, (μG.prod μH) (((γ : G × H)⁻¹ • D) ∩ P) :=
      (measure_mono hP_sub).trans (measure_iUnion_le _)
    have hinv_eq (γ : Λ) :
        (μG.prod μH) (((γ : G × H)⁻¹ • D) ∩ P) = (μG.prod μH) (D ∩ ((γ : G × H) • P)) := by
      have hpre : (fun x : G × H ↦ (γ : G × H) * x) ⁻¹' (D ∩ ((γ : G × H) • P)) =
          ((γ : G × H)⁻¹ • D) ∩ P := by
        ext x
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_smul_set_iff_inv_smul_mem,
          inv_inv, smul_eq_mul, inv_mul_cancel_left]
      rw [← hpre, measure_preimage_mul]
    have hdisj_inter : Pairwise fun γ₁ γ₂ : Λ ↦
        Disjoint (D ∩ ((γ₁ : G × H) • P)) (D ∩ ((γ₂ : G × H) • P)) :=
      fun γ₁ γ₂ hne ↦ (hP_disj hne).mono Set.inter_subset_right Set.inter_subset_right
    have hmeas_inter (γ : Λ) : MeasurableSet (D ∩ ((γ : G × H) • P)) :=
      hD_meas.inter (hP_meas.const_smul (γ : G × H))
    calc (μG.prod μH) P
        ≤ ∑' γ : Λ, (μG.prod μH) (((γ : G × H)⁻¹ • D) ∩ P) := hstep1
      _ = ∑' γ : Λ, (μG.prod μH) (D ∩ ((γ : G × H) • P)) := tsum_congr hinv_eq
      _ = (μG.prod μH) (⋃ γ : Λ, D ∩ ((γ : G × H) • P)) :=
          (measure_iUnion hdisj_inter hmeas_inter).symm
      _ ≤ (μG.prod μH) D := measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_left)
  have hD_lt_top : (μG.prod μH) D < ⊤ := by
    have hcov_eq := (hD_fd (μG.prod μH)).covolume_eq_volume
    rw [← hcov_eq]
    exact hΛ.covolume_ne_top.lt_top
  have hprod_lt_top : μG F₀ * μH (U : Set H) < ⊤ := by
    rw [← Measure.prod_prod]
    exact hP_le_D.trans_lt hD_lt_top
  have hU_ne_zero : μH (U : Set H) ≠ 0 :=
    hU_open.measure_ne_zero μH ⟨1, one_mem U⟩
  have hF₀_lt_top : μG F₀ < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_mul hU_ne_zero] at hprod_lt_top
    exact lt_irrefl _ hprod_lt_top
  have hcov_eq : covolume Γ₀ G μG = μG F₀ := (hF₀_fd μG).covolume_eq_volume
  have hlat : Γ₀.IsLattice μG := ⟨inferInstance, inferInstance, hcov_eq ▸ hF₀_lt_top⟩
  have hμG_ne : μG ≠ 0 := by
    intro h0
    exact isOpen_univ.measure_ne_zero μG Set.univ_nonempty (by simp [h0])
  rw [Subgroup.isMeasureLattice_iff_isLattice]
  exact ⟨inferInstance, (hlat.covolume_pos Γ₀ μG hμG_ne).ne', hlat⟩

end ProductLatticeProjection

/-! ### 2. Topological group isomorphism transport of Haar measure and lattices -/

section MeasureTransport

private lemma isHaarMeasure_map_mulEquiv_homeomorph {G H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H]
    (e : G ≃* H) (he : Continuous e) (hes : Continuous e.symm)
    (μ : Measure G) [μ.IsHaarMeasure] :
    (μ.map e).IsHaarMeasure := by
  let hHomeo : G ≃ₜ H :=
    { toEquiv := e.toEquiv
      continuous_toFun := he
      continuous_invFun := hes }
  have he_meas : Measurable e := he.measurable
  refine
    { toIsMulLeftInvariant := ⟨fun h ↦ by
        ext s hs
        have hmulH : Measurable (fun x : H ↦ h * x) :=
          (continuous_const.mul continuous_id).measurable
        have hmulG : Measurable (fun x : G ↦ e.symm h * x) :=
          (continuous_const.mul continuous_id).measurable
        rw [Measure.map_apply hmulH hs,
          Measure.map_apply he_meas (hs.preimage hmulH),
          Measure.map_apply he_meas hs]
        have hpre : e ⁻¹' ((h * ·) ⁻¹' s) = (e.symm h * ·) ⁻¹' (e ⁻¹' s) := by
          ext x
          simp only [Set.mem_preimage, map_mul, e.apply_symm_apply]
        rw [hpre, ← Measure.map_apply hmulG (hs.preimage he_meas),
          map_mul_left_eq_self μ (e.symm h)]⟩
      toIsFiniteMeasureOnCompacts := ⟨fun K hK ↦ by
        rw [Measure.map_apply he_meas hK.isClosed.measurableSet]
        exact (hHomeo.isCompact_preimage.mpr hK).measure_lt_top⟩
      toIsOpenPosMeasure := ⟨fun U hU hUne ↦ by
        rw [Measure.map_apply he_meas hU.measurableSet]
        exact (hU.preimage he).measure_ne_zero μ (hUne.preimage e.surjective)⟩ }

private lemma isMeasureLattice_map_mulEquiv_homeomorph {G H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (e : G ≃* H) (he : Continuous e) (hes : Continuous e.symm)
    (ν : Measure H) [ν.IsHaarMeasure]
    {Γ : Subgroup G}
    (hΓ : Γ.IsMeasureLattice (ν.map e.symm)) :
    (Γ.map e.toMonoidHom).IsMeasureLattice ν := by
  have _ : (ν.map e.symm).IsHaarMeasure :=
    isHaarMeasure_map_mulEquiv_homeomorph e.symm hes he ν
  have _ : DiscreteTopology Γ := hΓ.discreteTopology
  have _ : Countable Γ := hΓ.countable
  have _ : DiscreteTopology (Γ.map e.toMonoidHom) := by
    let eSub : Γ ≃ₜ Γ.map e.toMonoidHom :=
      { toFun := fun x ↦ ⟨e x.1, x.1, x.2, rfl⟩
        invFun := fun y ↦ ⟨e.symm y.1, by
          rcases y.2 with ⟨x, hx, hxy⟩
          have hxe : e.symm y.1 = x := by
            rw [← hxy]
            exact e.symm_apply_apply x
          rwa [hxe]⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
        continuous_toFun := (he.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (hes.comp continuous_subtype_val).subtype_mk fun y ↦ by
          rcases y.2 with ⟨x, hx, hxy⟩
          have hxe : e.symm y.1 = x := by
            rw [← hxy]
            exact e.symm_apply_apply x
          change e.symm y.1 ∈ Γ
          rwa [hxe] }
    exact eSub.symm.isEmbedding.discreteTopology
  have _ : Countable (Γ.map e.toMonoidHom) := (Γ.map e.toMonoidHom).countable_of_discreteTopology
  obtain ⟨D', hD'_meas, hD'_uniq, _, _, hD'_fd⟩ :=
    Γ.exists_borel_fundamentalDomain_of_discreteTopology
  let D : Set H := e.symm ⁻¹' D'
  have hD_meas : MeasurableSet D := hD'_meas.preimage hes.measurable
  have hD_uniq : ∀ y : H, ∃! γ : Γ.map e.toMonoidHom, γ • y ∈ D := by
    intro y
    obtain ⟨γ, hγ, hγ_u⟩ := hD'_uniq (e.symm y)
    refine ⟨⟨e γ.1, γ.1, γ.2, rfl⟩, ?_, ?_⟩
    · change e.symm (e γ.1 * y) ∈ D'
      rw [map_mul, e.symm_apply_apply]
      exact hγ
    · rintro ⟨_, x, hx, rfl⟩ hxD
      change e.symm (e x * y) ∈ D' at hxD
      rw [map_mul, e.symm_apply_apply] at hxD
      have hxeq : (⟨x, hx⟩ : Γ) = γ := hγ_u ⟨x, hx⟩ hxD
      exact Subtype.ext (congrArg (fun z : Γ ↦ e z.1) hxeq)
  have hD_fd : IsFundamentalDomain (Γ.map e.toMonoidHom) D ν :=
    IsFundamentalDomain.mk' hD_meas.nullMeasurableSet hD_uniq
  have hD_lt_top : ν D < ⊤ := by
    have hmap_eq : (ν.map e.symm) D' = ν D :=
      Measure.map_apply hes.measurable hD'_meas
    rw [← hmap_eq, ← (hD'_fd (ν.map e.symm)).covolume_eq_volume]
    exact hΓ.covolume_ne_top.lt_top
  have hlat : (Γ.map e.toMonoidHom).IsLattice ν :=
    ⟨inferInstance, inferInstance, hD_fd.covolume_eq_volume.symm ▸ hD_lt_top⟩
  have hν_ne : ν ≠ 0 := by
    intro h0
    exact isOpen_univ.measure_ne_zero ν Set.univ_nonempty (by simp [h0])
  rw [Subgroup.isMeasureLattice_iff_isLattice]
  exact ⟨inferInstance, (hlat.covolume_pos (Γ.map e.toMonoidHom) ν hν_ne).ne', hlat⟩

end MeasureTransport

/-! ### 3. Global injectivity, maximal matrix valuation, and class-group helpers -/

section ClassGroupDescent

private lemma glMap_comp_apply {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {n : ℕ}
    (f : R →+* S) (g : S →+* T) (A : GL (Fin n) R) :
    Matrix.GeneralLinearGroup.map (g.comp f) A =
      Matrix.GeneralLinearGroup.map g (Matrix.GeneralLinearGroup.map f A) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  simp

private lemma scalar_mul_apply {K : Type*} [CommRing K] {n : ℕ} (c : Kˣ) (A : GL (Fin n) K)
    (i j : Fin n) :
    ((Matrix.GeneralLinearGroup.scalar (Fin n) c * A : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) i j = (c : K) * (A : Matrix (Fin n) (Fin n) K) i j := by
  rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_mul]

private lemma coe_scalar_apply {K : Type*} [CommRing K] {n : ℕ} (c : Kˣ) (i j : Fin n) :
    ((Matrix.GeneralLinearGroup.scalar (Fin n) c : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) i j = if i = j then (c : K) else 0 := by
  rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply]

private lemma globalToSArithmeticPGLHom_injective {n : ℕ} (hn : 1 ≤ n)
    {F : Type*} [Field F] [NumberField F] {S : Finset (NumberFieldPlace F)}
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S) :
    Function.Injective (globalToSArithmeticPGLHom n F S) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
  obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective x
  have hw₀ : Matrix.ProjGenLinGroup.map (algebraMap F w₀.Completion)
      (Matrix.ProjGenLinGroup.mk A) = 1 :=
    congrFun hx ⟨.inl w₀, hS w₀⟩
  rw [Matrix.ProjGenLinGroup.map_mk] at hw₀
  obtain ⟨c, hc⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hw₀
  have hc' : Matrix.GeneralLinearGroup.map (algebraMap F w₀.Completion) A =
      Matrix.GeneralLinearGroup.scalar (Fin n) c⁻¹ := by
    rw [map_inv]
    exact eq_inv_of_mul_eq_one_left hc
  let d : w₀.Completionˣ := c⁻¹
  have hd_eq : Matrix.GeneralLinearGroup.map (algebraMap F w₀.Completion) A =
      Matrix.GeneralLinearGroup.scalar (Fin n) d := hc'
  let i₀ : Fin n := ⟨0, by omega⟩
  have hc_diag (i : Fin n) : algebraMap F w₀.Completion ((A : Matrix (Fin n) (Fin n) F) i i) =
      (d : w₀.Completion) := by
    have hij := congrArg (fun M : GL (Fin n) w₀.Completion ↦
      (M : Matrix (Fin n) (Fin n) w₀.Completion) i i) hd_eq
    simpa only [Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq] using hij
  have hc_off {i j : Fin n} (hij : i ≠ j) :
      algebraMap F w₀.Completion ((A : Matrix (Fin n) (Fin n) F) i j) = 0 := by
    have h0 := congrArg (fun M : GL (Fin n) w₀.Completion ↦
      (M : Matrix (Fin n) (Fin n) w₀.Completion) i j) hd_eq
    simpa only [Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.diagonal_apply_ne _ hij] using h0
  have ha0_ne : (A : Matrix (Fin n) (Fin n) F) i₀ i₀ ≠ 0 := by
    intro h0
    have := hc_diag i₀
    rw [h0, map_zero] at this
    exact d.ne_zero this.symm
  let u : Fˣ := Units.mk0 ((A : Matrix (Fin n) (Fin n) F) i₀ i₀) ha0_ne
  have hA_eq : A = Matrix.GeneralLinearGroup.scalar (Fin n) u := by
    apply Units.ext
    ext i j
    rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq]
      exact (algebraMap F w₀.Completion).injective ((hc_diag i).trans (hc_diag i₀).symm)
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact (algebraMap F w₀.Completion).injective (by rw [hc_off hij, map_zero])
  rw [hA_eq]
  exact Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨u⁻¹, by rw [← map_mul, mul_inv_cancel, map_one]⟩

private lemma valued_algebraMap_eq_valuation {F : Type*} [Field F] [NumberField F]
    (p : HeightOneSpectrum (RingOfIntegers F)) (x : F) :
    (Valued.v (algebraMap F (p.adicCompletion F) x) : WithZero (Multiplicative ℤ)) =
      p.valuation F x :=
  p.valuedAdicCompletion_eq_valuation' x

private lemma mem_adicCompletion_integer_iff_valued_le_one {F : Type*} [Field F] [NumberField F]
    (p : HeightOneSpectrum (RingOfIntegers F)) (x : p.adicCompletion F) :
    x ∈ 𝒪[p.adicCompletion F] ↔
      (Valued.v x : WithZero (Multiplicative ℤ)) ≤ 1 := by
  rw [p.integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring,
    HeightOneSpectrum.mem_adicCompletionIntegers]

private noncomputable def matMaxVal {F : Type*} [Field F] [NumberField F]
    (p : HeightOneSpectrum (RingOfIntegers F)) {n : ℕ} (A : GL (Fin n) F) :
    WithZero (Multiplicative ℤ) :=
  Finset.univ.sup fun ij : Fin n × Fin n ↦
    p.valuation F ((A : Matrix (Fin n) (Fin n) F) ij.1 ij.2)

private lemma matMaxVal_eq_valued {F : Type*} [Field F] [NumberField F]
    (p : HeightOneSpectrum (RingOfIntegers F)) {n : ℕ} (hn : 1 ≤ n)
    {A : GL (Fin n) F} {c : (p.adicCompletion F)ˣ} {K : GL (Fin n) (p.adicCompletion F)}
    (hK : K ∈ glIntSubgroup (p.adicCompletion F) n)
    (hfac : Matrix.GeneralLinearGroup.map (algebraMap F (p.adicCompletion F)) A =
      Matrix.GeneralLinearGroup.scalar (Fin n) c * K) :
    matMaxVal p A = Valued.v (c : p.adicCompletion F) := by
  have hentry (i j : Fin n) :
      algebraMap F (p.adicCompletion F) ((A : Matrix (Fin n) (Fin n) F) i j) =
        (c : p.adicCompletion F) * (K : Matrix (Fin n) (Fin n) (p.adicCompletion F)) i j := by
    have h := congrArg (fun M : GL (Fin n) (p.adicCompletion F) ↦
      (M : Matrix (Fin n) (Fin n) (p.adicCompletion F)) i j) hfac
    simpa [Matrix.GeneralLinearGroup.val_map_apply, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply] using h
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun ij _ ↦ ?_
    rw [← valued_algebraMap_eq_valuation, hentry, map_mul]
    have hKij : (Valued.v ((K : Matrix (Fin n) (Fin n) (p.adicCompletion F)) ij.1 ij.2) :
        WithZero (Multiplicative ℤ)) ≤ 1 :=
      (mem_adicCompletion_integer_iff_valued_le_one p _).mp (hK.1 ij.1 ij.2)
    simpa only [mul_one] using mul_le_mul_right hKij (Valued.v (c : p.adicCompletion F))
  · let i₀ : Fin n := ⟨0, by omega⟩
    have hsum1 : ∑ k : Fin n,
        (K : Matrix (Fin n) (Fin n) (p.adicCompletion F)) i₀ k *
          ((K⁻¹ : GL (Fin n) (p.adicCompletion F)) :
            Matrix (Fin n) (Fin n) (p.adicCompletion F)) k i₀ = 1 := by
      have h := congrArg (fun M : GL (Fin n) (p.adicCompletion F) ↦
        (M : Matrix (Fin n) (Fin n) (p.adicCompletion F)) i₀ i₀) (mul_inv_cancel K)
      rw [Units.val_mul, Matrix.mul_apply, Units.val_one, Matrix.one_apply_eq] at h
      exact h
    have hex : ∃ k : Fin n, (1 : WithZero (Multiplicative ℤ)) ≤
        Valued.v ((K : Matrix (Fin n) (Fin n) (p.adicCompletion F)) i₀ k *
          ((K⁻¹ : GL (Fin n) (p.adicCompletion F)) :
            Matrix (Fin n) (Fin n) (p.adicCompletion F)) k i₀) := by
      by_contra hall
      have hlt : (Valued.v (∑ k : Fin n,
          (K : Matrix (Fin n) (Fin n) (p.adicCompletion F)) i₀ k *
            ((K⁻¹ : GL (Fin n) (p.adicCompletion F)) :
              Matrix (Fin n) (Fin n) (p.adicCompletion F)) k i₀) :
          WithZero (Multiplicative ℤ)) < 1 :=
        Valuation.map_sum_lt Valued.v (by simp) fun k _ ↦ lt_of_not_ge fun hk ↦ hall ⟨k, hk⟩
      rw [hsum1, map_one] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨k, hk⟩ := hex
    rw [map_mul] at hk
    have hKinv : (Valued.v (((K⁻¹ : GL (Fin n) (p.adicCompletion F)) :
        Matrix (Fin n) (Fin n) (p.adicCompletion F)) k i₀) :
        WithZero (Multiplicative ℤ)) ≤ 1 :=
      (mem_adicCompletion_integer_iff_valued_le_one p _).mp (hK.2 k i₀)
    have hKge1 : (1 : WithZero (Multiplicative ℤ)) ≤
        Valued.v ((K : Matrix (Fin n) (Fin n) (p.adicCompletion F)) i₀ k) := by
      calc (1 : WithZero (Multiplicative ℤ))
          ≤ Valued.v ((K : Matrix (Fin n) (Fin n) (p.adicCompletion F)) i₀ k) *
              Valued.v (((K⁻¹ : GL (Fin n) (p.adicCompletion F)) :
                Matrix (Fin n) (Fin n) (p.adicCompletion F)) k i₀) := hk
        _ ≤ Valued.v ((K : Matrix (Fin n) (Fin n) (p.adicCompletion F)) i₀ k) * 1 :=
            mul_le_mul_right hKinv _
        _ = Valued.v ((K : Matrix (Fin n) (Fin n) (p.adicCompletion F)) i₀ k) := mul_one _
    calc (Valued.v (c : p.adicCompletion F) : WithZero (Multiplicative ℤ))
        = Valued.v (c : p.adicCompletion F) * 1 := (mul_one _).symm
      _ ≤ Valued.v (c : p.adicCompletion F) *
            Valued.v ((K : Matrix (Fin n) (Fin n) (p.adicCompletion F)) i₀ k) :=
          mul_le_mul_right hKge1 _
      _ = p.valuation F ((A : Matrix (Fin n) (Fin n) F) i₀ k) := by
          rw [← map_mul, ← hentry, valued_algebraMap_eq_valuation]
      _ ≤ matMaxVal p A :=
          Finset.le_sup (f := fun ij : Fin n × Fin n ↦
            p.valuation F ((A : Matrix (Fin n) (Fin n) F) ij.1 ij.2)) (Finset.mem_univ (i₀, k))

private lemma matMaxVal_scalar_mul {F : Type*} [Field F] [NumberField F]
    (p : HeightOneSpectrum (RingOfIntegers F)) {n : ℕ} (hn : 1 ≤ n)
    (lam : Fˣ) (A : GL (Fin n) F) :
    matMaxVal p (Matrix.GeneralLinearGroup.scalar (Fin n) lam * A) =
      p.valuation F (lam : F) * matMaxVal p A := by
  have hentry (i j : Fin n) :
      ((Matrix.GeneralLinearGroup.scalar (Fin n) lam * A : GL (Fin n) F) :
        Matrix (Fin n) (Fin n) F) i j = (lam : F) * (A : Matrix (Fin n) (Fin n) F) i j := by
    simp [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun ij _ ↦ ?_
    rw [hentry, map_mul]
    exact mul_le_mul_right (Finset.le_sup (f := fun kl : Fin n × Fin n ↦
      p.valuation F ((A : Matrix (Fin n) (Fin n) F) kl.1 kl.2)) (Finset.mem_univ ij)) _
  · have hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
    obtain ⟨ij, _, hij⟩ := Finset.exists_mem_eq_sup _ hne
      (fun kl : Fin n × Fin n ↦ p.valuation F ((A : Matrix (Fin n) (Fin n) F) kl.1 kl.2))
    rw [matMaxVal, hij, ← map_mul, ← hentry]
    exact Finset.le_sup (f := fun kl : Fin n × Fin n ↦
      p.valuation F (((Matrix.GeneralLinearGroup.scalar (Fin n) lam * A : GL (Fin n) F) :
        Matrix (Fin n) (Fin n) F) kl.1 kl.2)) (Finset.mem_univ ij)

private lemma count_finset_prod_unitOfPrime_of_mem {F : Type*} [Field F] [NumberField F]
    (E : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : HeightOneSpectrum (RingOfIntegers F) → ℤ)
    {q : HeightOneSpectrum (RingOfIntegers F)} (hq : q ∈ E) :
    FractionalIdeal.count F q
      ((∏ p ∈ E, p.unitOfPrime F ^ e p : (FractionalIdeal (RingOfIntegers F)⁰ F)ˣ) :
        FractionalIdeal (RingOfIntegers F)⁰ F) = e q := by
  classical
  have hcoe : ((∏ p ∈ E, p.unitOfPrime F ^ e p : (FractionalIdeal (RingOfIntegers F)⁰ F)ˣ) :
      FractionalIdeal (RingOfIntegers F)⁰ F) =
      ∏ p ∈ E, ((p.unitOfPrime F : FractionalIdeal (RingOfIntegers F)⁰ F) ^ e p) := by
    rw [← Units.coeHom_apply, map_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp [Units.val_zpow_eq_zpow_val]
  rw [hcoe, FractionalIdeal.count_prod F q E _ (fun p _ ↦ zpow_ne_zero _ (Units.ne_zero _))]
  simp only [HeightOneSpectrum.coe_unitOfPrime, FractionalIdeal.count_zpow,
    FractionalIdeal.count_maximal, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hq, ↓reduceIte]

private lemma count_finset_prod_unitOfPrime_of_not_mem {F : Type*} [Field F] [NumberField F]
    (E : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : HeightOneSpectrum (RingOfIntegers F) → ℤ)
    {q : HeightOneSpectrum (RingOfIntegers F)} (hq : q ∉ E) :
    FractionalIdeal.count F q
      ((∏ p ∈ E, p.unitOfPrime F ^ e p : (FractionalIdeal (RingOfIntegers F)⁰ F)ˣ) :
        FractionalIdeal (RingOfIntegers F)⁰ F) = 0 := by
  classical
  have hcoe : ((∏ p ∈ E, p.unitOfPrime F ^ e p : (FractionalIdeal (RingOfIntegers F)⁰ F)ˣ) :
      FractionalIdeal (RingOfIntegers F)⁰ F) =
      ∏ p ∈ E, ((p.unitOfPrime F : FractionalIdeal (RingOfIntegers F)⁰ F) ^ e p) := by
    rw [← Units.coeHom_apply, map_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp [Units.val_zpow_eq_zpow_val]
  rw [hcoe, FractionalIdeal.count_prod F q E _ (fun p _ ↦ zpow_ne_zero _ (Units.ne_zero _))]
  simp only [HeightOneSpectrum.coe_unitOfPrime, FractionalIdeal.count_zpow,
    FractionalIdeal.count_maximal, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hq, ↓reduceIte]

private lemma count_eq_zero_of_mem_closure_unitOfPrime {F : Type*} [Field F] [NumberField F]
    {T : Set (HeightOneSpectrum (RingOfIntegers F))}
    {J : (FractionalIdeal (RingOfIntegers F)⁰ F)ˣ}
    (hJ : J ∈ Subgroup.closure ((fun p : HeightOneSpectrum (RingOfIntegers F) ↦
      p.unitOfPrime F) '' T))
    {q : HeightOneSpectrum (RingOfIntegers F)} (hq : q ∉ T) :
    FractionalIdeal.count F q (J : FractionalIdeal (RingOfIntegers F)⁰ F) = 0 := by
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hJ
  · rintro _ ⟨p, hpT, rfl⟩
    rw [HeightOneSpectrum.coe_unitOfPrime]
    exact FractionalIdeal.count_maximal_coprime F q (fun h ↦ hq (h ▸ hpT))
  · exact FractionalIdeal.count_one F q
  · intro x y _ _ hx hy
    rw [Units.val_mul, FractionalIdeal.count_mul F q (Units.ne_zero x) (Units.ne_zero y),
      hx, hy, add_zero]
  · intro x _ hx
    rw [Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, hx, neg_zero]

private lemma finite_relIndex_of_ker_le {G Q : Type*} [Group G] [Group Q] [Finite Q]
    {H K : Subgroup G} (ψ : K →* Q)
    (hker : ψ.ker ≤ H.subgroupOf K) :
    H.IsFiniteRelIndex K := by
  have _ : Finite (K ⧸ ψ.ker) := Finite.of_injective _ (QuotientGroup.kerLift_injective ψ)
  let f : K ⧸ ψ.ker → K ⧸ H.subgroupOf K :=
    Quotient.lift (fun k : K ↦ (k : K ⧸ H.subgroupOf K)) fun a b hab ↦ by
      have hab' : a⁻¹ * b ∈ ψ.ker := (QuotientGroup.leftRel_apply).mp hab
      exact Quotient.sound ((QuotientGroup.leftRel_apply).mpr (hker hab'))
  have hf_surj : Function.Surjective f := by
    intro y
    obtain ⟨k, rfl⟩ := Quotient.exists_rep y
    exact ⟨QuotientGroup.mk k, rfl⟩
  have _ : Finite (K ⧸ H.subgroupOf K) := Finite.of_surjective f hf_surj
  rw [Subgroup.isFiniteRelIndex_iff_finiteIndex, Subgroup.finiteIndex_iff_finite_quotient]
  exact inferInstance

end ClassGroupDescent

/-! ### 4. Splitting $\mathrm{PGL}_n(F_{S'})$ and class-group index bound -/

section SArithmeticSplit

private noncomputable def sArithmeticSplitEquiv {n : ℕ} {F : Type*} [Field F] [NumberField F]
    {S S' : Finset (NumberFieldPlace F)}
    {E_fin : Finset (HeightOneSpectrum (RingOfIntegers F))}
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S)
    (hSS' : S ⊆ S')
    (hES' : ∀ p ∈ E_fin, (Sum.inr p : NumberFieldPlace F) ∈ S')
    (hdisj : ∀ p ∈ E_fin, (Sum.inr p : NumberFieldPlace F) ∉ S)
    (hcover : ∀ p : HeightOneSpectrum (RingOfIntegers F),
      (Sum.inr p : NumberFieldPlace F) ∈ S' → (Sum.inr p : NumberFieldPlace F) ∉ S → p ∈ E_fin) :
    SArithmeticPGL n F S' ≃*
      SArithmeticPGL n F S × (∀ p : E_fin, PGL(n, p.1.adicCompletion F)) := by
  classical
  let H := ∀ p : E_fin, PGL(n, p.1.adicCompletion F)
  let toPair : SArithmeticPGL n F S' → SArithmeticPGL n F S × H := fun g' ↦
    (fun v : S ↦ g' ⟨v.1, hSS' v.2⟩,
      fun p : E_fin ↦ g' ⟨.inr p.1, hES' p.1 p.2⟩)
  let ofPair : SArithmeticPGL n F S × H → SArithmeticPGL n F S' := fun gh ⟨v, hv⟩ ↦
    match v, hv with
    | .inl w, _ => gh.1 ⟨.inl w, hS w⟩
    | .inr p, hv =>
      if hpS : (Sum.inr p : NumberFieldPlace F) ∈ S then gh.1 ⟨.inr p, hpS⟩
      else gh.2 ⟨p, hcover p hv hpS⟩
  refine
    { toFun := toPair
      invFun := ofPair
      left_inv := fun g' ↦ funext fun ⟨v, hv⟩ ↦ ?_
      right_inv := fun ⟨g, h⟩ ↦ Prod.ext (funext fun ⟨v, hv⟩ ↦ ?_) (funext fun ⟨p, hp⟩ ↦ ?_)
      map_mul' := fun _ _ ↦ Prod.ext rfl rfl }
  · dsimp only [ofPair, toPair]
    cases v with
    | inl w => rfl
    | inr p =>
      by_cases hpS : (Sum.inr p : NumberFieldPlace F) ∈ S
      · simp only [hpS, ↓reduceDIte]
      · simp only [hpS, ↓reduceDIte]
  · dsimp only [toPair, ofPair]
    cases v with
    | inl w => rfl
    | inr p =>
      have hpS : (Sum.inr p : NumberFieldPlace F) ∈ S := hv
      simp only [hpS, ↓reduceDIte]
  · dsimp only [toPair, ofPair]
    simp only [hdisj p hp, ↓reduceDIte]

private lemma continuous_sArithmeticSplitEquiv_symm {n : ℕ} {F : Type*} [Field F] [NumberField F]
    {S S' : Finset (NumberFieldPlace F)}
    {E_fin : Finset (HeightOneSpectrum (RingOfIntegers F))}
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S)
    (hSS' : S ⊆ S')
    (hES' : ∀ p ∈ E_fin, (Sum.inr p : NumberFieldPlace F) ∈ S')
    (hdisj : ∀ p ∈ E_fin, (Sum.inr p : NumberFieldPlace F) ∉ S)
    (hcover : ∀ p : HeightOneSpectrum (RingOfIntegers F),
      (Sum.inr p : NumberFieldPlace F) ∈ S' → (Sum.inr p : NumberFieldPlace F) ∉ S → p ∈ E_fin) :
    Continuous (sArithmeticSplitEquiv (n := n) hS hSS' hES' hdisj hcover).symm := by
  classical
  let H := ∀ p : E_fin, PGL(n, p.1.adicCompletion F)
  refine continuous_pi fun ⟨v, hv⟩ ↦ ?_
  cases v with
  | inl w =>
    exact (continuous_apply (A := fun u : S ↦ PGL(n, NumberFieldCompletion F u.1))
      ⟨.inl w, hS w⟩).comp continuous_fst
  | inr p =>
    by_cases hpS : (Sum.inr p : NumberFieldPlace F) ∈ S
    · have hcont : Continuous fun gh : SArithmeticPGL n F S × H ↦ gh.1 ⟨.inr p, hpS⟩ :=
        (continuous_apply (A := fun u : S ↦ PGL(n, NumberFieldCompletion F u.1))
          ⟨.inr p, hpS⟩).comp continuous_fst
      refine hcont.congr fun gh ↦ ?_
      change gh.1 ⟨.inr p, hpS⟩ =
        if h : (Sum.inr p : NumberFieldPlace F) ∈ S then gh.1 ⟨.inr p, h⟩
        else gh.2 ⟨p, hcover p hv h⟩
      simp only [hpS, ↓reduceDIte]
    · have hpE : p ∈ E_fin := hcover p hv hpS
      have hcont : Continuous fun gh : SArithmeticPGL n F S × H ↦ gh.2 ⟨p, hpE⟩ :=
        (continuous_apply (A := fun q : E_fin ↦ PGL(n, q.1.adicCompletion F))
          ⟨p, hpE⟩).comp continuous_snd
      refine hcont.congr fun gh ↦ ?_
      change gh.2 ⟨p, hpE⟩ =
        if h : (Sum.inr p : NumberFieldPlace F) ∈ S then gh.1 ⟨.inr p, h⟩
        else gh.2 ⟨p, hcover p hv h⟩
      simp only [hpS, ↓reduceDIte]

private lemma sIntegral_le_proj {n : ℕ} {F : Type*} [Field F] [NumberField F]
    {S S' : Finset (NumberFieldPlace F)}
    {E_fin : Finset (HeightOneSpectrum (RingOfIntegers F))}
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S)
    (hSS' : S ⊆ S')
    (hES' : ∀ p ∈ E_fin, (Sum.inr p : NumberFieldPlace F) ∈ S')
    (hdisj : ∀ p ∈ E_fin, (Sum.inr p : NumberFieldPlace F) ∉ S)
    (hcover : ∀ p : HeightOneSpectrum (RingOfIntegers F),
      (Sum.inr p : NumberFieldPlace F) ∈ S' → (Sum.inr p : NumberFieldPlace F) ∉ S → p ∈ E_fin) :
    sIntegralPGLSubgroup n F S ≤
      projSubgroupOfCompactOpen
        ((sIntegralPGLSubgroup n F S').map
          (sArithmeticSplitEquiv (n := n) hS hSS' hES' hdisj hcover).toMonoidHom)
        (Subgroup.pi Set.univ fun p : E_fin ↦ pglCompactOpenSubgroup (p.1.adicCompletion F) n) := by
  let Φ := sArithmeticSplitEquiv (n := n) hS hSS' hES' hdisj hcover
  let R_S := (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F
  let R_S' := (finitePlacesOf (S' : Set (NumberFieldPlace F))).integer F
  let inclR : R_S →+* R_S' :=
    { toFun := fun x ↦ ⟨x.1, fun p hp ↦ x.2 p fun hpS ↦ hp (hSS' hpS)⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  rintro _ ⟨γ, rfl⟩
  let γ' : PGL(n, R_S') := Matrix.ProjGenLinGroup.map inclR γ
  refine ⟨(Φ (sIntegralPGLToSArithmeticHom n F S' γ')).2, ?_,
    ⟨sIntegralPGLToSArithmeticHom n F S' γ', ⟨γ', rfl⟩, Prod.ext ?_ rfl⟩⟩
  · intro p _
    obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective γ
    have hpS : p.1 ∉ finitePlacesOf (S : Set (NumberFieldPlace F)) := hdisj p.1 p.2
    let B_p : GL (Fin n) (p.1.adicCompletion F) :=
      Matrix.GeneralLinearGroup.map ((algebraMap F (p.1.adicCompletion F)).comp R_S.subtype) A
    have hA_int : B_p ∈ glIntSubgroup (p.1.adicCompletion F) n := by
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
      · rw [mem_adicCompletion_integer_iff_valued_le_one,
          Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply, RingHom.comp_apply,
          valued_algebraMap_eq_valuation]
        exact ((A : Matrix (Fin n) (Fin n) R_S) i j).2 p.1 hpS
      · rw [mem_adicCompletion_integer_iff_valued_le_one, ← map_inv,
          Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply, RingHom.comp_apply,
          valued_algebraMap_eq_valuation]
        exact (((A⁻¹ : GL (Fin n) R_S) : Matrix (Fin n) (Fin n) R_S) i j).2 p.1 hpS
    refine ⟨B_p, hA_int, ?_⟩
    change Matrix.ProjGenLinGroup.mk B_p =
      Matrix.ProjGenLinGroup.map (algebraMap F (p.1.adicCompletion F))
        (Matrix.ProjGenLinGroup.map R_S'.subtype
          (Matrix.ProjGenLinGroup.map inclR (Matrix.ProjGenLinGroup.mk A)))
    rw [Matrix.ProjGenLinGroup.map_mk, Matrix.ProjGenLinGroup.map_mk,
      Matrix.ProjGenLinGroup.map_mk]
    dsimp only [B_p]
    rw [glMap_comp_apply, ← glMap_comp_apply inclR R_S'.subtype]
    rfl
  · refine funext fun v ↦ ?_
    obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective γ
    change Matrix.ProjGenLinGroup.map (toNumberFieldCompletion F v.1)
      (Matrix.ProjGenLinGroup.map R_S'.subtype
        (Matrix.ProjGenLinGroup.map inclR (Matrix.ProjGenLinGroup.mk A))) =
      Matrix.ProjGenLinGroup.map (toNumberFieldCompletion F v.1)
        (Matrix.ProjGenLinGroup.map R_S.subtype (Matrix.ProjGenLinGroup.mk A))
    rw [Matrix.ProjGenLinGroup.map_mk, Matrix.ProjGenLinGroup.map_mk,
      Matrix.ProjGenLinGroup.map_mk, Matrix.ProjGenLinGroup.map_mk,
      Matrix.ProjGenLinGroup.map_mk, ← glMap_comp_apply inclR R_S'.subtype]
    rfl

private lemma exists_repA_of_mem_proj {n : ℕ} {F : Type*} [Field F] [NumberField F]
    {S S' : Finset (NumberFieldPlace F)}
    {E_fin : Finset (HeightOneSpectrum (RingOfIntegers F))}
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S)
    (hSS' : S ⊆ S')
    (hES' : ∀ p ∈ E_fin, (Sum.inr p : NumberFieldPlace F) ∈ S')
    (hdisj : ∀ p ∈ E_fin, (Sum.inr p : NumberFieldPlace F) ∉ S)
    (hcover : ∀ p : HeightOneSpectrum (RingOfIntegers F),
      (Sum.inr p : NumberFieldPlace F) ∈ S' → (Sum.inr p : NumberFieldPlace F) ∉ S → p ∈ E_fin)
    {g : SArithmeticPGL n F S}
    (hg : g ∈ projSubgroupOfCompactOpen
      ((sIntegralPGLSubgroup n F S').map
        (sArithmeticSplitEquiv (n := n) hS hSS' hES' hdisj hcover).toMonoidHom)
      (Subgroup.pi Set.univ fun p : E_fin ↦ pglCompactOpenSubgroup (p.1.adicCompletion F) n)) :
    ∃ A : GL (Fin n) ((finitePlacesOf (S' : Set (NumberFieldPlace F))).integer F),
      globalToSArithmeticPGLHom n F S
        (Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map
          ((finitePlacesOf (S' : Set (NumberFieldPlace F))).integer F).subtype A)) = g ∧
      ∀ p : E_fin, ∃ (c : (p.1.adicCompletion F)ˣ) (K : GL (Fin n) (p.1.adicCompletion F)),
        K ∈ glIntSubgroup (p.1.adicCompletion F) n ∧
        Matrix.GeneralLinearGroup.map (algebraMap F (p.1.adicCompletion F))
          (Matrix.GeneralLinearGroup.map
            ((finitePlacesOf (S' : Set (NumberFieldPlace F))).integer F).subtype A) =
          Matrix.GeneralLinearGroup.scalar (Fin n) c * K := by
  let R_S' := (finitePlacesOf (S' : Set (NumberFieldPlace F))).integer F
  rcases hg with ⟨h, hhU, g', ⟨γ', rfl⟩, hΦg'⟩
  obtain ⟨A, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective γ'
  have hfst : ((sArithmeticSplitEquiv (n := n) hS hSS' hES' hdisj hcover)
      (sIntegralPGLToSArithmeticHom n F S' (Matrix.ProjGenLinGroup.mk A))).1 = g :=
    congrArg Prod.fst hΦg'
  have hsnd : ((sArithmeticSplitEquiv (n := n) hS hSS' hES' hdisj hcover)
      (sIntegralPGLToSArithmeticHom n F S' (Matrix.ProjGenLinGroup.mk A))).2 = h :=
    congrArg Prod.snd hΦg'
  refine ⟨A, ?_, fun p ↦ ?_⟩
  · rw [← hfst]
    refine funext fun v ↦ ?_
    change Matrix.ProjGenLinGroup.map (toNumberFieldCompletion F v.1)
        (Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map R_S'.subtype A)) =
      Matrix.ProjGenLinGroup.map (toNumberFieldCompletion F v.1)
        (Matrix.ProjGenLinGroup.map R_S'.subtype (Matrix.ProjGenLinGroup.mk A))
    rw [Matrix.ProjGenLinGroup.map_mk, Matrix.ProjGenLinGroup.map_mk,
      Matrix.ProjGenLinGroup.map_mk]
  · have hp_mem : ((sArithmeticSplitEquiv (n := n) hS hSS' hES' hdisj hcover)
        (sIntegralPGLToSArithmeticHom n F S' (Matrix.ProjGenLinGroup.mk A))).2 p ∈
        pglCompactOpenSubgroup (p.1.adicCompletion F) n := by
      rw [hsnd]
      exact hhU p (Set.mem_univ p)
    rcases hp_mem with ⟨K, hK, hKeq⟩
    have hmk_eq : Matrix.ProjGenLinGroup.mk K =
        Matrix.ProjGenLinGroup.mk
          (Matrix.GeneralLinearGroup.map (algebraMap F (p.1.adicCompletion F))
            (Matrix.GeneralLinearGroup.map R_S'.subtype A)) := by
      rw [hKeq]
      change Matrix.ProjGenLinGroup.map (algebraMap F (p.1.adicCompletion F))
        (Matrix.ProjGenLinGroup.map R_S'.subtype (Matrix.ProjGenLinGroup.mk A)) = _
      rw [Matrix.ProjGenLinGroup.map_mk, Matrix.ProjGenLinGroup.map_mk]
    obtain ⟨c, hc⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hmk_eq
    refine ⟨c, K, hK, ?_⟩
    rw [← hc]
    apply Units.ext
    apply Matrix.ext
    intro i j
    simp [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, mul_comm]

private noncomputable def idealOfGL {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (E_fin : Finset (HeightOneSpectrum (RingOfIntegers F))) (AF : GL (Fin n) F) :
    (FractionalIdeal (RingOfIntegers F)⁰ F)ˣ :=
  ∏ p ∈ E_fin, p.unitOfPrime F ^ (-WithZero.log (matMaxVal p AF))

private lemma classOfGL_eq_of_global_eq {n : ℕ} (hn : 1 ≤ n)
    {F : Type*} [Field F] [NumberField F]
    {S S' : Finset (NumberFieldPlace F)}
    {T_fin E_fin : Finset (HeightOneSpectrum (RingOfIntegers F))}
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S)
    (hfinOf_eq : finitePlacesOf (S' : Set (NumberFieldPlace F)) =
      (T_fin : Set (HeightOneSpectrum (RingOfIntegers F))))
    (hE_iff : ∀ p : HeightOneSpectrum (RingOfIntegers F),
      p ∈ E_fin ↔ p ∈ T_fin ∧ p ∉ finitePlacesFinset S)
    (A₁ A₂ : GL (Fin n) ((finitePlacesOf (S' : Set (NumberFieldPlace F))).integer F))
    (heq : globalToSArithmeticPGLHom n F S
        (Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map
          ((finitePlacesOf (S' : Set (NumberFieldPlace F))).integer F).subtype A₁)) =
      globalToSArithmeticPGLHom n F S
        (Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map
          ((finitePlacesOf (S' : Set (NumberFieldPlace F))).integer F).subtype A₂))) :
    (QuotientGroup.mk (ClassGroup.mk F (idealOfGL E_fin
        (Matrix.GeneralLinearGroup.map
          ((finitePlacesOf (S' : Set (NumberFieldPlace F))).integer F).subtype A₁))) :
      ClassGroup (RingOfIntegers F) ⧸
        Subgroup.closure
          (HeightOneSpectrum.classGroupMk '' finitePlacesOf (S : Set (NumberFieldPlace F)))) =
    QuotientGroup.mk (ClassGroup.mk F (idealOfGL E_fin
        (Matrix.GeneralLinearGroup.map
          ((finitePlacesOf (S' : Set (NumberFieldPlace F))).integer F).subtype A₂))) := by
  let R_S' := (finitePlacesOf (S' : Set (NumberFieldPlace F))).integer F
  let A₁F : GL (Fin n) F := Matrix.GeneralLinearGroup.map R_S'.subtype A₁
  let A₂F : GL (Fin n) F := Matrix.GeneralLinearGroup.map R_S'.subtype A₂
  have hmk : Matrix.ProjGenLinGroup.mk A₁F = Matrix.ProjGenLinGroup.mk A₂F :=
    globalToSArithmeticPGLHom_injective hn hS heq
  obtain ⟨lam, hlam⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hmk
  have hA₂_eq : A₂F = Matrix.GeneralLinearGroup.scalar (Fin n) lam * A₁F := by
    rw [← hlam]
    apply Units.ext
    apply Matrix.ext
    intro i j
    simp [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, mul_comm]
  have hlam_val_out : ∀ q : HeightOneSpectrum (RingOfIntegers F), q ∉ T_fin →
      q.valuation F (lam : F) = 1 := by
    intro q hqT
    have hqS' : q ∉ finitePlacesOf (S' : Set (NumberFieldPlace F)) := by rwa [hfinOf_eq]
    let i₀ : Fin n := ⟨0, by omega⟩
    have hsc_pos : Matrix.GeneralLinearGroup.scalar (Fin n) lam =
        Matrix.GeneralLinearGroup.map R_S'.subtype (A₂ * A₁⁻¹) := by
      rw [map_mul, map_inv]
      change Matrix.GeneralLinearGroup.scalar (Fin n) lam = A₂F * A₁F⁻¹
      rw [hA₂_eq, mul_inv_cancel_right]
    have hsc_neg : Matrix.GeneralLinearGroup.scalar (Fin n) lam⁻¹ =
        Matrix.GeneralLinearGroup.map R_S'.subtype (A₁ * A₂⁻¹) := by
      rw [map_mul, map_inv]
      change Matrix.GeneralLinearGroup.scalar (Fin n) lam⁻¹ = A₁F * A₂F⁻¹
      rw [hA₂_eq, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul,
        ← map_inv (Matrix.GeneralLinearGroup.scalar (Fin n))]
    have hle1 : q.valuation F (lam : F) ≤ 1 := by
      have h := congrArg (fun M : GL (Fin n) F ↦ (M : Matrix (Fin n) (Fin n) F) i₀ i₀) hsc_pos
      rw [coe_scalar_apply, Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply] at h
      simp only [↓reduceIte] at h
      rw [h]
      exact (((A₂ * A₁⁻¹ : GL (Fin n) R_S') : Matrix (Fin n) (Fin n) R_S') i₀ i₀).2 q hqS'
    have hge1 : 1 ≤ q.valuation F (lam : F) := by
      have h := congrArg (fun M : GL (Fin n) F ↦ (M : Matrix (Fin n) (Fin n) F) i₀ i₀) hsc_neg
      rw [coe_scalar_apply, Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply] at h
      simp only [↓reduceIte] at h
      have hinv_le : q.valuation F ((lam⁻¹ : Fˣ) : F) ≤ 1 := by
        rw [h]
        exact (((A₁ * A₂⁻¹ : GL (Fin n) R_S') : Matrix (Fin n) (Fin n) R_S') i₀ i₀).2 q hqS'
      rw [Units.val_inv_eq_inv_val, map_inv₀] at hinv_le
      have hne : q.valuation F (lam : F) ≠ 0 := by
        rw [ne_eq, Valuation.zero_iff]; exact lam.ne_zero
      calc (1 : WithZero (Multiplicative ℤ))
          = (q.valuation F (lam : F))⁻¹ * q.valuation F (lam : F) := (inv_mul_cancel₀ hne).symm
        _ ≤ 1 * q.valuation F (lam : F) := mul_le_mul_left hinv_le _
        _ = q.valuation F (lam : F) := one_mul _
    exact le_antisymm hle1 hge1
  rw [QuotientGroup.eq, ← map_inv, ← map_mul]
  refine ClassGroup.mk_mem_closure_of_count_eq F lam fun q hqS ↦ ?_
  have hqSf : q ∉ finitePlacesFinset S := fun h ↦ hqS (mem_finitePlacesFinset.mp h)
  rw [Units.val_mul, FractionalIdeal.count_mul F q (Units.ne_zero _) (Units.ne_zero _),
    Units.val_inv_eq_inv_val, FractionalIdeal.count_inv,
    ← coe_toPrincipalIdeal lam,
    FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation]
  by_cases hqE : q ∈ E_fin
  · rw [idealOfGL, idealOfGL, count_finset_prod_unitOfPrime_of_mem E_fin _ hqE,
      count_finset_prod_unitOfPrime_of_mem E_fin _ hqE]
    change -(-(WithZero.log (matMaxVal q A₁F))) + -(WithZero.log (matMaxVal q A₂F)) =
      -(WithZero.log (q.valuation F (lam : F)))
    rw [hA₂_eq, matMaxVal_scalar_mul q hn lam]
    have hlam_ne : q.valuation F (lam : F) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]; exact lam.ne_zero
    have hM_ne : matMaxVal q A₁F ≠ 0 := by
      intro h0
      let i₀ : Fin n := ⟨0, by omega⟩
      have hdet : (A₁F : Matrix (Fin n) (Fin n) F) ≠ 0 := by
        intro hZ
        have h1 := congrArg (fun M : GL (Fin n) F ↦ (M : Matrix (Fin n) (Fin n) F) i₀ i₀)
          (mul_inv_cancel A₁F)
        rw [Units.val_mul, hZ, zero_mul, Units.val_one, Matrix.zero_apply,
          Matrix.one_apply_eq] at h1
        exact zero_ne_one h1
      obtain ⟨i, j, hij⟩ : ∃ i j : Fin n, (A₁F : Matrix (Fin n) (Fin n) F) i j ≠ 0 := by
        by_contra hall
        exact hdet (Matrix.ext fun i j ↦ Classical.byContradiction fun hij ↦ hall ⟨i, j, hij⟩)
      have hle := Finset.le_sup (f := fun kl : Fin n × Fin n ↦
        q.valuation F ((A₁F : Matrix (Fin n) (Fin n) F) kl.1 kl.2)) (Finset.mem_univ (i, j))
      rw [← matMaxVal, h0, le_zero_iff, Valuation.zero_iff] at hle
      exact hij hle
    rw [WithZero.log_mul hlam_ne hM_ne]
    ring
  · have hqT : q ∉ T_fin := fun h ↦ hqE ((hE_iff q).mpr ⟨h, hqSf⟩)
    rw [idealOfGL, idealOfGL, count_finset_prod_unitOfPrime_of_not_mem E_fin _ hqE,
      count_finset_prod_unitOfPrime_of_not_mem E_fin _ hqE,
      neg_zero, add_zero, hlam_val_out q hqT, WithZero.log_one, neg_zero]

private lemma mem_sIntegral_of_classOfGL_eq_one {n : ℕ} (hn : 1 ≤ n)
    {F : Type*} [Field F] [NumberField F]
    {S S' : Finset (NumberFieldPlace F)}
    {T_fin E_fin : Finset (HeightOneSpectrum (RingOfIntegers F))}
    (hfinOf_eq : finitePlacesOf (S' : Set (NumberFieldPlace F)) =
      (T_fin : Set (HeightOneSpectrum (RingOfIntegers F))))
    (hE_iff : ∀ p : HeightOneSpectrum (RingOfIntegers F),
      p ∈ E_fin ↔ p ∈ T_fin ∧ p ∉ finitePlacesFinset S)
    {g : SArithmeticPGL n F S}
    (A : GL (Fin n) ((finitePlacesOf (S' : Set (NumberFieldPlace F))).integer F))
    (hrep_eq : globalToSArithmeticPGLHom n F S
      (Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map
        ((finitePlacesOf (S' : Set (NumberFieldPlace F))).integer F).subtype A)) = g)
    (hrep_loc : ∀ p : E_fin, ∃ (c : (p.1.adicCompletion F)ˣ)
      (K : GL (Fin n) (p.1.adicCompletion F)),
      K ∈ glIntSubgroup (p.1.adicCompletion F) n ∧
      Matrix.GeneralLinearGroup.map (algebraMap F (p.1.adicCompletion F))
        (Matrix.GeneralLinearGroup.map
          ((finitePlacesOf (S' : Set (NumberFieldPlace F))).integer F).subtype A) =
        Matrix.GeneralLinearGroup.scalar (Fin n) c * K)
    (hclass1 : ClassGroup.mk F (idealOfGL E_fin (Matrix.GeneralLinearGroup.map
        ((finitePlacesOf (S' : Set (NumberFieldPlace F))).integer F).subtype A)) ∈
      Subgroup.closure
        (HeightOneSpectrum.classGroupMk '' finitePlacesOf (S : Set (NumberFieldPlace F)))) :
    g ∈ sIntegralPGLSubgroup n F S := by
  let R_S := (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F
  let R_S' := (finitePlacesOf (S' : Set (NumberFieldPlace F))).integer F
  let AF : GL (Fin n) F := Matrix.GeneralLinearGroup.map R_S'.subtype A
  have hmap_closure :
      Subgroup.closure
        (HeightOneSpectrum.classGroupMk '' finitePlacesOf (S : Set (NumberFieldPlace F))) =
      Subgroup.map (ClassGroup.mk F)
        (Subgroup.closure ((fun p : HeightOneSpectrum (RingOfIntegers F) ↦
          p.unitOfPrime F) '' finitePlacesOf (S : Set (NumberFieldPlace F)))) := by
    have hmk_eq : (fun p : HeightOneSpectrum (RingOfIntegers F) ↦
        ClassGroup.mk F (p.unitOfPrime F)) = HeightOneSpectrum.classGroupMk := by
      funext p
      rw [p.classGroupMk_eq_mk F]
      exact congrArg _ (Units.ext (p.coe_unitOfPrime F))
    simp only [MonoidHom.map_closure, Set.image_image, hmk_eq]
  rw [hmap_closure] at hclass1
  rcases hclass1 with ⟨J, hJ, hJeq⟩
  have htriv : ClassGroup.mk F (idealOfGL E_fin AF * J⁻¹) = 1 := by
    rw [map_mul, map_inv, hJeq, mul_inv_cancel]
  obtain ⟨lam, hlam⟩ := ClassGroup.mk_eq_one_iff_exists.mp htriv
  let BF : GL (Fin n) F := Matrix.GeneralLinearGroup.scalar (Fin n) lam⁻¹ * AF
  have hBF_int : ∀ (q : HeightOneSpectrum (RingOfIntegers F)),
      q ∉ finitePlacesOf (S : Set (NumberFieldPlace F)) →
      (∀ i j : Fin n, q.valuation F ((BF : Matrix (Fin n) (Fin n) F) i j) ≤ 1) ∧
      (∀ i j : Fin n,
        q.valuation F (((BF⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j) ≤ 1) := by
    intro q hqS
    have hqSf : q ∉ finitePlacesFinset S := fun h ↦ hqS (mem_finitePlacesFinset.mp h)
    have hcount_lam : -WithZero.log (q.valuation F (lam : F)) =
        FractionalIdeal.count F q
          ((idealOfGL E_fin AF : (FractionalIdeal (RingOfIntegers F)⁰ F)ˣ) :
            FractionalIdeal (RingOfIntegers F)⁰ F) := by
      have h := congrArg (fun I : (FractionalIdeal (RingOfIntegers F)⁰ F)ˣ ↦
        FractionalIdeal.count F q (I : FractionalIdeal (RingOfIntegers F)⁰ F)) hlam
      rw [FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation,
        Units.val_mul, FractionalIdeal.count_mul F q (Units.ne_zero _) (Units.ne_zero _),
        Units.val_inv_eq_inv_val, FractionalIdeal.count_inv,
        count_eq_zero_of_mem_closure_unitOfPrime hJ hqS, neg_zero, add_zero] at h
      exact h
    by_cases hqE : q ∈ E_fin
    · obtain ⟨c, K, hK, hfac⟩ := hrep_loc ⟨q, hqE⟩
      have hval_lam_eq : q.valuation F (lam : F) = Valued.v (c : q.adicCompletion F) := by
        rw [idealOfGL, count_finset_prod_unitOfPrime_of_mem E_fin _ hqE,
          matMaxVal_eq_valued q hn hK hfac, neg_inj] at hcount_lam
        have h1 : q.valuation F (lam : F) ≠ 0 := by
          rw [ne_eq, Valuation.zero_iff]; exact lam.ne_zero
        have h2 : (Valued.v (c : q.adicCompletion F) : WithZero (Multiplicative ℤ)) ≠ 0 := by
          rw [ne_eq, Valuation.zero_iff]; exact c.ne_zero
        rw [← WithZero.exp_log h1, ← WithZero.exp_log h2, hcount_lam]
      let uq : (q.adicCompletion F)ˣ :=
        Units.map (algebraMap F (q.adicCompletion F)).toMonoidHom lam⁻¹ * c
      have huq_val : (Valued.v (uq : q.adicCompletion F) : WithZero (Multiplicative ℤ)) = 1 := by
        have huq_coe : (uq : q.adicCompletion F) =
            (algebraMap F (q.adicCompletion F) (lam : F))⁻¹ * (c : q.adicCompletion F) := by
          change algebraMap F (q.adicCompletion F) ((lam⁻¹ : Fˣ) : F) *
            (c : q.adicCompletion F) = _
          rw [Units.val_inv_eq_inv_val, map_inv₀]
        rw [huq_coe, map_mul, map_inv₀, valued_algebraMap_eq_valuation, hval_lam_eq]
        exact inv_mul_cancel₀ (by rw [ne_eq, Valuation.zero_iff]; exact c.ne_zero)
      have hBF_q : Matrix.GeneralLinearGroup.map (algebraMap F (q.adicCompletion F)) BF =
          Matrix.GeneralLinearGroup.scalar (Fin n) uq * K := by
        change Matrix.GeneralLinearGroup.map (algebraMap F (q.adicCompletion F))
          (Matrix.GeneralLinearGroup.scalar (Fin n) lam⁻¹ * AF) = _
        rw [map_mul, hfac, ← mul_assoc, map_mul]
        congr 2
        apply Units.ext
        apply Matrix.ext
        intro i j
        rw [Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply, coe_scalar_apply,
          coe_scalar_apply]
        split_ifs with hij
        · rfl
        · simp
      have hsc_int : Matrix.GeneralLinearGroup.scalar (Fin n) uq ∈
          glIntSubgroup (q.adicCompletion F) n := by
        refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
        · rw [mem_adicCompletion_integer_iff_valued_le_one, coe_scalar_apply]
          split_ifs with hij
          · simp [huq_val]
          · simp
        · rw [mem_adicCompletion_integer_iff_valued_le_one,
            ← map_inv (Matrix.GeneralLinearGroup.scalar (Fin n)), coe_scalar_apply]
          split_ifs with hij
          · simp [Units.val_inv_eq_inv_val, huq_val]
          · simp
      have hBF_glInt : Matrix.GeneralLinearGroup.map (algebraMap F (q.adicCompletion F)) BF ∈
          glIntSubgroup (q.adicCompletion F) n := by
        rw [hBF_q]
        exact mul_mem hsc_int hK
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
      · rw [← valued_algebraMap_eq_valuation]
        exact (mem_adicCompletion_integer_iff_valued_le_one q _).mp (hBF_glInt.1 i j)
      · rw [← valued_algebraMap_eq_valuation]
        have hinv := hBF_glInt.2 i j
        rw [← map_inv] at hinv
        exact (mem_adicCompletion_integer_iff_valued_le_one q _).mp hinv
    · have hqT : q ∉ T_fin := fun h ↦ hqE ((hE_iff q).mpr ⟨h, hqSf⟩)
      have hqS' : q ∉ finitePlacesOf (S' : Set (NumberFieldPlace F)) := by rwa [hfinOf_eq]
      have hval_lam1 : q.valuation F (lam : F) = 1 := by
        rw [idealOfGL, count_finset_prod_unitOfPrime_of_not_mem E_fin _ hqE,
          neg_eq_zero] at hcount_lam
        have h1 : q.valuation F (lam : F) ≠ 0 := by
          rw [ne_eq, Valuation.zero_iff]; exact lam.ne_zero
        rw [← WithZero.exp_log h1, hcount_lam, WithZero.exp_zero]
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
      · have hentry : (BF : Matrix (Fin n) (Fin n) F) i j =
            ((lam⁻¹ : Fˣ) : F) * (AF : Matrix (Fin n) (Fin n) F) i j :=
          scalar_mul_apply lam⁻¹ AF i j
        rw [hentry, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hval_lam1, inv_one, one_mul]
        exact ((A : Matrix (Fin n) (Fin n) R_S') i j).2 q hqS'
      · have hentry : ((BF⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j =
            ((AF⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j * (lam : F) := by
          have hinv : BF⁻¹ = AF⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin n) lam := by
            simp [BF, mul_inv_rev]
          rw [hinv, Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
            Matrix.mul_diagonal]
        rw [hentry, map_mul, hval_lam1, mul_one]
        have hAF_inv : ((AF⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j =
            (((A⁻¹ : GL (Fin n) R_S') : Matrix (Fin n) (Fin n) R_S') i j : F) := by
          change ((Matrix.GeneralLinearGroup.map R_S'.subtype A)⁻¹ : GL (Fin n) F) i j = _
          rw [← map_inv]
          rfl
        rw [hAF_inv]
        exact (((A⁻¹ : GL (Fin n) R_S') : Matrix (Fin n) (Fin n) R_S') i j).2 q hqS'
  let B : GL (Fin n) R_S :=
    { val := Matrix.of fun i j ↦
        ⟨(BF : Matrix (Fin n) (Fin n) F) i j, fun q hqS ↦ (hBF_int q hqS).1 i j⟩
      inv := Matrix.of fun i j ↦
        ⟨((BF⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j,
          fun q hqS ↦ (hBF_int q hqS).2 i j⟩
      val_inv := by
        ext i j
        have h := congrArg (fun M : GL (Fin n) F ↦ (M : Matrix (Fin n) (Fin n) F) i j)
          (mul_inv_cancel BF)
        rw [Units.val_mul, Matrix.mul_apply, Units.val_one] at h
        have hsub (x : R_S) : R_S.subtype x = (x : F) := rfl
        change R_S.subtype _ = R_S.subtype ((1 : Matrix (Fin n) (Fin n) R_S) i j)
        rw [Matrix.mul_apply, map_sum]
        simp only [map_mul]
        simp only [Matrix.of_apply, hsub]
        rw [h]
        by_cases hij : i = j
        · subst hij; simp [Matrix.one_apply_eq]
        · simp [Matrix.one_apply_ne hij]
      inv_val := by
        ext i j
        have h := congrArg (fun M : GL (Fin n) F ↦ (M : Matrix (Fin n) (Fin n) F) i j)
          (inv_mul_cancel BF)
        rw [Units.val_mul, Matrix.mul_apply, Units.val_one] at h
        have hsub (x : R_S) : R_S.subtype x = (x : F) := rfl
        change R_S.subtype _ = R_S.subtype ((1 : Matrix (Fin n) (Fin n) R_S) i j)
        rw [Matrix.mul_apply, map_sum]
        simp only [map_mul]
        simp only [Matrix.of_apply, hsub]
        rw [h]
        by_cases hij : i = j
        · subst hij; simp [Matrix.one_apply_eq]
        · simp [Matrix.one_apply_ne hij] }
  refine ⟨Matrix.ProjGenLinGroup.mk B, ?_⟩
  have hmapB : Matrix.GeneralLinearGroup.map R_S.subtype B = BF := by
    apply Units.ext
    ext i j
    rfl
  have hmkB : Matrix.ProjGenLinGroup.map R_S.subtype (Matrix.ProjGenLinGroup.mk B) =
      Matrix.ProjGenLinGroup.mk AF := by
    rw [Matrix.ProjGenLinGroup.map_mk, hmapB]
    refine Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨lam, ?_⟩
    apply Units.ext
    apply Matrix.ext
    intro i j
    rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.mul_diagonal, scalar_mul_apply lam⁻¹ AF i j, Units.val_inv_eq_inv_val]
    have hlam_ne : (lam : F) ≠ 0 := lam.ne_zero
    calc (lam : F)⁻¹ * (AF : Matrix (Fin n) (Fin n) F) i j * (lam : F)
        = (lam : F)⁻¹ * (lam : F) * (AF : Matrix (Fin n) (Fin n) F) i j := by ring
      _ = (AF : Matrix (Fin n) (Fin n) F) i j := by rw [inv_mul_cancel₀ hlam_ne, one_mul]
  change globalToSArithmeticPGLHom n F S
    (Matrix.ProjGenLinGroup.map R_S.subtype (Matrix.ProjGenLinGroup.mk B)) = g
  rw [hmkB]
  exact hrep_eq

private lemma isFiniteRelIndex_sIntegral_of_proj {n : ℕ} (hn : 1 ≤ n)
    {F : Type*} [Field F] [NumberField F]
    {S S' : Finset (NumberFieldPlace F)}
    {T_fin E_fin : Finset (HeightOneSpectrum (RingOfIntegers F))}
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S)
    (hSS' : S ⊆ S')
    (hES' : ∀ p ∈ E_fin, (Sum.inr p : NumberFieldPlace F) ∈ S')
    (hdisj : ∀ p ∈ E_fin, (Sum.inr p : NumberFieldPlace F) ∉ S)
    (hcover : ∀ p : HeightOneSpectrum (RingOfIntegers F),
      (Sum.inr p : NumberFieldPlace F) ∈ S' → (Sum.inr p : NumberFieldPlace F) ∉ S → p ∈ E_fin)
    (hfinOf_eq : finitePlacesOf (S' : Set (NumberFieldPlace F)) =
      (T_fin : Set (HeightOneSpectrum (RingOfIntegers F))))
    (hE_iff : ∀ p : HeightOneSpectrum (RingOfIntegers F),
      p ∈ E_fin ↔ p ∈ T_fin ∧ p ∉ finitePlacesFinset S) :
    (sIntegralPGLSubgroup n F S).IsFiniteRelIndex
      (projSubgroupOfCompactOpen
        ((sIntegralPGLSubgroup n F S').map
          (sArithmeticSplitEquiv (n := n) hS hSS' hES' hdisj hcover).toMonoidHom)
        (Subgroup.pi Set.univ fun p : E_fin ↦
          pglCompactOpenSubgroup (p.1.adicCompletion F) n)) := by
  let Γ₀ := projSubgroupOfCompactOpen
    ((sIntegralPGLSubgroup n F S').map
      (sArithmeticSplitEquiv (n := n) hS hSS' hES' hdisj hcover).toMonoidHom)
    (Subgroup.pi Set.univ fun p : E_fin ↦ pglCompactOpenSubgroup (p.1.adicCompletion F) n)
  let R_S' := (finitePlacesOf (S' : Set (NumberFieldPlace F))).integer F
  let clSub : Subgroup (ClassGroup (RingOfIntegers F)) :=
    Subgroup.closure
      (HeightOneSpectrum.classGroupMk '' finitePlacesOf (S : Set (NumberFieldPlace F)))
  let Q := ClassGroup (RingOfIntegers F) ⧸ clSub
  have _ : Finite Q := Finite.of_surjective _ QuotientGroup.mk_surjective
  let classOfGL (AF : GL (Fin n) F) : Q :=
    QuotientGroup.mk (ClassGroup.mk F (idealOfGL E_fin AF))
  choose repA hrep_eq hrep_loc using fun g : Γ₀ ↦
    exists_repA_of_mem_proj hS hSS' hES' hdisj hcover g.2
  let ψ : Γ₀ →* Q :=
    { toFun := fun g ↦ classOfGL (Matrix.GeneralLinearGroup.map R_S'.subtype (repA g))
      map_one' := by
        have h1 := classOfGL_eq_of_global_eq hn hS hfinOf_eq hE_iff (repA 1) 1
          (by rw [hrep_eq 1, map_one, map_one, map_one]; rfl)
        rw [show classOfGL (Matrix.GeneralLinearGroup.map R_S'.subtype (repA 1)) =
            classOfGL (Matrix.GeneralLinearGroup.map R_S'.subtype (1 : GL (Fin n) R_S')) from h1]
        have hmat1 (p : HeightOneSpectrum (RingOfIntegers F)) :
            matMaxVal p (1 : GL (Fin n) F) = 1 :=
          (matMaxVal_eq_valued p hn (one_mem (glIntSubgroup (p.adicCompletion F) n))
            (by rw [map_one, map_one, one_mul])).trans (by simp)
        dsimp only [classOfGL, idealOfGL]
        rw [map_one]
        have hprod1 :
            (∏ p ∈ E_fin, p.unitOfPrime F ^ (-WithZero.log (matMaxVal p (1 : GL (Fin n) F)))) =
              1 :=
          Finset.prod_eq_one fun p _ ↦ by rw [hmat1 p, WithZero.log_one, neg_zero, zpow_zero]
        rw [hprod1, map_one, QuotientGroup.mk_one]
      map_mul' := fun g₁ g₂ ↦ by
        have hmul_eq := classOfGL_eq_of_global_eq hn hS hfinOf_eq hE_iff
          (repA (g₁ * g₂)) (repA g₁ * repA g₂) (by
            rw [hrep_eq (g₁ * g₂), map_mul, map_mul, map_mul, hrep_eq g₁, hrep_eq g₂]
            rfl)
        rw [show classOfGL (Matrix.GeneralLinearGroup.map R_S'.subtype (repA (g₁ * g₂))) =
            classOfGL (Matrix.GeneralLinearGroup.map R_S'.subtype (repA g₁ * repA g₂)) from hmul_eq]
        dsimp only [classOfGL]
        rw [← QuotientGroup.mk_mul, ← map_mul (ClassGroup.mk F)]
        congr 2
        dsimp only [idealOfGL]
        rw [map_mul, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        obtain ⟨c₁, K₁, hK₁, hfac₁⟩ := hrep_loc g₁ ⟨p, hp⟩
        obtain ⟨c₂, K₂, hK₂, hfac₂⟩ := hrep_loc g₂ ⟨p, hp⟩
        have hfac12 : Matrix.GeneralLinearGroup.map (algebraMap F (p.adicCompletion F))
            (Matrix.GeneralLinearGroup.map R_S'.subtype (repA g₁) *
              Matrix.GeneralLinearGroup.map R_S'.subtype (repA g₂)) =
            Matrix.GeneralLinearGroup.scalar (Fin n) (c₁ * c₂) * (K₁ * K₂) := by
          rw [map_mul, hfac₁, hfac₂, map_mul]
          have hcomm : K₁ * Matrix.GeneralLinearGroup.scalar (Fin n) c₂ =
              Matrix.GeneralLinearGroup.scalar (Fin n) c₂ * K₁ := by
            apply Units.ext
            apply Matrix.ext
            intro i j
            simp [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
              mul_comm]
          calc Matrix.GeneralLinearGroup.scalar (Fin n) c₁ * K₁ *
                (Matrix.GeneralLinearGroup.scalar (Fin n) c₂ * K₂)
              = Matrix.GeneralLinearGroup.scalar (Fin n) c₁ *
                  (K₁ * Matrix.GeneralLinearGroup.scalar (Fin n) c₂) * K₂ := by group
            _ = Matrix.GeneralLinearGroup.scalar (Fin n) c₁ *
                  (Matrix.GeneralLinearGroup.scalar (Fin n) c₂ * K₁) * K₂ := by rw [hcomm]
            _ = Matrix.GeneralLinearGroup.scalar (Fin n) c₁ *
                  Matrix.GeneralLinearGroup.scalar (Fin n) c₂ * (K₁ * K₂) := by group
        have hm1 := matMaxVal_eq_valued p hn hK₁ hfac₁
        have hm2 := matMaxVal_eq_valued p hn hK₂ hfac₂
        have hm12 := matMaxVal_eq_valued p hn (mul_mem hK₁ hK₂) hfac12
        rw [hm1, hm2, hm12, Units.val_mul, map_mul,
          WithZero.log_mul (by rw [ne_eq, Valuation.zero_iff]; exact c₁.ne_zero)
            (by rw [ne_eq, Valuation.zero_iff]; exact c₂.ne_zero),
          neg_add, zpow_add] }
  refine finite_relIndex_of_ker_le ψ fun g hg ↦ ?_
  rw [MonoidHom.mem_ker] at hg
  change QuotientGroup.mk (ClassGroup.mk F
    (idealOfGL E_fin (Matrix.GeneralLinearGroup.map R_S'.subtype (repA g)))) = 1 at hg
  rw [QuotientGroup.eq_one_iff] at hg
  exact mem_sIntegral_of_classOfGL_eq_one hn hfinOf_eq hE_iff (repA g)
    (hrep_eq g) (hrep_loc g) hg

end SArithmeticSplit

/-! ### 5. General Borel $S$-arithmetic lattice theorem for $\mathrm{PGL}_n$ -/

section BorelMain

/-- **Borel's $S$-arithmetic lattice theorem (measure-lattice form)**: for every $n \ge 1$, every
number field $F$, and every finite set of places $S$ containing all archimedean places,
$\mathrm{PGL}_n(\mathcal{O}_{F, S})$ is a finite-covolume measure lattice in $\mathrm{PGL}_n(F_S)$
with respect to every Borel left Haar measure $\mu$. -/
theorem isMeasureLattice_sIntegralPGLSubgroup {n : ℕ} (hn : 1 ≤ n)
    (F : Type*) [Field F] [NumberField F]
    (S : Finset (NumberFieldPlace F))
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S)
    [MeasurableSpace (SArithmeticPGL n F S)] [BorelSpace (SArithmeticPGL n F S)]
    (μ : Measure (SArithmeticPGL n F S)) [μ.IsHaarMeasure] :
    (sIntegralPGLSubgroup n F S).IsMeasureLattice μ := by
  classical
  let S_f : Finset (HeightOneSpectrum (RingOfIntegers F)) := finitePlacesFinset S
  obtain ⟨T_fin, hST, hPID_T⟩ :=
    IsDedekindDomain.exists_finset_superset_isPrincipalIdealRing_integer
      (R := RingOfIntegers F) F S_f
  let inrPlace : HeightOneSpectrum (RingOfIntegers F) → NumberFieldPlace F := Sum.inr
  let S' : Finset (NumberFieldPlace F) := S ∪ T_fin.image inrPlace
  have hSS' : S ⊆ S' := Finset.subset_union_left
  have hS' : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S' :=
    fun w ↦ hSS' (hS w)
  have hSf' : finitePlacesFinset S' = T_fin := by
    ext p
    rw [mem_finitePlacesFinset]
    change inrPlace p ∈ S ∪ T_fin.image inrPlace ↔ p ∈ T_fin
    rw [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (hpS | ⟨q, hqT, hqp⟩)
      · exact hST (mem_finitePlacesFinset.mpr hpS)
      · exact Sum.inr.inj hqp ▸ hqT
    · intro hpT
      exact Or.inr ⟨p, hpT, rfl⟩
  have hfinOf_eq : finitePlacesOf (S' : Set (NumberFieldPlace F)) =
      (T_fin : Set (HeightOneSpectrum (RingOfIntegers F))) := by
    rw [← coe_finitePlacesFinset, hSf']
  have _ : IsPrincipalIdealRing ((finitePlacesOf (S' : Set (NumberFieldPlace F))).integer F) := by
    rw [hfinOf_eq]
    exact hPID_T
  let E_fin : Finset (HeightOneSpectrum (RingOfIntegers F)) := T_fin \ S_f
  have hE_iff : ∀ p : HeightOneSpectrum (RingOfIntegers F),
      p ∈ E_fin ↔ p ∈ T_fin ∧ p ∉ finitePlacesFinset S := fun p ↦ Finset.mem_sdiff
  have hES' : ∀ p ∈ E_fin, (Sum.inr p : NumberFieldPlace F) ∈ S' := fun p hp ↦
    Finset.mem_union_right S (Finset.mem_image_of_mem inrPlace (Finset.mem_sdiff.mp hp).1)
  have hdisj : ∀ p ∈ E_fin, (Sum.inr p : NumberFieldPlace F) ∉ S := fun p hp hpS ↦
    (Finset.mem_sdiff.mp hp).2 (mem_finitePlacesFinset.mpr hpS)
  have hcover : ∀ p : HeightOneSpectrum (RingOfIntegers F),
      (Sum.inr p : NumberFieldPlace F) ∈ S' → (Sum.inr p : NumberFieldPlace F) ∉ S → p ∈ E_fin :=
    fun p hpS' hpS ↦
      Finset.mem_sdiff.mpr ⟨hSf' ▸ mem_finitePlacesFinset.mpr hpS',
        fun h ↦ hpS (mem_finitePlacesFinset.mp h)⟩
  let Φ := sArithmeticSplitEquiv (n := n) hS hSS' hES' hdisj hcover
  have hΦ_cont : Continuous Φ :=
    Continuous.prodMk
      (continuous_pi fun v : S ↦
        continuous_apply (A := fun u : S' ↦ PGL(n, NumberFieldCompletion F u.1))
          ⟨v.1, hSS' v.2⟩)
      (continuous_pi fun p : E_fin ↦
        continuous_apply (A := fun u : S' ↦ PGL(n, NumberFieldCompletion F u.1))
          ⟨.inr p.1, hES' p.1 p.2⟩)
  have hΦ_symm_cont := continuous_sArithmeticSplitEquiv_symm (n := n) hS hSS' hES' hdisj hcover
  let H := ∀ p : E_fin, PGL(n, p.1.adicCompletion F)
  have _ : ∀ p : E_fin, LocallyCompactSpace (p.1.adicCompletion F) := fun p ↦
    instLocallyCompactSpaceNumberFieldCompletion F (.inr p.1)
  have _ : ∀ p : E_fin, SecondCountableTopology (p.1.adicCompletion F) := fun p ↦
    instSecondCountableTopologyNumberFieldCompletion F (.inr p.1)
  let _ : MeasurableSpace H := borel _
  have _ : BorelSpace H := ⟨rfl⟩
  let μH : Measure H := Measure.haar
  let _ : MeasurableSpace (SArithmeticPGL n F S') := borel _
  have _ : BorelSpace (SArithmeticPGL n F S') := ⟨rfl⟩
  have _ : BorelSpace (SArithmeticPGL n F S × H) := Prod.borelSpace
  have _ : (μ.prod μH).IsHaarMeasure := inferInstance
  have _ : ((μ.prod μH).map Φ.symm).IsHaarMeasure :=
    isHaarMeasure_map_mulEquiv_homeomorph Φ.symm hΦ_symm_cont hΦ_cont (μ.prod μH)
  have hlat' : (sIntegralPGLSubgroup n F S').IsMeasureLattice ((μ.prod μH).map Φ.symm) :=
    isMeasureLattice_sIntegralPGLSubgroup_of_isPrincipalIdealRing hn F S' hS'
      ((μ.prod μH).map Φ.symm)
  let Λ : Subgroup (SArithmeticPGL n F S × H) :=
    (sIntegralPGLSubgroup n F S').map Φ.toMonoidHom
  have hΛ : Λ.IsMeasureLattice (μ.prod μH) :=
    isMeasureLattice_map_mulEquiv_homeomorph Φ hΦ_cont hΦ_symm_cont (μ.prod μH) hlat'
  let U_H : Subgroup H :=
    Subgroup.pi Set.univ fun p : E_fin ↦ pglCompactOpenSubgroup (p.1.adicCompletion F) n
  have hUH_open : IsOpen (U_H : Set H) := by
    change IsOpen (Set.univ.pi fun p : E_fin ↦
      (pglCompactOpenSubgroup (p.1.adicCompletion F) n : Set PGL(n, p.1.adicCompletion F)))
    refine isOpen_set_pi Set.finite_univ fun p _ ↦ ?_
    have _ : Finite (RingOfIntegers F ⧸ p.1.asIdeal) :=
      Ring.HasFiniteQuotients.finiteQuotient p.1.ne_bot
    have _ : IsNonarchimedeanLocalField (p.1.adicCompletion F) := ⟨⟩
    exact isOpen_pglCompactOpenSubgroup (p.1.adicCompletion F) n
  have hUH_comp : IsCompact (U_H : Set H) := by
    change IsCompact (Set.univ.pi fun p : E_fin ↦
      (pglCompactOpenSubgroup (p.1.adicCompletion F) n : Set PGL(n, p.1.adicCompletion F)))
    refine isCompact_univ_pi fun p ↦ ?_
    have _ : Finite (RingOfIntegers F ⧸ p.1.asIdeal) :=
      Ring.HasFiniteQuotients.finiteQuotient p.1.ne_bot
    have _ : IsNonarchimedeanLocalField (p.1.adicCompletion F) := ⟨⟩
    exact isCompact_pglCompactOpenSubgroup (p.1.adicCompletion F) n
  have hinj : ∀ h ∈ U_H, ((1 : SArithmeticPGL n F S), h) ∈ Λ → h = 1 := by
    rintro h _ ⟨g', ⟨γ', rfl⟩, hΦg'⟩
    have hfst : (Φ (sIntegralPGLToSArithmeticHom n F S' γ')).1 = 1 := congrArg Prod.fst hΦg'
    let xF : PGL(n, F) := Matrix.ProjGenLinGroup.map
      ((finitePlacesOf (S' : Set (NumberFieldPlace F))).integer F).subtype γ'
    have hxS : globalToSArithmeticPGLHom n F S xF = 1 := hfst
    have hx1 : xF = 1 := globalToSArithmeticPGLHom_injective hn hS (hxS.trans (map_one _).symm)
    have hsnd : (Φ (sIntegralPGLToSArithmeticHom n F S' γ')).2 = h := congrArg Prod.snd hΦg'
    rw [← hsnd]
    refine funext fun p ↦ ?_
    change Matrix.ProjGenLinGroup.map (algebraMap F (p.1.adicCompletion F)) xF = 1
    rw [hx1, map_one]
  let Γ₀ : Subgroup (SArithmeticPGL n F S) := projSubgroupOfCompactOpen Λ U_H
  have hΓ₀ : Γ₀.IsMeasureLattice μ :=
    isMeasureLattice_projSubgroupOfCompactOpen μ μH hΛ hUH_open hUH_comp hinj
  have hle : sIntegralPGLSubgroup n F S ≤ Γ₀ :=
    sIntegral_le_proj hS hSS' hES' hdisj hcover
  have _ : (sIntegralPGLSubgroup n F S).IsFiniteRelIndex Γ₀ :=
    isFiniteRelIndex_sIntegral_of_proj hn hS hSS' hES' hdisj hcover hfinOf_eq hE_iff
  exact hΓ₀.of_isFiniteRelIndex hle

/-- **Borel's $S$-arithmetic lattice theorem for $\mathrm{PGL}_n$**: for every $n \ge 1$, every
number field $F$, and every finite set of places $S$ of $F$ containing all archimedean places,
the $S$-integral subgroup $\mathrm{PGL}_n(\mathcal{O}_{F, S}) \le \mathrm{PGL}_n(F_S)$ is an
$S$-arithmetic lattice. -/
theorem isSArithmeticLatticePGL_sIntegralPGLSubgroup {n : ℕ} (hn : 1 ≤ n)
    (F : Type*) [Field F] [NumberField F]
    (S : Finset (NumberFieldPlace F))
    (hS : ∀ w : InfinitePlace F, (Sum.inl w : NumberFieldPlace F) ∈ S) :
    IsSArithmeticLatticePGL n (sIntegralPGLSubgroup n F S) := by
  let _ : MeasurableSpace (SArithmeticPGL n F S) := borel _
  have _ : BorelSpace (SArithmeticPGL n F S) := ⟨rfl⟩
  exact isSArithmeticLatticePGL_sIntegralPGLSubgroup_of_isMeasureLattice hS
    (isMeasureLattice_sIntegralPGLSubgroup hn F S hS Measure.haar)

end BorelMain

end

end Dynamics
