module

public import PaperLib.Dynamics.Topological.CantorAction.AlgebraicModel
public import PaperLib.Dynamics.OrbitEquivalence.FullGroup
public import PaperLib.GroupTheory.Nilpotent.ResidualFiniteness

import PaperLib.Topology.Instances.BrouwerCantor

/-!
# Local Quasi-Analyticity, Stability, and Noetherian Criteria for Cantor Actions

This module develops local quasi-analyticity (`PaperLib.MulAction.IsLocallyQuasiAnalytic`),
stability (`PaperLib.MulAction.IsStableAction`), and the Noetherian and topological-freeness
characterizations (cf. Dyer–Hurder–Lukina, *Topology Appl.* 2016; Hurder–Lukina, *Ergodic Theory
Dynam. Systems* 2021; *Proc. Amer. Math. Soc.* 2022):

1. **Local quasi-analyticity**: `PaperLib.MulAction.IsLocallyQuasiAnalytic G X` defined natively
   via uniform entourages $E \in \mathcal{U}(X)$ (with two-element equality form
   `PaperLib.MulAction.isLocallyQuasiAnalytic_iff_two` for groups and metric diameter equivalence
   `PaperLib.MulAction.isLocallyQuasiAnalytic_iff_metric` under `[PseudoMetricSpace X]`), plus
   invariance under `AreIsomorphic` and `AreReturnEquivalent`.
2. **Holonomy and enveloping characterizations**: for a minimal uniformly equicontinuous action on
   a nonempty compact Hausdorff space, `IsLocallyQuasiAnalytic G X` is equivalent to topological
   freeness (`MulAction.IsTopologicallyFree`) of the holonomy action on some adapted clopen set
   `U`, and to stabilization of the pointwise-fixing kernel subgroups along any adapted basis
   (noting that `[Nonempty X]` is needed for existence of a nonempty adapted set). Every
   `IsTopologicallyFree` action is automatically `IsLocallyQuasiAnalytic`.
3. **Stability**: `PaperLib.MulAction.IsStableAction G X`, defined as local quasi-analyticity of
   the enveloping action `EllisSemigroup G X ↷ X`, shown to imply `IsLocallyQuasiAnalytic G X`, to
   be invariant under `AreIsomorphic` and `AreReturnEquivalent`, and to be equivalent to
   stabilization of the closed pointwise-fixing kernel subgroups
   `PaperLib.MulAction.pointwiseFixClosedSubgroup` in `EllisSemigroup G X` and to topological
   freeness of the enveloping holonomy action on an adapted neighborhood.
4. **Noetherian and topologically-Noetherian criteria**: any minimal equicontinuous action of a
   Noetherian group (`[WellFoundedGT (Subgroup G)]`, in particular any finitely generated
   nilpotent or polycyclic group) is locally quasi-analytic
   (`PaperLib.MulAction.isLocallyQuasiAnalytic_of_wellFoundedGT`), and any minimal equicontinuous
   action whose enveloping group satisfies `[WellFoundedGT (ClosedSubgroup (EllisSemigroup G X))]`
   is stable (`PaperLib.MulAction.isStableAction_of_wellFoundedGT_closedSubgroup`).

## Main definitions

- `PaperLib.MulAction.IsLocallyQuasiAnalytic`
- `PaperLib.MulAction.pointwiseFixSubgroup`, `PaperLib.MulAction.pointwiseFixClosedSubgroup`
- `PaperLib.MulAction.IsStableAction`, `PaperLib.MulAction.AdaptedBasis.toEllisSemigroup`

## Main results

- `PaperLib.MulAction.isLocallyQuasiAnalytic_iff_two`,
  `PaperLib.MulAction.isLocallyQuasiAnalytic_iff_metric`,
  `PaperLib.MulAction.IsLocallyQuasiAnalytic.of_isTopologicallyFree`,
  `PaperLib.MulAction.AreIsomorphic.isLocallyQuasiAnalytic_iff`,
  `PaperLib.MulAction.AreReturnEquivalent.isLocallyQuasiAnalytic_iff`
- `PaperLib.MulAction.isAdapted_ellisSemigroup_iff`,
  `PaperLib.MulAction.isLocallyQuasiAnalytic_iff_exists_isAdapted_isTopologicallyFree`,
  `PaperLib.MulAction.AdaptedBasis.isLocallyQuasiAnalytic_iff_pointwiseFix_stabilizes`
- `PaperLib.MulAction.IsStableAction.isLocallyQuasiAnalytic`,
  `PaperLib.MulAction.isStableAction_iff_exists_isAdapted_isTopologicallyFree_ellis`,
  `PaperLib.MulAction.AdaptedBasis.isStableAction_iff_pointwiseFix_stabilizes`,
  `PaperLib.MulAction.AreIsomorphic.isStableAction_iff`,
  `PaperLib.MulAction.AreReturnEquivalent.isStableAction_iff`
- `PaperLib.MulAction.isLocallyQuasiAnalytic_of_wellFoundedGT`,
  `PaperLib.MulAction.isLocallyQuasiAnalytic_of_fg_of_isNilpotent`,
  `PaperLib.MulAction.isStableAction_of_wellFoundedGT_closedSubgroup`
-/

public section

open Filter Set Topology TopologicalSpace
open scoped Pointwise Uniformity

open _root_.MulAction

namespace PaperLib.MulAction

/-! ### Section 1: Local Quasi-Analyticity (`IsLocallyQuasiAnalytic`) -/

section LQA

/-- An action of `G` on a uniform space `X` is *locally quasi-analytic* if there exists an
entourage `E ∈ 𝓤 X` such that whenever `U` is open with `U ×ˢ U ⊆ E` and `g : G` fixes a
nonempty open subset `V ⊆ U` pointwise, `g` fixes all of `U` pointwise. -/
def IsLocallyQuasiAnalytic (G X : Type*) [UniformSpace X] [SMul G X] : Prop :=
  ∃ E ∈ 𝓤 X, ∀ U : Set X, IsOpen U → U ×ˢ U ⊆ E →
    ∀ V ⊆ U, IsOpen V → V.Nonempty → ∀ g : G, (∀ x ∈ V, g • x = x) → ∀ x ∈ U, g • x = x

/-- Definitional unfolding of `PaperLib.MulAction.IsLocallyQuasiAnalytic`. -/
theorem isLocallyQuasiAnalytic_def (G X : Type*) [UniformSpace X] [SMul G X] :
    IsLocallyQuasiAnalytic G X =
      (∃ E ∈ 𝓤 X, ∀ U : Set X, IsOpen U → U ×ˢ U ⊆ E →
        ∀ V ⊆ U, IsOpen V → V.Nonempty → ∀ g : G, (∀ x ∈ V, g • x = x) → ∀ x ∈ U, g • x = x) := by
  rfl

/-- Characterization of `PaperLib.MulAction.IsLocallyQuasiAnalytic`. -/
@[grind =]
theorem isLocallyQuasiAnalytic_iff (G X : Type*) [UniformSpace X] [SMul G X] :
    IsLocallyQuasiAnalytic G X ↔
      ∃ E ∈ 𝓤 X, ∀ U : Set X, IsOpen U → U ×ˢ U ⊆ E →
        ∀ V ⊆ U, IsOpen V → V.Nonempty → ∀ g : G, (∀ x ∈ V, g • x = x) → ∀ x ∈ U, g • x = x := by
  rfl

/-- Group two-element characterization of `PaperLib.MulAction.IsLocallyQuasiAnalytic`: if `g₁` and
`g₂` agree on a nonempty open subset `V ⊆ U`, they agree on all of `U`. -/
theorem isLocallyQuasiAnalytic_iff_two (G X : Type*) [Group G] [UniformSpace X] [MulAction G X] :
    IsLocallyQuasiAnalytic G X ↔
      ∃ E ∈ 𝓤 X, ∀ U : Set X, IsOpen U → U ×ˢ U ⊆ E →
        ∀ V ⊆ U, IsOpen V → V.Nonempty →
          ∀ g₁ g₂ : G, (∀ x ∈ V, g₁ • x = g₂ • x) → ∀ x ∈ U, g₁ • x = g₂ • x := by
  constructor
  · rintro ⟨E, hE, hLQA⟩
    refine ⟨E, hE, fun U hU hUE V hVU hV hVne g₁ g₂ hagree x hxU ↦ ?_⟩
    have hfix : ∀ y ∈ V, (g₂⁻¹ * g₁) • y = y := fun y hyV ↦ by
      rw [mul_smul, hagree y hyV, inv_smul_smul]
    have hUfix := hLQA U hU hUE V hVU hV hVne (g₂⁻¹ * g₁) hfix x hxU
    rw [mul_smul] at hUfix
    exact inv_smul_eq_iff.mp hUfix
  · rintro ⟨E, hE, htwo⟩
    refine ⟨E, hE, fun U hU hUE V hVU hV hVne g hfix x hxU ↦ ?_⟩
    simpa using htwo U hU hUE V hVU hV hVne g 1 (fun y hy ↦ by simpa using hfix y hy) x hxU

/-- Metric diameter characterization of `MulAction.IsLocallyQuasiAnalytic` on a pseudometric
space. -/
theorem isLocallyQuasiAnalytic_iff_metric (G X : Type*) [PseudoMetricSpace X] [SMul G X] :
    IsLocallyQuasiAnalytic G X ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ U : Set X, IsOpen U → Bornology.IsBounded U → Metric.diam U < ε →
        ∀ V ⊆ U, IsOpen V → V.Nonempty → ∀ g : G, (∀ x ∈ V, g • x = x) → ∀ x ∈ U, g • x = x := by
  constructor
  · rintro ⟨E, hE, hLQA⟩
    obtain ⟨ε, hε, hεE⟩ := Metric.mem_uniformity_dist.mp hE
    refine ⟨ε, hε, fun U hU hbdd hdiam V hVU hV ⟨v₀, hv₀⟩ g hfix x hxU ↦ ?_⟩
    refine hLQA U hU (fun ⟨a, b⟩ hab ↦ hεE ?_) V hVU hV ⟨v₀, hv₀⟩ g hfix x hxU
    exact (Metric.dist_le_diam_of_mem hbdd hab.1 hab.2).trans_lt hdiam
  · rintro ⟨ε, hε, hmet⟩
    refine ⟨{p : X × X | dist p.1 p.2 < ε / 2},
      Metric.mem_uniformity_dist.mpr ⟨ε / 2, half_pos hε, fun {a b} h ↦ h⟩,
      fun U hU hUE V hVU hV hVne g hfix x hxU ↦ ?_⟩
    have hbdd : Bornology.IsBounded U :=
      Metric.isBounded_iff.mpr
        ⟨ε / 2, fun a ha b hb ↦ (show dist a b < ε / 2 from hUE (Set.mk_mem_prod ha hb)).le⟩
    have hdiam : Metric.diam U < ε := by
      have hle : Metric.diam U ≤ ε / 2 :=
        Metric.diam_le_of_forall_dist_le (half_pos hε).le fun a ha b hb ↦
          (show dist a b < ε / 2 from hUE (Set.mk_mem_prod ha hb)).le
      linarith
    exact hmet U hU hbdd hdiam V hVU hV hVne g hfix x hxU

/-- Every topologically free action on a uniform space is locally quasi-analytic (globally, with
`E = Set.univ`). -/
theorem IsLocallyQuasiAnalytic.of_isTopologicallyFree {G X : Type*} [Group G] [UniformSpace X]
    [MulAction G X] [IsTopologicallyFree G X] : IsLocallyQuasiAnalytic G X := by
  refine ⟨Set.univ, Filter.univ_mem, fun U _ _ V hVU hV hVne g hfix x _ ↦ ?_⟩
  by_cases hg : g = 1
  · subst hg
    exact one_smul G x
  · obtain ⟨v, hv⟩ := hVne
    have hv_int : v ∈ interior (fixedBy X g) :=
      mem_interior.mpr ⟨V, fun y hy ↦ hfix y hy, hV, hv⟩
    rw [IsTopologicallyFree.interior_fixedBy_eq_empty g hg] at hv_int
    exact False.elim (Set.notMem_empty v hv_int)

private lemma isLocallyQuasiAnalytic_of_equivariant {A₁ B₁ A₂ B₂ : Type*} [Group A₁] [Group A₂]
    [UniformSpace B₁] [UniformSpace B₂] [CompactSpace B₂] [MulAction A₁ B₁] [MulAction A₂ B₂]
    (f : B₁ ≃ₜ B₂) (φ : A₁ ≃* A₂) (hfeq : ∀ g x, f (g • x) = φ g • f x)
    (hLQA_in : IsLocallyQuasiAnalytic A₁ B₁) : IsLocallyQuasiAnalytic A₂ B₂ := by
  obtain ⟨E₁, hE₁, hLQA⟩ := hLQA_in
  have hfsymm_unif : UniformContinuous f.symm :=
    CompactSpace.uniformContinuous_of_continuous f.symm.continuous
  refine ⟨Prod.map f.symm f.symm ⁻¹' E₁, hfsymm_unif hE₁,
    fun U hU hUE V hVU hV hVne g₂ hfix x hxU ↦ ?_⟩
  let U₁ : Set B₁ := f ⁻¹' U
  let V₁ : Set B₁ := f ⁻¹' V
  have hU₁_open : IsOpen U₁ := hU.preimage f.continuous
  have hV₁_open : IsOpen V₁ := hV.preimage f.continuous
  have hV₁_ne : V₁.Nonempty := by
    obtain ⟨y, hy⟩ := hVne
    exact ⟨f.symm y, by simp [V₁, hy]⟩
  have hU₁_E : U₁ ×ˢ U₁ ⊆ E₁ := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    have hf_ab : (f a, f b) ∈ Prod.map f.symm f.symm ⁻¹' E₁ := hUE (Set.mk_mem_prod ha hb)
    simpa using hf_ab
  have hfix₁ : ∀ y ∈ V₁, φ.symm g₂ • y = y := fun y hy ↦ by
    apply f.injective
    rw [hfeq, φ.apply_symm_apply]
    exact hfix (f y) hy
  have hU₁_fix := hLQA U₁ hU₁_open hU₁_E V₁ (Set.preimage_mono hVU) hV₁_open hV₁_ne
    (φ.symm g₂) hfix₁ (f.symm x) (by simpa [U₁] using hxU)
  have hres := congrArg f hU₁_fix
  simpa [hfeq, φ.apply_symm_apply, f.apply_symm_apply] using hres

/-- Local quasi-analyticity is preserved by isomorphism of actions on compact uniform spaces. -/
theorem AreIsomorphic.isLocallyQuasiAnalytic_iff {G₁ X₁ G₂ X₂ : Type*} [Group G₁] [Group G₂]
    [UniformSpace X₁] [UniformSpace X₂] [CompactSpace X₁] [CompactSpace X₂]
    [MulAction G₁ X₁] [MulAction G₂ X₂] (his : AreIsomorphic G₁ X₁ G₂ X₂) :
    IsLocallyQuasiAnalytic G₁ X₁ ↔ IsLocallyQuasiAnalytic G₂ X₂ := by
  obtain ⟨h, θ, heq⟩ := (areIsomorphic_iff _ _ _ _).mp his
  exact ⟨isLocallyQuasiAnalytic_of_equivariant h θ heq,
    isLocallyQuasiAnalytic_of_equivariant h.symm θ.symm fun g₂ x₂ ↦ h.injective (by
      rw [h.apply_symm_apply, heq, θ.apply_symm_apply, h.apply_symm_apply])⟩

end LQA

/-! ### Section 2: Pointwise-Fixing Kernels and Holonomy Characterization -/

section PointwiseFix

/-- The pointwise-fixing subgroup `{g : G | ∀ x ∈ U, g • x = x}` of a subset `U ⊆ X`. -/
def pointwiseFixSubgroup (G : Type*) {X : Type*} [Group G] [MulAction G X] (U : Set X) :
    Subgroup G where
  carrier := {g : G | ∀ x ∈ U, g • x = x}
  one_mem' _ _ := one_smul G _
  mul_mem' {a b} ha hb x hx := by rw [mul_smul, hb x hx, ha x hx]
  inv_mem' {a} ha x hx := by rw [inv_smul_eq_iff, ha x hx]

theorem pointwiseFixSubgroup_def (G : Type*) {X : Type*} [Group G] [MulAction G X] (U : Set X) :
    (pointwiseFixSubgroup G U : Set G) = {g : G | ∀ x ∈ U, g • x = x} := by
  rfl

@[grind =]
theorem mem_pointwiseFixSubgroup_iff {G X : Type*} [Group G] [MulAction G X] (U : Set X) (g : G) :
    g ∈ pointwiseFixSubgroup G U ↔ ∀ x ∈ U, g • x = x := by
  rfl

theorem pointwiseFixSubgroup_antitone {G X : Type*} [Group G] [MulAction G X] :
    Antitone (pointwiseFixSubgroup G (X := X)) :=
  fun _ _ hUV _ hg x hx ↦ hg x (hUV hx)

/-- When `G` acts by pointwise-continuous transformations on a Hausdorff space `X`,
`pointwiseFixSubgroup G U` is closed and hence a `ClosedSubgroup G`. -/
def pointwiseFixClosedSubgroup (G : Type*) {X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [T2Space X] [MulAction G X]
    (hcont_act : ∀ x : X, Continuous fun g : G ↦ g • x) (U : Set X) : ClosedSubgroup G where
  toSubgroup := pointwiseFixSubgroup G U
  isClosed' := by
    have heq : (pointwiseFixSubgroup G U : Set G) = ⋂ x ∈ U, {g : G | g • x = x} := by
      ext g
      simp [mem_pointwiseFixSubgroup_iff]
    change IsClosed (pointwiseFixSubgroup G U : Set G)
    rw [heq]
    exact isClosed_biInter fun x _ ↦ isClosed_eq (hcont_act x) continuous_const

@[simp, grind =]
theorem coe_pointwiseFixClosedSubgroup {G X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [T2Space X] [MulAction G X]
    (hcont_act : ∀ x : X, Continuous fun g : G ↦ g • x) (U : Set X) :
    (pointwiseFixClosedSubgroup G hcont_act U : Subgroup G) = pointwiseFixSubgroup G U := by
  rfl

private lemma adapted_partition_entourage {G X : Type*} [Group G] [UniformSpace X]
    [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X] [IsMinimal G X]
    {U : Set X} (hU : IsAdapted G U) :
    (⋃ k : G, (k • U) ×ˢ (k • U)) ∈ 𝓤 X := by
  have hopen : IsOpen (⋃ k : G, (k • U) ×ˢ (k • U)) := isOpen_iUnion fun k ↦ by
    have hpre : k • U = (fun x : X ↦ k⁻¹ • x) ⁻¹' U := by
      ext x
      simp [Set.mem_smul_set_iff_inv_smul_mem]
    have hko : IsOpen (k • U) := hpre ▸ hU.isOpen.preimage (continuous_const_smul k⁻¹)
    exact hko.prod hko
  have hdiag : Set.diagonal X ⊆ ⋃ k : G, (k • U) ×ˢ (k • U) := by
    rintro ⟨x, y⟩ (hxy : x = y)
    subst hxy
    have hx : x ∈ ⋃ k : G, k • U := hU.iUnion_smul_eq_univ.symm ▸ Set.mem_univ x
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨k, hk, hk⟩
  exact nhdsSet_diagonal_eq_uniformity (α := X) ▸ hopen.mem_nhdsSet.mpr hdiag

private lemma subset_smul_of_prod_subset_partition {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] {U W : Set X} (hU : IsAdapted G U)
    (hW : W ×ˢ W ⊆ ⋃ k : G, (k • U) ×ˢ (k • U)) (hWne : W.Nonempty) :
    ∃ k : G, W ⊆ k • U := by
  obtain ⟨w₀, hw₀⟩ := hWne
  obtain ⟨k, hk₀, -⟩ := Set.mem_iUnion.mp (hW (Set.mk_mem_prod hw₀ hw₀))
  refine ⟨k, fun w hw ↦ ?_⟩
  obtain ⟨k', hwk'₀, hwk'⟩ := Set.mem_iUnion.mp (hW (Set.mk_mem_prod hw₀ hw))
  rcases hU.disjoint_or_eq k k' with heq | hdisj
  · exact heq ▸ hwk'
  · exact False.elim (hdisj.notMem_of_mem_left hk₀ hwk'₀)

private lemma isLocallyQuasiAnalytic_of_adapted_holonomy_free {G X : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [MulAction G X] [IsMinimal G X]
    [IsUniformEquicontinuous G X] {U : Set X} (hU : IsAdapted G U)
    (hfree : @IsTopologicallyFree (holonomyGroup hU) U _ _ inferInstance) :
    IsLocallyQuasiAnalytic G X := by
  have : ContinuousConstSMul G X := inferInstance
  refine ⟨⋃ k : G, (k • U) ×ˢ (k • U), adapted_partition_entourage hU, ?_⟩
  intro W _ hWE V hVU hV hVne g hfix x hxW
  obtain ⟨k, hWk⟩ := subset_smul_of_prod_subset_partition hU hWE (hVne.mono hVU)
  let V' : Set U := Subtype.val ⁻¹' (k⁻¹ • V)
  have hkV_open : IsOpen (k⁻¹ • V) := by
    have hpre : k⁻¹ • V = (fun z : X ↦ k • z) ⁻¹' V := by
      ext z
      simp [Set.mem_smul_set_iff_inv_smul_mem]
    exact hpre ▸ hV.preimage (continuous_const_smul k)
  have hV'_open : IsOpen V' := hkV_open.preimage continuous_subtype_val
  have hV'_ne : V'.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := hVne
    have hkv₀ : k⁻¹ • v₀ ∈ U := by
      rw [← Set.mem_smul_set_iff_inv_smul_mem]
      exact hWk (hVU hv₀)
    exact ⟨⟨k⁻¹ • v₀, hkv₀⟩, by
      change k⁻¹ • v₀ ∈ k⁻¹ • V
      exact Set.smul_mem_smul_set hv₀⟩
  have hstab : k⁻¹ * g * k ∈ stabilizer G U := by
    rw [hU.mem_stabilizer_iff]
    obtain ⟨y, hyV'⟩ := hV'_ne
    have hyV : k • (y : X) ∈ V := by
      change (y : X) ∈ k⁻¹ • V at hyV'
      rwa [Set.mem_smul_set_iff_inv_smul_mem, inv_inv] at hyV'
    have hmy : (k⁻¹ * g * k) • (y : X) = (y : X) := by
      rw [mul_smul, mul_smul, hfix _ hyV, inv_smul_smul]
    exact ⟨(y : X), hmy ▸ Set.smul_mem_smul_set y.2, y.2⟩
  let φ : holonomyGroup hU := ⟨holonomyHom hU ⟨k⁻¹ * g * k, hstab⟩, ⟨k⁻¹ * g * k, hstab⟩, rfl⟩
  have hV'_sub : V' ⊆ fixedBy U φ := by
    intro y hyV'
    have hyV : k • (y : X) ∈ V := by
      change (y : X) ∈ k⁻¹ • V at hyV'
      rwa [Set.mem_smul_set_iff_inv_smul_mem, inv_inv] at hyV'
    ext
    change (k⁻¹ * g * k) • (y : X) = (y : X)
    rw [mul_smul, mul_smul, hfix _ hyV, inv_smul_smul]
  have hφ_one : φ = 1 := by
    by_contra hne
    obtain ⟨v, hv⟩ := hV'_ne
    have hv_int : v ∈ interior (fixedBy U φ) := mem_interior.mpr ⟨V', hV'_sub, hV'_open, hv⟩
    have hemp := @IsTopologicallyFree.interior_fixedBy_eq_empty (holonomyGroup hU) U _ _
      inferInstance hfree φ hne
    rw [hemp] at hv_int
    exact Set.notMem_empty v hv_int
  have hxk : k⁻¹ • x ∈ U := by
    rw [← Set.mem_smul_set_iff_inv_smul_mem]
    exact hWk hxW
  have hφ_fix : φ • (⟨k⁻¹ • x, hxk⟩ : U) = ⟨k⁻¹ • x, hxk⟩ := by rw [hφ_one, one_smul]
  have hval := congrArg Subtype.val hφ_fix
  change (k⁻¹ * g * k) • (k⁻¹ • x) = k⁻¹ • x at hval
  rw [mul_smul, mul_smul, smul_inv_smul] at hval
  have := congrArg (k • ·) hval
  simpa [smul_inv_smul] using this

private lemma holonomy_isTopologicallyFree_of_isLocallyQuasiAnalytic {G X : Type*} [Group G]
    [UniformSpace X] [MulAction G X] [IsUniformEquicontinuous G X] {U : Set X}
    (hU : IsAdapted G U)
    {E : Set (X × X)} (hUE : U ×ˢ U ⊆ E)
    (hLQA_E : ∀ W : Set X, IsOpen W → W ×ˢ W ⊆ E →
      ∀ V ⊆ W, IsOpen V → V.Nonempty → ∀ g : G, (∀ x ∈ V, g • x = x) → ∀ x ∈ W, g • x = x) :
    @IsTopologicallyFree (holonomyGroup hU) U _ _ inferInstance := by
  have : ContinuousConstSMul G X := inferInstance
  refine ⟨fun φ hφ ↦ ?_⟩
  by_contra hne
  have hnonempty : (interior (fixedBy U φ)).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨⟨g, hg⟩, hφg⟩ := φ.2
  have hV_open : IsOpen (Subtype.val '' interior (fixedBy U φ)) :=
    hU.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior
  have hV_sub : Subtype.val '' interior (fixedBy U φ) ⊆ U := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hV_ne : (Subtype.val '' interior (fixedBy U φ)).Nonempty := hnonempty.image Subtype.val
  have hfix : ∀ y ∈ Subtype.val '' interior (fixedBy U φ), g • y = y := by
    rintro _ ⟨y, hy, rfl⟩
    have hy_fix : φ • y = y := interior_subset hy
    have hval := congrArg Subtype.val hy_fix
    change (φ.1 y : X) = y.1 at hval
    rwa [← hφg, holonomyHom_apply] at hval
  have hU_fix := hLQA_E U hU.isOpen hUE _ hV_sub hV_open hV_ne g hfix
  apply hφ
  ext y
  change (φ.1 y : X) = y.1
  rw [← hφg, holonomyHom_apply]
  exact hU_fix y.1 y.2

private lemma isLocallyQuasiAnalytic_iff_holonomy_of_adapted {G X : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [MulAction G X] [IsMinimal G X]
    [IsUniformEquicontinuous G X] {U : Set X} (hU : IsAdapted G U) :
    IsLocallyQuasiAnalytic G X ↔
      IsLocallyQuasiAnalytic (holonomyGroup hU) U := by
  have : ContinuousConstSMul G X := inferInstance
  constructor
  · rintro ⟨E, hE, hLQA⟩
    refine ⟨(fun p : U × U ↦ ((p.1 : X), (p.2 : X))) ⁻¹' E, Filter.preimage_mem_comap hE, ?_⟩
    intro W hW hWE V hVU hV hVne φ hfix x hxW
    obtain ⟨⟨g, _⟩, hφg⟩ := φ.2
    let W' : Set X := Subtype.val '' W
    let V' : Set X := Subtype.val '' V
    have hW'_open : IsOpen W' := hU.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hW
    have hV'_open : IsOpen V' := hU.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hV
    have hW'_E : W' ×ˢ W' ⊆ E := by
      rintro ⟨a, b⟩ ⟨⟨a', ha', rfl⟩, ⟨b', hb', rfl⟩⟩
      exact hWE (Set.mk_mem_prod ha' hb')
    have hfix' : ∀ y ∈ V', g • y = y := by
      rintro _ ⟨y, hy, rfl⟩
      have hval := congrArg Subtype.val (hfix y hy)
      change (φ.1 y : X) = y.1 at hval
      rwa [← hφg, holonomyHom_apply] at hval
    have hW'_fix := hLQA W' hW'_open hW'_E V' (Set.image_mono hVU) hV'_open
      (hVne.image Subtype.val) g hfix' x.1 ⟨x, hxW, rfl⟩
    ext
    change (φ.1 x : X) = x.1
    rw [← hφg, holonomyHom_apply]
    exact hW'_fix
  · rintro ⟨E', hE', hLQA'⟩
    rw [uniformity_subtype, Filter.mem_comap] at hE'
    obtain ⟨E₀, hE₀, hE₀_sub⟩ := hE'
    obtain ⟨E₁, hE₁, hE₁_eq⟩ :=
      (isUniformEquicontinuous_iff_entourage (M := G) (X := X)).mp ‹_› E₀ hE₀
    refine ⟨E₁ ∩ ⋃ k : G, (k • U) ×ˢ (k • U),
      Filter.inter_mem hE₁ (adapted_partition_entourage hU), ?_⟩
    intro W hW hWE V hVU hV hVne g hfix x hxW
    obtain ⟨k, hWk⟩ :=
      subset_smul_of_prod_subset_partition hU (hWE.trans Set.inter_subset_right) (hVne.mono hVU)
    let W' : Set U := Subtype.val ⁻¹' (k⁻¹ • W)
    let V' : Set U := Subtype.val ⁻¹' (k⁻¹ • V)
    have hW'_open : IsOpen W' := by
      have hpre : k⁻¹ • W = (fun z : X ↦ k • z) ⁻¹' W := by
        ext z; simp [Set.mem_smul_set_iff_inv_smul_mem]
      exact (hpre ▸ hW.preimage (continuous_const_smul k)).preimage continuous_subtype_val
    have hV'_open : IsOpen V' := by
      have hpre : k⁻¹ • V = (fun z : X ↦ k • z) ⁻¹' V := by
        ext z; simp [Set.mem_smul_set_iff_inv_smul_mem]
      exact (hpre ▸ hV.preimage (continuous_const_smul k)).preimage continuous_subtype_val
    have hV'_ne : V'.Nonempty := by
      obtain ⟨v₀, hv₀⟩ := hVne
      have hkv₀ : k⁻¹ • v₀ ∈ U := by
        rw [← Set.mem_smul_set_iff_inv_smul_mem]; exact hWk (hVU hv₀)
      exact ⟨⟨k⁻¹ • v₀, hkv₀⟩, Set.smul_mem_smul_set hv₀⟩
    have hW'_E : W' ×ˢ W' ⊆ E' := by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      have hka : k • (a : X) ∈ W := by
        change (a : X) ∈ k⁻¹ • W at ha
        rwa [Set.mem_smul_set_iff_inv_smul_mem, inv_inv] at ha
      have hkb : k • (b : X) ∈ W := by
        change (b : X) ∈ k⁻¹ • W at hb
        rwa [Set.mem_smul_set_iff_inv_smul_mem, inv_inv] at hb
      have hab₁ : (k • (a : X), k • (b : X)) ∈ E₁ := (hWE ⟨hka, hkb⟩).1
      have hab₀ := hE₁_eq hab₁ k⁻¹
      rw [inv_smul_smul, inv_smul_smul] at hab₀
      exact hE₀_sub hab₀
    have hstab : k⁻¹ * g * k ∈ stabilizer G U := by
      rw [hU.mem_stabilizer_iff]
      obtain ⟨y, hyV'⟩ := hV'_ne
      have hyV : k • (y : X) ∈ V := by
        change (y : X) ∈ k⁻¹ • V at hyV'
        rwa [Set.mem_smul_set_iff_inv_smul_mem, inv_inv] at hyV'
      have hmy : (k⁻¹ * g * k) • (y : X) = (y : X) := by
        rw [mul_smul, mul_smul, hfix _ hyV, inv_smul_smul]
      exact ⟨(y : X), hmy ▸ Set.smul_mem_smul_set y.2, y.2⟩
    let φ : holonomyGroup hU := ⟨holonomyHom hU ⟨k⁻¹ * g * k, hstab⟩, ⟨k⁻¹ * g * k, hstab⟩, rfl⟩
    have hfix' : ∀ y ∈ V', φ • y = y := fun y hyV' ↦ by
      have hyV : k • (y : X) ∈ V := by
        change (y : X) ∈ k⁻¹ • V at hyV'
        rwa [Set.mem_smul_set_iff_inv_smul_mem, inv_inv] at hyV'
      ext
      change (k⁻¹ * g * k) • (y : X) = (y : X)
      rw [mul_smul, mul_smul, hfix _ hyV, inv_smul_smul]
    have hxk : k⁻¹ • x ∈ U := by
      rw [← Set.mem_smul_set_iff_inv_smul_mem]; exact hWk hxW
    have hW'_fix := hLQA' W' hW'_open hW'_E V' (Set.preimage_mono (Set.smul_set_mono hVU))
      hV'_open hV'_ne φ hfix' ⟨k⁻¹ • x, hxk⟩ (Set.smul_mem_smul_set hxW)
    have hval := congrArg Subtype.val hW'_fix
    change (k⁻¹ * g * k) • (k⁻¹ • x) = k⁻¹ • x at hval
    rw [mul_smul, mul_smul, smul_inv_smul] at hval
    have := congrArg (k • ·) hval
    simpa [smul_inv_smul] using this

/-- A minimal uniformly equicontinuous action on a nonempty compact Hausdorff totally disconnected
first-countable space is locally quasi-analytic if and only if there exists an adapted clopen set
`U` whose holonomy group acts topologically freely on `U`. -/
theorem isLocallyQuasiAnalytic_iff_exists_isAdapted_isTopologicallyFree {G X : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    [FirstCountableTopology X] [Nonempty X] [MulAction G X] [IsMinimal G X]
    [IsUniformEquicontinuous G X] :
    IsLocallyQuasiAnalytic G X ↔
      ∃ (U : Set X) (hU : IsAdapted G U),
        @IsTopologicallyFree (holonomyGroup hU) U _ _ inferInstance := by
  have : ContinuousConstSMul G X := inferInstance
  constructor
  · intro ⟨E, hE, hLQA_E⟩
    obtain ⟨W, hW, hW_symm, hWW⟩ := comp_symm_mem_uniformity_sets hE
    obtain ⟨x⟩ := ‹Nonempty X›
    have heq : IsEquicontinuous G X :=
      (isEquicontinuous_iff_isUniformEquicontinuous (M := G) (X := X)).mpr ‹_›
    obtain ⟨b, _⟩ := exists_adaptedBasis (G := G) (X := X) x
    obtain ⟨n, hn⟩ := b.mem_nhds_of_iInter_eq_singleton (SetRel.ball_mem_nhds x hW)
    refine ⟨(b.sets n : Set X), b.isAdapted n,
      holonomy_isTopologicallyFree_of_isLocallyQuasiAnalytic (b.isAdapted n) ?_ hLQA_E⟩
    rintro ⟨a, c⟩ ⟨ha, hc⟩
    have _ : SetRel.IsSymm W := hW_symm
    exact hWW (SetRel.prodMk_mem_comp (hn ha) (SetRel.symm W (hn hc)))
  · rintro ⟨U, hU, hfree⟩
    exact isLocallyQuasiAnalytic_of_adapted_holonomy_free hU hfree

/-- Along any adapted neighborhood basis `b` of a minimal uniformly equicontinuous action,
`IsLocallyQuasiAnalytic G X` holds if and only if the increasing sequence of pointwise-fixing
kernel subgroups `pointwiseFixSubgroup G (b.sets n)` stabilizes. -/
theorem AdaptedBasis.isLocallyQuasiAnalytic_iff_pointwiseFix_stabilizes {G X : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [IsMinimal G X]
    [IsUniformEquicontinuous G X] {x : X} (b : AdaptedBasis G X x) :
    IsLocallyQuasiAnalytic G X ↔
      ∃ N : ℕ, ∀ n ≥ N,
        pointwiseFixSubgroup G (b.sets n : Set X) = pointwiseFixSubgroup G (b.sets N : Set X) := by
  have : ContinuousConstSMul G X := inferInstance
  constructor
  · rintro ⟨E, hE, hLQA_E⟩
    obtain ⟨W, hW, hW_symm, hWW⟩ := comp_symm_mem_uniformity_sets hE
    obtain ⟨N, hN⟩ := b.mem_nhds_of_iInter_eq_singleton (SetRel.ball_mem_nhds x hW)
    refine ⟨N, fun n hn ↦ le_antisymm ?_ (pointwiseFixSubgroup_antitone (b.antitone hn))⟩
    intro g hg y hy
    have hUE : (b.sets N : Set X) ×ˢ (b.sets N : Set X) ⊆ E := by
      rintro ⟨a, c⟩ ⟨ha, hc⟩
      have _ : SetRel.IsSymm W := hW_symm
      exact hWW (SetRel.prodMk_mem_comp (hN ha) (SetRel.symm W (hN hc)))
    exact hLQA_E (b.sets N : Set X) (b.isAdapted N).isOpen hUE (b.sets n : Set X)
      (b.antitone hn) (b.isAdapted n).isOpen (b.isAdapted n).nonempty g hg y hy
  · rintro ⟨N, hstab⟩
    refine isLocallyQuasiAnalytic_of_adapted_holonomy_free (b.isAdapted N) ?_
    refine ⟨fun φ hφ ↦ ?_⟩
    by_contra hne
    have hnonempty : (interior (fixedBy (b.sets N : Set X) φ)).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨v, hv⟩ := hnonempty
    obtain ⟨⟨g, _⟩, hφg⟩ := φ.2
    let V : Set X := Subtype.val '' interior (fixedBy (b.sets N : Set X) φ)
    have hV_open : IsOpen V :=
      (b.isAdapted N).isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior
    have hvV : (v : X) ∈ V := ⟨v, hv, rfl⟩
    let φh := b.codingHomeomorph
    have hnhds : φh '' V ∈ 𝓝 (φh (v : X)) :=
      (φh.isOpenMap _ hV_open).mem_nhds (Set.mem_image_of_mem φh hvV)
    obtain ⟨m, hm⟩ := CosetChainLimit.exists_proj_eq_subset_of_mem_nhds hnhds
    let n : ℕ := max N m
    have hNn : N ≤ n := le_max_left N m
    have hmn : m ≤ n := le_max_right N m
    obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (CosetChainLimit.proj n (φh (v : X)))
    have h_stabN : h ∈ stabilizer G (b.sets N : Set X) := by
      change h ∈ b.stabilizerChain N
      have hvN : CosetChainLimit.proj N (φh (v : X)) = ((1 : G) : G ⧸ b.stabilizerChain N) := by
        have h1 : ∀ y ∈ (b.sets N : Set X),
            CosetChainLimit.proj N (b.codingHomeomorph y) =
              ((1 : G) : G ⧸ b.stabilizerChain N) := by
          intro y hy
          have hlim : y ∈ closure ((MulAction.orbit G x) ∩ (b.sets N : Set X)) := by
            rw [mem_closure_iff]
            intro W hWo hyW
            obtain ⟨z, hz, k, hkx⟩ := (MulAction.dense_orbit G x).inter_open_nonempty
              (W ∩ (b.sets N : Set X)) (hWo.inter (b.isAdapted N).isOpen) ⟨y, hyW, hy⟩
            exact ⟨z, hz.1, ⟨⟨k, hkx⟩, hz.2⟩⟩
          have hcl : IsClosed {w : X | CosetChainLimit.proj N (b.codingHomeomorph w) =
              ((1 : G) : G ⧸ b.stabilizerChain N)} :=
            (CosetChainLimit.isClopen_proj_eq N
              ((1 : G) : G ⧸ b.stabilizerChain N)).isClosed.preimage
              b.codingHomeomorph.continuous
          have hsub : (MulAction.orbit G x) ∩ (b.sets N : Set X) ⊆
              {w : X | CosetChainLimit.proj N (b.codingHomeomorph w) =
                ((1 : G) : G ⧸ b.stabilizerChain N)} := by
            rintro _ ⟨⟨k, rfl⟩, hk⟩
            simp only [Set.mem_ofPred_eq, b.codingHomeomorph_smul, b.codingHomeomorph_basepoint,
              CosetChainLimit.proj_smul_basepoint, QuotientGroup.eq, mul_one,
              Subgroup.inv_mem_iff]
            change k ∈ stabilizer G (b.sets N : Set X)
            rw [(b.isAdapted N).mem_stabilizer_iff]
            exact ⟨k • x, Set.smul_mem_smul_set (b.mem N), hk⟩
          exact closure_minimal hsub hcl hlim
        exact h1 (v : X) v.2
      have hcompat := CosetChainLimit.quotientMapOfLE_proj hNn (φh (v : X))
      rw [← hh, hvN] at hcompat
      change ((h : G) : G ⧸ b.stabilizerChain N) = ((1 : G) : G ⧸ b.stabilizerChain N) at hcompat
      rwa [QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff] at hcompat
    have hhn_sub : h • (b.sets n : Set X) ⊆ V := by
      intro w hw
      have hw_img : φh w ∈ φh '' V := by
        refine hm ?_
        have hproj_n : CosetChainLimit.proj n (φh w) = CosetChainLimit.proj n (φh (v : X)) := by
          rw [← hh]
          obtain ⟨k, hwk⟩ := Set.mem_smul_set.mp hw
          have hw_eq : w = h • k := hwk.2.symm
          have hk_in : k ∈ (b.sets n : Set X) := hwk.1
          have hk_proj : CosetChainLimit.proj n (b.codingHomeomorph k) =
              ((1 : G) : G ⧸ b.stabilizerChain n) := by
            have hlim : k ∈ closure ((MulAction.orbit G x) ∩ (b.sets n : Set X)) := by
              rw [mem_closure_iff]
              intro W hWo hkW
              obtain ⟨z, hz, t, htx⟩ := (MulAction.dense_orbit G x).inter_open_nonempty
                (W ∩ (b.sets n : Set X)) (hWo.inter (b.isAdapted n).isOpen) ⟨k, hkW, hk_in⟩
              exact ⟨z, hz.1, ⟨⟨t, htx⟩, hz.2⟩⟩
            have hcl : IsClosed {u : X | CosetChainLimit.proj n (b.codingHomeomorph u) =
                ((1 : G) : G ⧸ b.stabilizerChain n)} :=
              (CosetChainLimit.isClopen_proj_eq n
                ((1 : G) : G ⧸ b.stabilizerChain n)).isClosed.preimage
                b.codingHomeomorph.continuous
            have hsub : (MulAction.orbit G x) ∩ (b.sets n : Set X) ⊆
                {u : X | CosetChainLimit.proj n (b.codingHomeomorph u) =
                  ((1 : G) : G ⧸ b.stabilizerChain n)} := by
              rintro _ ⟨⟨t, rfl⟩, ht⟩
              simp only [Set.mem_ofPred_eq, b.codingHomeomorph_smul, b.codingHomeomorph_basepoint,
                CosetChainLimit.proj_smul_basepoint, QuotientGroup.eq, mul_one,
                Subgroup.inv_mem_iff]
              change t ∈ stabilizer G (b.sets n : Set X)
              rw [(b.isAdapted n).mem_stabilizer_iff]
              exact ⟨t • x, Set.smul_mem_smul_set (b.mem n), ht⟩
            exact closure_minimal hsub hcl hlim
          rw [hw_eq, b.codingHomeomorph_smul, CosetChainLimit.proj_smul, hk_proj]
          change ((h * 1 : G) : G ⧸ b.stabilizerChain n) = (h : G ⧸ b.stabilizerChain n)
          rw [mul_one]
        have hproj_m := CosetChainLimit.quotientMapOfLE_proj hmn (φh w)
        have hproj_mv := CosetChainLimit.quotientMapOfLE_proj hmn (φh (v : X))
        change CosetChainLimit.proj m (φh w) = CosetChainLimit.proj m (φh (v : X))
        rw [← hproj_m, ← hproj_mv, hproj_n]
      obtain ⟨u, hu, huw⟩ := hw_img
      exact (φh.injective huw) ▸ hu
    have hg_fix_hn : h⁻¹ * g * h ∈ pointwiseFixSubgroup G (b.sets n : Set X) := by
      intro y hy
      have hyV : h • y ∈ V := hhn_sub (Set.smul_mem_smul_set hy)
      obtain ⟨u, hu_int, hu_eq⟩ := hyV
      have hu_fix : φ • u = u := interior_subset hu_int
      have hval := congrArg Subtype.val hu_fix
      change (φ.1 u : X) = u.1 at hval
      rw [← hφg, holonomyHom_apply, hu_eq] at hval
      rw [mul_smul, mul_smul, hval, inv_smul_smul]
    have hg_fix_N : h⁻¹ * g * h ∈ pointwiseFixSubgroup G (b.sets N : Set X) :=
      (hstab n hNn) ▸ hg_fix_hn
    apply hφ
    ext y
    change (φ.1 y : X) = y.1
    rw [← hφg, holonomyHom_apply]
    have hyN : h⁻¹ • y.1 ∈ (b.sets N : Set X) := by
      rw [← Set.mem_smul_set_iff_inv_smul_mem, MulAction.mem_stabilizer_iff.mp h_stabN]
      exact y.2
    have hfix_y := hg_fix_N (h⁻¹ • y.1) hyN
    rw [mul_smul, mul_smul, smul_inv_smul] at hfix_y
    have := congrArg (h • ·) hfix_y
    simpa [smul_inv_smul] using this

end PointwiseFix

/-! ### Section 3: Stability (`IsStableAction`) and Return-Equivalence Invariance -/

section Stability

/-- A group action `(X, G)` on a compact Hausdorff uniform space is *stable* if its Ellis
enveloping group `EllisSemigroup G X` acts locally quasi-analytically on `X`. -/
def IsStableAction (G X : Type*) [UniformSpace X] [SMul G X] : Prop :=
  IsLocallyQuasiAnalytic (EllisSemigroup G X) X

theorem isStableAction_def (G X : Type*) [UniformSpace X] [SMul G X] :
    IsStableAction G X = IsLocallyQuasiAnalytic (EllisSemigroup G X) X := by
  rfl

@[simp, grind =]
theorem isStableAction_iff (G X : Type*) [UniformSpace X] [SMul G X] :
    IsStableAction G X ↔ IsLocallyQuasiAnalytic (EllisSemigroup G X) X := by
  rfl

/-- Every stable action is locally quasi-analytic (`G` embeds via `toEllisSemigroup`). -/
theorem IsStableAction.isLocallyQuasiAnalytic {G X : Type*} [UniformSpace X] [SMul G X]
    (h : IsStableAction G X) : IsLocallyQuasiAnalytic G X := by
  obtain ⟨E, hE, hLQA⟩ := h
  refine ⟨E, hE, fun U hU hUE V hVU hV hVne g hfix x hxU ↦ ?_⟩
  exact hLQA U hU hUE V hVU hV hVne (EllisSemigroup.toEllisSemigroup g) hfix x hxU

/-- Under a uniformly equicontinuous action on a compact Hausdorff space, `U` is adapted to
`EllisSemigroup G X` if and only if `U` is adapted to `G`. -/
theorem isAdapted_ellisSemigroup_iff {G X : Type*} [Group G] [UniformSpace X] [CompactSpace X]
    [T2Space X] [MulAction G X] [IsUniformEquicontinuous G X] (U : Set X) :
    IsAdapted (EllisSemigroup G X) U ↔ IsAdapted G U := by
  rw [isAdapted_iff, isAdapted_iff]
  constructor
  · rintro ⟨hne, hcl, hstab⟩
    exact ⟨hne, hcl, fun g hne_g ↦ hstab (EllisSemigroup.toEllisSemigroup g) hne_g⟩
  · rintro ⟨hne, hcl, hstab⟩
    refine ⟨hne, hcl, fun p ⟨y, hy1, hy2⟩ ↦ ?_⟩
    have hsub_fwd : p • U ⊆ U := by
      rintro _ ⟨z, hz, rfl⟩
      by_contra hzU
      let W₁ : Set (EllisSemigroup G X) := {q | q⁻¹ • y ∈ U}
      let W₂ : Set (EllisSemigroup G X) := {q | q • z ∈ Uᶜ}
      have hW₁_open : IsOpen W₁ :=
        hcl.isOpen.preimage ((EllisSemigroup.continuous_eval y).comp continuous_inv)
      have hW₂_open : IsOpen W₂ :=
        hcl.isClosed.isOpen_compl.preimage (EllisSemigroup.continuous_eval z)
      have hpW₁ : p ∈ W₁ := by
        change p⁻¹ • y ∈ U
        rwa [← Set.mem_smul_set_iff_inv_smul_mem]
      have hpW₂ : p ∈ W₂ := hzU
      obtain ⟨_, hg, g, rfl⟩ := (EllisSemigroup.denseRange_toEllisSemigroup.inter_open_nonempty
        (W₁ ∩ W₂) (hW₁_open.inter hW₂_open) ⟨p, hpW₁, hpW₂⟩)
      have hg1 : g⁻¹ • y ∈ U := by
        have h' : (EllisSemigroup.toEllisSemigroup g)⁻¹ • y ∈ U := hg.1
        rw [← EllisSemigroup.toEllisSemigroupMonoidHom_apply, ← map_inv,
          EllisSemigroup.toEllisSemigroupMonoidHom_apply] at h'
        exact h'
      have hgU : g • U = U := hstab g ⟨y, (Set.mem_smul_set_iff_inv_smul_mem).mpr hg1, hy2⟩
      have hgz : (EllisSemigroup.toEllisSemigroup (X := X) g) • z ∈ U := by
        change g • z ∈ U
        rw [← hgU]
        exact Set.smul_mem_smul_set hz
      exact hg.2 hgz
    have hpinv_ne : (p⁻¹ • U ∩ U).Nonempty := by
      refine ⟨p⁻¹ • y, Set.smul_mem_smul_set hy2, ?_⟩
      rwa [← Set.mem_smul_set_iff_inv_smul_mem]
    have hsub_bwd : p⁻¹ • U ⊆ U := by
      rintro _ ⟨z, hz, rfl⟩
      by_contra hzU
      let W₁ : Set (EllisSemigroup G X) := {q | q⁻¹ • (p⁻¹ • y) ∈ U}
      let W₂ : Set (EllisSemigroup G X) := {q | q • z ∈ Uᶜ}
      have hW₁_open : IsOpen W₁ :=
        hcl.isOpen.preimage ((EllisSemigroup.continuous_eval (p⁻¹ • y)).comp continuous_inv)
      have hW₂_open : IsOpen W₂ :=
        hcl.isClosed.isOpen_compl.preimage (EllisSemigroup.continuous_eval z)
      have hpW₁ : p⁻¹ ∈ W₁ := by
        change (p⁻¹)⁻¹ • (p⁻¹ • y) ∈ U
        rw [inv_smul_smul]
        exact hy2
      have hpW₂ : p⁻¹ ∈ W₂ := hzU
      obtain ⟨_, hg, g, rfl⟩ := (EllisSemigroup.denseRange_toEllisSemigroup.inter_open_nonempty
        (W₁ ∩ W₂) (hW₁_open.inter hW₂_open) ⟨p⁻¹, hpW₁, hpW₂⟩)
      have hg1 : g⁻¹ • (p⁻¹ • y) ∈ U := by
        have h' : (EllisSemigroup.toEllisSemigroup g)⁻¹ • (p⁻¹ • y) ∈ U := hg.1
        rw [← EllisSemigroup.toEllisSemigroupMonoidHom_apply, ← map_inv,
          EllisSemigroup.toEllisSemigroupMonoidHom_apply] at h'
        exact h'
      have hgU : g • U = U := hstab g ⟨p⁻¹ • y, (Set.mem_smul_set_iff_inv_smul_mem).mpr hg1,
        (Set.mem_smul_set_iff_inv_smul_mem).mp hy1⟩
      have hgz : (EllisSemigroup.toEllisSemigroup (X := X) g) • z ∈ U := by
        change g • z ∈ U
        rw [← hgU]
        exact Set.smul_mem_smul_set hz
      exact hg.2 hgz
    refine Set.Subset.antisymm hsub_fwd fun z hz ↦ ?_
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    exact hsub_bwd (Set.smul_mem_smul_set hz)

/-- Reinterpret an `AdaptedBasis G X x` as an `AdaptedBasis (EllisSemigroup G X) X x`. -/
def AdaptedBasis.toEllisSemigroup {G X : Type*} [Group G] [UniformSpace X] [CompactSpace X]
    [T2Space X] [MulAction G X] [IsUniformEquicontinuous G X] {x : X} (b : AdaptedBasis G X x) :
    AdaptedBasis (EllisSemigroup G X) X x where
  sets := b.sets
  antitone' := b.antitone
  mem' := b.mem
  isAdapted' n := (isAdapted_ellisSemigroup_iff (G := G) (b.sets n : Set X)).mpr (b.isAdapted n)
  iInter_eq_singleton' := b.iInter_eq_singleton

private instance instIsMinimalEllisOfIsMinimal {G X : Type*} [Group G] [UniformSpace X]
    [MulAction G X] [IsMinimal G X]
    [IsUniformEquicontinuous G X] : IsMinimal (EllisSemigroup G X) X := by
  refine ⟨fun x ↦ ?_⟩
  have hsub : orbit G x ⊆ orbit (EllisSemigroup G X) x := by
    rintro _ ⟨g, rfl⟩
    exact ⟨EllisSemigroup.toEllisSemigroup g, rfl⟩
  rw [dense_iff_closure_eq]
  exact Set.eq_univ_of_subset (closure_mono hsub) (MulAction.dense_orbit G x).closure_eq

/-- Enveloping holonomy characterization of stability: a minimal uniformly equicontinuous action on
a nonempty compact Hausdorff totally disconnected first-countable space is stable if and only if
there exists an adapted clopen set `U` whose enveloping holonomy group acts topologically freely on
`U`. -/
theorem isStableAction_iff_exists_isAdapted_isTopologicallyFree_ellis {G X : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    [FirstCountableTopology X] [Nonempty X] [MulAction G X] [IsMinimal G X]
    [IsUniformEquicontinuous G X] :
    IsStableAction G X ↔
      ∃ (U : Set X) (hU : IsAdapted (EllisSemigroup G X) U),
        @IsTopologicallyFree (holonomyGroup hU) U _ _
          (by have : ContinuousConstSMul (EllisSemigroup G X) X := inferInstance
              exact inferInstance) :=
  isLocallyQuasiAnalytic_iff_exists_isAdapted_isTopologicallyFree

/-- Kernel stabilization characterization of stability: along any adapted neighborhood basis `b`
of a minimal uniformly equicontinuous action, `IsStableAction G X` holds if and only if the
pointwise-fixing kernel subgroups in `EllisSemigroup G X` stabilize. -/
theorem AdaptedBasis.isStableAction_iff_pointwiseFix_stabilizes {G X : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [IsMinimal G X]
    [IsUniformEquicontinuous G X] {x : X} (b : AdaptedBasis G X x) :
    IsStableAction G X ↔
      ∃ N : ℕ, ∀ n ≥ N,
        pointwiseFixSubgroup (EllisSemigroup G X) (b.sets n : Set X) =
          pointwiseFixSubgroup (EllisSemigroup G X) (b.sets N : Set X) :=
  b.toEllisSemigroup.isLocallyQuasiAnalytic_iff_pointwiseFix_stabilizes

/-- Stability is preserved by isomorphism of uniformly equicontinuous actions on compact Hausdorff
spaces. -/
theorem AreIsomorphic.isStableAction_iff {G₁ X₁ G₂ X₂ : Type*} [Group G₁] [Group G₂]
    [UniformSpace X₁] [UniformSpace X₂] [CompactSpace X₁] [T2Space X₁]
    [CompactSpace X₂] [T2Space X₂] [MulAction G₁ X₁] [MulAction G₂ X₂]
    [IsUniformEquicontinuous G₁ X₁] [IsUniformEquicontinuous G₂ X₂]
    (his : AreIsomorphic G₁ X₁ G₂ X₂) :
    IsStableAction G₁ X₁ ↔ IsStableAction G₂ X₂ := by
  obtain ⟨h, θ, heq⟩ := (areIsomorphic_iff _ _ _ _).mp his
  exact AreIsomorphic.isLocallyQuasiAnalytic_iff
    ((areIsomorphic_iff _ _ _ _).mpr
      ⟨h, (AreIsomorphic.ellisSemigroupContinuousMulEquiv h θ heq).toMulEquiv, fun p x ↦
        (AreIsomorphic.ellisSemigroupContinuousMulEquiv_smul h θ heq p x).symm⟩)

/-- Return equivalence preserves `IsLocallyQuasiAnalytic` for minimal uniformly equicontinuous
actions on compact spaces. -/
theorem AreReturnEquivalent.isLocallyQuasiAnalytic_iff {G₁ X₁ G₂ X₂ : Type*} [Group G₁] [Group G₂]
    [UniformSpace X₁] [UniformSpace X₂] [CompactSpace X₁] [CompactSpace X₂]
    [MulAction G₁ X₁] [MulAction G₂ X₂] [IsMinimal G₁ X₁] [IsMinimal G₂ X₂]
    [IsUniformEquicontinuous G₁ X₁] [IsUniformEquicontinuous G₂ X₂]
    (hre : AreReturnEquivalent G₁ X₁ G₂ X₂) :
    IsLocallyQuasiAnalytic G₁ X₁ ↔ IsLocallyQuasiAnalytic G₂ X₂ := by
  obtain ⟨U₁, U₂, h₁, h₂, his⟩ := (areReturnEquivalent_iff _ _ _ _).mp hre
  have h1c := h₁.compactSpace_subtype
  have h2c := h₂.compactSpace_subtype
  exact (isLocallyQuasiAnalytic_iff_holonomy_of_adapted h₁).trans
    ((his.isLocallyQuasiAnalytic_iff).trans
      (isLocallyQuasiAnalytic_iff_holonomy_of_adapted h₂).symm)

private lemma isStableAction_iff_holonomy_of_adapted {G X : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [IsMinimal G X]
    [IsUniformEquicontinuous G X] {U : Set X} (hU : IsAdapted G U) :
    IsStableAction G X ↔
      IsStableAction (holonomyGroup hU) U := by
  have : ContinuousConstSMul G X := inferInstance
  have hUE : IsAdapted (EllisSemigroup G X) U := (isAdapted_ellisSemigroup_iff U).mpr hU
  have hUc : CompactSpace U := hU.compactSpace_subtype
  have hUm : IsMinimal (holonomyGroup hU) U := hU.isMinimal_holonomyGroup
  have hUeq : IsUniformEquicontinuous (holonomyGroup hU) U :=
    hU.isUniformEquicontinuous_holonomyGroup
  -- Relate `EllisSemigroup (holonomyGroup hU) U` and `holonomyGroup hUE` via restriction
  have h1 : IsStableAction G X ↔ IsLocallyQuasiAnalytic (holonomyGroup hUE) U :=
    isLocallyQuasiAnalytic_iff_holonomy_of_adapted hUE
  rw [h1, isStableAction_iff]
  have hres_mem : ∀ p (hp : p ∈ stabilizer (EllisSemigroup G X) U),
      (holonomyHom hUE ⟨p, hp⟩ : U ≃ₜ U).toFun ∈ ellisSemigroupSet (holonomyGroup hU) U := by
    intro p hp
    rw [ellisSemigroupSet_def, mem_closure_iff]
    intro O hOo hO
    -- Use density of `toEllisSemigroup '' stabilizer G U` in `stabilizer (EllisSemigroup G X) U`
    obtain ⟨x₀, hx₀⟩ := hU.nonempty
    have hS_open : IsOpen (stabilizer (EllisSemigroup G X) U : Set (EllisSemigroup G X)) := by
      have heq : (stabilizer (EllisSemigroup G X) U : Set (EllisSemigroup G X)) =
          {q : EllisSemigroup G X | q • x₀ ∈ U} := by
        ext q
        rw [SetLike.mem_coe, hUE.mem_stabilizer_iff]
        exact ⟨fun hq ↦ by
          have hqU := hUE.smul_eq_of_nonempty_inter hq
          change q • x₀ ∈ U
          rw [← hqU]
          exact Set.smul_mem_smul_set hx₀,
          fun hq ↦ ⟨q • x₀, Set.smul_mem_smul_set hx₀, hq⟩⟩
      rw [heq]
      exact hU.isOpen.preimage (EllisSemigroup.continuous_eval x₀)
    have hres_cont : Continuous (fun q : stabilizer (EllisSemigroup G X) U ↦
        (holonomyHom hUE q : U → U)) :=
      continuous_pi fun y ↦
        ((EllisSemigroup.continuous_eval (y : X)).comp continuous_subtype_val).subtype_mk _
    let O' : Set (stabilizer (EllisSemigroup G X) U) :=
      (fun q : stabilizer (EllisSemigroup G X) U ↦ (holonomyHom hUE q : U → U)) ⁻¹' O
    have hO'_open : IsOpen O' := hOo.preimage hres_cont
    have hO'' : IsOpen (Subtype.val '' O') :=
      hS_open.isOpenEmbedding_subtypeVal.isOpenMap _ hO'_open
    have hp_in : p ∈ Subtype.val '' O' := ⟨⟨p, hp⟩, hO, rfl⟩
    obtain ⟨_, hg, g, rfl⟩ := EllisSemigroup.denseRange_toEllisSemigroup.inter_open_nonempty
      _ hO'' ⟨p, hp_in⟩
    obtain ⟨⟨q, hq⟩, hqO', hqg⟩ := hg
    have hg_stab : g ∈ stabilizer G U := by
      rw [hU.mem_stabilizer_iff]
      have hq_stab := hUE.mem_stabilizer_iff (EllisSemigroup.toEllisSemigroup g) |>.mp (hqg ▸ hq)
      exact hq_stab
    refine ⟨((holonomyHom hU ⟨g, hg_stab⟩ : U ≃ₜ U) : U → U), ?_,
      ⟨⟨holonomyHom hU ⟨g, hg_stab⟩, ⟨g, hg_stab⟩, rfl⟩, rfl⟩⟩
    have heq_fn : ((holonomyHom hU ⟨g, hg_stab⟩ : U ≃ₜ U) : U → U) =
        (holonomyHom hUE ⟨q, hq⟩ : U → U) := by
      ext y
      change (EllisSemigroup.toEllisSemigroup (X := X) g) • (y : X) =
        (q : EllisSemigroup G X) • (y : X)
      rw [← hqg]
    rw [heq_fn]
    exact hqO'
  have hsurj : ∀ r : EllisSemigroup (holonomyGroup hU) U,
      ∃ p : holonomyGroup hUE, ∀ y : U, r • y = p • y := by
    let S : Set (U → U) := Set.range (fun p : holonomyGroup hUE ↦ ((p.1 : U ≃ₜ U) : U → U))
    have hcpt : IsCompact (stabilizer (EllisSemigroup G X) U : Set (EllisSemigroup G X)) := by
      have hcl : IsClosed (stabilizer (EllisSemigroup G X) U : Set (EllisSemigroup G X)) := by
        have heq : (stabilizer (EllisSemigroup G X) U : Set (EllisSemigroup G X)) =
            ⋂ y ∈ U, {q : EllisSemigroup G X | q • y ∈ U} := by
          ext q
          simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_iInter,
            Set.mem_ofPred_eq]
          constructor
          · intro hq y hy
            rw [← hq]
            exact Set.smul_mem_smul_set hy
          · intro hq
            obtain ⟨x₀, hx₀⟩ := hU.nonempty
            exact hUE.smul_eq_of_nonempty_inter ⟨q • x₀, Set.smul_mem_smul_set hx₀, hq x₀ hx₀⟩
        rw [heq]
        exact isClosed_biInter fun y _ ↦ hU.isClosed.preimage (EllisSemigroup.continuous_eval y)
      exact hcl.isCompact
    have hcont : Continuous (fun q : stabilizer (EllisSemigroup G X) U ↦
        (holonomyHom hUE q : U → U)) :=
      continuous_pi fun y ↦
        ((EllisSemigroup.continuous_eval (y : X)).comp continuous_subtype_val).subtype_mk _
    have hS_closed : IsClosed S := by
      have hScpt : IsCompact S := by
        have : CompactSpace (stabilizer (EllisSemigroup G X) U) :=
          isCompact_iff_compactSpace.mp hcpt
        have hS_eq : S = Set.range (fun q : stabilizer (EllisSemigroup G X) U ↦
            (holonomyHom hUE q : U → U)) := by
          ext f
          simp only [S, Set.mem_range]
          constructor
          · rintro ⟨⟨_, ⟨q, rfl⟩⟩, rfl⟩; exact ⟨q, rfl⟩
          · rintro ⟨q, rfl⟩; exact ⟨⟨holonomyHom hUE q, q, rfl⟩, rfl⟩
        rw [hS_eq]
        exact isCompact_range hcont
      exact hScpt.isClosed
    have hrng : (Set.range fun φ : holonomyGroup hU ↦ (φ • · : U → U)) ⊆ S := by
      rintro _ ⟨⟨_, ⟨⟨g, hg⟩, rfl⟩⟩, rfl⟩
      have hgE : EllisSemigroup.toEllisSemigroup g ∈ stabilizer (EllisSemigroup G X) U := by
        rw [hUE.mem_stabilizer_iff]
        exact (hU.mem_stabilizer_iff g).mp hg
      refine ⟨⟨holonomyHom hUE ⟨EllisSemigroup.toEllisSemigroup g, hgE⟩,
        ⟨EllisSemigroup.toEllisSemigroup g, hgE⟩, rfl⟩, ?_⟩
      ext y
      rfl
    intro r
    have hr_mem : (r : U → U) ∈ S :=
      closure_minimal hrng hS_closed r.mem_ellisSemigroupSet'
    obtain ⟨p, hp⟩ := hr_mem
    exact ⟨p, fun y ↦ congrFun hp y |>.symm⟩
  constructor
  · rintro ⟨E, hE, hLQA⟩
    refine ⟨E, hE, fun W hW hWE V hVU hV hVne r hfix x hxW ↦ ?_⟩
    obtain ⟨p, hp⟩ := hsurj r
    have hfix' : ∀ y ∈ V, p • y = y := fun y hy ↦ (hp y).symm.trans (hfix y hy)
    exact (hp x).trans (hLQA W hW hWE V hVU hV hVne p hfix' x hxW)
  · rintro ⟨E, hE, hLQA⟩
    refine ⟨E, hE, fun W hW hWE V hVU hV hVne p hfix x hxW ↦ ?_⟩
    obtain ⟨⟨q, hq⟩, hpq⟩ := p.2
    let r : EllisSemigroup (holonomyGroup hU) U := ⟨(p.1 : U → U), hpq ▸ hres_mem q hq⟩
    have hr_fix : ∀ y ∈ V, r • y = y := hfix
    exact hLQA W hW hWE V hVU hV hVne r hr_fix x hxW

/-- Return equivalence preserves `IsStableAction` for minimal uniformly equicontinuous actions on
compact Hausdorff spaces. -/
theorem AreReturnEquivalent.isStableAction_iff {G₁ X₁ G₂ X₂ : Type*} [Group G₁] [Group G₂]
    [UniformSpace X₁] [UniformSpace X₂] [CompactSpace X₁] [T2Space X₁]
    [CompactSpace X₂] [T2Space X₂] [MulAction G₁ X₁] [MulAction G₂ X₂]
    [IsMinimal G₁ X₁] [IsMinimal G₂ X₂]
    [IsUniformEquicontinuous G₁ X₁] [IsUniformEquicontinuous G₂ X₂]
    (hre : AreReturnEquivalent G₁ X₁ G₂ X₂) :
    IsStableAction G₁ X₁ ↔ IsStableAction G₂ X₂ := by
  obtain ⟨U₁, U₂, h₁, h₂, his⟩ := (areReturnEquivalent_iff _ _ _ _).mp hre
  have h1c := h₁.compactSpace_subtype
  have h2c := h₂.compactSpace_subtype
  have h1ue := h₁.isUniformEquicontinuous_holonomyGroup
  have h2ue := h₂.isUniformEquicontinuous_holonomyGroup
  exact (isStableAction_iff_holonomy_of_adapted h₁).trans
    ((his.isStableAction_iff).trans (isStableAction_iff_holonomy_of_adapted h₂).symm)

end Stability

/-! ### Section 4: Noetherian and Topologically-Noetherian Criteria -/

section Noetherian

/-- Every minimal uniformly equicontinuous action of a Noetherian group
(`[WellFoundedGT (Subgroup G)]`) on a compact Hausdorff totally disconnected first-countable space
is locally quasi-analytic. -/
theorem isLocallyQuasiAnalytic_of_wellFoundedGT {G X : Type*} [Group G] [WellFoundedGT (Subgroup G)]
    [UniformSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    [FirstCountableTopology X] [MulAction G X] [IsMinimal G X] [IsUniformEquicontinuous G X] :
    IsLocallyQuasiAnalytic G X := by
  by_cases hne : Nonempty X
  · obtain ⟨x⟩ := hne
    have heq : IsEquicontinuous G X :=
      (isEquicontinuous_iff_isUniformEquicontinuous (M := G) (X := X)).mpr ‹_›
    obtain ⟨b, _⟩ := exists_adaptedBasis (G := G) (X := X) x
    have hmono : Monotone (fun n : ℕ ↦ pointwiseFixSubgroup G (b.sets n : Set X)) :=
      fun _ _ hmn ↦ pointwiseFixSubgroup_antitone (b.antitone hmn)
    obtain ⟨N, hN⟩ := Subgroup.exists_forall_ge_eq_of_monotone hmono
    exact b.isLocallyQuasiAnalytic_iff_pointwiseFix_stabilizes.mpr ⟨N, hN⟩
  · rw [not_nonempty_iff] at hne
    exact ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ _ _ ⟨v, _⟩ ↦ hne.elim v⟩

/-- Every minimal uniformly equicontinuous action of a finitely generated nilpotent group on a
compact Hausdorff totally disconnected first-countable space is locally quasi-analytic. -/
theorem isLocallyQuasiAnalytic_of_fg_of_isNilpotent {G X : Type*} [Group G] [Group.FG G]
    [Group.IsNilpotent G] [UniformSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] [FirstCountableTopology X] [MulAction G X] [IsMinimal G X]
    [IsUniformEquicontinuous G X] :
    IsLocallyQuasiAnalytic G X := by
  have : WellFoundedGT (Subgroup G) := Subgroup.wellFoundedGT_of_fg_of_isNilpotent
  exact isLocallyQuasiAnalytic_of_wellFoundedGT

/-- If the enveloping group `EllisSemigroup G X` has Noetherian closed-subgroup lattice
(`[WellFoundedGT (ClosedSubgroup (EllisSemigroup G X))]`), then every minimal uniformly
equicontinuous action on a compact Hausdorff totally disconnected first-countable space is stable
(and hence locally quasi-analytic). -/
theorem isStableAction_of_wellFoundedGT_closedSubgroup {G X : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    [FirstCountableTopology X] [MulAction G X] [IsMinimal G X] [IsUniformEquicontinuous G X]
    [WellFoundedGT (ClosedSubgroup (EllisSemigroup G X))] :
    IsStableAction G X := by
  by_cases hne : Nonempty X
  · obtain ⟨x⟩ := hne
    have heq : IsEquicontinuous G X :=
      (isEquicontinuous_iff_isUniformEquicontinuous (M := G) (X := X)).mpr ‹_›
    obtain ⟨b, _⟩ := exists_adaptedBasis (G := G) (X := X) x
    let K : ℕ → ClosedSubgroup (EllisSemigroup G X) :=
      fun n ↦ pointwiseFixClosedSubgroup (EllisSemigroup G X)
        (fun y ↦ EllisSemigroup.continuous_eval y) (b.sets n : Set X)
    have hmono : Monotone K := fun _ _ hmn ↦
      show (K _ : Subgroup (EllisSemigroup G X)) ≤ (K _ : Subgroup (EllisSemigroup G X)) from
        pointwiseFixSubgroup_antitone (b.antitone hmn)
    obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition ⟨K, hmono⟩
    refine b.isStableAction_iff_pointwiseFix_stabilizes.mpr ⟨N, fun n hn ↦ ?_⟩
    exact congrArg ClosedSubgroup.toSubgroup (hN n hn).symm
  · rw [not_nonempty_iff] at hne
    exact ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ _ _ ⟨v, _⟩ ↦ hne.elim v⟩

end Noetherian

end PaperLib.MulAction

/-! ### Section 5: Positive and Negative Stability Witnesses -/

namespace PaperLib.Dynamics

/-- Positive `[Nontrivial]` stability witness: the dyadic odometer `Multiplicative ℤ ↷ (ℕ → Bool)`
is minimal, uniformly equicontinuous, topologically free, locally quasi-analytic, and stable. -/
private theorem odometer_isStableAction_witness :
    ∃ (G X : Type) (_ : Group G) (_ : Nontrivial G) (_ : UniformSpace X)
      (_ : CompactSpace X) (_ : T2Space X) (_ : TotallyDisconnectedSpace X)
      (_ : FirstCountableTopology X) (_ : Nontrivial X)
      (instA : MulAction G X),
      @MulAction.IsMinimal G X _ _ instA ∧
      @MulAction.IsUniformEquicontinuous G X _ instA.toSMul ∧
      @MulAction.IsTopologicallyFree G X _ _ instA ∧
      @PaperLib.MulAction.IsLocallyQuasiAnalytic G X _ instA.toSMul ∧
      @PaperLib.MulAction.IsStableAction G X _ instA.toSMul := by
  let instMul := odometerMulAction
  have hmin := isMinimal_odometerMulAction
  have hueq := isUniformEquicontinuous_odometerMulAction
  have hcont := continuousConstSMul_odometerMulAction
  have hfree : @MulAction.IsTopologicallyFree (Multiplicative ℤ) (ℕ → Bool) _ _ instMul := by
    let _ := instMul
    let _ := hmin
    let _ := hcont
    refine ⟨fun g hg ↦ ?_⟩
    have hfix_empty : MulAction.fixedBy (ℕ → Bool) g = ∅ := by
      ext x
      simp only [MulAction.mem_fixedBy, Set.mem_empty_iff_false, iff_false]
      intro hx
      have hm : Multiplicative.toAdd g ≠ 0 := fun h0 ↦ hg (by simpa using h0)
      have hall_fix : ∀ y : ℕ → Bool, g • y = y := by
        have hsub : MulAction.orbit (Multiplicative ℤ) x ⊆ MulAction.fixedBy (ℕ → Bool) g := by
          rintro _ ⟨h, rfl⟩
          change g • (h • x) = h • x
          rw [← mul_smul, mul_comm, mul_smul, hx]
        have hcl : IsClosed (MulAction.fixedBy (ℕ → Bool) g) :=
          isClosed_eq (continuous_const_smul g) continuous_id
        have huniv : MulAction.fixedBy (ℕ → Bool) g = Set.univ :=
          Set.eq_univ_of_subset (closure_minimal hsub hcl) (MulAction.dense_orbit _ x).closure_eq
        intro y
        have hy : y ∈ MulAction.fixedBy (ℕ → Bool) g := huniv.symm ▸ Set.mem_univ y
        exact hy
      let m : ℕ := Int.natAbs (Multiplicative.toAdd g)
      have hm_pos : 0 < m := Int.natAbs_pos.mpr hm
      let n : ℕ := m + 1
      have hm_lt : m < 2 ^ n := lt_trans (Nat.lt_succ_self m) (Nat.lt_pow_self (by norm_num))
      let y0 : ℕ → Bool := fun _ ↦ false
      have hy0_fix : (PiNat.odometer ^ (Multiplicative.toAdd g)) y0 = y0 := hall_fix y0
      let toPerm : ((ℕ → Bool) ≃ₜ (ℕ → Bool)) →* Equiv.Perm (ℕ → Bool) :=
        { toFun := Homeomorph.toEquiv
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      have hm_fix : PiNat.odometer^[m] y0 = y0 := by
        have hpow_iter : (PiNat.odometer ^ m) y0 = PiNat.odometer^[m] y0 := by
          change (toPerm (PiNat.odometer ^ m)) y0 = _
          rw [toPerm.map_pow, Equiv.Perm.coe_pow]
          rfl
        rw [← hpow_iter]
        rcases Int.natAbs_eq (Multiplicative.toAdd g) with hpos | hneg
        · have hz : ((m : ℕ) : ℤ) = Multiplicative.toAdd g := hpos.symm
          change (PiNat.odometer ^ ((m : ℕ) : ℤ)) y0 = y0
          rw [hz]
          exact hy0_fix
        · have hinv : g⁻¹ • y0 = y0 := (by
            have := hall_fix (g⁻¹ • y0)
            simpa [smul_inv_smul] using this : y0 = g⁻¹ • y0).symm
          have hz : ((m : ℕ) : ℤ) = Multiplicative.toAdd g⁻¹ := by
            rw [toAdd_inv]
            omega
          change (PiNat.odometer ^ ((m : ℕ) : ℤ)) y0 = y0
          rw [hz]
          exact hinv
      have hmod := PiNat.binaryPrefixVal_odometer_iterate_mod n m y0
      rw [hm_fix] at hmod
      have hval0 : PiNat.binaryPrefixVal n y0 = 0 := by
        simp [PiNat.binaryPrefixVal_def, y0]
      rw [hval0] at hmod
      change 0 % 2 ^ n = (0 + m) % 2 ^ n at hmod
      rw [Nat.zero_add, Nat.zero_mod] at hmod
      have hdiv : 2 ^ n ∣ m := Nat.dvd_of_mod_eq_zero hmod.symm
      exact absurd (Nat.le_of_dvd hm_pos hdiv) (not_le_of_gt hm_lt)
    rw [hfix_empty, interior_empty]
  have hLQA : @PaperLib.MulAction.IsLocallyQuasiAnalytic (Multiplicative ℤ) (ℕ → Bool) _
      instMul.toSMul :=
    @PaperLib.MulAction.IsLocallyQuasiAnalytic.of_isTopologicallyFree (Multiplicative ℤ)
      (ℕ → Bool) _ _ instMul hfree
  have hstable : @PaperLib.MulAction.IsStableAction (Multiplicative ℤ) (ℕ → Bool) _
      instMul.toSMul := by
    let _ := instMul
    let _ := hmin
    let _ := hueq
    let instComm : CommGroup (@MulAction.EllisSemigroup (Multiplicative ℤ) (ℕ → Bool) _
        instMul.toSMul) := MulAction.EllisSemigroup.instCommGroup
    let instMinE : MulAction.IsMinimal (@MulAction.EllisSemigroup (Multiplicative ℤ) (ℕ → Bool) _
        instMul.toSMul) (ℕ → Bool) := inferInstance
    have hfreeE : @MulAction.IsTopologicallyFree
        (@MulAction.EllisSemigroup (Multiplicative ℤ) (ℕ → Bool) _ instMul.toSMul) (ℕ → Bool)
        _ _ inferInstance := by
      refine ⟨fun p hp ↦ ?_⟩
      have hfix_empty : MulAction.fixedBy (ℕ → Bool) p = ∅ := by
        ext x
        simp only [MulAction.mem_fixedBy, Set.mem_empty_iff_false, iff_false]
        intro hx
        have hsub : MulAction.orbit (@MulAction.EllisSemigroup (Multiplicative ℤ) (ℕ → Bool) _
            instMul.toSMul) x ⊆ MulAction.fixedBy (ℕ → Bool) p := by
          rintro _ ⟨q, rfl⟩
          change p • (q • x) = q • x
          rw [← mul_smul, mul_comm, mul_smul, hx]
        have hcl : IsClosed (MulAction.fixedBy (ℕ → Bool) p) :=
          isClosed_eq (continuous_const_smul p) continuous_id
        have huniv : MulAction.fixedBy (ℕ → Bool) p = Set.univ :=
          Set.eq_univ_of_subset (closure_minimal hsub hcl) (MulAction.dense_orbit _ x).closure_eq
        apply hp
        refine DFunLike.ext p 1 fun y ↦ ?_
        have hy : y ∈ MulAction.fixedBy (ℕ → Bool) p := huniv.symm ▸ Set.mem_univ y
        exact hy
      rw [hfix_empty, interior_empty]
    exact @PaperLib.MulAction.IsLocallyQuasiAnalytic.of_isTopologicallyFree _ (ℕ → Bool) _ _
      inferInstance hfreeE
  exact ⟨Multiplicative ℤ, ℕ → Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, instMul, hmin, hueq, hfree, hLQA,
    hstable⟩

private def branchFlip (k : ℕ) : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun x n := if (∀ i < k, x i = false) ∧ n = k then !x k else x n
  invFun x n := if (∀ i < k, x i = false) ∧ n = k then !x k else x n
  left_inv x := by
    ext n
    have hpre : (∀ i < k, (if (∀ j < k, x j = false) ∧ i = k then !x k else x i) = false) ↔
        ∀ i < k, x i = false :=
      forall₂_congr fun i hi ↦ by simp [hi.ne]
    by_cases hn : n = k
    · subst hn
      dsimp only
      simp only [hpre]
      split_ifs
      · exact Bool.not_not (x n)
      · rfl
    · dsimp only
      simp [hn]
  right_inv x := by
    ext n
    have hpre : (∀ i < k, (if (∀ j < k, x j = false) ∧ i = k then !x k else x i) = false) ↔
        ∀ i < k, x i = false :=
      forall₂_congr fun i hi ↦ by simp [hi.ne]
    by_cases hn : n = k
    · subst hn
      dsimp only
      simp only [hpre]
      split_ifs
      · exact Bool.not_not (x n)
      · rfl
    · dsimp only
      simp [hn]
  continuous_toFun := by
    refine continuous_pi fun n ↦ ?_
    by_cases hn : n = k
    · subst hn
      let S : Set (ℕ → Bool) := {x : ℕ → Bool | ∀ i < n, x i = false}
      have hS_cl : IsClopen S := by
        have hS_eq : S = ⋂ i ∈ Finset.range n, {x : ℕ → Bool | x i = false} := by
          ext x
          simp [S, Finset.mem_range]
        rw [hS_eq]
        refine isClopen_biInter_finset fun i _ ↦
          ⟨isClosed_eq (continuous_apply i) continuous_const, ?_⟩
        have h_eq : {x : ℕ → Bool | x i = false} = {x : ℕ → Bool | x i ≠ true} := by
          ext x
          cases x i <;> simp
        rw [h_eq]
        exact isOpen_ne_fun (continuous_apply i) continuous_const
      have hfr : frontier {x : ℕ → Bool | (∀ i < n, x i = false) ∧ n = n} = ∅ := by
        simpa [S] using hS_cl.frontier_eq
      exact Continuous.if (fun x hx ↦ False.elim (by rw [hfr] at hx; exact hx))
        (continuous_of_discreteTopology.comp (continuous_apply n)) (continuous_apply n)
    · simpa [hn] using continuous_apply n
  continuous_invFun := by
    refine continuous_pi fun n ↦ ?_
    by_cases hn : n = k
    · subst hn
      let S : Set (ℕ → Bool) := {x : ℕ → Bool | ∀ i < n, x i = false}
      have hS_cl : IsClopen S := by
        have hS_eq : S = ⋂ i ∈ Finset.range n, {x : ℕ → Bool | x i = false} := by
          ext x
          simp [S, Finset.mem_range]
        rw [hS_eq]
        refine isClopen_biInter_finset fun i _ ↦
          ⟨isClosed_eq (continuous_apply i) continuous_const, ?_⟩
        have h_eq : {x : ℕ → Bool | x i = false} = {x : ℕ → Bool | x i ≠ true} := by
          ext x
          cases x i <;> simp
        rw [h_eq]
        exact isOpen_ne_fun (continuous_apply i) continuous_const
      have hfr : frontier {x : ℕ → Bool | (∀ i < n, x i = false) ∧ n = n} = ∅ := by
        simpa [S] using hS_cl.frontier_eq
      exact Continuous.if (fun x hx ↦ False.elim (by rw [hfr] at hx; exact hx))
        (continuous_of_discreteTopology.comp (continuous_apply n)) (continuous_apply n)
    · simpa [hn] using continuous_apply n

private lemma branchFlip_prefix_iff (k n : ℕ) (x y : ℕ → Bool) :
    (∀ i < n, x i = y i) ↔ ∀ i < n, branchFlip k x i = branchFlip k y i := by
  suffices fwd : ∀ a b : ℕ → Bool,
      (∀ i < n, a i = b i) → ∀ i < n, branchFlip k a i = branchFlip k b i by
    refine ⟨fwd x y, fun h i hi ↦ ?_⟩
    have hinv := fwd (branchFlip k x) (branchFlip k y) h i hi
    change (branchFlip k).symm (branchFlip k x) i = (branchFlip k).symm (branchFlip k y) i at hinv
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply] at hinv
    exact hinv
  intro a b hab i hi
  change (if (∀ j < k, a j = false) ∧ i = k then !a k else a i) =
    (if (∀ j < k, b j = false) ∧ i = k then !b k else b i)
  by_cases hik : i = k
  · subst hik
    have hpre : (∀ j < i, a j = false) ↔ (∀ j < i, b j = false) :=
      forall₂_congr fun j hj ↦ by rw [hab j (lt_trans hj hi)]
    rw [hab i hi]
    simp [hpre]
  · simp [hik, hab i hi]

private def levelPreservingGroup : Subgroup ((ℕ → Bool) ≃ₜ (ℕ → Bool)) where
  carrier := {f | ∀ (n : ℕ) (x y : ℕ → Bool), (∀ i < n, x i = y i) ↔ ∀ i < n, f x i = f y i}
  one_mem' _ _ _ := Iff.rfl
  mul_mem' {f g} hf hg n x y := (hg n x y).trans (hf n (g x) (g y))
  inv_mem' {f} hf n x y := by
    have h1 := hf n (f.symm x) (f.symm y)
    simpa [f.apply_symm_apply] using h1.symm

/-- Negative `[Nontrivial]` separation witness on the Cantor space `ℕ → Bool`: the prefix-preserving
tree-automorphism group `levelPreservingGroup` acts minimally and uniformly equicontinuously on
`ℕ → Bool`, yet fails local quasi-analyticity (`¬ IsLocallyQuasiAnalytic`) and therefore fails
stability (`¬ IsStableAction`). -/
private theorem levelPreserving_not_isLocallyQuasiAnalytic_witness :
    ∃ (G X : Type) (_ : Group G) (_ : Nontrivial G) (_ : UniformSpace X)
      (_ : CompactSpace X) (_ : T2Space X) (_ : TotallyDisconnectedSpace X)
      (_ : FirstCountableTopology X) (_ : Nontrivial X)
      (instA : MulAction G X),
      @MulAction.IsMinimal G X _ _ instA ∧
      @MulAction.IsUniformEquicontinuous G X _ instA.toSMul ∧
      ¬ @PaperLib.MulAction.IsLocallyQuasiAnalytic G X _ instA.toSMul ∧
      ¬ @PaperLib.MulAction.IsStableAction G X _ instA.toSMul := by
  let G := levelPreservingGroup
  have hodom_fwd : ∀ {n : ℕ} {a b : ℕ → Bool},
      (∀ i < n, a i = b i) → ∀ i < n, PiNat.odometer a i = PiNat.odometer b i := by
    intro n a b hab i hi
    simp only [PiNat.odometer_def]
    have hpre : (∀ j < i, a j = true) ↔ (∀ j < i, b j = true) :=
      forall₂_congr fun j hj ↦ by rw [hab j (lt_trans hj hi)]
    simp only [hpre, hab i hi]
  let τ : G := ⟨PiNat.odometer, fun n x y ↦ ⟨hodom_fwd, fun h i hi ↦ by
    have hneg : ∀ i < n, (!PiNat.odometer (fun m ↦ !PiNat.odometer x m) i) =
        (!PiNat.odometer (fun m ↦ !PiNat.odometer y m) i) := fun i hi ↦
      congrArg Bool.not <| hodom_fwd (fun j hj ↦ congrArg Bool.not (h j hj)) i hi
    simpa only [← PiNat.odometer_symm_apply, PiNat.odometer.symm_apply_apply] using hneg i hi⟩⟩
  have hτ_ne : τ ≠ 1 := fun h ↦ by
    have h0 := congrArg (fun f : G ↦ f.1 (fun _ ↦ true)) h
    exact PiNat.odometer_ne_self (fun _ ↦ true) h0
  have : Nontrivial G := ⟨⟨τ, 1, hτ_ne⟩⟩
  have hmin : MulAction.IsMinimal G (ℕ → Bool) := by
    refine ⟨fun x ↦ ?_⟩
    rw [dense_iff_closure_eq]
    let toPerm : ((ℕ → Bool) ≃ₜ (ℕ → Bool)) →* Equiv.Perm (ℕ → Bool) :=
      { toFun := Homeomorph.toEquiv
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    have hsub : Set.range (fun k : ℤ ↦ (PiNat.odometer.toEquiv ^ k) x) ⊆ MulAction.orbit G x := by
      rintro _ ⟨k, rfl⟩
      refine ⟨τ ^ k, ?_⟩
      change ((τ ^ k).1) x = (PiNat.odometer.toEquiv ^ k) x
      have hpow : (τ ^ k).1 = PiNat.odometer ^ k := map_zpow G.subtype τ k
      rw [hpow]
      exact congrFun (congrArg DFunLike.coe (map_zpow toPerm PiNat.odometer k)) x
    exact Set.eq_univ_of_subset (closure_mono hsub) (PiNat.dense_range_odometer_zpow x).closure_eq
  have hpi_unif : ∀ {S : Set ((ℕ → Bool) × (ℕ → Bool))}, S ∈ 𝓤 (ℕ → Bool) →
      ∃ n : ℕ, {p : (ℕ → Bool) × (ℕ → Bool) | ∀ i < n, p.1 i = p.2 i} ⊆ S := by
    intro S hS
    rw [Pi.uniformity, Filter.mem_iInf] at hS
    obtain ⟨F, hF_fin, V, hV, rfl⟩ := hS
    let n : ℕ := hF_fin.toFinset.sup Nat.succ
    refine ⟨n, fun ⟨a, b⟩ hab ↦ ?_⟩
    rw [Set.mem_iInter]
    rintro ⟨i, hi⟩
    have hi_lt : i < n := lt_of_lt_of_le (Nat.lt_succ_self i)
      (Finset.le_sup (f := Nat.succ) (hF_fin.mem_toFinset.mpr hi))
    have hVi := hV ⟨i, hi⟩
    rw [Filter.mem_comap] at hVi
    obtain ⟨T, hT, hTV⟩ := hVi
    rw [DiscreteUniformity.eq_principal_setRelId (X := Bool)] at hT
    exact hTV (hT (hab i hi_lt))
  have hueq : MulAction.IsUniformEquicontinuous G (ℕ → Bool) := by
    rw [MulAction.isUniformEquicontinuous_iff_entourage]
    intro S hS
    obtain ⟨n, hn⟩ := hpi_unif hS
    refine ⟨{p : (ℕ → Bool) × (ℕ → Bool) | ∀ i < n, p.1 i = p.2 i}, ?_, fun a b hab g ↦ ?_⟩
    · refine Filter.mem_of_superset ?_ Subset.rfl
      rw [Pi.uniformity]
      have hmem : ∀ i ∈ Finset.range n,
          {p : (ℕ → Bool) × (ℕ → Bool) | p.1 i = p.2 i} ∈
            Filter.comap (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ (p.1 i, p.2 i)) (𝓤 Bool) := by
        intro i _
        rw [Filter.mem_comap]
        exact ⟨Set.diagonal Bool,
          DiscreteUniformity.eq_principal_setRelId (X := Bool) ▸ Filter.mem_principal_self _,
          fun p hp ↦ hp⟩
      have hfin_int : (⋂ i ∈ Finset.range n,
          {p : (ℕ → Bool) × (ℕ → Bool) | p.1 i = p.2 i}) ∈ ⨅ i : ℕ, Filter.comap
            (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ (p.1 i, p.2 i)) (𝓤 Bool) :=
        Filter.biInter_mem (Finset.finite_toSet _) |>.mpr fun i hi ↦
          Filter.mem_iInf_of_mem i (hmem i hi)
      refine Filter.mem_of_superset hfin_int ?_
      intro p hp i hi
      exact Set.mem_iInter₂.mp hp i (Finset.mem_range.mpr hi)
    · exact hn ((g.2 n a b).mp hab)
  have hnotLQA : ¬ PaperLib.MulAction.IsLocallyQuasiAnalytic G (ℕ → Bool) := by
    rintro ⟨E, hE, hLQA⟩
    obtain ⟨k, hk⟩ := hpi_unif hE
    let U : Set (ℕ → Bool) := {x : ℕ → Bool | ∀ i < k, x i = false}
    let V : Set (ℕ → Bool) := {x : ℕ → Bool | ∀ i < k + 1, x i = if i = k then true else false}
    have hU_open : IsOpen U := by
      have hU_eq : U = ⋂ i ∈ Finset.range k, {x : ℕ → Bool | x i ≠ true} := by
        ext x
        simp only [U, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
        refine forall₂_congr fun i _ ↦ ?_
        cases x i <;> simp
      rw [hU_eq]
      exact isOpen_biInter_finset fun i _ ↦ isOpen_ne_fun (continuous_apply i) continuous_const
    have hV_open : IsOpen V := by
      have hV_eq : V = ⋂ i ∈ Finset.range (k + 1),
          {x : ℕ → Bool | x i ≠ !(if i = k then true else false)} := by
        ext x
        simp only [V, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
        refine forall₂_congr fun i _ ↦ ?_
        cases x i <;> by_cases hik : i = k <;> simp [hik]
      rw [hV_eq]
      exact isOpen_biInter_finset fun i _ ↦ isOpen_ne_fun (continuous_apply i) continuous_const
    have hVU : V ⊆ U := fun x hx i hi ↦ by
      have hxi := hx i (Nat.lt_succ_of_lt hi)
      simpa [hi.ne] using hxi
    have hVne : V.Nonempty := ⟨fun i ↦ if i = k then true else false, fun _ _ ↦ rfl⟩
    have hUE : U ×ˢ U ⊆ E := fun ⟨a, b⟩ ⟨ha, hb⟩ ↦ hk fun i hi ↦ (ha i hi).trans (hb i hi).symm
    let s : G := ⟨branchFlip (k + 1), branchFlip_prefix_iff (k + 1)⟩
    have hfix : ∀ x ∈ V, s • x = x := by
      intro x hx
      ext n
      change (if (∀ i < k + 1, x i = false) ∧ n = k + 1 then !x (k + 1) else x n) = x n
      have hnot : ¬ ∀ i < k + 1, x i = false := fun hall ↦ by
        have hxk := hx k (Nat.lt_succ_self k)
        have hxk' := hall k (Nat.lt_succ_self k)
        simp only [ite_true] at hxk
        have : true = false := hxk.symm.trans hxk'
        contradiction
      simp only [hnot, false_and, ↓reduceIte]
    let x₀ : ℕ → Bool := fun _ ↦ false
    have hx₀ : x₀ ∈ U := fun _ _ ↦ rfl
    have hfix_x₀ := hLQA U hU_open hUE V hVU hV_open hVne s hfix x₀ hx₀
    have hk1 := congrFun hfix_x₀ (k + 1)
    change (if (∀ i < k + 1, x₀ i = false) ∧ k + 1 = k + 1 then !x₀ (k + 1) else x₀ (k + 1)) =
      x₀ (k + 1) at hk1
    simp [x₀] at hk1
  have hnotStable : ¬ PaperLib.MulAction.IsStableAction G (ℕ → Bool) :=
    fun hst ↦ hnotLQA hst.isLocallyQuasiAnalytic
  exact ⟨G, ℕ → Bool, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hmin, hueq, hnotLQA, hnotStable⟩

end PaperLib.Dynamics

