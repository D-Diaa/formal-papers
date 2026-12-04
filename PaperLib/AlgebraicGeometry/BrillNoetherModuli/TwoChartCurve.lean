/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Moduli.ProjectiveCharts
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.LocalNodeLift
public import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Basic
import PaperLib.LinearAlgebra.Submodule.FiniteUnion
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Two-Chart Projective Positioning and Affine Curve Charts

General projective positioning for covering a scheme over an infinite field `k` by the first two
standard affine charts of `ℙʳ_k`, together with affine chart coordinate presentations and overlap
gluing for closed subschemes of `ℙʳ_k`:

1. **Subspace avoidance and pair extension** (`exists_notMem_biUnion_proper_submodules`,
   `exists_linearEquiv_of_linearIndependent_pair`): over an infinite field, a finite union of proper
   subspaces never covers the whole vector space, and any linearly independent pair extends to a
   linear automorphism of `Fin (r + 1) → k`.
2. **Vanishing submodules and general two-chart positioning** (`vanishingSubmodule`,
   `exists_two_chart_cover`): given a `k`-morphism `i : X ⟶ ℙʳ_k` (`1 ≤ r`) over an infinite field
   `k` whose source has finitely many irreducible components and whose generic-point-avoiding
   sections of `i^* 𝒪(1)` have finite vanishing loci, any finite subset `Z ⊆ X` can be placed
   inside the first standard chart `U₀` while covering `X` by `U₀ ⊔ U₁ = ⊤`.
3. **Specialization to projective nodal curves** (`exists_two_chart_projective_embedding`):
   for an unobstructed non-degenerate prestable curve `i : X ↪ ℙʳ_k` (`1 ≤ r`, `k` infinite),
   the projective automorphism preserves non-degeneracy and unobstructedness while placing
   `(X.singularLocus k).support` inside `U₀`, with both `U₀` and `U₁` affine.
4. **Chart surjectivity, overlap gluing, and LCI ideals**
   (`surjective_projectiveSpaceChartHom_of_isClosedImmersion`, `twoChartOverlap_ker_eq`,
   `nodal_chart_hypotheses_and_lci`): on standard charts `U_j` of a closed immersion `X ↪ ℙʳ_k`,
   the inhomogeneous coordinate rings `Γ(X, U_j)` are quotients of `MvPolynomial (Fin r) k` whose
   localizations at `X 0` are identified on `U₀ ⊓ U₁` via `projChartOverlapEquiv k r`, and for
   prestable curves (`2 ≤ r`, `k = k̄`) the defining ideals are locally regular.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped _root_.AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry.BrillNoetherModuli

open _root_.AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.BrillNoetherModuli
open PaperLib.AlgebraicGeometry.Moduli

universe u

/-! ### Section 1: Finite Union of Proper Subspaces and Pair Extension -/

section LinearPositioning

/-- Over an infinite field `k`, a finite union of proper `k`-subspaces cannot cover `V`. -/
theorem exists_notMem_biUnion_proper_submodules {k : Type u} [Field k] [Infinite k]
    {V : Type*} [AddCommGroup V] [Module k V]
    {ι : Type*} (s : Finset ι) (S : ι → Submodule k V) (hS : ∀ i ∈ s, S i ≠ ⊤) :
    ∃ v : V, ∀ i ∈ s, v ∉ S i :=
  Submodule.exists_notMem_of_finset_ne_top s hS

/-- Any two linearly independent vectors in `Fin (r + 1) → k` (`1 ≤ r`) are the images of the
first two standard basis vectors under a linear automorphism of `Fin (r + 1) → k`. -/
theorem exists_linearEquiv_of_linearIndependent_pair {k : Type u} [Field k] {r : ℕ}
    (hr : 1 ≤ r) {v₀ v₁ : Fin (r + 1) → k}
    (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ∉ Submodule.span k ({v₀} : Set (Fin (r + 1) → k))) :
    ∃ e : (Fin (r + 1) → k) ≃ₗ[k] (Fin (r + 1) → k),
      e (Pi.single 0 1) = v₀ ∧ e (Pi.single 1 1) = v₁ := by
  classical
  have hne : v₀ ≠ v₁ := fun h => hv₁ (h ▸ Submodule.subset_span (Set.mem_singleton v₀))
  let s : Set (Fin (r + 1) → k) := {v₀, v₁}
  have hli : LinearIndepOn k id s := by
    rw [linearIndepOn_iff']
    intro t g ht hsum x hx
    let c₀ : k := if v₀ ∈ t then g v₀ else 0
    let c₁ : k := if v₁ ∈ t then g v₁ else 0
    have hsum' : c₀ • v₀ + c₁ • v₁ = 0 := by
      have htsub : t ⊆ ({v₀, v₁} : Finset (Fin (r + 1) → k)) := fun y hy => by
        have := ht hy
        simpa [s] using this
      have h1 :
          ∑ y ∈ ({v₀, v₁} : Finset (Fin (r + 1) → k)), (if y ∈ t then g y else 0) • y =
            ∑ y ∈ t, g y • y := by
        rw [← Finset.sum_subset htsub]
        · refine Finset.sum_congr rfl fun y hy => by simp [hy]
        · intro y _ hyt; simp [hyt]
      rw [Finset.sum_pair hne] at h1
      exact h1.trans hsum
    have hc₁ : c₁ = 0 := by
      by_contra h1
      have hv1_eq : v₁ = (-c₁⁻¹ * c₀) • v₀ := by
        have h2 : c₁ • v₁ = (-c₀) • v₀ := by
          rw [neg_smul]
          exact eq_neg_of_add_eq_zero_right hsum'
        have h3 := congrArg (c₁⁻¹ • ·) h2
        rw [smul_smul, inv_mul_cancel₀ h1, one_smul, smul_smul, mul_neg, ← neg_mul] at h3
        exact h3
      exact hv₁ (hv1_eq ▸ Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_singleton v₀)))
    have hc₀ : c₀ = 0 := by
      rw [hc₁, zero_smul, add_zero] at hsum'
      exact (smul_eq_zero.mp hsum').resolve_right hv₀
    rcases ht hx with rfl | rfl
    · simpa [c₀, hx] using hc₀
    · simpa [c₁, hx] using hc₁
  let b := Module.Basis.extend hli
  have _ : Finite (hli.extend (Set.subset_univ s)) := Module.Finite.finite_basis b
  let _ : Fintype (hli.extend (Set.subset_univ s)) := Fintype.ofFinite _
  have hcard : Fintype.card (Fin (r + 1)) = Fintype.card (hli.extend (Set.subset_univ s)) := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_pi k] at h1
    simpa [Fintype.card_fin] using h1
  let σ₀ : Fin (r + 1) ≃ hli.extend (Set.subset_univ s) := Fintype.equivOfCardEq hcard
  let a₀ : hli.extend (Set.subset_univ s) :=
    ⟨v₀, hli.subset_extend (Set.subset_univ s) (Or.inl rfl)⟩
  let a₁ : hli.extend (Set.subset_univ s) :=
    ⟨v₁, hli.subset_extend (Set.subset_univ s) (Or.inr rfl)⟩
  have ha01 : a₀ ≠ a₁ := fun h => hne (congrArg Subtype.val h)
  have h01 : (0 : Fin (r + 1)) ≠ (1 : Fin (r + 1)) := by
    intro h
    have hv := congrArg Fin.val h
    have h1v : (1 : Fin (r + 1)).val = 1 := by
      change 1 % (r + 1) = 1
      exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_zero, h1v] at hv
    exact Nat.zero_ne_one hv
  let σ₁ : Fin (r + 1) ≃ hli.extend (Set.subset_univ s) :=
    σ₀.trans (Equiv.swap (σ₀ 0) a₀)
  have hσ₁_0 : σ₁ 0 = a₀ := by simp [σ₁]
  have hσ₁_1_ne : σ₁ 1 ≠ a₀ := fun h => h01 (σ₁.injective (hσ₁_0.trans h.symm))
  let σ : Fin (r + 1) ≃ hli.extend (Set.subset_univ s) :=
    σ₁.trans (Equiv.swap (σ₁ 1) a₁)
  have hσ_0 : σ 0 = a₀ := by
    change Equiv.swap (σ₁ 1) a₁ (σ₁ 0) = a₀
    rw [hσ₁_0, Equiv.swap_apply_of_ne_of_ne hσ₁_1_ne.symm ha01]
  have hσ_1 : σ 1 = a₁ := by simp [σ]
  let b' : Module.Basis (Fin (r + 1)) k (Fin (r + 1) → k) := b.reindex σ.symm
  let e : (Fin (r + 1) → k) ≃ₗ[k] (Fin (r + 1) → k) :=
    (Pi.basisFun k (Fin (r + 1))).equiv b' (Equiv.refl _)
  have hpi : ∀ j : Fin (r + 1), Pi.single j (1 : k) = Pi.basisFun k (Fin (r + 1)) j := fun j => by
    ext l
    simp [Pi.single_apply, Pi.basisFun_apply]
  refine ⟨e, ?_, ?_⟩
  · rw [hpi 0, Module.Basis.equiv_apply]
    simp only [b', Equiv.refl_apply, Module.Basis.reindex_apply, Equiv.symm_symm, hσ_0, b]
    exact Module.Basis.extend_apply_self hli a₀
  · rw [hpi 1, Module.Basis.equiv_apply]
    simp only [b', Equiv.refl_apply, Module.Basis.reindex_apply, Equiv.symm_symm, hσ_1, b]
    exact Module.Basis.extend_apply_self hli a₁

end LinearPositioning

/-! ### Section 2: Vanishing Submodules and Two-Chart Positioning -/

section TwoChartPositioning

private lemma mem_nonvanishingLocus_iff_exists_maximalIdeal {k : Type u} [Field k] {r : ℕ}
    {X : Scheme.{u}} [X.Over (Spec (.of k))] (Sf : GeneratingSectionFamily k r X) (x : X)
    (hx_top : x ∈ (⊤ : X.Opens))
    (φ : (Fin (r + 1) → k) →ₗ[k] Γ(Sf.lineBundle.obj, ⊤)) :
    ∃ g₀ : Sf.lineBundle.obj.presheaf.stalk x,
      Function.Bijective (fun a : X.presheaf.stalk x => a • g₀) ∧
      ∀ v : Fin (r + 1) → k,
        x ∉ Sf.lineBundle.obj.nonvanishingLocus (φ v) ↔
          ∃ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x),
            a • g₀ = Sf.lineBundle.obj.presheaf.germ ⊤ x hx_top (φ v) := by
  have hex : ∃ l : Fin (r + 1), x ∈ Sf.lineBundle.obj.nonvanishingLocus (Sf.sections l) := by
    have hcov : (⊤ : X.Opens) ≤
        ⨆ l : Fin (r + 1), Sf.lineBundle.obj.nonvanishingLocus (Sf.sections l) :=
      Sf.isGeneratingSectionFamily.ge
    have hx : x ∈ ⨆ l : Fin (r + 1), Sf.lineBundle.obj.nonvanishingLocus (Sf.sections l) :=
      hcov hx_top
    simpa [TopologicalSpace.Opens.mem_iSup] using hx
  let l₀ := hex.choose
  have hl₀ : x ∈ Sf.lineBundle.obj.nonvanishingLocus (Sf.sections l₀) := hex.choose_spec
  let g₀ : Sf.lineBundle.obj.presheaf.stalk x :=
    Sf.lineBundle.obj.presheaf.germ ⊤ x hx_top (Sf.sections l₀)
  have htop : Submodule.span (X.presheaf.stalk x) {g₀} = ⊤ :=
    (Scheme.Modules.mem_nonvanishingLocus_iff_of_mem hx_top).mp hl₀
  have hbij := Scheme.Modules.bijective_toSpanSingleton_of_span_eq_top Sf.lineBundle.obj x htop
  refine ⟨g₀, hbij, fun v => ?_⟩
  obtain ⟨a, ha⟩ := hbij.2 (Sf.lineBundle.obj.presheaf.germ ⊤ x hx_top (φ v))
  change a • g₀ = Sf.lineBundle.obj.presheaf.germ ⊤ x hx_top (φ v) at ha
  have hunit : x ∈ Sf.lineBundle.obj.nonvanishingLocus (φ v) ↔ IsUnit a := by
    rw [Scheme.Modules.mem_nonvanishingLocus_iff_of_mem hx_top, ← ha]
    constructor
    · intro hsp
      have hg0 : g₀ ∈ Submodule.span (X.presheaf.stalk x) {a • g₀} := hsp.symm ▸ trivial
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hg0
      rw [smul_smul] at hb
      have hba : b * a = 1 := hbij.1 (hb.trans (one_smul _ g₀).symm)
      exact isUnit_iff_exists_inv.mpr ⟨b, mul_comm b a ▸ hba⟩
    · rintro ⟨u, rfl⟩
      rw [eq_top_iff, ← htop, Submodule.span_singleton_le_iff_mem]
      have h1 : (↑u⁻¹ : X.presheaf.stalk x) •
          ((u : X.presheaf.stalk x) • g₀) = g₀ := by
        rw [smul_smul, Units.inv_mul, one_smul]
      have hmem := Submodule.smul_mem
        (Submodule.span (X.presheaf.stalk x) {(u : X.presheaf.stalk x) • g₀})
        (↑u⁻¹ : X.presheaf.stalk x) (Submodule.subset_span (Set.mem_singleton _))
      rwa [h1] at hmem
  rw [hunit, ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal]
  exact ⟨fun hm => ⟨a, hm, ha⟩,
    fun ⟨a', hm', ha'⟩ => (hbij.1 (ha'.trans ha.symm)) ▸ hm'⟩

/-- The proper `k`-subspace of `Fin (r + 1) → k` consisting of linear combinations of sections of
`Sf` that vanish at a point `x : X`. -/
@[expose]
def vanishingSubmodule {k : Type u} [Field k] {r : ℕ} {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (Sf : GeneratingSectionFamily k r X) (x : X) : Submodule k (Fin (r + 1) → k) where
  carrier := {v | x ∉ Sf.lineBundle.obj.nonvanishingLocus
    ((Sf.toLinearPair.linearMap : (Fin (r + 1) → k) →ₗ[k] Γ(Sf.lineBundle.obj, ⊤)) v)}
  zero_mem' := by
    let φ : (Fin (r + 1) → k) →ₗ[k] Γ(Sf.lineBundle.obj, ⊤) := Sf.toLinearPair.linearMap
    have hx_top : x ∈ (⊤ : X.Opens) := trivial
    obtain ⟨g₀, _, hmem_iff⟩ := mem_nonvanishingLocus_iff_exists_maximalIdeal Sf x hx_top φ
    change x ∉ Sf.lineBundle.obj.nonvanishingLocus (φ 0)
    rw [hmem_iff]
    exact ⟨0, Ideal.zero_mem _, by rw [zero_smul, map_zero, map_zero]⟩
  add_mem' {v₁ v₂} hv₁ hv₂ := by
    let φ : (Fin (r + 1) → k) →ₗ[k] Γ(Sf.lineBundle.obj, ⊤) := Sf.toLinearPair.linearMap
    have hx_top : x ∈ (⊤ : X.Opens) := trivial
    obtain ⟨g₀, _, hmem_iff⟩ := mem_nonvanishingLocus_iff_exists_maximalIdeal Sf x hx_top φ
    change x ∉ Sf.lineBundle.obj.nonvanishingLocus (φ v₁) at hv₁
    change x ∉ Sf.lineBundle.obj.nonvanishingLocus (φ v₂) at hv₂
    change x ∉ Sf.lineBundle.obj.nonvanishingLocus (φ (v₁ + v₂))
    rw [hmem_iff] at hv₁ hv₂ ⊢
    obtain ⟨a₁, ha₁, h1⟩ := hv₁
    obtain ⟨a₂, ha₂, h2⟩ := hv₂
    exact ⟨a₁ + a₂, Ideal.add_mem _ ha₁ ha₂, by
      rw [add_smul, h1, h2, map_add, map_add]⟩
  smul_mem' c {v} hv := by
    let φ : (Fin (r + 1) → k) →ₗ[k] Γ(Sf.lineBundle.obj, ⊤) := Sf.toLinearPair.linearMap
    have hx_top : x ∈ (⊤ : X.Opens) := trivial
    obtain ⟨g₀, _, hmem_iff⟩ := mem_nonvanishingLocus_iff_exists_maximalIdeal Sf x hx_top φ
    change x ∉ Sf.lineBundle.obj.nonvanishingLocus (φ v) at hv
    change x ∉ Sf.lineBundle.obj.nonvanishingLocus (φ (c • v))
    rw [hmem_iff] at hv ⊢
    obtain ⟨a, ha, h1⟩ := hv
    let c_st : X.presheaf.stalk x :=
      X.presheaf.germ ⊤ x hx_top ((X.baseRingToStructurePresheaf k).app (op ⊤) c)
    refine ⟨c_st * a, Ideal.mul_mem_left _ c_st ha, ?_⟩
    rw [mul_smul, h1, map_smul,
      Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
      Scheme.Modules.germ_smul]

@[simp]
lemma mem_vanishingSubmodule {k : Type u} [Field k] {r : ℕ} {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (Sf : GeneratingSectionFamily k r X) (x : X)
    (v : Fin (r + 1) → k) :
    v ∈ vanishingSubmodule Sf x ↔
      x ∉ Sf.lineBundle.obj.nonvanishingLocus (Sf.toLinearPair.linearMap v) := Iff.rfl

lemma vanishingSubmodule_ne_top {k : Type u} [Field k] {r : ℕ} {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (Sf : GeneratingSectionFamily k r X) (x : X) :
    vanishingSubmodule Sf x ≠ ⊤ := by
  have hx : x ∈ ⨆ l : Fin (r + 1), Sf.lineBundle.obj.nonvanishingLocus (Sf.sections l) :=
    Sf.isGeneratingSectionFamily.ge trivial
  obtain ⟨l, hl⟩ :
      ∃ l : Fin (r + 1), x ∈ Sf.lineBundle.obj.nonvanishingLocus (Sf.sections l) := by
    simpa [TopologicalSpace.Opens.mem_iSup] using hx
  intro htop
  have hmem : Pi.single l (1 : k) ∈ vanishingSubmodule Sf x := htop.symm ▸ trivial
  rw [mem_vanishingSubmodule, GeneratingSectionFamily.toLinearPair_linearMap_single] at hmem
  exact hmem hl

/-- The nonvanishing locus of the `j`-th coordinate section pulled back along
`i ≫ (projSpaceLinearAut k r e).hom` equals the nonvanishing locus of
`Sf.toLinearPair.linearMap (e (Pi.single j 1))`. -/
lemma pullback_projSpaceLinearAut_nonvanishingLocus {k : Type u} [Field k] {r : ℕ}
    {X : Scheme.{u}} [X.Over (Spec (.of k))] (i : X ⟶ projectiveSpace k r)
    [i.IsOver (Spec (.of k))] (e : (Fin (r + 1) → k) ≃ₗ[k] (Fin (r + 1) → k))
    (j : Fin (r + 1)) :
    let Sf := (projectiveSpaceUniversalFamily k r).pullback i
    let Sf' := (projectiveSpaceUniversalFamily k r).pullback
      (i ≫ (projSpaceLinearAut k r e).hom)
    Sf'.lineBundle.obj.nonvanishingLocus (Sf'.sections j) =
      Sf.lineBundle.obj.nonvanishingLocus (Sf.toLinearPair.linearMap (e (Pi.single j 1))) := by
  intro Sf Sf'
  let i' := i ≫ (projSpaceLinearAut k r e).hom
  have h1 : Sf'.lineBundle.obj.nonvanishingLocus (Sf'.sections j) =
      i' ⁻¹ᵁ projectiveSpaceBasicOpen k r j := by
    have hrec := InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (R := k) (n := r) i'
    have hpre := Sf'.lineBundle.toProjectiveSpace_preimage_basicOpen (R := k) Sf'.sections
      Sf'.isGeneratingSectionFamily j
    rw [hrec] at hpre
    exact hpre.symm
  have h2 : i' ⁻¹ᵁ projectiveSpaceBasicOpen k r j =
      i ⁻¹ᵁ (projectiveSpaceTwistingOne k r).obj.nonvanishingLocus
        (projSpaceLinearCoord k r e j) := by
    change (i ≫ (projSpaceLinearAut k r e).hom) ⁻¹ᵁ projectiveSpaceBasicOpen k r j = _
    rw [Scheme.Hom.comp_preimage, projSpaceLinearAut_preimage_basicOpen]
  have h3 : i ⁻¹ᵁ (projectiveSpaceTwistingOne k r).obj.nonvanishingLocus
        (projSpaceLinearCoord k r e j) =
      Sf.lineBundle.obj.nonvanishingLocus
        (i.pullbackSectionsLE (projectiveSpaceTwistingOne k r).obj ⊤ ⊤ i.preimage_top.ge
          (projSpaceLinearCoord k r e j)) := by
    change i ⁻¹ᵁ _ = ((Scheme.Modules.pullback i).obj
      (projectiveSpaceTwistingOne k r).obj).nonvanishingLocus _
    rw [Scheme.Modules.nonvanishingLocus_pullbackSectionsLE, top_inf_eq]
  have hsec :
      i.pullbackSectionsLE (projectiveSpaceTwistingOne k r).obj ⊤ ⊤ i.preimage_top.ge
        (projSpaceLinearCoord k r e j) =
      Sf.toLinearPair.linearMap (e (Pi.single j 1)) := by
    rw [projSpaceLinearCoord_eq_sum k r e j, map_sum]
    have hlin : Sf.toLinearPair.linearMap (e (Pi.single j 1)) =
        ∑ l : Fin (r + 1), (e (Pi.single j 1) l) • Sf.sections l := by
      have he : e (Pi.single j 1) =
          ∑ l : Fin (r + 1), (e (Pi.single j 1) l) • Pi.single l (1 : k) := by
        ext l; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [he, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, GeneratingSectionFamily.toLinearPair_linearMap_single]
      rfl
    rw [hlin]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
      map_smulₛₗ, Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul]
    congr 1
    have hbase := Scheme.Modules.app_baseRingToStructurePresheaf k i ⊤ (e (Pi.single j 1) l)
    rw [Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply]
    have hnat := ConcreteCategory.congr_hom
      ((X.baseRingToStructurePresheaf k).naturality (homOfLE i.preimage_top.ge).op)
      (e (Pi.single j 1) l)
    simp only [Functor.const_obj_map, CommRingCat.hom_comp, RingHom.comp_apply] at hnat
    exact (congrArg (X.presheaf.map (homOfLE i.preimage_top.ge).op).hom hbase).trans hnat.symm
  exact h1.trans (h2.trans (h3.trans (congrArg Sf.lineBundle.obj.nonvanishingLocus hsec)))

/-- **General two-chart projective covering**: over an infinite field `k` with `1 ≤ r`, let
`i : X ⟶ ℙʳ_k` be a `k`-morphism from a scheme `X` with finitely many irreducible components
such that every global section of `i^* 𝒪(1)` avoiding the generic points of all irreducible
components has finite vanishing locus. Then for any finite subset `Z ⊆ X`, there exists a
`k`-linear automorphism `e` of `Fin (r + 1) → k` such that for
`i' = i ≫ (projSpaceLinearAut k r e).hom`, the first two standard open charts `U₀, U₁` cover `X`
(`U₀ ⊔ U₁ = ⊤`) and `Z ⊆ U₀`. -/
theorem exists_two_chart_cover
    (k : Type u) [Field k] [Infinite k]
    {r : ℕ} (hr : 1 ≤ r)
    {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (i : X ⟶ projectiveSpace k r) [i.IsOver (Spec (.of k))]
    (Z : Set X) (hZ : Z.Finite)
    (hirred : (irreducibleComponents X).Finite)
    (hcompl :
      let Sf := (projectiveSpaceUniversalFamily k r).pullback i
      ∀ s : Γ(Sf.lineBundle.obj, ⊤),
        (∀ C (hC : C ∈ irreducibleComponents X),
          hC.1.genericPoint ∈ Sf.lineBundle.obj.nonvanishingLocus s) →
        ((Sf.lineBundle.obj.nonvanishingLocus s : Set X)ᶜ).Finite) :
    ∃ e : (Fin (r + 1) → k) ≃ₗ[k] (Fin (r + 1) → k),
      let i' := i ≫ (projSpaceLinearAut k r e).hom
      let Sf' := (projectiveSpaceUniversalFamily k r).pullback i'
      let U₀ := Sf'.lineBundle.obj.nonvanishingLocus (Sf'.sections 0)
      let U₁ := Sf'.lineBundle.obj.nonvanishingLocus (Sf'.sections 1)
      U₀ ⊔ U₁ = ⊤ ∧ Z ⊆ (U₀ : Set X) := by
  classical
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    let Sf := (projectiveSpaceUniversalFamily k r).pullback i
    let genPts : Set X :=
      (fun C : irreducibleComponents X => C.2.1.genericPoint) '' Set.univ
    have hgen_fin : genPts.Finite := by
      have _ : Finite (irreducibleComponents X) := hirred.to_subtype
      exact Set.finite_univ.image _
    let bad₀ : Set X := Z ∪ genPts
    have hbad₀_fin : bad₀.Finite := hZ.union hgen_fin
    obtain ⟨v₀, hv₀_avoid⟩ := exists_notMem_biUnion_proper_submodules
      hbad₀_fin.toFinset (fun x => vanishingSubmodule Sf x)
      (fun x _ => vanishingSubmodule_ne_top Sf x)
    have hv₀_Z : ∀ x ∈ Z,
        x ∈ Sf.lineBundle.obj.nonvanishingLocus (Sf.toLinearPair.linearMap v₀) := fun x hx => by
      have h1 := hv₀_avoid x (hbad₀_fin.mem_toFinset.mpr (Or.inl hx))
      rw [mem_vanishingSubmodule] at h1
      exact not_not.mp h1
    have hv₀_gen : ∀ C (hC : C ∈ irreducibleComponents X),
        hC.1.genericPoint ∈
          (Sf.lineBundle.obj.nonvanishingLocus (Sf.toLinearPair.linearMap v₀) : Set X) := by
      intro C hC
      have hmem : hC.1.genericPoint ∈ bad₀ := Or.inr ⟨⟨C, hC⟩, trivial, rfl⟩
      have h1 := hv₀_avoid hC.1.genericPoint (hbad₀_fin.mem_toFinset.mpr hmem)
      rw [mem_vanishingSubmodule] at h1
      exact not_not.mp h1
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      have hmem_irred := irreducibleComponent_mem_irreducibleComponents x₀
      have h1 := hv₀_gen (irreducibleComponent x₀) hmem_irred
      rw [h0, map_zero] at h1
      change hmem_irred.1.genericPoint ∈
        (Sf.lineBundle.obj.nonvanishingLocus (0 : Γ(Sf.lineBundle.obj, ⊤)) : Set X) at h1
      have hzero : Sf.lineBundle.obj.nonvanishingLocus (0 : Γ(Sf.lineBundle.obj, ⊤)) = ⊥ := by
        apply le_antisymm _ bot_le
        intro y hy
        exfalso
        have htop : Submodule.span (X.presheaf.stalk y)
            {(0 : Sf.lineBundle.obj.presheaf.stalk y)} = ⊤ := by
          have hmem := (Scheme.Modules.mem_nonvanishingLocus_iff_of_mem trivial).mp hy
          rwa [map_zero] at hmem
        rw [Submodule.span_singleton_eq_bot.mpr rfl] at htop
        have hsub : Subsingleton (Sf.lineBundle.obj.presheaf.stalk y) := by
          refine ⟨fun a b => ?_⟩
          have ha : a ∈ (⊥ : Submodule (X.presheaf.stalk y) _) := htop.symm ▸ Submodule.mem_top
          have hb : b ∈ (⊥ : Submodule (X.presheaf.stalk y) _) := htop.symm ▸ Submodule.mem_top
          simp only [Submodule.mem_bot] at ha hb
          exact ha.trans hb.symm
        exact vanishingSubmodule_ne_top Sf y (by
          ext v; simp only [mem_vanishingSubmodule, Submodule.mem_top, iff_true]
          intro hy'
          have htop' := (Scheme.Modules.mem_nonvanishingLocus_iff_of_mem trivial).mp hy'
          have hbij := Scheme.Modules.bijective_toSpanSingleton_of_span_eq_top
            Sf.lineBundle.obj y htop'
          have h10 : (1 : X.presheaf.stalk y) = 0 := hbij.1 (Subsingleton.elim _ _)
          exact zero_ne_one h10.symm)
      rw [hzero] at h1
      exact h1
    have hZ₀_fin :
        ((Sf.lineBundle.obj.nonvanishingLocus (Sf.toLinearPair.linearMap v₀) : Set X)ᶜ).Finite :=
      hcompl (Sf.toLinearPair.linearMap v₀) hv₀_gen
    let S_idx : Finset (Option X) := insert none (hZ₀_fin.toFinset.image some)
    let S_fn : Option X → Submodule k (Fin (r + 1) → k) := fun o =>
      match o with
      | none => Submodule.span k ({v₀} : Set (Fin (r + 1) → k))
      | some x => vanishingSubmodule Sf x
    have hS_ne : ∀ o ∈ S_idx, S_fn o ≠ ⊤ := fun o _ => by
      cases o with
      | none =>
        intro htop
        have hdim : Module.finrank k (Fin (r + 1) → k) ≤ 1 := by
          rw [← finrank_top (R := k) (M := Fin (r + 1) → k), ← htop]
          exact finrank_span_singleton hv₀_ne |>.le
        rw [Module.finrank_pi k, Fintype.card_fin] at hdim
        omega
      | some x => exact vanishingSubmodule_ne_top Sf x
    obtain ⟨v₁, hv₁_avoid⟩ := exists_notMem_biUnion_proper_submodules S_idx S_fn hS_ne
    have hv₁_indep : v₁ ∉ Submodule.span k ({v₀} : Set (Fin (r + 1) → k)) :=
      hv₁_avoid none (Finset.mem_insert_self none _)
    obtain ⟨e, he₀, he₁⟩ :=
      exists_linearEquiv_of_linearIndependent_pair hr hv₀_ne hv₁_indep
    refine ⟨e, ?_, ?_⟩
    · have hU₀ := pullback_projSpaceLinearAut_nonvanishingLocus i e 0
      have hU₁ := pullback_projSpaceLinearAut_nonvanishingLocus i e 1
      dsimp only at hU₀ hU₁ ⊢
      rw [he₀] at hU₀
      rw [he₁] at hU₁
      apply le_antisymm le_top
      intro x _
      rw [hU₀, hU₁]
      by_cases hx : x ∈ Sf.lineBundle.obj.nonvanishingLocus (Sf.toLinearPair.linearMap v₀)
      · exact Or.inl hx
      · refine Or.inr ?_
        have hx_idx : some x ∈ S_idx :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (hZ₀_fin.mem_toFinset.mpr hx))
        have hnot := hv₁_avoid (some x) hx_idx
        rw [mem_vanishingSubmodule] at hnot
        exact not_not.mp hnot
    · have hU₀ := pullback_projSpaceLinearAut_nonvanishingLocus i e 0
      dsimp only at hU₀
      rw [he₀] at hU₀
      intro x hx
      rw [SetLike.mem_coe, hU₀]
      exact hv₀_Z x hx
  · have _ : IsEmpty X := not_nonempty_iff.mp hne
    refine ⟨LinearEquiv.refl k (Fin (r + 1) → k), ?_, ?_⟩
    · ext x
      exact (IsEmpty.false x).elim
    · intro x _
      exact (IsEmpty.false x).elim

/-- **Two-chart projective positioning of a nodal curve**: over an infinite field `k`, after a
linear automorphism of `ℙʳ_k` (`1 ≤ r`), the first two standard affine charts `U₀, U₁` cover `X`
(`U₀ ⊔ U₁ = ⊤`), with `U₀` containing the entire singular locus of `X`, while preserving
non-degeneracy and unobstructedness. -/
theorem exists_two_chart_projective_embedding
    (k : Type u) [Field k] [Infinite k]
    {r : ℕ} (hr : 1 ≤ r) {d : ℤ}
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [PrestableFamily (X ↘ Spec (.of k))]
    {i : X ⟶ projectiveSpace k r}
    (hnd : IsNonDegenerateProjectiveEmbedding k r d i)
    (hunob : IsUnobstructedInProjectiveSpace k r i) :
    ∃ e : (Fin (r + 1) → k) ≃ₗ[k] (Fin (r + 1) → k),
      let i' := i ≫ (projSpaceLinearAut k r e).hom
      let Sf' := (projectiveSpaceUniversalFamily k r).pullback i'
      let U₀ := Sf'.lineBundle.obj.nonvanishingLocus (Sf'.sections 0)
      let U₁ := Sf'.lineBundle.obj.nonvanishingLocus (Sf'.sections 1)
      IsNonDegenerateProjectiveEmbedding k r d i' ∧
      IsUnobstructedInProjectiveSpace k r i' ∧
      U₀ ⊔ U₁ = ⊤ ∧
      ((X.singularLocus k).support : Set X) ⊆ (U₀ : Set X) ∧
      IsAffineOpen U₀ ∧ IsAffineOpen U₁ := by
  have _ : IsClosedImmersion i := (isNonDegenerateProjectiveEmbedding_iff k r d i).mp hnd |>.1
  have _ : i.IsOver (Spec (.of k)) :=
    (isNonDegenerateProjectiveEmbedding_iff k r d i).mp hnd |>.2.1
  have _ : IsNoetherian X :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of k))
  obtain ⟨e, hcov, hsing⟩ := exists_two_chart_cover k hr i
    ((X.singularLocus k).support : Set X) (finite_support_singularLocus k X)
    NoetherianSpace.finite_irreducibleComponents
    (fun s hs => finite_compl_nonvanishingLocus_of_avoids_genericPoints k _ s hs)
  refine ⟨e, isNonDegenerateProjectiveEmbedding_comp_projSpaceLinearAut k r hnd e,
    isUnobstructedInProjectiveSpace_comp_projSpaceLinearAut k r hunob e, hcov, hsing, ?_, ?_⟩
  · let i' := i ≫ (projSpaceLinearAut k r e).hom
    let Sf' := (projectiveSpaceUniversalFamily k r).pullback i'
    have hrec := InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (R := k) (n := r) i'
    have hpre := Sf'.lineBundle.toProjectiveSpace_preimage_basicOpen (R := k) Sf'.sections
      Sf'.isGeneratingSectionFamily 0
    rw [hrec] at hpre
    rw [← hpre]
    have _ : IsClosedImmersion i' := inferInstance
    exact (isAffineOpen_projectiveSpaceBasicOpen k r 0).preimage i'
  · let i' := i ≫ (projSpaceLinearAut k r e).hom
    let Sf' := (projectiveSpaceUniversalFamily k r).pullback i'
    have hrec := InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (R := k) (n := r) i'
    have hpre := Sf'.lineBundle.toProjectiveSpace_preimage_basicOpen (R := k) Sf'.sections
      Sf'.isGeneratingSectionFamily 1
    rw [hrec] at hpre
    rw [← hpre]
    have _ : IsClosedImmersion i' := inferInstance
    exact (isAffineOpen_projectiveSpaceBasicOpen k r 1).preimage i'

end TwoChartPositioning

/-! ### Section 3: Chart Surjectivity, Overlap Gluing, and LCI Ideals -/

section AffineChartsAndLCI

/-- On every standard chart `U_j = X_{s_j}` of a closed immersion `i : X ↪ ℙʳ_k`, the chart
open `U_j` is affine and `projectiveSpaceChartHom` is surjective. -/
theorem surjective_projectiveSpaceChartHom_of_isClosedImmersion
    {k : Type u} [Field k] {r : ℕ} {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (i : X ⟶ projectiveSpace k r) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
    (j : Fin (r + 1)) :
    let Sf := (projectiveSpaceUniversalFamily k r).pullback i
    IsAffineOpen (Sf.lineBundle.obj.nonvanishingLocus (Sf.sections j)) ∧
      Function.Surjective
        (InvertibleSheaf.projectiveSpaceChartHom k Sf.lineBundle Sf.sections j) := by
  intro Sf
  let L := Sf.lineBundle
  let s := Sf.sections
  let hs := Sf.isGeneratingSectionFamily
  have hrec := InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (R := k) (n := r) i
  have hpre : i ⁻¹ᵁ projectiveSpaceBasicOpen k r j = L.obj.nonvanishingLocus (s j) := by
    have h := L.toProjectiveSpace_preimage_basicOpen (R := k) s hs j
    rwa [hrec] at h
  have haff : IsAffineOpen (L.obj.nonvanishingLocus (s j)) :=
    hpre ▸ (isAffineOpen_projectiveSpaceBasicOpen k r j).preimage i
  refine ⟨haff, ?_⟩
  have hres := L.resLE_toProjectiveSpace_comp_chartIsoSpec (R := k) s hs j
  have _ : IsIso (L.obj.nonvanishingLocus (s j)).toSpecΓ := by
    rw [← haff.isoSpec_hom]; infer_instance
  have hcl_res : IsClosedImmersion ((L.toProjectiveSpace k s hs).resLE
      (projectiveSpaceBasicOpen k r j) (L.obj.nonvanishingLocus (s j))
      (L.toProjectiveSpace_preimage_basicOpen s hs j).ge) := by
    have h_eq : (L.toProjectiveSpace k s hs).resLE (projectiveSpaceBasicOpen k r j)
        (L.obj.nonvanishingLocus (s j))
        (L.toProjectiveSpace_preimage_basicOpen s hs j).ge =
        (X.isoOfEq hpre.symm).hom ≫
          (i ∣_ projectiveSpaceBasicOpen k r j) := by
      rw [← cancel_mono (projectiveSpaceBasicOpen k r j).ι, Scheme.Hom.resLE_comp_ι, hrec,
        Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.isoOfEq_hom_ι]
    rw [h_eq]
    infer_instance
  have hcl_spec : IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (InvertibleSheaf.projectiveSpaceChartHom k L s j))) := by
    have heq : Spec.map (CommRingCat.ofHom (InvertibleSheaf.projectiveSpaceChartHom k L s j)) =
        inv (L.obj.nonvanishingLocus (s j)).toSpecΓ ≫
          (L.toProjectiveSpace k s hs).resLE (projectiveSpaceBasicOpen k r j)
            (L.obj.nonvanishingLocus (s j))
            (L.toProjectiveSpace_preimage_basicOpen s hs j).ge ≫
          (projectiveSpaceChartIsoSpec k r j).hom := by
      rw [hres, IsIso.inv_hom_id_assoc]
    rw [heq]
    infer_instance
  have hsurj := (IsClosedImmersion.isAffine_surjective_of_isAffine
    (Spec.map (CommRingCat.ofHom (InvertibleSheaf.projectiveSpaceChartHom k L s j)))).2
  intro y
  have hnat := Scheme.ΓSpecIso_naturality
    (CommRingCat.ofHom (InvertibleSheaf.projectiveSpaceChartHom k L s j))
  obtain ⟨x, hx⟩ := hsurj
    ((Scheme.ΓSpecIso (.of Γ(X, L.obj.nonvanishingLocus (s j)))).inv y)
  refine ⟨(Scheme.ΓSpecIso (.of (MvPolynomial (Fin r) k))).hom x, ?_⟩
  have hx' := congrArg (Scheme.ΓSpecIso (.of Γ(X, L.obj.nonvanishingLocus (s j)))).hom hx
  rw [Iso.inv_hom_id_apply] at hx'
  have h1 := ConcreteCategory.congr_hom hnat x
  simpa using h1.symm.trans hx'

/-- Exact chart overlap identification: on `U₀ ⊓ U₁`, the localized chart homomorphisms from
`Localization.Away (X 0)` agree via `projChartOverlapEquiv k r`, and the two chart kernels glue
on the nose. -/
theorem twoChartOverlap_ker_eq
    {k : Type u} [Field k] {r : ℕ} [NeZero r] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (i : X ⟶ projectiveSpace k r) [IsClosedImmersion i] [i.IsOver (Spec (.of k))] :
    let Sf := (projectiveSpaceUniversalFamily k r).pullback i
    let U₀ := Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 0)
    let U₁ := Sf.lineBundle.obj.nonvanishingLocus (Sf.sections 1)
    let π₀ := InvertibleSheaf.projectiveSpaceChartHom k Sf.lineBundle Sf.sections 0
    let π₁ := InvertibleSheaf.projectiveSpaceChartHom k Sf.lineBundle Sf.sections 1
    let loc := algebraMap (MvPolynomial (Fin r) k)
      (Localization.Away (MvPolynomial.X (0 : Fin r) : MvPolynomial (Fin r) k))
    X.basicOpen (π₀ (MvPolynomial.X 0)) = U₀ ⊓ U₁ ∧
    X.basicOpen (π₁ (MvPolynomial.X 0)) = U₀ ⊓ U₁ ∧
    ((RingHom.ker π₀).map loc).map (projChartOverlapEquiv k r).toRingHom =
      (RingHom.ker π₁).map loc := by
  intro Sf U₀ U₁ π₀ π₁ loc
  let L := Sf.lineBundle
  let s := Sf.sections
  have h1val : (1 : Fin (r + 1)).val = 1 := by
    have hrpos : 1 < r + 1 := by have := NeZero.pos r; omega
    exact Nat.mod_eq_of_lt hrpos
  have h0_succ : (0 : Fin (r + 1)).succAbove (0 : Fin r) = 1 := by
    ext; simp [Fin.succAbove]
  have h1_succ : (1 : Fin (r + 1)).succAbove (0 : Fin r) = 0 := by
    ext
    have hlt : (0 : Fin r).castSucc < (1 : Fin (r + 1)) := by
      change 0 < (1 : Fin (r + 1)).val
      rw [h1val]
      omega
    simp [Fin.succAbove_of_castSucc_lt _ _ hlt]
  have hsucc_eq : ∀ j : Fin r, j ≠ 0 →
      (1 : Fin (r + 1)).succAbove j = (0 : Fin (r + 1)).succAbove j := fun j hj => by
    have hle : (1 : Fin (r + 1)) ≤ j.castSucc := by
      change (1 : Fin (r + 1)).val ≤ j.val
      rw [h1val]
      have : j.val ≠ 0 := fun h => hj (Fin.ext h)
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.succAbove_zero]
  have hπ₀_X0 : π₀ (MvPolynomial.X 0) = L.sectionRatio (s 0) (s 1) le_rfl := by
    rw [InvertibleSheaf.projectiveSpaceChartHom_X, h0_succ]
  have hπ₁_X0 : π₁ (MvPolynomial.X 0) = L.sectionRatio (s 1) (s 0) le_rfl := by
    rw [InvertibleSheaf.projectiveSpaceChartHom_X, h1_succ]
  have hbo₀ : X.basicOpen (π₀ (MvPolynomial.X 0)) = U₀ ⊓ U₁ := by
    rw [hπ₀_X0, InvertibleSheaf.basicOpen_sectionRatio]
  have hbo₁ : X.basicOpen (π₁ (MvPolynomial.X 0)) = U₀ ⊓ U₁ := by
    rw [hπ₁_X0, InvertibleSheaf.basicOpen_sectionRatio, inf_comm]
  refine ⟨hbo₀, hbo₁, ?_⟩
  have haff₀ : IsAffineOpen U₀ :=
    (surjective_projectiveSpaceChartHom_of_isClosedImmersion i 0).1
  have haff₁ : IsAffineOpen U₁ :=
    (surjective_projectiveSpaceChartHom_of_isClosedImmersion i 1).1
  let res₀ : Γ(X, U₀) →+* Γ(X, U₀ ⊓ U₁) :=
    (X.presheaf.map (homOfLE inf_le_left).op).hom
  let res₁ : Γ(X, U₁) →+* Γ(X, U₀ ⊓ U₁) :=
    (X.presheaf.map (homOfLE inf_le_right).op).hom
  have hloc₀ : @IsLocalization.Away Γ(X, U₀) _ (π₀ (MvPolynomial.X 0))
      Γ(X, U₀ ⊓ U₁) _ res₀.toAlgebra := by
    let _ : Algebra Γ(X, U₀) Γ(X, X.basicOpen (π₀ (MvPolynomial.X 0))) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le _)).op).hom.toAlgebra
    let _ : Algebra Γ(X, U₀) Γ(X, U₀ ⊓ U₁) := res₀.toAlgebra
    have _ : IsLocalization.Away (π₀ (MvPolynomial.X 0))
        Γ(X, X.basicOpen (π₀ (MvPolynomial.X 0))) :=
      haff₀.isLocalization_basicOpen (π₀ (MvPolynomial.X 0))
    let eIso := X.presheaf.mapIso (eqToIso hbo₀.symm).op
    let eAlg :
        Γ(X, X.basicOpen (π₀ (MvPolynomial.X 0))) ≃ₐ[Γ(X, U₀)] Γ(X, U₀ ⊓ U₁) :=
      { eIso.commRingCatIsoToRingEquiv with
        commutes' := fun a => by
          change (X.presheaf.map (homOfLE (X.basicOpen_le _)).op ≫
            X.presheaf.map (eqToHom hbo₀.symm).op) a = res₀ a
          rw [← CategoryTheory.Functor.map_comp]
          rfl }
    exact IsLocalization.isLocalization_of_algEquiv
      (Submonoid.powers (π₀ (MvPolynomial.X 0))) eAlg
  have hloc₁ : @IsLocalization.Away Γ(X, U₁) _ (π₁ (MvPolynomial.X 0))
      Γ(X, U₀ ⊓ U₁) _ res₁.toAlgebra := by
    let _ : Algebra Γ(X, U₁) Γ(X, X.basicOpen (π₁ (MvPolynomial.X 0))) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le _)).op).hom.toAlgebra
    let _ : Algebra Γ(X, U₁) Γ(X, U₀ ⊓ U₁) := res₁.toAlgebra
    have _ : IsLocalization.Away (π₁ (MvPolynomial.X 0))
        Γ(X, X.basicOpen (π₁ (MvPolynomial.X 0))) :=
      haff₁.isLocalization_basicOpen (π₁ (MvPolynomial.X 0))
    let eIso := X.presheaf.mapIso (eqToIso hbo₁.symm).op
    let eAlg :
        Γ(X, X.basicOpen (π₁ (MvPolynomial.X 0))) ≃ₐ[Γ(X, U₁)] Γ(X, U₀ ⊓ U₁) :=
      { eIso.commRingCatIsoToRingEquiv with
        commutes' := fun a => by
          change (X.presheaf.map (homOfLE (X.basicOpen_le _)).op ≫
            X.presheaf.map (eqToHom hbo₁.symm).op) a = res₁ a
          rw [← CategoryTheory.Functor.map_comp]
          rfl }
    exact IsLocalization.isLocalization_of_algEquiv
      (Submonoid.powers (π₁ (MvPolynomial.X 0))) eAlg
  have hunit₀ : IsUnit ((res₀.comp π₀) (MvPolynomial.X 0)) := by
    let _ : Algebra Γ(X, U₀) Γ(X, U₀ ⊓ U₁) := res₀.toAlgebra
    exact IsLocalization.Away.algebraMap_isUnit
      (S := Γ(X, U₀ ⊓ U₁)) (π₀ (MvPolynomial.X 0))
  have hunit₁ : IsUnit ((res₁.comp π₁) (MvPolynomial.X 0)) := by
    let _ : Algebra Γ(X, U₁) Γ(X, U₀ ⊓ U₁) := res₁.toAlgebra
    exact IsLocalization.Away.algebraMap_isUnit
      (S := Γ(X, U₀ ⊓ U₁)) (π₁ (MvPolynomial.X 0))
  let x₀ : MvPolynomial (Fin r) k := MvPolynomial.X 0
  let π₀_loc : Localization.Away x₀ →+* Γ(X, U₀ ⊓ U₁) :=
    IsLocalization.Away.lift x₀ hunit₀
  let π₁_loc : Localization.Away x₀ →+* Γ(X, U₀ ⊓ U₁) :=
    IsLocalization.Away.lift x₀ hunit₁
  have hres₀_X0 : res₀ (π₀ (MvPolynomial.X 0)) = L.sectionRatio (s 0) (s 1) inf_le_left := by
    rw [hπ₀_X0]
    exact InvertibleSheaf.sectionRatio_res L (s 0) (s 1) le_rfl (homOfLE inf_le_left)
  have hres₁_X0 :
      res₁ (π₁ (MvPolynomial.X 0)) = L.sectionRatio (s 1) (s 0) inf_le_right := by
    rw [hπ₁_X0]
    exact InvertibleSheaf.sectionRatio_res L (s 1) (s 0) le_rfl (homOfLE inf_le_right)
  have hprod_one : res₀ (π₀ (MvPolynomial.X 0)) * res₁ (π₁ (MvPolynomial.X 0)) = 1 := by
    rw [hres₀_X0, hres₁_X0]
    exact (InvertibleSheaf.overlapRatioUnit L (s 0) (s 1) inf_le_left inf_le_right).inv_mul
  have hπ₀_inv : π₀_loc (IsLocalization.Away.invSelf x₀) =
      res₁ (π₁ (MvPolynomial.X 0)) := by
    have hm : π₀_loc (loc x₀) * π₀_loc (IsLocalization.Away.invSelf x₀) = 1 := by
      rw [← map_mul, IsLocalization.Away.mul_invSelf x₀, map_one]
    have hlocX : π₀_loc (loc x₀) = res₀ (π₀ x₀) :=
      IsLocalization.Away.lift_eq x₀ hunit₀ x₀
    rw [hlocX] at hm
    have h1 := congrArg (res₁ (π₁ x₀) * ·) hm
    rw [← mul_assoc, mul_comm (res₁ _), hprod_one, one_mul, mul_one] at h1
    exact h1
  have hcomp_loc : π₀_loc.comp (projChartOverlapEquiv k r).toRingHom = π₁_loc := by
    apply IsLocalization.ringHom_ext (Submonoid.powers x₀)
    apply MvPolynomial.ringHom_ext
    · intro c
      change π₀_loc (projChartOverlapEquiv k r (loc (MvPolynomial.C c))) =
        π₁_loc (loc (MvPolynomial.C c))
      rw [projChartOverlapEquiv_algebraMap, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
        IsScalarTower.algebraMap_apply k (MvPolynomial (Fin r) k), MvPolynomial.algebraMap_eq]
      change π₀_loc (loc (MvPolynomial.C c)) = π₁_loc (loc (MvPolynomial.C c))
      rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq,
        RingHom.comp_apply, RingHom.comp_apply,
        InvertibleSheaf.projectiveSpaceChartHom_C, InvertibleSheaf.projectiveSpaceChartHom_C]
      have hn₀ := ConcreteCategory.congr_hom
        ((X.baseRingToStructurePresheaf k).naturality
          (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op) c
      have hn₁ := ConcreteCategory.congr_hom
        ((X.baseRingToStructurePresheaf k).naturality
          (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op) c
      simp only [Functor.const_obj_map, CommRingCat.hom_comp, RingHom.comp_apply] at hn₀ hn₁
      exact hn₀.symm.trans hn₁
    · intro j
      change π₀_loc (projChartOverlapEquiv k r (loc (MvPolynomial.X j))) =
        π₁_loc (loc (MvPolynomial.X j))
      rw [projChartOverlapEquiv_algebraMap]
      have hR : π₁_loc (loc (MvPolynomial.X j)) = res₁ (π₁ (MvPolynomial.X j)) :=
        IsLocalization.Away.lift_eq x₀ hunit₁ (MvPolynomial.X j)
      rw [hR]
      by_cases hj : j = 0
      · subst hj
        rw [projChartOverlapBaseHom_X_zero, hπ₀_inv]
      · rw [projChartOverlapBaseHom_X_ne_zero k r hj, map_mul, hπ₀_inv, hres₁_X0]
        have hLX : π₀_loc (loc (MvPolynomial.X j)) = res₀ (π₀ (MvPolynomial.X j)) :=
          IsLocalization.Away.lift_eq x₀ hunit₀ (MvPolynomial.X j)
        rw [hLX, InvertibleSheaf.projectiveSpaceChartHom_X,
          InvertibleSheaf.projectiveSpaceChartHom_X, hsucc_eq j hj,
          InvertibleSheaf.sectionRatio_res L (s 0) _ le_rfl (homOfLE inf_le_left),
          InvertibleSheaf.sectionRatio_res L (s 1) _ le_rfl (homOfLE inf_le_right)]
        exact (InvertibleSheaf.eq_sectionRatio_of_smul_eq L (s 1)
          (s ((0 : Fin (r + 1)).succAbove j)) inf_le_right (by
            rw [mul_smul, InvertibleSheaf.sectionRatio_smul,
              InvertibleSheaf.sectionRatio_smul]))
  have hker_eq : ∀ (U : X.Opens) (res : Γ(X, U) →+* Γ(X, U₀ ⊓ U₁))
      (π : MvPolynomial (Fin r) k →+* Γ(X, U))
      (hloc : @IsLocalization.Away Γ(X, U) _ (π x₀)
        Γ(X, U₀ ⊓ U₁) _ res.toAlgebra)
      (hu : IsUnit ((res.comp π) x₀)),
      RingHom.ker (IsLocalization.Away.lift x₀ hu) =
        (RingHom.ker π).map loc := fun U res π hloc hu => by
    let _ : Algebra Γ(X, U) Γ(X, U₀ ⊓ U₁) := res.toAlgebra
    have _ : IsLocalization.Away (π x₀) Γ(X, U₀ ⊓ U₁) := hloc
    apply le_antisymm
    · intro z hz
      rw [RingHom.mem_ker] at hz
      obtain ⟨⟨p, ⟨_, m, rfl⟩⟩, hz_eq⟩ := IsLocalization.surj (Submonoid.powers x₀) z
      dsimp only at hz_eq
      have hp0 : res (π p) = 0 := by
        have h1 := congrArg (IsLocalization.Away.lift x₀ hu) hz_eq
        rw [map_mul, hz, zero_mul, IsLocalization.Away.lift_eq, RingHom.comp_apply] at h1
        exact h1.symm
      obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
        (IsLocalization.map_eq_zero_iff (Submonoid.powers (π x₀))
          Γ(X, U₀ ⊓ U₁) (π p)).mp hp0
      have hker_p : x₀ ^ n * p ∈ RingHom.ker π := by
        rw [RingHom.mem_ker, map_mul, map_pow]
        exact hn
      have hz_form : z = loc (x₀ ^ n * p) * IsLocalization.Away.invSelf x₀ ^ (n + m) := by
        have h1 := congrArg (· * IsLocalization.Away.invSelf x₀ ^ m) hz_eq
        rw [mul_assoc, map_pow, ← mul_pow, IsLocalization.Away.mul_invSelf x₀,
          one_pow, mul_one] at h1
        rw [h1, map_mul, map_pow, pow_add, ← mul_assoc, mul_comm (loc _ ^ n), mul_assoc,
          mul_assoc, ← mul_assoc (loc _ ^ n), ← mul_pow, IsLocalization.Away.mul_invSelf x₀,
          one_pow, one_mul]
      rw [hz_form]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem loc hker_p)
    · rw [Ideal.map_le_iff_le_comap]
      intro p hp
      change IsLocalization.Away.lift x₀ hu (loc p) = 0
      rw [IsLocalization.Away.lift_eq, RingHom.comp_apply, RingHom.mem_ker.mp hp, map_zero]
  have hker₀ : RingHom.ker π₀_loc = (RingHom.ker π₀).map loc :=
    hker_eq U₀ res₀ π₀ hloc₀ hunit₀
  have hker₁ : RingHom.ker π₁_loc = (RingHom.ker π₁).map loc :=
    hker_eq U₁ res₁ π₁ hloc₁ hunit₁
  rw [← hker₀, ← hker₁]
  ext z
  constructor
  · intro hz
    rw [Ideal.mem_map_iff_of_surjective (projChartOverlapEquiv k r).toRingEquiv.toRingHom
      (projChartOverlapEquiv k r).surjective] at hz
    obtain ⟨w, hw, hwz⟩ := hz
    have hinv : projChartOverlapEquiv k r z = w := by
      rw [← hwz]
      exact projChartOverlapEquiv_apply_apply k r w
    rw [RingHom.mem_ker, ← hcomp_loc, RingHom.comp_apply]
    change π₀_loc (projChartOverlapEquiv k r z) = 0
    rw [hinv]
    exact hw
  · intro hz
    rw [RingHom.mem_ker, ← hcomp_loc, RingHom.comp_apply] at hz
    have hmem : projChartOverlapEquiv k r z ∈ RingHom.ker π₀_loc := hz
    have hinv : projChartOverlapEquiv k r (projChartOverlapEquiv k r z) = z :=
      projChartOverlapEquiv_apply_apply k r z
    exact hinv ▸ Ideal.mem_map_of_mem (projChartOverlapEquiv k r).toRingHom hmem

/-- Every standard chart ideal `ker π_j` of a prestable curve `i : X ↪ ℙʳ_k` (`2 ≤ r`,
`k = k̄`) satisfies the syntomic and unramified singular-locus hypotheses of `LocalNodeLift`,
and is therefore a locally regular (LCI) ideal. -/
theorem nodal_chart_hypotheses_and_lci
    {k : Type u} [Field k] [IsAlgClosed k] {r : ℕ} (hr : 2 ≤ r)
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [PrestableFamily (X ↘ Spec (.of k))]
    (i : X ⟶ projectiveSpace k r) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
    (j : Fin (r + 1)) :
    let Sf := (projectiveSpaceUniversalFamily k r).pullback i
    let I₀ := RingHom.ker (InvertibleSheaf.projectiveSpaceChartHom k Sf.lineBundle Sf.sections j)
    (∀ (q : Ideal (MvPolynomial (Fin r) k ⧸ I₀)) [q.IsPrime],
      ∃ a : MvPolynomial (Fin r) k ⧸ I₀, a ∉ q ∧
        TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 1 k (Localization.Away a)) ∧
    Algebra.FormallyUnramified k
      ((MvPolynomial (Fin r) k ⧸ I₀) ⧸
        fittingIdeal (MvPolynomial (Fin r) k ⧸ I₀)
          Ω[(MvPolynomial (Fin r) k ⧸ I₀)⁄k] 1) ∧
    IsLocallyRegularIdeal I₀ := by
  intro Sf I₀
  let U := Sf.lineBundle.obj.nonvanishingLocus (Sf.sections j)
  let π := InvertibleSheaf.projectiveSpaceChartHom k Sf.lineBundle Sf.sections j
  obtain ⟨haff, hπ_surj⟩ := surjective_projectiveSpaceChartHom_of_isClosedImmersion i j
  let _ : Algebra k Γ(X, U) := ((X.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra
  let πAlg : MvPolynomial (Fin r) k →ₐ[k] Γ(X, U) :=
    { π with
      commutes' := fun c =>
        InvertibleSheaf.projectiveSpaceChartHom_C Sf.lineBundle Sf.sections j c }
  have hπAlg_surj : Function.Surjective πAlg := hπ_surj
  have _ : Algebra.FiniteType k Γ(X, U) := Algebra.FiniteType.of_surjective πAlg hπAlg_surj
  have hker_eq : RingHom.ker πAlg.toRingHom = I₀ := rfl
  let e : (MvPolynomial (Fin r) k ⧸ I₀) ≃ₐ[k] Γ(X, U) :=
    Ideal.quotientKerAlgEquivOfSurjective hπAlg_surj
  have hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of k)) :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne
  have hsyn : ∀ (q : Ideal (MvPolynomial (Fin r) k ⧸ I₀)) [q.IsPrime],
      ∃ a : MvPolynomial (Fin r) k ⧸ I₀, a ∉ q ∧
        TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 1 k (Localization.Away a) := by
    intro q hq
    have hsyn_sch : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of k)) := hnodal.syntomic
    have hle : U ≤ (X ↘ Spec (.of k)) ⁻¹ᵁ ⊤ := by simp
    have happ := (HasRingHomProperty.iff_appLE (P := @SyntomicOfRelativeDimension 1)).mp hsyn_sch
      ⟨⊤, isAffineOpen_top _⟩ ⟨U, haff⟩ hle
    have hresIso := TauCeti.isStandardSyntomicOfRelativeDimension_respectsIso 1
    have hloc_U : RingHom.Locally (@TauCeti.IsStandardSyntomicOfRelativeDimension 1)
        ((X.baseRingToStructurePresheaf k).app (op U)).hom := by
      rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.hom_comp]
      exact (RingHom.locally_respectsIso hresIso).2 _
        (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv happ
    have hloc_B : RingHom.Locally (@TauCeti.IsStandardSyntomicOfRelativeDimension 1)
        (algebraMap k (MvPolynomial (Fin r) k ⧸ I₀)) := by
      have hcomp : algebraMap k (MvPolynomial (Fin r) k ⧸ I₀) =
          e.symm.toRingHom.comp ((X.baseRingToStructurePresheaf k).app (op U)).hom := by
        ext c
        exact (e.symm.commutes c).symm
      rw [hcomp]
      exact (RingHom.locally_respectsIso hresIso).1 _ e.symm.toRingEquiv hloc_U
    rw [RingHom.locally_iff_isLocalization hresIso] at hloc_B
    obtain ⟨s, hs, hfs⟩ := hloc_B
    have ⟨a, ha_mem, ha_not⟩ : ∃ a ∈ s, a ∉ q := by
      by_contra hall
      push Not at hall
      exact hq.ne_top (eq_top_iff.mpr (hs ▸ Ideal.span_le.mpr hall))
    refine ⟨a, ha_not, ?_⟩
    have hfa := hfs a ha_mem (Localization.Away a)
    rw [← IsScalarTower.algebraMap_eq k (MvPolynomial (Fin r) k ⧸ I₀) (Localization.Away a),
      TauCeti.isStandardSyntomicOfRelativeDimension_algebraMap] at hfa
    exact hfa
  have hUnram : Algebra.FormallyUnramified k
      ((MvPolynomial (Fin r) k ⧸ I₀) ⧸
        fittingIdeal (MvPolynomial (Fin r) k ⧸ I₀)
          Ω[(MvPolynomial (Fin r) k ⧸ I₀)⁄k] 1) := by
    have _ : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of k)) := hnodal.syntomic
    have hUnram_U : Algebra.FormallyUnramified k
        (Γ(X, U) ⧸ fittingIdeal Γ(X, U) Ω[Γ(X, U)⁄k] 1) := by
      have hI := X.singularLocus_ideal (R := k) ⟨U, haff⟩
      exact hI ▸ X.formallyUnramified_quotient_singularLocus_ideal hnodal ⟨U, haff⟩
    have hfit : fittingIdeal Γ(X, U) Ω[Γ(X, U)⁄k] 1 =
        (fittingIdeal (MvPolynomial (Fin r) k ⧸ I₀)
          Ω[(MvPolynomial (Fin r) k ⧸ I₀)⁄k] 1).map e.toRingHom :=
      TauCeti.fittingIdeal_kaehlerDifferential_eq_map_algEquiv e 1
    let eQ := Ideal.quotientEquivAlg _ _ e hfit
    exact Algebra.FormallyUnramified.of_equiv eQ.symm
  exact ⟨hsyn, hUnram, isLocallyRegularIdeal_of_nodal hr I₀ hsyn⟩

end AffineChartsAndLCI

end PaperLib.AlgebraicGeometry.BrillNoetherModuli
