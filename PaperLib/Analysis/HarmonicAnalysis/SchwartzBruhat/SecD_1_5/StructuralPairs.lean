module

public import PaperLib.Analysis.Fourier.IdempotentMeasure.Basic
public import PaperLib.Analysis.Fourier.PontryaginTopology
public import PaperLib.Topology.LocallyCompactGroupLie.AlmostAbelian
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Maps.Proper.Basic

import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.Defs
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Topology.Algebra.PontryaginDual

/-!
# Structural Pairs and Dual Annihilators on Locally Compact Abelian Groups

This module develops the topological duality of annihilator subgroups
`PontryaginDual.dualAnnihilator` on locally compact Hausdorff abelian groups and formalizes
**good compact subgroups** and **structural pairs** (for Schwartz–Bruhat spaces on Hausdorff LCA
groups):

1. **Dual annihilator topology & lattice operations**: closedness, antitonicity, openness for
   compact subgroups, compactness for open subgroups, `(H₁ ⊔ H₂)^⊥ = H₁^⊥ ⊓ H₂^⊥`,
   `H₁^⊥ ⊔ H₂^⊥ ≤ (H₁ ⊓ H₂)^⊥`, equality on compact Hausdorff and discrete abelian groups,
   properness of quotient maps by compact subgroups, and injectivity + closed range of
   `G ⧸ (K₁ ⊓ K₂) →ₜ* (G ⧸ K₁) × (G ⧸ K₂)`.
2. **Good subgroups & structural pairs**: `TopologicalGroup.IsGoodSubgroup`, compact generation
   of suprema of compactly generated subgroups, `TopologicalGroup.StructuralPair` with its
   partial order (`p₁ ≤ p₂` iff `Γ₁ ≤ Γ₂` and `K₂ ≤ K₁`), compact generation and LCA properties
   of `Γ ⧸ K`, directedness, and the dual structural pair `(Γ^⊥, K^⊥)` on `PontryaginDual G`.
3. **Fourier invariance ↔ annihilator support**: equivalence between left `H`-invariance /
   `Γ`-support of `f` and `H^⊥`-support / `Γ^⊥`-invariance of `l1FourierTransform μ f`.
4. **Intended-domain witnesses**: explicit structural pairs and positive/negative
   `IsGoodSubgroup` witnesses on `Circle`, `Multiplicative ℤ`, and `Circle × Multiplicative ℤ`.

## Main declarations

* `PontryaginDual.isClosed_dualAnnihilator`, `PontryaginDual.dualAnnihilator_antitone`,
  `PontryaginDual.isOpen_dualAnnihilator_of_isCompact`,
  `PontryaginDual.isCompact_dualAnnihilator_of_isOpen`,
  `PontryaginDual.dualAnnihilator_sup`,
  `PontryaginDual.sup_dualAnnihilator_le_dualAnnihilator_inf`,
  `PontryaginDual.dualAnnihilator_inf_eq_sup_of_compactSpace`,
  `PontryaginDual.dualAnnihilator_inf_eq_sup_of_discreteTopology`
* `QuotientGroup.isProperMap_mk_of_isCompact`, `QuotientGroup.quotientInfProd`,
  `QuotientGroup.quotientInfProd_injective`, `QuotientGroup.isClosed_range_quotientInfProd`
* `TopologicalGroup.IsGoodSubgroup`, `TopologicalGroup.IsCompactlyGenerated.sup`,
  `TopologicalGroup.IsCompactlyGenerated.sup_openSubgroup`,
  `TopologicalGroup.IsGoodSubgroup.inf_of_dualAnnihilator_inf_eq_sup`
* `TopologicalGroup.StructuralPair`,
  `TopologicalGroup.StructuralPair.isCompactlyGenerated_quotient`,
  `TopologicalGroup.StructuralPair.isDirected_of_dualAnnihilator_inf_eq_sup`,
  `TopologicalGroup.StructuralPair.isDirected_of_compactSpace`,
  `TopologicalGroup.StructuralPair.isDirected_of_discreteTopology`,
  `TopologicalGroup.StructuralPair.dualCompactSubgroup`,
  `TopologicalGroup.StructuralPair.dualOpenSubgroup`,
  `TopologicalGroup.StructuralPair.dualCompact_le_dualOpen`,
  `TopologicalGroup.StructuralPair.dualOfBidualEquiv`
* `PontryaginDual.l1FourierTransform_eq_zero_of_mul_invariant`,
  `PontryaginDual.l1FourierTransform_mul_eq_of_support_subset`,
  `PontryaginDual.invariant_iff_support_l1FourierTransform_subset`,
  `PontryaginDual.support_subset_and_invariant_iff_fourier`
* `TopologicalGroup.StructuralPair.circleTrivial`,
  `TopologicalGroup.StructuralPair.intTrivial`,
  `TopologicalGroup.StructuralPair.circleProdInt`,
  `TopologicalGroup.isGoodSubgroup_bot_circle`, `TopologicalGroup.isGoodSubgroup_top_circle`,
  `TopologicalGroup.isGoodSubgroup_bot_int`, `TopologicalGroup.not_isGoodSubgroup_top_int`

## Source correspondence

* Schwartz–Bruhat spaces on Hausdorff LCA groups, Definition D.1.5.1 (`IsGoodSubgroup`,
  `StructuralPair`) and Lemma D.1.5.2 (quotient compact generation, directedness, dual structural
  pairs, and Fourier support/invariance duality).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped Pointwise Real

/-! ### 1. Proper Quotient Maps and Diagonal Quotient Embedding -/

namespace QuotientGroup

section ProperQuotient

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- If `K ≤ G` is a compact subgroup of a topological group `G`, then the quotient map
`QuotientGroup.mk : G → G ⧸ K` is proper. -/
theorem isProperMap_mk_of_isCompact {K : Subgroup G} (hK : IsCompact (K : Set G)) :
    IsProperMap (QuotientGroup.mk : G → G ⧸ K) := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨QuotientGroup.continuous_mk, QuotientGroup.isClosedMap_coe hK, fun q ↦ ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hfib : (QuotientGroup.mk : G → G ⧸ K) ⁻¹' {QuotientGroup.mk g} =
      (fun k : G ↦ g * k) '' (K : Set G) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, QuotientGroup.eq, mem_image, SetLike.mem_coe]
    exact ⟨fun hx ↦ ⟨g⁻¹ * x, by simpa using K.inv_mem hx, by group⟩,
      fun ⟨k, hk, hkx⟩ ↦ by subst hkx; simpa using K.inv_mem hk⟩
  rw [hfib]
  exact hK.image (continuous_const_mul g)

end ProperQuotient

section QuotientInfProdBasic

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- The canonical continuous homomorphism `G ⧸ (K₁ ⊓ K₂) →ₜ* (G ⧸ K₁) × (G ⧸ K₂)`. -/
def quotientInfProd (K₁ K₂ : Subgroup G) : G ⧸ (K₁ ⊓ K₂) →ₜ* (G ⧸ K₁) × (G ⧸ K₂) where
  toMonoidHom :=
    QuotientGroup.lift (K₁ ⊓ K₂) ((QuotientGroup.mk' K₁).prod (QuotientGroup.mk' K₂)) fun x hx ↦
      Prod.ext ((QuotientGroup.eq_one_iff x).mpr hx.1) ((QuotientGroup.eq_one_iff x).mpr hx.2)
  continuous_toFun :=
    (QuotientGroup.isQuotientMap_mk (K₁ ⊓ K₂)).continuous_iff.mpr
      (QuotientGroup.continuous_mk.prodMk QuotientGroup.continuous_mk)

@[simp, grind =]
theorem quotientInfProd_apply_mk (K₁ K₂ : Subgroup G) (g : G) :
    quotientInfProd K₁ K₂ (QuotientGroup.mk g) = (QuotientGroup.mk g, QuotientGroup.mk g) :=
  rfl

/-- The canonical homomorphism `G ⧸ (K₁ ⊓ K₂) →ₜ* (G ⧸ K₁) × (G ⧸ K₂)` is injective. -/
theorem quotientInfProd_injective (K₁ K₂ : Subgroup G) : Injective (quotientInfProd K₁ K₂) := by
  intro q₁ q₂ hq
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q₂
  have h1 : (QuotientGroup.mk x : G ⧸ K₁) = QuotientGroup.mk y := congrArg Prod.fst hq
  have h2 : (QuotientGroup.mk x : G ⧸ K₂) = QuotientGroup.mk y := congrArg Prod.snd hq
  exact QuotientGroup.eq.mpr ⟨QuotientGroup.eq.mp h1, QuotientGroup.eq.mp h2⟩

end QuotientInfProdBasic

section QuotientInfProdClosed

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- For compact subgroups `K₁, K₂ ≤ G` of a Hausdorff commutative topological group `G`,
the diagonal quotient map `G ⧸ (K₁ ⊓ K₂) →ₜ* (G ⧸ K₁) × (G ⧸ K₂)` has closed range. -/
theorem isClosed_range_quotientInfProd [T2Space G] {K₁ K₂ : Subgroup G}
    (hK₁ : IsCompact (K₁ : Set G)) (hK₂ : IsCompact (K₂ : Set G)) :
    IsClosed (Set.range (quotientInfProd K₁ K₂)) := by
  have hprop : IsProperMap
      (Prod.map (QuotientGroup.mk : G → G ⧸ K₁) (QuotientGroup.mk : G → G ⧸ K₂)) :=
    (isProperMap_mk_of_isCompact hK₁).prodMap (isProperMap_mk_of_isCompact hK₂)
  have hrange : Set.range (quotientInfProd K₁ K₂) =
      Prod.map (QuotientGroup.mk : G → G ⧸ K₁) (QuotientGroup.mk : G → G ⧸ K₂) ''
        Set.diagonal G := by
    ext ⟨q₁, q₂⟩
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨(g, g), rfl, hq⟩
    · rintro ⟨⟨x, y⟩, hxy, hmap⟩
      have hxy' : x = y := hxy
      subst hxy'
      exact ⟨QuotientGroup.mk x, hmap⟩
  rw [hrange]
  exact hprop.isClosedMap _ isClosed_diagonal

end QuotientInfProdClosed

end QuotientGroup

/-! ### 2. Topological and Lattice Properties of `PontryaginDual.dualAnnihilator` -/

namespace PontryaginDual

section BasicProperties

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- The dual annihilator `H^⊥` is closed in `PontryaginDual G`. -/
theorem isClosed_dualAnnihilator (H : Subgroup G) :
    IsClosed (dualAnnihilator H : Set (PontryaginDual G)) := by
  have heq : (dualAnnihilator H : Set (PontryaginDual G)) =
      ⋂ x ∈ H, (fun χ : PontryaginDual G ↦ χ x) ⁻¹' {1} := by
    ext χ; simp
  rw [heq]
  exact isClosed_biInter fun x _ ↦
    isClosed_singleton.preimage (continuous_eval_const (F := G →ₜ* Circle) x)

/-- The dual annihilator is antitone: `H₁ ≤ H₂ → H₂^⊥ ≤ H₁^⊥`. -/
theorem dualAnnihilator_antitone : Antitone (dualAnnihilator (G := G)) :=
  fun _ _ hle _ hγ x hx ↦ hγ x (hle hx)

/-- The dual annihilator of `⊥` is `⊤`. -/
@[simp]
theorem dualAnnihilator_bot : dualAnnihilator (⊥ : Subgroup G) = ⊤ := by
  ext γ; simp

/-- The dual annihilator of `⊤` is `⊥`. -/
@[simp]
theorem dualAnnihilator_top : dualAnnihilator (⊤ : Subgroup G) = ⊥ := by
  ext γ
  simp only [mem_dualAnnihilator_iff, Subgroup.mem_top, forall_const, Subgroup.mem_bot]
  exact ⟨fun h ↦ PontryaginDual.ext h, fun h x ↦ h ▸ rfl⟩

/-- The dual annihilator of a compact subgroup `H ≤ G` is open in `PontryaginDual G`. -/
theorem isOpen_dualAnnihilator_of_isCompact {H : Subgroup G} (hH : IsCompact (H : Set G)) :
    IsOpen (dualAnnihilator H : Set (PontryaginDual G)) := by
  let V : Set (PontryaginDual G) :=
    {ψ | Set.MapsTo ψ (H : Set G) (Circle.centeredArc (π / 2))}
  have hVopen : IsOpen V :=
    isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo hH (Circle.isOpen_centeredArc (π / 2)))
  have hVeq : V = (dualAnnihilator H : Set (PontryaginDual G)) := by
    ext ψ
    simp only [V, mem_ofPred_eq, SetLike.mem_coe, mem_dualAnnihilator_iff]
    refine ⟨fun hψ x hx ↦ ?_, fun hψ x hx ↦ ?_⟩
    · refine Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n _ ↦ ?_
      simpa using hψ (H.pow_mem hx n)
    · rw [hψ x hx, Circle.mem_centeredArc (by linarith [Real.pi_pos])]
      simp [Real.pi_pos]
  rwa [hVeq] at hVopen

/-- The dual annihilator of an open subgroup `H ≤ G` is compact in `PontryaginDual G`. -/
theorem isCompact_dualAnnihilator_of_isOpen [IsTopologicalGroup G] {H : Subgroup G}
    (hH : IsOpen (H : Set G)) :
    IsCompact (dualAnnihilator H : Set (PontryaginDual G)) := by
  have : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology hH
  let q : G →ₜ* G ⧸ H := ⟨QuotientGroup.mk' H, QuotientGroup.continuous_mk⟩
  have hrange : Set.range (PontryaginDual.map q) =
      (dualAnnihilator H : Set (PontryaginDual G)) := by
    ext χ
    simp only [mem_range, SetLike.mem_coe, mem_dualAnnihilator_iff]
    constructor
    · rintro ⟨ψ, rfl⟩ x hx
      have hqx : q x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      simp [PontryaginDual.map_apply, hqx]
    · intro hχ
      let ψ : PontryaginDual (G ⧸ H) :=
        ⟨QuotientGroup.lift H χ.toMonoidHom fun x hx ↦ hχ x hx, continuous_of_discreteTopology⟩
      exact ⟨ψ, PontryaginDual.ext fun _ ↦ rfl⟩
  rw [← hrange]
  exact isCompact_range (map_continuous (PontryaginDual.map q))

/-- The dual annihilator converts suprema to infima: `(H₁ ⊔ H₂)^⊥ = H₁^⊥ ⊓ H₂^⊥`. -/
theorem dualAnnihilator_sup (H₁ H₂ : Subgroup G) :
    dualAnnihilator (H₁ ⊔ H₂) = dualAnnihilator H₁ ⊓ dualAnnihilator H₂ := by
  refine le_antisymm
    (le_inf (dualAnnihilator_antitone le_sup_left) (dualAnnihilator_antitone le_sup_right)) ?_
  intro γ hγ x hx
  have hker : H₁ ⊔ H₂ ≤ γ.toMonoidHom.ker :=
    sup_le (fun a ha ↦ hγ.1 a ha) (fun b hb ↦ hγ.2 b hb)
  exact hker hx

/-- Dual annihilator inclusion for infima: `H₁^⊥ ⊔ H₂^⊥ ≤ (H₁ ⊓ H₂)^⊥`. -/
theorem sup_dualAnnihilator_le_dualAnnihilator_inf (H₁ H₂ : Subgroup G) :
    dualAnnihilator H₁ ⊔ dualAnnihilator H₂ ≤ dualAnnihilator (H₁ ⊓ H₂) :=
  sup_le (dualAnnihilator_antitone inf_le_left) (dualAnnihilator_antitone inf_le_right)

private theorem mem_sup_dualAnnihilator_of_extend {K₁ K₂ : Subgroup G} {γ : PontryaginDual G}
    (Ψ : PontryaginDual ((G ⧸ K₁) × (G ⧸ K₂)))
    (hΨ : ∀ x : G, Ψ (QuotientGroup.mk x, QuotientGroup.mk x) = γ x) :
    γ ∈ dualAnnihilator K₁ ⊔ dualAnnihilator K₂ := by
  let ι₁ : (G ⧸ K₁) →ₜ* (G ⧸ K₁) × (G ⧸ K₂) :=
    ⟨MonoidHom.inl (G ⧸ K₁) (G ⧸ K₂), continuous_id.prodMk continuous_const⟩
  let ι₂ : (G ⧸ K₂) →ₜ* (G ⧸ K₁) × (G ⧸ K₂) :=
    ⟨MonoidHom.inr (G ⧸ K₁) (G ⧸ K₂), continuous_const.prodMk continuous_id⟩
  let q₁ : G →ₜ* G ⧸ K₁ := ⟨QuotientGroup.mk' K₁, QuotientGroup.continuous_mk⟩
  let q₂ : G →ₜ* G ⧸ K₂ := ⟨QuotientGroup.mk' K₂, QuotientGroup.continuous_mk⟩
  let γ₁ : PontryaginDual G := (Ψ.comp ι₁).comp q₁
  let γ₂ : PontryaginDual G := (Ψ.comp ι₂).comp q₂
  have hγ₁ : γ₁ ∈ dualAnnihilator K₁ := fun x hx ↦ by
    have hqx : (QuotientGroup.mk x : G ⧸ K₁) = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    change Ψ (QuotientGroup.mk x, 1) = 1
    rw [hqx]
    exact _root_.map_one Ψ
  have hγ₂ : γ₂ ∈ dualAnnihilator K₂ := fun x hx ↦ by
    have hqx : (QuotientGroup.mk x : G ⧸ K₂) = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    change Ψ (1, QuotientGroup.mk x) = 1
    rw [hqx]
    exact _root_.map_one Ψ
  have hprod : γ₁ * γ₂ = γ := PontryaginDual.ext fun x ↦ by
    change Ψ (QuotientGroup.mk x, 1) * Ψ (1, QuotientGroup.mk x) = γ x
    rw [← _root_.map_mul Ψ]
    have hpair : ((QuotientGroup.mk x, (1 : G ⧸ K₂)) *
        ((1 : G ⧸ K₁), QuotientGroup.mk x) : (G ⧸ K₁) × (G ⧸ K₂)) =
        (QuotientGroup.mk x, QuotientGroup.mk x) := Prod.ext (mul_one _) (one_mul _)
    rw [hpair, hΨ x]
  rw [← hprod]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hγ₁) (Subgroup.mem_sup_right hγ₂)

end BasicProperties

section CompactInfSup

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]

/-- On a compact Hausdorff abelian group `G`, the dual annihilator of the intersection of two closed
subgroups equals the supremum of their dual annihilators: `(K₁ ⊓ K₂)^⊥ = K₁^⊥ ⊔ K₂^⊥`. -/
theorem dualAnnihilator_inf_eq_sup_of_compactSpace {K₁ K₂ : Subgroup G}
    (hK₁ : IsClosed (K₁ : Set G)) (hK₂ : IsClosed (K₂ : Set G)) :
    dualAnnihilator (K₁ ⊓ K₂) = dualAnnihilator K₁ ⊔ dualAnnihilator K₂ := by
  refine le_antisymm ?_ (sup_dualAnnihilator_le_dualAnnihilator_inf K₁ K₂)
  intro γ hγ
  have : IsClosed (K₁ : Set G) := hK₁
  have : IsClosed (K₂ : Set G) := hK₂
  have : IsClosed ((K₁ ⊓ K₂ : Subgroup G) : Set G) := hK₁.inter hK₂
  let φ := QuotientGroup.quotientInfProd K₁ K₂
  have hφ_inj : Injective φ := QuotientGroup.quotientInfProd_injective K₁ K₂
  let R : Subgroup ((G ⧸ K₁) × (G ⧸ K₂)) := φ.toMonoidHom.range
  have hR_closed : IsClosed (R : Set ((G ⧸ K₁) × (G ⧸ K₂))) :=
    QuotientGroup.isClosed_range_quotientInfProd hK₁.isCompact hK₂.isCompact
  let eAlg : (G ⧸ (K₁ ⊓ K₂)) ≃* R :=
    MulEquiv.ofBijective φ.toMonoidHom.rangeRestrict
      ⟨fun a b hab ↦ hφ_inj (congrArg Subtype.val hab), φ.toMonoidHom.rangeRestrict_surjective⟩
  let eHomeo : (G ⧸ (K₁ ⊓ K₂)) ≃ₜ R :=
    Continuous.homeoOfEquivCompactToT2 (f := eAlg.toEquiv) (φ.continuous.subtype_mk _)
  let ψQ : PontryaginDual (G ⧸ (K₁ ⊓ K₂)) :=
    { toMonoidHom := QuotientGroup.lift (K₁ ⊓ K₂) γ.toMonoidHom fun x hx ↦ hγ x hx
      continuous_toFun := (QuotientGroup.isQuotientMap_mk (K₁ ⊓ K₂)).continuous_iff.mpr
        (map_continuous γ) }
  let ψR : PontryaginDual R :=
    { toMonoidHom := ψQ.toMonoidHom.comp eAlg.symm.toMonoidHom
      continuous_toFun := ψQ.continuous.comp eHomeo.symm.continuous }
  obtain ⟨Ψ, hΨ⟩ := exists_extend_of_isClosed hR_closed ψR
  refine mem_sup_dualAnnihilator_of_extend Ψ fun x ↦ ?_
  let r : R := ⟨φ (QuotientGroup.mk x), ⟨QuotientGroup.mk x, rfl⟩⟩
  have hval : Ψ r.1 = ψQ (eAlg.symm r) := DFunLike.congr_fun hΨ r
  have her : eAlg.symm r = QuotientGroup.mk x :=
    eAlg.injective (by rw [eAlg.apply_symm_apply]; rfl)
  change Ψ r.1 = γ x
  rw [hval, her]
  rfl

end CompactInfSup

section DiscreteExtension

private lemma discreteTopology_quotient {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (H : Subgroup G) : DiscreteTopology (G ⧸ H) :=
  discreteTopology_iff_isOpen_singleton.mpr fun _ ↦ isOpen_coinduced.mpr (isOpen_discrete _)

/-- On a discrete abelian group `G`, any character on a subgroup extends to `G` (since `Circle`
is divisible, hence injective as a `ℤ`-module). -/
private theorem exists_extend_of_discreteTopology {G : Type*} [CommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] (H : Subgroup G) (ψ : PontryaginDual H) :
    ∃ γ : PontryaginDual G, γ.comp ⟨H.subtype, continuous_subtype_val⟩ = ψ := by
  let eC : AddCircle (1 : ℝ) ≃+ Additive Circle :=
    { toEquiv := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).toEquiv.trans
        Additive.ofMul
      map_add' := fun x y ↦ by
        simp [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add] }
  have hbaer : Module.Baer ℤ (AddCircle (1 : ℝ)) := Module.Baer.of_divisible (AddCircle (1 : ℝ))
  let f : Additive H →+ Additive G := H.subtype.toAdditive
  have hf_inj : Injective f := fun a b hab ↦
    Additive.toMul.injective (H.subtype_injective (Additive.ofMul.injective hab))
  let g : Additive H →+ AddCircle (1 : ℝ) := eC.symm.toAddMonoidHom.comp ψ.toMonoidHom.toAdditive
  obtain ⟨h, hh⟩ := hbaer.extension_property_addMonoidHom f hf_inj g
  let γHom : G →* Circle :=
    { toFun := fun x ↦ Additive.toMul (eC (h (Additive.ofMul x)))
      map_one' := by simp
      map_mul' := fun x y ↦ by simp }
  refine ⟨⟨γHom, continuous_of_discreteTopology⟩, PontryaginDual.ext fun x ↦ ?_⟩
  have hx : h (f (Additive.ofMul x)) = g (Additive.ofMul x) :=
    DFunLike.congr_fun hh (Additive.ofMul x)
  change Additive.toMul (eC (h (f (Additive.ofMul x)))) = ψ x
  rw [hx]
  change Additive.toMul (eC (eC.symm (Additive.ofMul (ψ x)))) = ψ x
  rw [eC.apply_symm_apply]
  rfl

/-- On a discrete abelian group `G`, the dual annihilator of the intersection of any two subgroups
equals the supremum of their dual annihilators: `(K₁ ⊓ K₂)^⊥ = K₁^⊥ ⊔ K₂^⊥`. -/
theorem dualAnnihilator_inf_eq_sup_of_discreteTopology {G : Type*} [CommGroup G]
    [TopologicalSpace G] [DiscreteTopology G] (K₁ K₂ : Subgroup G) :
    dualAnnihilator (K₁ ⊓ K₂) = dualAnnihilator K₁ ⊔ dualAnnihilator K₂ := by
  refine le_antisymm ?_ (sup_dualAnnihilator_le_dualAnnihilator_inf K₁ K₂)
  intro γ hγ
  have : DiscreteTopology (G ⧸ K₁) := discreteTopology_quotient K₁
  have : DiscreteTopology (G ⧸ K₂) := discreteTopology_quotient K₂
  have : DiscreteTopology (G ⧸ (K₁ ⊓ K₂)) := discreteTopology_quotient (K₁ ⊓ K₂)
  let φ := QuotientGroup.quotientInfProd K₁ K₂
  have hφ_inj : Injective φ := QuotientGroup.quotientInfProd_injective K₁ K₂
  let R : Subgroup ((G ⧸ K₁) × (G ⧸ K₂)) := φ.toMonoidHom.range
  let eR : (G ⧸ (K₁ ⊓ K₂)) ≃* R :=
    MulEquiv.ofBijective φ.toMonoidHom.rangeRestrict
      ⟨fun a b hab ↦ hφ_inj (congrArg Subtype.val hab), φ.toMonoidHom.rangeRestrict_surjective⟩
  let ψQ : PontryaginDual (G ⧸ (K₁ ⊓ K₂)) :=
    ⟨QuotientGroup.lift (K₁ ⊓ K₂) γ.toMonoidHom fun x hx ↦ hγ x hx, continuous_of_discreteTopology⟩
  let ψR : PontryaginDual R :=
    ⟨ψQ.toMonoidHom.comp eR.symm.toMonoidHom, continuous_of_discreteTopology⟩
  obtain ⟨Ψ, hΨ⟩ := exists_extend_of_discreteTopology R ψR
  refine mem_sup_dualAnnihilator_of_extend Ψ fun x ↦ ?_
  let r : R := ⟨φ (QuotientGroup.mk x), ⟨QuotientGroup.mk x, rfl⟩⟩
  have hval : Ψ r.1 = ψQ (eR.symm r) := DFunLike.congr_fun hΨ r
  have her : eR.symm r = QuotientGroup.mk x := eR.injective (by rw [eR.apply_symm_apply]; rfl)
  change Ψ r.1 = γ x
  rw [hval, her]
  rfl

end DiscreteExtension

end PontryaginDual

/-! ### 3. Good Subgroups and Structural Pairs -/

namespace TopologicalGroup

section CompactGenerationSup

/-- The supremum of two compactly generated subgroups of a commutative topological group is
compactly generated. -/
theorem IsCompactlyGenerated.sup {G : Type*} [CommGroup G] [TopologicalSpace G]
    {H₁ H₂ : Subgroup G}
    (h₁ : IsCompactlyGenerated H₁) (h₂ : IsCompactlyGenerated H₂) :
    IsCompactlyGenerated (H₁ ⊔ H₂ : Subgroup G) := by
  obtain ⟨K₁, hK₁_comp, hK₁_cl⟩ := h₁
  obtain ⟨K₂, hK₂_comp, hK₂_cl⟩ := h₂
  let ι₁ : H₁ →* (H₁ ⊔ H₂ : Subgroup G) := Subgroup.inclusion le_sup_left
  let ι₂ : H₂ →* (H₁ ⊔ H₂ : Subgroup G) := Subgroup.inclusion le_sup_right
  let K : Set (H₁ ⊔ H₂ : Subgroup G) := (ι₁ '' K₁) ∪ (ι₂ '' K₂)
  refine ⟨K, (hK₁_comp.image (continuous_subtype_val.subtype_mk _)).union
    (hK₂_comp.image (continuous_subtype_val.subtype_mk _)), ?_⟩
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ _
  rw [Subgroup.mem_sup] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  have ha_mem : ι₁ ⟨a, ha⟩ ∈ Subgroup.closure K := by
    have h2 : ι₁ ⟨a, ha⟩ ∈ (Subgroup.closure K₁).map ι₁ := ⟨⟨a, ha⟩, hK₁_cl ▸ trivial, rfl⟩
    rw [MonoidHom.map_closure] at h2
    exact Subgroup.closure_mono subset_union_left h2
  have hb_mem : ι₂ ⟨b, hb⟩ ∈ Subgroup.closure K := by
    have h2 : ι₂ ⟨b, hb⟩ ∈ (Subgroup.closure K₂).map ι₂ := ⟨⟨b, hb⟩, hK₂_cl ▸ trivial, rfl⟩
    rw [MonoidHom.map_closure] at h2
    exact Subgroup.closure_mono subset_union_right h2
  have hmul : (⟨a * b, Subgroup.mul_mem _ (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)⟩ :
      (H₁ ⊔ H₂ : Subgroup G)) = ι₁ ⟨a, ha⟩ * ι₂ ⟨b, hb⟩ := rfl
  rw [hmul]
  exact Subgroup.mul_mem _ ha_mem hb_mem

/-- The supremum of two compactly generated open subgroups of a commutative topological group is
compactly generated. -/
theorem IsCompactlyGenerated.sup_openSubgroup {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Γ₁ Γ₂ : OpenSubgroup G}
    (h₁ : IsCompactlyGenerated Γ₁) (h₂ : IsCompactlyGenerated Γ₂) :
    IsCompactlyGenerated (Γ₁ ⊔ Γ₂ : OpenSubgroup G) :=
  IsCompactlyGenerated.sup (H₁ := Γ₁.toSubgroup) (H₂ := Γ₂.toSubgroup) h₁ h₂

/-- A continuous multiplicative equivalence preserves `IsCompactlyGenerated`. -/
theorem IsCompactlyGenerated.of_continuousMulEquiv {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) (hG : IsCompactlyGenerated G) :
    IsCompactlyGenerated H :=
  hG.of_surjective (f := e.toMonoidHom) e.continuous e.surjective

end CompactGenerationSup

section GoodSubgroup

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- A subgroup `K ≤ G` is **good** if `K` is compact and its dual annihilator `K^⊥` is compactly
generated in `PontryaginDual G`. -/
def IsGoodSubgroup (K : Subgroup G) : Prop :=
  IsCompact (K : Set G) ∧ IsCompactlyGenerated (PontryaginDual.dualAnnihilator K)

/-- Definitional characterization of `TopologicalGroup.IsGoodSubgroup`. -/
theorem isGoodSubgroup_def (K : Subgroup G) :
    IsGoodSubgroup K =
      (IsCompact (K : Set G) ∧ IsCompactlyGenerated (PontryaginDual.dualAnnihilator K)) :=
  rfl

/-- Unfolding equivalence for `TopologicalGroup.IsGoodSubgroup`. -/
@[simp, grind =]
theorem isGoodSubgroup_iff (K : Subgroup G) :
    IsGoodSubgroup K ↔
      IsCompact (K : Set G) ∧ IsCompactlyGenerated (PontryaginDual.dualAnnihilator K) :=
  Iff.rfl

/-- Every good subgroup of a Hausdorff group is closed. -/
theorem IsGoodSubgroup.isClosed [T2Space G] {K : Subgroup G} (hK : IsGoodSubgroup K) :
    IsClosed (K : Set G) :=
  hK.1.isClosed

/-- The dual annihilator of a good subgroup is open in `PontryaginDual G`. -/
theorem IsGoodSubgroup.isOpen_dualAnnihilator {K : Subgroup G} (hK : IsGoodSubgroup K) :
    IsOpen (PontryaginDual.dualAnnihilator K : Set (PontryaginDual G)) :=
  PontryaginDual.isOpen_dualAnnihilator_of_isCompact hK.1

/-- If `K₁` and `K₂` are good subgroups of a Hausdorff commutative topological group and
`(K₁ ⊓ K₂)^⊥ = K₁^⊥ ⊔ K₂^⊥`, then `K₁ ⊓ K₂` is good. -/
theorem IsGoodSubgroup.inf_of_dualAnnihilator_inf_eq_sup [T2Space G]
    {K₁ K₂ : Subgroup G} (h₁ : IsGoodSubgroup K₁) (h₂ : IsGoodSubgroup K₂)
    (heq : PontryaginDual.dualAnnihilator (K₁ ⊓ K₂) =
      PontryaginDual.dualAnnihilator K₁ ⊔ PontryaginDual.dualAnnihilator K₂) :
    IsGoodSubgroup (K₁ ⊓ K₂) := by
  refine ⟨h₁.1.inter_right h₂.isClosed, ?_⟩
  rw [heq]
  exact IsCompactlyGenerated.sup h₁.2 h₂.2

end GoodSubgroup

section StructuralPairDef

/-- A **structural pair** on a commutative topological group `G` consists of a good compact
subgroup `K ≤ G` and a compactly generated open subgroup `Γ ≤ G` with `K ≤ Γ`. -/
@[ext]
structure StructuralPair (G : Type*) [CommGroup G] [TopologicalSpace G] where
  /-- The good compact subgroup `K ≤ G`. -/
  compactSubgroup : Subgroup G
  /-- The compactly generated open subgroup `Γ ≤ G`. -/
  openSubgroup : OpenSubgroup G
  /-- The inclusion `K ≤ Γ`. -/
  le : compactSubgroup ≤ openSubgroup.toSubgroup
  /-- Goodness of `K`: `K` is compact and `K^⊥` is compactly generated. -/
  isGood : IsGoodSubgroup compactSubgroup
  /-- Compact generation of `Γ`. -/
  isCompactlyGenerated_openSubgroup : IsCompactlyGenerated openSubgroup

namespace StructuralPair

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- The partial order on structural pairs: `p₁ ≤ p₂` iff `Γ₁ ≤ Γ₂` and `K₂ ≤ K₁`. -/
instance instPartialOrder : PartialOrder (StructuralPair G) where
  le p₁ p₂ :=
    p₁.openSubgroup.toSubgroup ≤ p₂.openSubgroup.toSubgroup ∧
      p₂.compactSubgroup ≤ p₁.compactSubgroup
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩
  le_antisymm p₁ p₂ h₁₂ h₂₁ := by
    ext x
    · exact ⟨fun hx ↦ h₂₁.2 hx, fun hx ↦ h₁₂.2 hx⟩
    · exact ⟨fun hx ↦ h₁₂.1 hx, fun hx ↦ h₂₁.1 hx⟩

@[simp, grind =]
theorem le_iff {p₁ p₂ : StructuralPair G} :
    p₁ ≤ p₂ ↔
      p₁.openSubgroup.toSubgroup ≤ p₂.openSubgroup.toSubgroup ∧
        p₂.compactSubgroup ≤ p₁.compactSubgroup :=
  Iff.rfl

/-- The quotient `Γ ⧸ K` attached to a structural pair `(K, Γ)` is compactly generated. -/
theorem isCompactlyGenerated_quotient (p : StructuralPair G) :
    IsCompactlyGenerated
      (p.openSubgroup ⧸ p.compactSubgroup.subgroupOf p.openSubgroup.toSubgroup) :=
  p.isCompactlyGenerated_openSubgroup.of_surjective
    (f := QuotientGroup.mk' _) QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective _)

/-- For a structural pair `(K, Γ)` on a locally compact Hausdorff commutative topological group,
the quotient `Γ ⧸ K` is Hausdorff, locally compact, and compactly generated. -/
theorem quotient_t2_locallyCompact_compactlyGenerated [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (p : StructuralPair G) :
    T2Space (p.openSubgroup ⧸ p.compactSubgroup.subgroupOf p.openSubgroup.toSubgroup) ∧
      LocallyCompactSpace
        (p.openSubgroup ⧸ p.compactSubgroup.subgroupOf p.openSubgroup.toSubgroup) ∧
      IsCompactlyGenerated
        (p.openSubgroup ⧸ p.compactSubgroup.subgroupOf p.openSubgroup.toSubgroup) := by
  have hK_cl : IsClosed (p.compactSubgroup.subgroupOf p.openSubgroup.toSubgroup :
      Set p.openSubgroup) :=
    p.isGood.isClosed.preimage continuous_subtype_val
  have hΓ_loc : LocallyCompactSpace p.openSubgroup :=
    p.openSubgroup.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  exact ⟨inferInstance, inferInstance, p.isCompactlyGenerated_quotient⟩

/-- Directedness of `StructuralPair G` whenever pairs of good compact subgroups satisfy
`(K₁ ⊓ K₂)^⊥ = K₁^⊥ ⊔ K₂^⊥`: any two structural pairs `(K₁, Γ₁)` and `(K₂, Γ₂)` admit the common
upper bound `(K₁ ⊓ K₂, Γ₁ ⊔ Γ₂)`. -/
theorem isDirected_of_dualAnnihilator_inf_eq_sup [IsTopologicalGroup G] [T2Space G]
    (hinf : ∀ K₁ K₂ : Subgroup G, IsGoodSubgroup K₁ → IsGoodSubgroup K₂ →
      PontryaginDual.dualAnnihilator (K₁ ⊓ K₂) =
        PontryaginDual.dualAnnihilator K₁ ⊔ PontryaginDual.dualAnnihilator K₂) :
    IsDirected (StructuralPair G) (· ≤ ·) := by
  refine ⟨fun p₁ p₂ ↦ ?_⟩
  let p : StructuralPair G :=
    { compactSubgroup := p₁.compactSubgroup ⊓ p₂.compactSubgroup
      openSubgroup := p₁.openSubgroup ⊔ p₂.openSubgroup
      le := inf_le_left.trans (p₁.le.trans le_sup_left)
      isGood := p₁.isGood.inf_of_dualAnnihilator_inf_eq_sup p₂.isGood
        (hinf _ _ p₁.isGood p₂.isGood)
      isCompactlyGenerated_openSubgroup :=
        IsCompactlyGenerated.sup_openSubgroup
          p₁.isCompactlyGenerated_openSubgroup p₂.isCompactlyGenerated_openSubgroup }
  exact ⟨p, ⟨le_sup_left, inf_le_left⟩, ⟨le_sup_right, inf_le_right⟩⟩

/-- On a compact Hausdorff abelian group, `StructuralPair G` is unconditionally directed. -/
theorem isDirected_of_compactSpace [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
    IsDirected (StructuralPair G) (· ≤ ·) :=
  isDirected_of_dualAnnihilator_inf_eq_sup fun _ _ h₁ h₂ ↦
    PontryaginDual.dualAnnihilator_inf_eq_sup_of_compactSpace h₁.isClosed h₂.isClosed

/-- On a discrete abelian group, `StructuralPair G` is unconditionally directed. -/
theorem isDirected_of_discreteTopology [DiscreteTopology G] :
    IsDirected (StructuralPair G) (· ≤ ·) :=
  isDirected_of_dualAnnihilator_inf_eq_sup fun K₁ K₂ _ _ ↦
    PontryaginDual.dualAnnihilator_inf_eq_sup_of_discreteTopology K₁ K₂

/-- The dual compact subgroup `Γ^⊥ ≤ PontryaginDual G` attached to a structural pair `(K, Γ)`. -/
def dualCompactSubgroup (p : StructuralPair G) : Subgroup (PontryaginDual G) :=
  PontryaginDual.dualAnnihilator p.openSubgroup.toSubgroup

theorem dualCompactSubgroup_def (p : StructuralPair G) :
    p.dualCompactSubgroup = PontryaginDual.dualAnnihilator p.openSubgroup.toSubgroup :=
  rfl

/-- `Γ^⊥` is compact in `PontryaginDual G`. -/
theorem isCompact_dualCompactSubgroup [IsTopologicalGroup G] (p : StructuralPair G) :
    IsCompact (p.dualCompactSubgroup : Set (PontryaginDual G)) :=
  PontryaginDual.isCompact_dualAnnihilator_of_isOpen p.openSubgroup.isOpen

/-- The dual open subgroup `K^⊥ ≤ PontryaginDual G` attached to a structural pair `(K, Γ)`. -/
def dualOpenSubgroup (p : StructuralPair G) : OpenSubgroup (PontryaginDual G) where
  toSubgroup := PontryaginDual.dualAnnihilator p.compactSubgroup
  isOpen' := p.isGood.isOpen_dualAnnihilator

@[simp, grind =]
theorem toSubgroup_dualOpenSubgroup (p : StructuralPair G) :
    p.dualOpenSubgroup.toSubgroup = PontryaginDual.dualAnnihilator p.compactSubgroup :=
  rfl

/-- `K^⊥` is compactly generated as a topological subgroup of `PontryaginDual G`. -/
theorem isCompactlyGenerated_dualOpenSubgroup (p : StructuralPair G) :
    IsCompactlyGenerated p.dualOpenSubgroup :=
  p.isGood.2

/-- Inclusion of dual subgroups: `Γ^⊥ ≤ K^⊥`. -/
theorem dualCompact_le_dualOpen (p : StructuralPair G) :
    p.dualCompactSubgroup ≤ p.dualOpenSubgroup.toSubgroup :=
  PontryaginDual.dualAnnihilator_antitone p.le

/-- Given a Pontryagin bidual isomorphism `e : G ≃ₜ* PontryaginDual (PontryaginDual G)` matching
evaluation `e g χ = χ g`, the pair `(Γ^⊥, K^⊥)` is a structural pair on `PontryaginDual G`
whenever `Γ` satisfies the double-annihilator property `(Γ^⊥)^⊥ = Γ`. -/
def dualOfBidualEquiv [IsTopologicalGroup G] (p : StructuralPair G)
    (e : G ≃ₜ* PontryaginDual (PontryaginDual G))
    (he : ∀ g χ, e g χ = χ g)
    (hbiann : PontryaginDual.annihilator p.dualCompactSubgroup = p.openSubgroup.toSubgroup) :
    StructuralPair (PontryaginDual G) where
  compactSubgroup := p.dualCompactSubgroup
  openSubgroup := p.dualOpenSubgroup
  le := p.dualCompact_le_dualOpen
  isGood := by
    refine ⟨p.isCompact_dualCompactSubgroup, ?_⟩
    have hmem_fwd : ∀ g : p.openSubgroup,
        e g.1 ∈ PontryaginDual.dualAnnihilator p.dualCompactSubgroup := fun g χ hχ ↦ by
      rw [he g.1 χ]; exact hχ g.1 g.2
    have hmem_inv : ∀ Φ : PontryaginDual.dualAnnihilator p.dualCompactSubgroup,
        e.symm Φ.1 ∈ p.openSubgroup := fun Φ ↦ by
      change e.symm Φ.1 ∈ p.openSubgroup.toSubgroup
      rw [← hbiann, PontryaginDual.mem_annihilator_iff]
      intro χ hχ
      have hΦ := Φ.2 χ hχ
      rwa [← he (e.symm Φ.1) χ, e.apply_symm_apply]
    let eSub : p.openSubgroup ≃ₜ* PontryaginDual.dualAnnihilator p.dualCompactSubgroup :=
      { toFun := fun g ↦ ⟨e g.1, hmem_fwd g⟩
        invFun := fun Φ ↦ ⟨e.symm Φ.1, hmem_inv Φ⟩
        left_inv := fun g ↦ Subtype.ext (e.symm_apply_apply g.1)
        right_inv := fun Φ ↦ Subtype.ext (e.apply_symm_apply Φ.1)
        map_mul' := fun g₁ g₂ ↦ Subtype.ext (map_mul e g₁.1 g₂.1)
        continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk hmem_fwd
        continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk hmem_inv }
    exact p.isCompactlyGenerated_openSubgroup.of_continuousMulEquiv eSub
  isCompactlyGenerated_openSubgroup := p.isCompactlyGenerated_dualOpenSubgroup

@[simp, grind =]
theorem dualOfBidualEquiv_compactSubgroup [IsTopologicalGroup G] (p : StructuralPair G)
    (e : G ≃ₜ* PontryaginDual (PontryaginDual G)) (he : ∀ g χ, e g χ = χ g)
    (hbiann : PontryaginDual.annihilator p.dualCompactSubgroup = p.openSubgroup.toSubgroup) :
    (p.dualOfBidualEquiv e he hbiann).compactSubgroup = p.dualCompactSubgroup :=
  rfl

@[simp, grind =]
theorem dualOfBidualEquiv_openSubgroup [IsTopologicalGroup G] (p : StructuralPair G)
    (e : G ≃ₜ* PontryaginDual (PontryaginDual G)) (he : ∀ g χ, e g χ = χ g)
    (hbiann : PontryaginDual.annihilator p.dualCompactSubgroup = p.openSubgroup.toSubgroup) :
    (p.dualOfBidualEquiv e he hbiann).openSubgroup = p.dualOpenSubgroup :=
  rfl

end StructuralPair

end StructuralPairDef

end TopologicalGroup

/-! ### 4. Fourier Invariance and Annihilator Support Duality -/

namespace PontryaginDual

section FourierSupportBasic

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [MeasurableSpace G]

/-- If `f : G → ℂ` is supported on `Γ`, then its $L^1$ Fourier transform is invariant under
multiplication by elements of `dualAnnihilator Γ`. -/
theorem l1FourierTransform_mul_eq_of_support_subset {μ : Measure G}
    {Γ : Subgroup G} {f : G → ℂ} (hsupp : ∀ x ∉ Γ, f x = 0)
    {η : PontryaginDual G} (hη : η ∈ dualAnnihilator Γ) (γ : PontryaginDual G) :
    l1FourierTransform μ f (η * γ) = l1FourierTransform μ f γ := by
  rw [l1FourierTransform_def, l1FourierTransform_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Γ
  · simp [hη x hx]
  · simp [hsupp x hx]

end FourierSupportBasic

section FourierSupportInvariance

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- If `f : G → ℂ` is `H`-invariant under left translation and `μ` is left-invariant, then the
$L^1$ Fourier transform `l1FourierTransform μ f` vanishes outside `dualAnnihilator H`. -/
theorem l1FourierTransform_eq_zero_of_mul_invariant {μ : Measure G} [μ.IsMulLeftInvariant]
    {H : Subgroup G} {f : G → ℂ} (hinv : ∀ h ∈ H, ∀ x, f (h * x) = f x)
    {γ : PontryaginDual G} (hγ : γ ∉ dualAnnihilator H) :
    l1FourierTransform μ f γ = 0 := by
  rw [mem_dualAnnihilator_iff] at hγ
  push Not at hγ
  obtain ⟨h, hhH, hγh⟩ := hγ
  have htr : l1FourierTransform μ (fun x ↦ f (h * x)) γ =
      (γ h : ℂ) * l1FourierTransform μ f γ :=
    l1FourierTransform_mul_left μ f h γ
  have heq : l1FourierTransform μ (fun x ↦ f (h * x)) γ = l1FourierTransform μ f γ := by
    simp_rw [hinv h hhH]
  have hmul : (1 - (γ h : ℂ)) * l1FourierTransform μ f γ = 0 := by
    calc (1 - (γ h : ℂ)) * l1FourierTransform μ f γ
        = l1FourierTransform μ f γ - (γ h : ℂ) * l1FourierTransform μ f γ := by ring
      _ = 0 := by rw [← htr, heq, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr fun h1 ↦ hγh (Circle.ext h1.symm))

/-- Under Fourier inversion `f x = ∫ γ, l1FourierTransform μ f γ * γ x ∂μDual`, left
`H`-invariance of `f` is equivalent to `Function.support (l1FourierTransform μ f) ⊆ H^⊥`. -/
theorem invariant_iff_support_l1FourierTransform_subset
    [MeasurableSpace (PontryaginDual G)]
    {μ : Measure G} [μ.IsMulLeftInvariant] {μDual : Measure (PontryaginDual G)}
    {H : Subgroup G} {f : G → ℂ}
    (hinv_formula : ∀ x, f x = ∫ γ, l1FourierTransform μ f γ * (γ x : ℂ) ∂μDual) :
    (∀ h ∈ H, ∀ x, f (h * x) = f x) ↔
      Function.support (l1FourierTransform μ f) ⊆
        (dualAnnihilator H : Set (PontryaginDual G)) := by
  constructor
  · intro hinv γ hγ
    by_contra hnot
    exact hγ (l1FourierTransform_eq_zero_of_mul_invariant hinv hnot)
  · intro hsupp h hhH x
    rw [hinv_formula (h * x), hinv_formula x]
    refine integral_congr_ae (.of_forall fun γ ↦ ?_)
    change l1FourierTransform μ f γ * ((γ (h * x) : Circle) : ℂ) =
      l1FourierTransform μ f γ * ((γ x : Circle) : ℂ)
    by_cases hγ : l1FourierTransform μ f γ = 0
    · rw [hγ, zero_mul, zero_mul]
    · have hγH : γ ∈ dualAnnihilator H := hsupp hγ
      rw [_root_.map_mul, hγH h hhH, one_mul]

/-- Under Fourier inversion and the double-annihilator property `(Γ^⊥)^⊥ = Γ`, a function `f` is
supported on `Γ` and `K`-invariant if and only if its $L^1$ Fourier transform is `Γ^⊥`-invariant
and supported on `K^⊥`. -/
theorem support_subset_and_invariant_iff_fourier
    [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
    {μ : Measure G} [μ.IsMulLeftInvariant]
    {μDual : Measure (PontryaginDual G)} [μDual.IsMulLeftInvariant]
    (p : TopologicalGroup.StructuralPair G) {f : G → ℂ}
    (hinv_formula : ∀ x, f x = ∫ γ, l1FourierTransform μ f γ * (γ x : ℂ) ∂μDual)
    (hbiann : annihilator p.dualCompactSubgroup = p.openSubgroup.toSubgroup) :
    ((∀ x ∉ p.openSubgroup.toSubgroup, f x = 0) ∧
      (∀ k ∈ p.compactSubgroup, ∀ x, f (k * x) = f x)) ↔
    ((∀ η ∈ p.dualCompactSubgroup, ∀ γ,
        l1FourierTransform μ f (η * γ) = l1FourierTransform μ f γ) ∧
      Function.support (l1FourierTransform μ f) ⊆
        (p.dualOpenSubgroup : Set (PontryaginDual G))) := by
  constructor
  · rintro ⟨hsupp, hinv⟩
    refine ⟨fun η hη γ ↦ l1FourierTransform_mul_eq_of_support_subset hsupp hη γ, ?_⟩
    exact (invariant_iff_support_l1FourierTransform_subset hinv_formula).mp hinv
  · rintro ⟨hdual_inv, hdual_supp⟩
    refine ⟨fun x hx ↦ ?_, (invariant_iff_support_l1FourierTransform_subset hinv_formula).mpr
      hdual_supp⟩
    have hx_not : x ∉ annihilator p.dualCompactSubgroup := by rwa [hbiann]
    rw [mem_annihilator_iff] at hx_not
    push Not at hx_not
    obtain ⟨η, hη, hηx⟩ := hx_not
    have hchange := MeasureTheory.integral_mul_left_eq_self
      (fun γ : PontryaginDual G ↦ l1FourierTransform μ f γ * (γ x : ℂ)) η (μ := μDual)
    have hmul : ∫ γ, l1FourierTransform μ f (η * γ) * ((η * γ) x : ℂ) ∂μDual =
        (η x : ℂ) * ∫ γ, l1FourierTransform μ f γ * (γ x : ℂ) ∂μDual := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun γ ↦ ?_)
      change l1FourierTransform μ f (η * γ) * (((η * γ) x : Circle) : ℂ) =
        (η x : ℂ) * (l1FourierTransform μ f γ * (γ x : ℂ))
      rw [hdual_inv η hη γ, PontryaginDual.mul_apply, Circle.coe_mul]
      ring
    have heq : (1 - (η x : ℂ)) * f x = 0 := by
      rw [hinv_formula x]
      calc (1 - (η x : ℂ)) * ∫ γ, l1FourierTransform μ f γ * (γ x : ℂ) ∂μDual
          = (∫ γ, l1FourierTransform μ f γ * (γ x : ℂ) ∂μDual) -
              (η x : ℂ) * ∫ γ, l1FourierTransform μ f γ * (γ x : ℂ) ∂μDual := by ring
        _ = 0 := by rw [← hmul, hchange, sub_self]
    exact (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr fun h1 ↦ hηx (Circle.ext h1.symm))

end FourierSupportInvariance

end PontryaginDual

/-! ### 5. Intended-Domain Witnesses -/

namespace TopologicalGroup

section Witnesses

private theorem isCompactlyGenerated_pontryaginDual_circle :
    IsCompactlyGenerated (PontryaginDual Circle) := by
  let idChar : PontryaginDual Circle := ContinuousMonoidHom.id Circle
  refine ⟨{idChar}, isCompact_singleton, ?_⟩
  rw [eq_top_iff]
  intro χ _
  obtain ⟨n, hn, _⟩ := (χ : Circle →ₜ* Circle).existsUnique_circle_eq_zpow
  have hχ : χ = idChar ^ n := PontryaginDual.ext fun z ↦ by
    let ev : PontryaginDual Circle →* Circle :=
      { toFun := fun φ ↦ φ z, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    have hpow : (idChar ^ n) z = (idChar z) ^ n := map_zpow ev idChar n
    rw [hpow]
    exact hn z
  rw [hχ]
  exact Subgroup.zpow_mem _ (Subgroup.subset_closure (mem_singleton idChar)) n

/-- Positive witness: `⊥` is a good subgroup of `Circle` (its dual annihilator is
`⊤ ≃ PontryaginDual Circle ≃ ℤ`, which is compactly generated). -/
theorem isGoodSubgroup_bot_circle : IsGoodSubgroup (⊥ : Subgroup Circle) := by
  refine ⟨isCompact_singleton, ?_⟩
  rw [PontryaginDual.dualAnnihilator_bot]
  exact isCompactlyGenerated_pontryaginDual_circle.of_continuousMulEquiv
    { toEquiv := Subgroup.topEquiv.symm.toEquiv
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }

/-- Positive witness: `⊤` is a good subgroup of `Circle` (its dual annihilator is `⊥`). -/
theorem isGoodSubgroup_top_circle : IsGoodSubgroup (⊤ : Subgroup Circle) := by
  refine ⟨isCompact_univ, ?_⟩
  rw [PontryaginDual.dualAnnihilator_top]
  have : CompactSpace (⊥ : Subgroup (PontryaginDual Circle)) :=
    isCompact_iff_compactSpace.mp (by simp)
  exact isCompactlyGenerated_of_compactSpace _

/-- Positive witness: `⊥` is a good subgroup of `Multiplicative ℤ` (its dual annihilator is
`⊤ ≃ PontryaginDual (Multiplicative ℤ) ≃ Circle`, which is compact, hence compactly generated). -/
theorem isGoodSubgroup_bot_int : IsGoodSubgroup (⊥ : Subgroup (Multiplicative ℤ)) := by
  refine ⟨isCompact_singleton, ?_⟩
  rw [PontryaginDual.dualAnnihilator_bot]
  have : CompactSpace (⊤ : Subgroup (PontryaginDual (Multiplicative ℤ))) :=
    isCompact_iff_compactSpace.mp (by simpa using isCompact_univ)
  exact isCompactlyGenerated_of_compactSpace _

/-- Negative witness: `⊤` is not a good subgroup of `Multiplicative ℤ` (since `Multiplicative ℤ`
is infinite and discrete, hence not compact). -/
theorem not_isGoodSubgroup_top_int : ¬ IsGoodSubgroup (⊤ : Subgroup (Multiplicative ℤ)) :=
  fun h ↦ Set.infinite_univ h.1.finite_of_discrete

/-- Concrete structural pair `(⊥, ⊤)` on `Circle`. -/
def StructuralPair.circleTrivial : StructuralPair Circle where
  compactSubgroup := ⊥
  openSubgroup := ⊤
  le := bot_le
  isGood := isGoodSubgroup_bot_circle
  isCompactlyGenerated_openSubgroup := by
    have : CompactSpace (⊤ : OpenSubgroup Circle) :=
      isCompact_iff_compactSpace.mp (by simpa using isCompact_univ)
    exact isCompactlyGenerated_of_compactSpace _

/-- Concrete structural pair `(⊥, ⊤)` on `Multiplicative ℤ`. -/
def StructuralPair.intTrivial : StructuralPair (Multiplicative ℤ) where
  compactSubgroup := ⊥
  openSubgroup := ⊤
  le := bot_le
  isGood := isGoodSubgroup_bot_int
  isCompactlyGenerated_openSubgroup := by
    let g : (⊤ : OpenSubgroup (Multiplicative ℤ)) := ⟨Multiplicative.ofAdd 1, trivial⟩
    refine ⟨{g}, isCompact_singleton, eq_top_iff.mpr fun ⟨x, _⟩ _ ↦ ?_⟩
    have hx : (⟨x, trivial⟩ : (⊤ : OpenSubgroup (Multiplicative ℤ))) = g ^ x.toAdd := by
      ext
      change x = (Multiplicative.ofAdd (1 : ℤ)) ^ x.toAdd
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
    rw [hx]
    exact Subgroup.zpow_mem _ (Subgroup.subset_closure (mem_singleton g)) x.toAdd

/-- Concrete structural pair `(Circle × {1}, Circle × ℤ)` on the non-compact, non-discrete LCA
group `Circle × Multiplicative ℤ`. -/
def StructuralPair.circleProdInt : StructuralPair (Circle × Multiplicative ℤ) where
  compactSubgroup := (⊤ : Subgroup Circle).prod (⊥ : Subgroup (Multiplicative ℤ))
  openSubgroup := ⊤
  le := le_top
  isGood := by
    let K : Subgroup (Circle × Multiplicative ℤ) :=
      (⊤ : Subgroup Circle).prod (⊥ : Subgroup (Multiplicative ℤ))
    refine ⟨isCompact_univ.prod isCompact_singleton, ?_⟩
    let q₂ : (Circle × Multiplicative ℤ) →ₜ* Multiplicative ℤ :=
      ⟨MonoidHom.snd Circle (Multiplicative ℤ), continuous_snd⟩
    have hrange : Set.range (PontryaginDual.map q₂) =
        (PontryaginDual.dualAnnihilator K : Set (PontryaginDual (Circle × Multiplicative ℤ))) := by
      ext χ
      simp only [mem_range, SetLike.mem_coe, PontryaginDual.mem_dualAnnihilator_iff]
      constructor
      · rintro ⟨ψ, rfl⟩ ⟨z, n⟩ ⟨_, hn⟩
        have hn1 : n = 1 := hn
        change ψ n = 1
        rw [hn1]
        exact _root_.map_one ψ
      · intro hχ
        let ψ : PontryaginDual (Multiplicative ℤ) :=
          ⟨χ.toMonoidHom.comp (MonoidHom.inr Circle (Multiplicative ℤ)),
            continuous_of_discreteTopology⟩
        refine ⟨ψ, PontryaginDual.ext fun ⟨z, n⟩ ↦ ?_⟩
        have h1 : χ (z, 1) = 1 := hχ (z, 1) ⟨trivial, rfl⟩
        have hsplit : (z, n) = (z, (1 : Multiplicative ℤ)) * ((1 : Circle), n) := by
          ext <;> simp
        conv_rhs => rw [hsplit]
        rw [_root_.map_mul, h1, one_mul]
        rfl
    have hcomp : IsCompact (PontryaginDual.dualAnnihilator K :
        Set (PontryaginDual (Circle × Multiplicative ℤ))) := by
      rw [← hrange]
      exact isCompact_range (map_continuous (PontryaginDual.map q₂))
    have : CompactSpace (PontryaginDual.dualAnnihilator K) :=
      isCompact_iff_compactSpace.mp hcomp
    exact isCompactlyGenerated_of_compactSpace _
  isCompactlyGenerated_openSubgroup := by
    let S : Set (⊤ : OpenSubgroup (Circle × Multiplicative ℤ)) :=
      (fun z : Circle ↦ (⟨(z, 1), trivial⟩ : (⊤ : OpenSubgroup (Circle × Multiplicative ℤ)))) ''
        Set.univ ∪
      {(⟨(1, Multiplicative.ofAdd 1), trivial⟩ : (⊤ : OpenSubgroup (Circle × Multiplicative ℤ)))}
    refine ⟨S, (isCompact_univ.image ((continuous_id.prodMk continuous_const).subtype_mk _)).union
      isCompact_singleton, eq_top_iff.mpr fun ⟨⟨z, n⟩, _⟩ _ ↦ ?_⟩
    let a : (⊤ : OpenSubgroup (Circle × Multiplicative ℤ)) := ⟨(z, 1), trivial⟩
    let b : (⊤ : OpenSubgroup (Circle × Multiplicative ℤ)) := ⟨(1, Multiplicative.ofAdd 1), trivial⟩
    have heq : (⟨(z, n), trivial⟩ : (⊤ : OpenSubgroup (Circle × Multiplicative ℤ))) =
        a * b ^ n.toAdd := by
      ext
      · simp [a, b]
      · change n = 1 * (Multiplicative.ofAdd (1 : ℤ)) ^ n.toAdd
        rw [one_mul, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
    rw [heq]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl ⟨z, trivial, rfl⟩))
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (Or.inr (mem_singleton b))) n.toAdd)

end Witnesses

end TopologicalGroup
