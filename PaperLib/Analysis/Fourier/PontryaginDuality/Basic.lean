module

public import PaperLib.Analysis.Fourier.IdempotentMeasure.Basic
public import PaperLib.Analysis.Fourier.PontryaginTopology

import PaperLib.Analysis.MaximalDuality.ConvolutionLCA
import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# Pontryagin Duals of Products and Quotients, Evaluation Map, and Character Separation

This module establishes the structural topological-group dual constructions and Gelfand–Raikov
character separation for general locally compact Hausdorff abelian (LCA) groups without second
countability or compactness assumptions:

1. **Functorial congruence and product duals**: `PontryaginDual.dualCongr` transports continuous
   topological-group isomorphisms `G ≃ₜ* H` to `PontryaginDual H ≃ₜ* PontryaginDual G`;
   `PontryaginDual.mulProdEquiv` and `PontryaginDual.addProdEquiv` identify the Pontryagin dual of
   a binary product with the product of the Pontryagin duals as topological groups.
2. **Compact lifting and quotient-annihilator duality**: `QuotientGroup.exists_compact_image_eq`
   and `QuotientAddGroup.exists_compact_image_eq` lift compact subsets from quotients by closed
   subgroups on locally compact groups; `PontryaginDual.quotientEquivAnnihilator` and
   `PontryaginDual.addQuotientEquivAnnihilator` establish `PontryaginDual (G ⧸ H) ≃ₜ*
   PontryaginDual.dualAnnihilator H`.
3. **Canonical double-dual evaluation homomorphism**: `PontryaginDual.mulEvalHom` and
   `PontryaginDual.addEvalHom` define the continuous evaluation homomorphism into the double dual.
4. **Gelfand–Raikov character separation**: `PontryaginDual.exists_apply_ne_of_ne_add`,
   `PontryaginDual.exists_apply_ne_of_ne_mul`, `PontryaginDual.addEvalHom_injective`, and
   `PontryaginDual.evalHom_injective` prove that continuous characters separate points of every
   locally compact Hausdorff abelian group via Bochner spectral measures of $L^2$ translates.

## Main declarations

* `PontryaginDual.dualCongr`
* `PontryaginDual.mulProdEquiv`, `PontryaginDual.addProdEquiv`
* `QuotientGroup.exists_compact_image_eq`, `QuotientAddGroup.exists_compact_image_eq`
* `PontryaginDual.quotientEquivAnnihilator`, `PontryaginDual.addQuotientEquivAnnihilator`
* `PontryaginDual.mulEvalHom`, `PontryaginDual.addEvalHom`
* `PontryaginDual.exists_apply_ne_of_ne_add`, `PontryaginDual.exists_apply_ne_of_ne_mul`
* `PontryaginDual.addEvalHom_injective`, `PontryaginDual.evalHom_injective`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Pointwise

/-! ### 1. Congruence and Binary Product Duals -/

namespace PontryaginDual

section Congr

variable {G H : Type*} [Monoid G] [Monoid H] [TopologicalSpace G] [TopologicalSpace H]

/-- Contravariant transport of `PontryaginDual` along a continuous multiplicative isomorphism
`e : G ≃ₜ* H`. -/
def dualCongr (e : G ≃ₜ* H) : PontryaginDual H ≃ₜ* PontryaginDual G where
  toFun χ := χ.comp ⟨e.toMonoidHom, e.continuous_toFun⟩
  invFun γ := γ.comp ⟨e.symm.toMonoidHom, e.continuous_invFun⟩
  left_inv χ := PontryaginDual.ext fun h ↦ congrArg χ (e.apply_symm_apply h)
  right_inv γ := PontryaginDual.ext fun g ↦ congrArg γ (e.symm_apply_apply g)
  map_mul' _ _ := PontryaginDual.ext fun _ ↦ rfl
  continuous_toFun := ContinuousMonoidHom.continuous_comp_left ⟨e.toMonoidHom, e.continuous_toFun⟩
  continuous_invFun :=
    ContinuousMonoidHom.continuous_comp_left ⟨e.symm.toMonoidHom, e.continuous_invFun⟩

/-- Evaluation formula for `PontryaginDual.dualCongr`. -/
@[simp, grind =]
theorem dualCongr_apply (e : G ≃ₜ* H) (χ : PontryaginDual H) (g : G) :
    dualCongr e χ g = χ (e g) :=
  rfl

/-- Inverse evaluation formula for `PontryaginDual.dualCongr`. -/
@[simp, grind =]
theorem dualCongr_symm_apply (e : G ≃ₜ* H) (γ : PontryaginDual G) (h : H) :
    (dualCongr e).symm γ h = γ (e.symm h) :=
  rfl

end Congr

section Product

variable {G H : Type*} [Monoid G] [Monoid H] [TopologicalSpace G] [TopologicalSpace H]

/-- Topological group isomorphism between `PontryaginDual (G × H)` and
`PontryaginDual G × PontryaginDual H`. -/
def mulProdEquiv : PontryaginDual (G × H) ≃ₜ* PontryaginDual G × PontryaginDual H where
  toFun χ :=
    (χ.comp (ContinuousMonoidHom.inl G H), χ.comp (ContinuousMonoidHom.inr G H))
  invFun p := (p.1 : G →ₜ* Circle).coprod (p.2 : H →ₜ* Circle)
  left_inv χ := PontryaginDual.ext fun ⟨g, h⟩ ↦ by
    change χ (g, 1) * χ (1, h) = χ (g, h)
    rw [← _root_.map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  right_inv p := Prod.ext
    (PontryaginDual.ext fun g ↦ by
      change p.1 g * p.2 1 = p.1 g
      rw [_root_.map_one, mul_one])
    (PontryaginDual.ext fun h ↦ by
      change p.1 1 * p.2 h = p.2 h
      rw [_root_.map_one, one_mul])
  map_mul' _ _ := Prod.ext (PontryaginDual.ext fun _ ↦ rfl) (PontryaginDual.ext fun _ ↦ rfl)
  continuous_toFun :=
    (ContinuousMonoidHom.continuous_comp_left (ContinuousMonoidHom.inl G H)).prodMk
      (ContinuousMonoidHom.continuous_comp_left (ContinuousMonoidHom.inr G H))
  continuous_invFun := by
    change Continuous (fun p : PontryaginDual G × PontryaginDual H ↦
      ((p.1 : G →ₜ* Circle).coprod (p.2 : H →ₜ* Circle) : PontryaginDual (G × H)))
    rw [continuous_iff_continuousAt]
    rintro ⟨γ₀, η₀⟩
    rw [ContinuousAt, Filter.tendsto_iff_forall_eventually_mem]
    intro U hU
    rw [mem_nhds_iff] at hU
    obtain ⟨V, hVU, hVopen, hVmem⟩ := hU
    obtain ⟨K, ε, hK, hε, hball⟩ := exists_compactBall_subset_of_isOpen hVopen hVmem
    have hK₁ : IsCompact (Prod.fst '' K) := hK.image continuous_fst
    have hK₂ : IsCompact (Prod.snd '' K) := hK.image continuous_snd
    have hε2 : 0 < ε / 2 := half_pos hε
    have hnhds : compactBall γ₀ (Prod.fst '' K) (ε / 2) ×ˢ
        compactBall η₀ (Prod.snd '' K) (ε / 2) ∈ 𝓝 (γ₀, η₀) :=
      ((isOpen_compactBall γ₀ hK₁ (ε / 2)).prod (isOpen_compactBall η₀ hK₂ (ε / 2))).mem_nhds
        ⟨self_mem_compactBall _ _ hε2, self_mem_compactBall _ _ hε2⟩
    refine Filter.mem_of_superset hnhds ?_
    rintro ⟨γ, η⟩ ⟨hγ, hη⟩
    apply hVU
    apply hball
    intro ⟨x, y⟩ hxy
    have hγx := hγ x (Set.mem_image_of_mem Prod.fst hxy)
    have hηy := hη y (Set.mem_image_of_mem Prod.snd hxy)
    have hdiff :
        ((((γ : G →ₜ* Circle).coprod (η : H →ₜ* Circle) : PontryaginDual (G × H)) (x, y) :
            Circle) : ℂ) -
          ((((γ₀ : G →ₜ* Circle).coprod (η₀ : H →ₜ* Circle) : PontryaginDual (G × H)) (x, y) :
            Circle) : ℂ) =
          ((γ x : ℂ) - (γ₀ x : ℂ)) * (η y : ℂ) + (γ₀ x : ℂ) * ((η y : ℂ) - (η₀ y : ℂ)) := by
      change (γ x * η y : Circle).1 - (γ₀ x * η₀ y : Circle).1 = _
      rw [Circle.coe_mul, Circle.coe_mul]
      ring
    change ‖((((γ : G →ₜ* Circle).coprod (η : H →ₜ* Circle) : PontryaginDual (G × H)) (x, y) :
        Circle) : ℂ) -
      ((((γ₀ : G →ₜ* Circle).coprod (η₀ : H →ₜ* Circle) : PontryaginDual (G × H)) (x, y) :
        Circle) : ℂ)‖ < ε
    rw [hdiff]
    calc
      ‖((γ x : ℂ) - (γ₀ x : ℂ)) * (η y : ℂ) + (γ₀ x : ℂ) * ((η y : ℂ) - (η₀ y : ℂ))‖
          ≤ ‖((γ x : ℂ) - (γ₀ x : ℂ)) * (η y : ℂ)‖ +
              ‖(γ₀ x : ℂ) * ((η y : ℂ) - (η₀ y : ℂ))‖ := norm_add_le _ _
      _ = ‖(γ x : ℂ) - (γ₀ x : ℂ)‖ + ‖(η y : ℂ) - (η₀ y : ℂ)‖ := by
            rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, one_mul]
      _ < ε / 2 + ε / 2 := add_lt_add hγx hηy
      _ = ε := add_halves ε

/-- Forward evaluation formula for `PontryaginDual.mulProdEquiv`. -/
@[simp, grind =]
theorem mulProdEquiv_apply (χ : PontryaginDual (G × H)) :
    mulProdEquiv χ =
      (χ.comp (ContinuousMonoidHom.inl G H), χ.comp (ContinuousMonoidHom.inr G H)) :=
  rfl

/-- Inverse evaluation formula for `PontryaginDual.mulProdEquiv`. -/
@[simp, grind =]
theorem mulProdEquiv_symm_apply (p : PontryaginDual G × PontryaginDual H) (x : G) (y : H) :
    mulProdEquiv.symm p (x, y) = p.1 x * p.2 y :=
  rfl

end Product

section AddProduct

variable {G H : Type*} [AddMonoid G] [AddMonoid H] [TopologicalSpace G] [TopologicalSpace H]

/-- Additive product dual isomorphism: `PontryaginDual (Multiplicative (G × H))` is
topologically isomorphic to `PontryaginDual (Multiplicative G) × PontryaginDual (Multiplicative H)`.
-/
def addProdEquiv :
    PontryaginDual (Multiplicative (G × H)) ≃ₜ*
      PontryaginDual (Multiplicative G) × PontryaginDual (Multiplicative H) :=
  let e : Multiplicative (G × H) ≃ₜ* Multiplicative G × Multiplicative H :=
    { toFun := fun x ↦ (Multiplicative.ofAdd x.toAdd.1, Multiplicative.ofAdd x.toAdd.2)
      invFun := fun p ↦ Multiplicative.ofAdd (p.1.toAdd, p.2.toAdd)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_id
      continuous_invFun := continuous_id }
  (dualCongr e.symm).trans mulProdEquiv

/-- Forward evaluation formula for `PontryaginDual.addProdEquiv`. -/
@[simp, grind =]
theorem addProdEquiv_apply (χ : PontryaginDual (Multiplicative (G × H))) :
    addProdEquiv χ =
      (χ.comp
          ⟨{ toFun := fun x ↦ Multiplicative.ofAdd (x.toAdd, (0 : H))
             map_one' := rfl
             map_mul' := fun x y ↦ by
               rw [← ofAdd_add, toAdd_mul, Prod.mk_add_mk, add_zero] },
            (continuous_ofAdd : Continuous (Multiplicative.ofAdd : G × H → _)).comp
              ((continuous_toAdd : Continuous (Multiplicative.toAdd : Multiplicative G → G)).prodMk
                (continuous_const : Continuous fun _ : Multiplicative G ↦ (0 : H)))⟩,
        χ.comp
          ⟨{ toFun := fun y ↦ Multiplicative.ofAdd ((0 : G), y.toAdd)
             map_one' := rfl
             map_mul' := fun x y ↦ by
               rw [← ofAdd_add, toAdd_mul, Prod.mk_add_mk, zero_add] },
            ((continuous_ofAdd : Continuous (Multiplicative.ofAdd : G × H → _)).comp
              ((continuous_const.prodMk continuous_toAdd :
                Continuous (fun y : Multiplicative H ↦ ((0 : G), y.toAdd)))))⟩) := by
  ext <;> rfl

/-- Inverse evaluation formula for `PontryaginDual.addProdEquiv`. -/
@[simp, grind =]
theorem addProdEquiv_symm_apply
    (p : PontryaginDual (Multiplicative G) × PontryaginDual (Multiplicative H)) (x : G) (y : H) :
    addProdEquiv.symm p (.ofAdd (x, y)) = p.1 (.ofAdd x) * p.2 (.ofAdd y) :=
  rfl

end AddProduct

end PontryaginDual

/-! ### 2. Compact Lifting and Quotient-Annihilator Duality -/

namespace QuotientGroup

/-- On a locally compact topological group `G` and a closed subgroup `H ≤ G`, every compact subset
`K'` of `G ⧸ H` is the quotient image of a compact subset `K ⊆ G`. -/
@[to_additive
/-- On a locally compact topological additive group `G` and a closed subgroup `H ≤ G`, every compact
subset `K'` of `G ⧸ H` is the quotient image of a compact subset `K ⊆ G`. -/]
theorem exists_compact_image_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] {H : Subgroup G} (hH : IsClosed (H : Set G))
    {K' : Set (G ⧸ H)} (hK' : IsCompact K') :
    ∃ K : Set G, IsCompact K ∧ QuotientGroup.mk '' K = K' := by
  classical
  have : IsClosed (H : Set G) := hH
  have : T2Space (G ⧸ H) := inferInstance
  obtain ⟨C, hC_comp, hC_nhds⟩ := exists_compact_mem_nhds (1 : G)
  have hC_int : (1 : G) ∈ interior C := mem_interior_iff_mem_nhds.mpr hC_nhds
  let U : G → Set (G ⧸ H) := fun x ↦ QuotientGroup.mk '' (x • interior C)
  have hU_open : ∀ x : G, IsOpen (U x) := fun x ↦
    QuotientGroup.isOpenMap_coe _ (isOpen_interior.leftCoset x)
  have hU_cov : K' ⊆ ⋃ x : G, U x := by
    intro q _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    refine Set.mem_iUnion.mpr ⟨x, x, ?_, rfl⟩
    exact ⟨1, hC_int, by simp⟩
  obtain ⟨t, ht_cov⟩ := hK'.elim_finite_subcover U hU_open hU_cov
  let L : Set G := ⋃ x ∈ t, x • C
  have hL_comp : IsCompact L := t.isCompact_biUnion fun x _ ↦ hC_comp.smul x
  have hK'_sub : K' ⊆ QuotientGroup.mk '' L := by
    intro q hq
    obtain ⟨x, hxt, y, hy, rfl⟩ := Set.mem_iUnion₂.mp (ht_cov hq)
    rcases hy with ⟨c, hc, rfl⟩
    exact ⟨x • c, Set.mem_iUnion₂.mpr ⟨x, hxt, ⟨c, interior_subset hc, rfl⟩⟩, rfl⟩
  refine ⟨L ∩ QuotientGroup.mk ⁻¹' K', ?_, ?_⟩
  · exact hL_comp.inter_right (hK'.isClosed.preimage QuotientGroup.continuous_mk)
  · ext q
    constructor
    · rintro ⟨x, ⟨_, hxq⟩, rfl⟩
      exact hxq
    · intro hq
      obtain ⟨x, hxL, hxq⟩ := hK'_sub hq
      exact ⟨x, ⟨hxL, by simpa [hxq] using hq⟩, hxq⟩

end QuotientGroup

namespace PontryaginDual

section Quotient

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

/-- Quotient-annihilator topological group isomorphism: for a closed subgroup `H` of a locally
compact abelian group `G`, `PontryaginDual (G ⧸ H) ≃ₜ* PontryaginDual.dualAnnihilator H`. -/
def quotientEquivAnnihilator {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    PontryaginDual (G ⧸ H) ≃ₜ* PontryaginDual.dualAnnihilator H where
  toFun φ :=
    ⟨φ.comp ⟨QuotientGroup.mk' H, QuotientGroup.continuous_mk⟩,
      mem_dualAnnihilator_iff.mpr fun x hx ↦ by
        change φ (QuotientGroup.mk x) = 1
        have hq : (QuotientGroup.mk x : G ⧸ H) = 1 :=
          QuotientGroup.eq.mpr (by simpa using H.inv_mem hx)
        rw [hq, _root_.map_one]⟩
  invFun χ :=
    ({ toMonoidHom := QuotientGroup.lift H (χ.1 : G →* Circle) fun x hx ↦
         MonoidHom.mem_ker.mpr ((mem_dualAnnihilator_iff.mp χ.2) x hx)
       continuous_toFun := by
         rw [(QuotientGroup.isQuotientMap_mk H).continuous_iff]
         exact ContinuousMapClass.map_continuous χ.1 } : PontryaginDual (G ⧸ H))
  left_inv φ := PontryaginDual.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rfl
  right_inv χ := Subtype.ext (PontryaginDual.ext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (PontryaginDual.ext fun _ ↦ rfl)
  continuous_toFun :=
    (ContinuousMonoidHom.continuous_comp_left
      ⟨QuotientGroup.mk' H, QuotientGroup.continuous_mk⟩).subtype_mk _
  continuous_invFun := by
    change Continuous (fun χ : PontryaginDual.dualAnnihilator H ↦
      ({ toMonoidHom := QuotientGroup.lift H (χ.1 : G →* Circle) fun x hx ↦
           MonoidHom.mem_ker.mpr ((mem_dualAnnihilator_iff.mp χ.2) x hx)
         continuous_toFun := by
           rw [(QuotientGroup.isQuotientMap_mk H).continuous_iff]
           exact ContinuousMapClass.map_continuous χ.1 } : PontryaginDual (G ⧸ H)))
    rw [continuous_iff_continuousAt]
    intro χ₀
    rw [ContinuousAt, Filter.tendsto_iff_forall_eventually_mem]
    intro U hU
    rw [mem_nhds_iff] at hU
    obtain ⟨V, hVU, hVopen, hVmem⟩ := hU
    obtain ⟨K', ε, hK', hε, hball⟩ := exists_compactBall_subset_of_isOpen hVopen hVmem
    obtain ⟨K, hK, hK_eq⟩ := QuotientGroup.exists_compact_image_eq hH hK'
    have hnhds : Subtype.val ⁻¹' compactBall χ₀.1 K ε ∈ 𝓝 χ₀ :=
      ((isOpen_compactBall χ₀.1 hK ε).preimage continuous_subtype_val).mem_nhds
        (self_mem_compactBall χ₀.1 K hε)
    refine Filter.mem_of_superset hnhds ?_
    intro χ hχ
    apply hVU
    apply hball
    intro q hq
    rw [← hK_eq] at hq
    obtain ⟨x, hxK, rfl⟩ := hq
    exact hχ x hxK

/-- Forward evaluation formula for `PontryaginDual.quotientEquivAnnihilator`. -/
@[simp, grind =]
theorem quotientEquivAnnihilator_apply {H : Subgroup G} (hH : IsClosed (H : Set G))
    (φ : PontryaginDual (G ⧸ H)) (x : G) :
    (quotientEquivAnnihilator hH φ).1 x = φ (QuotientGroup.mk x) :=
  rfl

/-- Inverse evaluation formula for `PontryaginDual.quotientEquivAnnihilator`. -/
@[simp, grind =]
theorem quotientEquivAnnihilator_symm_apply {H : Subgroup G} (hH : IsClosed (H : Set G))
    (χ : PontryaginDual.dualAnnihilator H) (x : G) :
    (quotientEquivAnnihilator hH).symm χ (QuotientGroup.mk x) = χ.1 x :=
  rfl

end Quotient

section AddQuotient

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G]

/-- Additive quotient-annihilator topological group isomorphism: for a closed subgroup `H` of a
locally compact additive abelian group `G`,
`PontryaginDual (Multiplicative (G ⧸ H)) ≃ₜ* PontryaginDual.dualAnnihilator H.toSubgroup`. -/
def addQuotientEquivAnnihilator {H : AddSubgroup G} (hH : IsClosed (H : Set G)) :
    PontryaginDual (Multiplicative (G ⧸ H)) ≃ₜ* PontryaginDual.dualAnnihilator H.toSubgroup :=
  let toMulQuot : G ⧸ H →+ Additive (Multiplicative G ⧸ H.toSubgroup) :=
    QuotientAddGroup.lift H
      { toFun := fun x ↦ Additive.ofMul (QuotientGroup.mk (Multiplicative.ofAdd x))
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
      fun x hx ↦ by
        rw [AddMonoidHom.mem_ker]
        change Additive.ofMul (QuotientGroup.mk (Multiplicative.ofAdd x)) = 0
        have hq : (QuotientGroup.mk (Multiplicative.ofAdd x) :
            Multiplicative G ⧸ H.toSubgroup) = 1 :=
          QuotientGroup.eq.mpr (by simpa [Multiplicative.mem_toSubgroup] using H.neg_mem hx)
        rw [hq]; rfl
  let ofMulQuot : Multiplicative G ⧸ H.toSubgroup →* Multiplicative (G ⧸ H) :=
    QuotientGroup.lift H.toSubgroup
      { toFun := fun x ↦ Multiplicative.ofAdd (QuotientAddGroup.mk x.toAdd)
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
      fun x hx ↦ by
        rw [MonoidHom.mem_ker]
        change Multiplicative.ofAdd (QuotientAddGroup.mk x.toAdd) = 1
        have hx' : x.toAdd ∈ H := (Multiplicative.mem_toSubgroup H x).mp hx
        have hq : (QuotientAddGroup.mk x.toAdd : G ⧸ H) = 0 :=
          QuotientAddGroup.eq.mpr (by simpa using H.neg_mem hx')
        rw [hq]; rfl
  let e : Multiplicative (G ⧸ H) ≃ₜ* Multiplicative G ⧸ H.toSubgroup :=
    { toFun := fun q ↦ Additive.toMul (toMulQuot q.toAdd)
      invFun := ofMulQuot
      left_inv := fun q ↦ by
        obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective q.toAdd
        apply Multiplicative.toAdd.injective
        change Multiplicative.toAdd (ofMulQuot (Additive.toMul (toMulQuot q.toAdd))) = q.toAdd
        rw [← hx]; rfl
      right_inv := fun q ↦ by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; rfl
      map_mul' := fun q₁ q₂ ↦ by
        change Additive.toMul (toMulQuot (q₁.toAdd + q₂.toAdd)) = _
        rw [map_add]; rfl
      continuous_toFun := by
        change Continuous
          ((fun x : G ⧸ H ↦ Additive.toMul (toMulQuot x)) ∘
            (Multiplicative.toAdd : Multiplicative (G ⧸ H) → G ⧸ H))
        refine Continuous.comp ?_ continuous_toAdd
        rw [(QuotientAddGroup.isQuotientMap_mk H).continuous_iff]
        exact QuotientGroup.continuous_mk.comp
          (continuous_ofAdd : Continuous (Multiplicative.ofAdd : G → Multiplicative G))
      continuous_invFun := by
        rw [(QuotientGroup.isQuotientMap_mk H.toSubgroup).continuous_iff]
        exact (continuous_ofAdd : Continuous (Multiplicative.ofAdd : G ⧸ H → _)).comp
          (QuotientAddGroup.continuous_mk.comp
            (continuous_toAdd : Continuous (Multiplicative.toAdd : Multiplicative G → G))) }
  (dualCongr e.symm).trans
    (quotientEquivAnnihilator (H := H.toSubgroup)
      (show IsClosed (H.toSubgroup : Set (Multiplicative G)) from hH))

/-- Forward evaluation formula for `PontryaginDual.addQuotientEquivAnnihilator`. -/
@[simp, grind =]
theorem addQuotientEquivAnnihilator_apply {H : AddSubgroup G} (hH : IsClosed (H : Set G))
    (φ : PontryaginDual (Multiplicative (G ⧸ H))) (x : G) :
    (addQuotientEquivAnnihilator hH φ).1 (.ofAdd x) = φ (.ofAdd (QuotientAddGroup.mk x)) :=
  rfl

/-- Inverse evaluation formula for `PontryaginDual.addQuotientEquivAnnihilator`. -/
@[simp, grind =]
theorem addQuotientEquivAnnihilator_symm_apply {H : AddSubgroup G} (hH : IsClosed (H : Set G))
    (χ : PontryaginDual.dualAnnihilator H.toSubgroup) (x : G) :
    (addQuotientEquivAnnihilator hH).symm χ (.ofAdd (QuotientAddGroup.mk x)) = χ.1 (.ofAdd x) :=
  rfl

end AddQuotient

/-! ### 3. Canonical Double-Dual Evaluation Homomorphism -/

section EvalHom

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [LocallyCompactSpace G]

/-- Canonical continuous evaluation homomorphism `G →ₜ* PontryaginDual (PontryaginDual G)`
sending `g` to `χ ↦ χ g`. -/
def mulEvalHom : G →ₜ* PontryaginDual (PontryaginDual G) where
  toFun g :=
    { toFun := fun χ ↦ χ g
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_eval_const (F := G →ₜ* Circle) g }
  map_one' := PontryaginDual.ext fun χ ↦ _root_.map_one χ
  map_mul' g₁ g₂ := PontryaginDual.ext fun χ ↦ _root_.map_mul χ g₁ g₂
  continuous_toFun := by
    refine ContinuousMonoidHom.continuous_of_continuous_uncurry _ ?_
    exact (continuous_eval (F := G →ₜ* Circle)).comp continuous_swap

/-- Evaluation formula for `PontryaginDual.mulEvalHom`. -/
@[simp, grind =]
theorem mulEvalHom_apply (g : G) (χ : PontryaginDual G) : mulEvalHom g χ = χ g :=
  rfl

end EvalHom

section AddEvalHom

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [LocallyCompactSpace G]

/-- Additive canonical evaluation homomorphism
`G →ₜ+ Additive (PontryaginDual (PontryaginDual (Multiplicative G)))` sending `x` to
`χ ↦ χ (.ofAdd x)`. -/
def addEvalHom : G →ₜ+ Additive (PontryaginDual (PontryaginDual (Multiplicative G))) where
  toFun x := Additive.ofMul (mulEvalHom (Multiplicative.ofAdd x))
  map_zero' := by simp
  map_add' x y := by
    change Additive.ofMul (mulEvalHom (Multiplicative.ofAdd x * Multiplicative.ofAdd y)) = _
    rw [_root_.map_mul]
    rfl
  continuous_toFun := (map_continuous (mulEvalHom (G := Multiplicative G))).comp continuous_ofAdd

/-- Evaluation formula for `PontryaginDual.addEvalHom`. -/
@[simp, grind =]
theorem addEvalHom_apply (x : G) (χ : PontryaginDual (Multiplicative G)) :
    Additive.toMul (addEvalHom x) χ = χ (.ofAdd x) :=
  rfl

end AddEvalHom

/-! ### 4. Gelfand–Raikov Character Separation -/

section CharacterSeparation

/-- **Gelfand–Raikov character separation** (additive form): on any locally compact Hausdorff
abelian additive group `G`, continuous characters separate distinct points. -/
theorem exists_apply_ne_of_ne_add {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] {x y : G} (hxy : x ≠ y) :
    ∃ χ : PontryaginDual (Multiplicative G), χ (.ofAdd x) ≠ χ (.ofAdd y) := by
  let h₀ : G := x - y
  have hh₀ : h₀ ≠ 0 := sub_ne_zero.mpr hxy
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace (PontryaginDual (Multiplicative G)) := borel _
  have _ : BorelSpace (PontryaginDual (Multiplicative G)) := ⟨rfl⟩
  let m : Measure G := Measure.addHaar
  have hsub_cont : Continuous (fun p : G × G ↦ p.1 - p.2) := continuous_fst.sub continuous_snd
  have hV_mem : (fun p : G × G ↦ p.1 - p.2) ⁻¹' {h₀}ᶜ ∈ 𝓝 ((0 : G), (0 : G)) :=
    (isClosed_singleton.isOpen_compl.preimage hsub_cont).mem_nhds (by simp [hh₀.symm])
  rw [nhds_prod_eq, Filter.mem_prod_self_iff] at hV_mem
  obtain ⟨V, hV_nhds, hV_sub⟩ := hV_mem
  obtain ⟨V₀, hV₀_sub, hV₀_open, h0V₀⟩ := mem_nhds_iff.mp hV_nhds
  obtain ⟨K, hK_comp, h0K_int, hKV₀⟩ := exists_compact_subset hV₀_open h0V₀
  obtain ⟨u, hu0, hu_out, hu_supp, _⟩ :=
    exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (0 : G)))
      isOpen_interior.isClosed_compl
      (Set.disjoint_compl_right_iff_subset.mpr (Set.singleton_subset_iff.mpr h0K_int))
  let gfun : G → ℂ := fun z ↦ (u z : ℂ)
  have hg_cont : Continuous gfun := Complex.continuous_ofReal.comp u.continuous
  have hg_supp : HasCompactSupport gfun := hu_supp.comp_left Complex.ofReal_zero
  have hg_mem : MemLp gfun 2 m := hg_cont.memLp_of_hasCompactSupport hg_supp
  let g : Lp ℂ 2 m := hg_mem.toLp gfun
  have hg_norm_pos : 0 < ‖g‖ := by
    have hsq_eq : (‖g‖ ^ 2 : ℂ) = ∫ z, (u z * u z : ℂ) ∂m := by
      have hself : (‖g‖ ^ 2 : ℂ) = ⟪g, g⟫_ℂ := by simp [Complex.coe_algebraMap]
      rw [hself, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg_mem.coeFn_toLp] with z hz
      rw [hz, RCLike.inner_apply]
      simp [gfun]
    have hint_pos : 0 < ∫ z, u z * u z ∂m :=
      (u.continuous.mul u.continuous).integral_pos_of_hasCompactSupport_nonneg_ne_zero
        hu_supp.mul_left (fun _ ↦ mul_self_nonneg _)
        (x := 0) (by simp [hu0 (Set.mem_singleton 0)])
    have hreal : (∫ z, (u z * u z : ℂ) ∂m) = ((∫ z, u z * u z ∂m : ℝ) : ℂ) := by
      simpa using (Complex.ofRealCLM.integral_comp_comm
        ((u.continuous.mul u.continuous).integrable_of_hasCompactSupport hu_supp.mul_left))
    have hnorm_sq : ‖g‖ ^ 2 = ∫ z, u z * u z ∂m :=
      Complex.ofReal_injective (by simpa using hsq_eq.trans hreal)
    refine lt_of_le_of_ne (norm_nonneg g) (Ne.symm fun h0 ↦ ?_)
    rw [h0, sq, mul_zero] at hnorm_sq
    exact hint_pos.ne hnorm_sq
  have hinner_zero : ⟪m.translateLp 2 (-h₀) g, g⟫_ℂ = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [m.coeFn_translateLp (-h₀) g,
      (measurePreserving_add_right m (-h₀)).quasiMeasurePreserving.ae_eq_comp hg_mem.coeFn_toLp,
      hg_mem.coeFn_toLp] with z hz1 hz2 hz3
    have htr : (m.translateLp 2 (-h₀) g) z = gfun (z - h₀) := by
      simpa [Function.comp_apply, sub_eq_add_neg] using hz1.trans hz2
    rw [RCLike.inner_apply, htr, hz3]
    by_cases hzm : z ∈ interior K
    · have hzV : z ∈ V := hV₀_sub (hKV₀ (interior_subset hzm))
      have hsub_not : z - h₀ ∉ interior K := by
        intro hmem
        have hzsubV : z - h₀ ∈ V := hV₀_sub (hKV₀ (interior_subset hmem))
        have hbad := hV_sub (Set.mk_mem_prod hzV hzsubV)
        apply hbad
        simp
      have hu_eq0 : u (z - h₀) = 0 := hu_out hsub_not
      simp [gfun, hu_eq0]
    · have hu_eq0 : u z = 0 := hu_out hzm
      simp [gfun, hu_eq0]
  obtain ⟨σ, -, hσ_mass, hσ_eq⟩ := exists_spectralMeasure_l2_translate m g
  by_contra hall
  push Not at hall
  have hconst : ∀ χ : PontryaginDual (Multiplicative G), (χ (.ofAdd h₀) : ℂ) = 1 := fun χ ↦ by
    have hxy_eq : χ (.ofAdd x) = χ (.ofAdd y) := hall χ
    have hsub : Multiplicative.ofAdd h₀ =
        Multiplicative.ofAdd x * (Multiplicative.ofAdd y)⁻¹ :=
      div_eq_mul_inv (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
    rw [hsub, _root_.map_mul, map_inv, hxy_eq, mul_inv_cancel, Circle.coe_one]
  have h1 : ∫ χ, (χ (.ofAdd h₀) : ℂ) ∂σ.toMeasure = (‖g‖ ^ 2 : ℝ) := by
    simp only [hconst, integral_const, mul_one, Complex.real_smul]
    exact congrArg ((↑) : ℝ → ℂ) hσ_mass
  have h0 : ∫ χ, (χ (.ofAdd h₀) : ℂ) ∂σ.toMeasure = 0 := (hσ_eq h₀).trans hinner_zero
  have hsq : ‖g‖ ^ 2 = 0 := Complex.ofReal_injective (h1.symm.trans h0)
  exact (sq_pos_of_pos hg_norm_pos).ne' hsq

/-- Injectivity of the additive double-dual evaluation homomorphism `PontryaginDual.addEvalHom`
for every locally compact Hausdorff abelian additive group. -/
theorem addEvalHom_injective {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] :
    Function.Injective (addEvalHom (G := G)) := by
  intro x y hxy
  by_contra hne
  obtain ⟨χ, hχ⟩ := exists_apply_ne_of_ne_add hne
  apply hχ
  have hval := congrArg
    (fun z : Additive (PontryaginDual (PontryaginDual (Multiplicative G))) ↦ Additive.toMul z χ) hxy
  simpa [addEvalHom_apply] using hval

/-- **Gelfand–Raikov character separation** (multiplicative form): on any locally compact
Hausdorff abelian group `G`, continuous characters separate distinct points. -/
theorem exists_apply_ne_of_ne_mul {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] {x y : G} (hxy : x ≠ y) :
    ∃ χ : PontryaginDual G, χ x ≠ χ y := by
  have : T2Space (Additive G) := ‹T2Space G›
  have hxy' : Additive.ofMul x ≠ Additive.ofMul y := fun h ↦ hxy (Additive.ofMul.injective h)
  obtain ⟨χ, hχ⟩ := exists_apply_ne_of_ne_add hxy'
  let e : Multiplicative (Additive G) ≃ₜ* G :=
    { toFun := fun z ↦ Additive.toMul z.toAdd
      invFun := fun z ↦ Multiplicative.ofAdd (Additive.ofMul z)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_id
      continuous_invFun := continuous_id }
  refine ⟨dualCongr e.symm χ, ?_⟩
  change χ (.ofAdd (.ofMul x)) ≠ χ (.ofAdd (.ofMul y))
  exact hχ

/-- Injectivity of the double-dual evaluation homomorphism `PontryaginDual.mulEvalHom` for every
locally compact Hausdorff abelian group. -/
theorem evalHom_injective {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] :
    Function.Injective (mulEvalHom (G := G)) := by
  intro x y hxy
  by_contra hne
  obtain ⟨χ, hχ⟩ := exists_apply_ne_of_ne_mul hne
  exact hχ (DFunLike.congr_fun hxy χ)

end CharacterSeparation

/-! ### 5. Nontrivial Witnesses -/

section Witnesses

/-- Nontrivial witness for `PontryaginDual.mulProdEquiv` on `Circle × Circle`: the characters
`mulProdEquiv.symm (id, 1)` and `mulProdEquiv.symm (1, id)` are distinct. -/
theorem prodEquiv_circle_witness :
    (mulProdEquiv.symm (ContinuousMonoidHom.id Circle, (1 : PontryaginDual Circle)) :
        PontryaginDual (Circle × Circle)) ≠
      mulProdEquiv.symm ((1 : PontryaginDual Circle), ContinuousMonoidHom.id Circle) := by
  intro h
  have hval := DFunLike.congr_fun h (-1, 1)
  rw [mulProdEquiv_symm_apply, mulProdEquiv_symm_apply] at hval
  change ((-1 : Circle) * 1 : Circle) = (1 * (1 : Circle) : Circle) at hval
  have hcoe := congrArg (Subtype.val : Circle → ℂ) hval
  change ((-1 : Circle) : ℂ) * 1 = 1 * 1 at hcoe
  norm_num at hcoe

/-- Concrete character separation witness on `ℝ` and `Multiplicative ℝ`. -/
theorem evalHom_multiplicativeReal_witness :
    ∃ χ : PontryaginDual (Multiplicative ℝ),
      χ (.ofAdd (1 : ℝ)) ≠ χ (.ofAdd (0 : ℝ)) ∧
      mulEvalHom (Multiplicative.ofAdd (1 : ℝ)) ≠ mulEvalHom (Multiplicative.ofAdd (0 : ℝ)) := by
  refine ⟨realExpChar Real.pi, ?_, ?_⟩
  · intro h
    have hcoe := congrArg (Subtype.val : Circle → ℂ) h
    simp only [realExpChar_apply, toAdd_ofAdd, mul_one, mul_zero, Circle.exp_zero, Circle.coe_one,
      Circle.coe_exp, Complex.exp_pi_mul_I] at hcoe
    norm_num at hcoe
  · intro h
    have hval := DFunLike.congr_fun h (realExpChar Real.pi)
    have hcoe := congrArg (Subtype.val : Circle → ℂ) hval
    simp only [mulEvalHom_apply, realExpChar_apply, toAdd_ofAdd, mul_one, mul_zero, Circle.exp_zero,
      Circle.coe_one, Circle.coe_exp, Complex.exp_pi_mul_I] at hcoe
    norm_num at hcoe

/-- Concrete quotient-annihilator witness for `ℤ ≤ ℝ`: `realExpChar (2 * π)` lies in the dual
annihilator of `AddSubgroup.zmultiples (1 : ℝ)` and descends via `addQuotientEquivAnnihilator` to
a nontrivial character of `ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)`. -/
theorem addQuotientEquivAnnihilator_zmultiples_witness :
    ∃ (hZ : IsClosed ((AddSubgroup.zmultiples (1 : ℝ) : AddSubgroup ℝ) : Set ℝ))
      (χ : PontryaginDual.dualAnnihilator (AddSubgroup.zmultiples (1 : ℝ)).toSubgroup),
      (addQuotientEquivAnnihilator hZ).symm χ
        (.ofAdd (QuotientAddGroup.mk (1 / 2 : ℝ))) = -1 := by
  have hZ : IsClosed ((AddSubgroup.zmultiples (1 : ℝ) : AddSubgroup ℝ) : Set ℝ) := by
    rw [← isOpen_compl_iff]
    have hcomp : ((AddSubgroup.zmultiples (1 : ℝ) : AddSubgroup ℝ) : Set ℝ)ᶜ =
        ⋃ k : ℤ, Set.Ioo (k : ℝ) (k + 1 : ℝ) := by
      ext x
      simp only [Set.mem_compl_iff, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul,
        mul_one, Set.mem_iUnion, Set.mem_Ioo]
      constructor
      · intro hx
        refine ⟨Int.floor x, lt_of_le_of_ne (Int.floor_le x) (fun h ↦ hx ⟨Int.floor x, h⟩),
          Int.lt_floor_add_one x⟩
      · rintro ⟨k, hk1, hk2⟩ ⟨m, rfl⟩
        have hm1 : k < m := Int.cast_lt.mp hk1
        have hm2 : m < k + 1 := by exact_mod_cast hk2
        omega
    rw [hcomp]
    exact isOpen_iUnion fun _ ↦ isOpen_Ioo
  let χ₀ : PontryaginDual (Multiplicative ℝ) := realExpChar (2 * Real.pi)
  have hχ₀ : χ₀ ∈ dualAnnihilator (AddSubgroup.zmultiples (1 : ℝ)).toSubgroup := by
    rw [mem_dualAnnihilator_iff]
    intro x hx
    rw [Multiplicative.mem_toSubgroup, AddSubgroup.mem_zmultiples_iff] at hx
    obtain ⟨k, hk⟩ := hx
    have hx' : x = Multiplicative.ofAdd (k : ℝ) := by
      apply Multiplicative.toAdd.injective
      simpa [zsmul_eq_mul, mul_one] using hk.symm
    rw [hx']
    apply Circle.ext
    simp only [χ₀, realExpChar_apply, toAdd_ofAdd, Circle.coe_exp, Circle.coe_one]
    rw [show ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I = k * (2 * Real.pi * Complex.I) by
      push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  refine ⟨hZ, ⟨χ₀, hχ₀⟩, ?_⟩
  rw [addQuotientEquivAnnihilator_symm_apply]
  apply Circle.ext
  simp only [χ₀, realExpChar_apply, toAdd_ofAdd, Circle.coe_exp, Circle.coe_neg, Circle.coe_one]
  rw [show ((2 * Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I by
    push_cast; ring]
  exact Complex.exp_pi_mul_I

end Witnesses

end PontryaginDual

end
