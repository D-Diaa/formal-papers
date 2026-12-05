module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.SurfaceMappingClass.DehnNielsenBaer
public import PaperLib.Topology.SurfaceMappingClass.SurfaceGroupTorelli

import PaperLib.Algebra.Order.LeftOrderable
import PaperLib.GroupTheory.FreeGroup.FoxCalculus
import PaperLib.GroupTheory.LimitGroup.BiOrderability
import PaperLib.Topology.Surface.SurfaceGroup
import PaperLib.Topology.SurfaceMappingClass.CyclicExtRigidity
import PaperLib.Topology.SurfaceMappingClass.SerreResolution
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

/-!
# Ivanov's Torelli Torsion-Freeness Theorem for Bordered Orientable Surface Groups

Canonical missing-pillar megatheorem establishing Ivanov's Torelli torsion-freeness theorem for
bordered orientable surface groups `TauCeti.SurfaceGroup.Orientable g r` with `r ≤ 1` boundary
components, together with its standard `@[megatheorem_corollary]` consequences:

1. **Canonical megatheorem**:
   - `TauCeti.SurfaceGroup.Orientable.ivanov_isMulTorsionFree_cappedTorelliSubgroup`: for every
     genus `g : ℕ` and boundary count `r ≤ 1`, the capped homological Torelli subgroup
     `cappedTorelliSubgroup g r ≤ peripheralOuterSubgroup g r` is torsion-free.
2. **Torelli rigidity & finite-subgroup corollaries on `Orientable g r` (`r ≤ 1`)**:
   - `eq_one_of_isOfFinOrder_of_mem_cappedTorelliSubgroup`,
     `cappedHomologyRep_ne_one_of_ne_one_of_isOfFinOrder`,
     `eq_bot_of_finite_subgroup_cappedTorelliSubgroup`,
     `inf_cappedTorelliSubgroup_eq_bot_of_finite`,
     `injective_domRestrict_cappedHomologyRep_of_finite`.
   - Universe-polymorphic transfer along any injective `Θ : G →* peripheralOuterSubgroup g r`:
     `isMulTorsionFree_torelliSubgroup_comp_of_injective`,
     `eq_one_of_isOfFinOrder_of_comp_eq_one_of_injective`,
     `eq_bot_of_finite_subgroup_torelliSubgroup_comp_of_injective`,
     `injective_domRestrict_comp_of_finite_of_injective`.
   - Specialization to `orientedPeripheralOuterSubgroup g r`:
     `isMulTorsionFree_orientedCappedTorelliSubgroup`,
     `injective_domRestrict_orientedCappedHomologyRep_of_finite`.
3. **Serre level-`ℓ` congruence torsion-freeness and finite-subgroup bounds (`r ≤ 1`, `3 ≤ ℓ`)**:
   - `isMulTorsionFree_comap_principalCongruenceSubgroupZMod`,
     `normal_finiteIndex_isMulTorsionFree_comap_principalCongruenceSubgroupZMod`,
     `injective_domRestrict_modZMod_cappedHomologyRep_of_finite`,
     `card_subgroup_dvd_card_gl_zmod`, `orderOf_dvd_card_gl_zmod`,
     `exists_normal_finiteIndex_isMulTorsionFree_peripheralOuterSubgroup`.
4. **Closed topological surface `homologicalTorelliSubgroup` corollaries**:
   - `Homeomorph.MappingClassGroup.toAbelianizationAut_ne_one_of_ne_one_of_isOfFinOrder`,
     `eq_bot_of_finite_subgroup_homologicalTorelliSubgroup`,
     `inf_homologicalTorelliSubgroup_eq_bot_of_finite`,
     `eq_bot_of_finite_subgroup_torelliSubgroup_of_le_homologicalTorelliSubgroup`.

## Main declarations

- `TauCeti.SurfaceGroup.Orientable.ivanov_isMulTorsionFree_cappedTorelliSubgroup`
- `TauCeti.SurfaceGroup.Orientable.eq_one_of_isOfFinOrder_of_mem_cappedTorelliSubgroup`,
  `cappedHomologyRep_ne_one_of_ne_one_of_isOfFinOrder`,
  `eq_bot_of_finite_subgroup_cappedTorelliSubgroup`,
  `inf_cappedTorelliSubgroup_eq_bot_of_finite`,
  `injective_domRestrict_cappedHomologyRep_of_finite`
- `TauCeti.SurfaceGroup.Orientable.isMulTorsionFree_torelliSubgroup_comp_of_injective`,
  `eq_one_of_isOfFinOrder_of_comp_eq_one_of_injective`,
  `eq_bot_of_finite_subgroup_torelliSubgroup_comp_of_injective`,
  `injective_domRestrict_comp_of_finite_of_injective`
- `TauCeti.SurfaceGroup.Orientable.isMulTorsionFree_orientedCappedTorelliSubgroup`,
  `injective_domRestrict_orientedCappedHomologyRep_of_finite`
- `TauCeti.SurfaceGroup.Orientable.isMulTorsionFree_comap_principalCongruenceSubgroupZMod`,
  `normal_finiteIndex_isMulTorsionFree_comap_principalCongruenceSubgroupZMod`,
  `injective_domRestrict_modZMod_cappedHomologyRep_of_finite`,
  `card_subgroup_dvd_card_gl_zmod`, `orderOf_dvd_card_gl_zmod`,
  `exists_normal_finiteIndex_isMulTorsionFree_peripheralOuterSubgroup`
- `Homeomorph.MappingClassGroup.toAbelianizationAut_ne_one_of_ne_one_of_isOfFinOrder`,
  `eq_bot_of_finite_subgroup_homologicalTorelliSubgroup`,
  `inf_homologicalTorelliSubgroup_eq_bot_of_finite`,
  `eq_bot_of_finite_subgroup_torelliSubgroup_of_le_homologicalTorelliSubgroup`
-/

namespace TauCeti.SurfaceGroup.Orientable

section FoxResolution

open scoped commutatorElement
open _root_.MonoidAlgebra (of single mapDomainRingHom)
open FreeGroup (foxDeriv foxGroupDeriv)

private abbrev MA (H : Type*) := MonoidAlgebra ℤ H

private noncomputable abbrev aug (H : Type*) [Monoid H] := MonoidAlgebra.augmentation ℤ H

private theorem noZeroDivisors_monoidAlgebra_of_isLeftOrderable {G : Type*} [Group G]
    (h : Group.IsLeftOrderable G) : NoZeroDivisors (MA G) := by
  obtain ⟨_, _⟩ := h
  have : TwoUniqueProds G := TwoUniqueProds.of_covariant_right
  have : UniqueProds G := TwoUniqueProds.toUniqueProds G
  exact inferInstance

private theorem augmentation_of {G : Type*} [Monoid G] (g : G) : aug G (of ℤ G g) = 1 := by
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.augmentation_single]

private theorem mapDomainRingHom_of {G H : Type*} [Monoid G] [Monoid H] (f : G →* H) (g : G) :
    mapDomainRingHom ℤ f (of ℤ G g) = of ℤ H (f g) := by
  simp [mapDomainRingHom, MonoidAlgebra.of_apply]

private theorem mapDomainRingHom_comp_apply {G H K : Type*} [Monoid G] [Monoid H] [Monoid K]
    (g : H →* K) (f : G →* H) (r : MA G) :
    mapDomainRingHom ℤ g (mapDomainRingHom ℤ f r) = mapDomainRingHom ℤ (g.comp f) r := by
  induction r using MonoidAlgebra.induction_on with
  | of x => simp
  | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | smul _ _ hr => rw [map_zsmul, map_zsmul, map_zsmul, hr]

private theorem augmentation_mapDomainRingHom_int {G H : Type*} [Monoid G] [Monoid H]
    (f : G →* H) (r : MA G) : aug H (mapDomainRingHom ℤ f r) = aug G r := by
  induction r using MonoidAlgebra.induction_on with
  | of g => rw [mapDomainRingHom_of, augmentation_of, augmentation_of]
  | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | smul _ _ hr => rw [map_zsmul, map_zsmul, map_zsmul, hr]

private theorem mapDomainRingHom_surjective {G H : Type*} [Monoid G] [Monoid H]
    {f : G →* H} (hf : Function.Surjective f) : Function.Surjective (mapDomainRingHom ℤ f) := by
  intro y; induction y using MonoidAlgebra.induction_on with
  | of h => obtain ⟨g, rfl⟩ := hf h; exact ⟨of ℤ G g, mapDomainRingHom_of f g⟩
  | add _ _ h₁ h₂ => obtain ⟨x₁, rfl⟩ := h₁; obtain ⟨x₂, rfl⟩ := h₂; exact ⟨x₁ + x₂, map_add _ _ _⟩
  | smul c _ hy => obtain ⟨x, rfl⟩ := hy; exact ⟨c • x, map_zsmul _ _ _⟩

private noncomputable def foxD0 {G : Type*} [Group G] {m : ℕ} (gens : Fin m → G) :
    (Fin m → MA G) →ₗ[MA G] MA G where
  toFun v := ∑ j, v j * (of ℤ G (gens j) - 1)
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_assoc, Finset.mul_sum]

private theorem aug_foxD0 {G : Type*} [Group G] {m : ℕ} (gens : Fin m → G) (v : Fin m → MA G) :
    aug G (foxD0 gens v) = 0 := by
  simp [foxD0, map_sum, map_mul, map_sub]

private noncomputable def semilinMat {G : Type*} [Group G] {m : ℕ}
    (σ : MA G →+* MA G) (M : Fin m → Fin m → MA G) : (Fin m → MA G) →ₛₗ[σ] (Fin m → MA G) where
  toFun v j := ∑ i, σ (v i) * M i j
  map_add' _ _ := funext fun _ ↦ by simp [map_add, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by simp [map_mul, mul_assoc, Finset.mul_sum]

private theorem semilinMat_single {G : Type*} [Group G] {m : ℕ}
    (σ : MA G →+* MA G) (M : Fin m → Fin m → MA G) (i j : Fin m) :
    semilinMat σ M (Pi.single i 1) j = M i j := by
  change ∑ k : Fin m, σ ((Pi.single i (1 : MA G) : Fin m → MA G) k) * M k j = _
  rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [h]) (by simp)]; simp

private theorem foxD0_semilinMat {G : Type*} [Group G] {m : ℕ}
    (gens : Fin m → G) (θ : MulAut G) (M : Fin m → Fin m → MA G)
    (hM : ∀ i, ∑ j, M i j * (of ℤ G (gens j) - 1) = of ℤ G (θ (gens i)) - 1) (v : Fin m → MA G) :
    mapDomainRingHom ℤ θ.toMonoidHom (foxD0 gens v) =
      foxD0 gens (semilinMat (mapDomainRingHom ℤ θ.toMonoidHom) M v) := by
  change mapDomainRingHom ℤ θ.toMonoidHom (∑ i, v i * (of ℤ G (gens i) - 1)) =
    ∑ j, (∑ i, mapDomainRingHom ℤ θ.toMonoidHom (v i) * M i j) * (of ℤ G (gens j) - 1)
  rw [map_sum]
  simp_rw [map_mul, map_sub, map_one, mapDomainRingHom_of, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, hM i]; rfl

private theorem mem_commutator_of_cappedHomologyHom_eq_one {g r : ℕ} (hr : r ≤ 1)
    {u : Orientable g r} (hu : cappedHomologyHom g r u = 1) :
    u ∈ commutator (Orientable g r) := by
  let ab : Orientable g r →* Group.Abelianization (Orientable g r) := Group.Abelianization.of
  let ψ : Multiplicative (Fin g ⊕ Fin g → ℤ) →* Group.Abelianization (Orientable g r) :=
    { toFun := fun v ↦ ∏ i : Fin g, ab (a g r i) ^ (Multiplicative.toAdd v (.inl i)) *
        ab (b g r i) ^ (Multiplicative.toAdd v (.inr i))
      map_one' := by simp
      map_mul' := fun _ _ ↦ by
        simp only [toAdd_mul, Pi.add_apply, zpow_add, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun _ _ ↦ mul_mul_mul_comm _ _ _ _ }
  have hcomp : ψ.comp (cappedHomologyHom g r) = ab := Orientable.hom_ext
    (fun i ↦ by
      simp only [MonoidHom.comp_apply, cappedHomologyHom_a, ψ, MonoidHom.coe_mk, OneHom.coe_mk,
        toAdd_ofAdd]
      rw [Finset.prod_eq_single i (fun _ _ hk ↦ by simp [hk]) (by simp)]; simp)
    (fun i ↦ by
      simp only [MonoidHom.comp_apply, cappedHomologyHom_b, ψ, MonoidHom.coe_mk, OneHom.coe_mk,
        toAdd_ofAdd]
      rw [Finset.prod_eq_single i (fun _ _ hk ↦ by simp [hk]) (by simp)]; simp)
    (fun j ↦ by
      simp only [MonoidHom.comp_apply, cappedHomologyHom_peripheral, map_one]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
      · exact Fin.elim0 j
      · fin_cases j
        have hp := Orientable.peripheral_last g 0
        simp only [Fin.last_zero, List.ofFn_zero, List.prod_nil, mul_one] at hp
        change 1 = ab (peripheral g 1 0)
        rw [hp, map_inv, map_list_prod, List.map_ofFn, List.prod_eq_one, inv_one]
        rintro _ h; rcases List.mem_ofFn.mp h with ⟨i, rfl⟩
        simp only [Function.comp_def, map_mul, map_inv]
        rw [mul_right_comm _ _ (ab (a g 1 i)), inv_mul_cancel, one_mul, inv_mul_cancel])
  have hab : ab u = 1 := by simpa [hu] using (DFunLike.congr_fun hcomp u).symm
  exact Group.Abelianization.ker_of (Orientable g r) ▸ MonoidHom.mem_ker.mpr hab

private theorem exists_prime_aut_of_not_isMulTorsionFree {g r : ℕ} (hr : r ≤ 1)
    (hZ : Subgroup.center (Orientable g r) = ⊥)
    (hnot : ¬ IsMulTorsionFree (cappedTorelliSubgroup g r)) :
    ∃ (p : ℕ) (_ : p.Prime) (φ : MulAut (Orientable g r)) (w : Orientable g r),
      φ ∉ MulAut.innerAut (Orientable g r) ∧ φ w = w ∧ φ ^ p = MulAut.conj w ∧
        (∀ u : Orientable g r, cappedHomologyHom g r (φ u) = cappedHomologyHom g r u) ∧
        (∀ u : Orientable g r, u⁻¹ * φ u ∈ commutator (Orientable g r)) := by
  rw [isMulTorsionFree_iff_not_isOfFinOrder] at hnot; push Not at hnot
  obtain ⟨x, hx1, hfin⟩ := hnot
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd fun h1 ↦ hx1 (orderOf_eq_one_iff.mp h1)
  let y : cappedTorelliSubgroup g r := x ^ (orderOf x / p)
  have hyp : y ^ p = 1 := by
    change (x ^ (orderOf x / p)) ^ p = 1
    rw [← pow_mul, Nat.div_mul_cancel hdvd, pow_orderOf_eq_one]
  have hy1 : y ≠ 1 := fun h ↦ Nat.not_dvd_of_pos_of_lt
    (Nat.div_pos (Nat.le_of_dvd hfin.orderOf_pos hdvd) hp.pos)
    (Nat.div_lt_self hfin.orderOf_pos hp.one_lt) (orderOf_dvd_of_pow_eq_one h)
  obtain ⟨φ, hφ⟩ := MulAut.outAutMk_surjective (Orientable g r) y.1.1
  have hφ_out : φ ∉ MulAut.innerAut (Orientable g r) := fun hin ↦
    hy1 (Subtype.ext (Subtype.ext (hφ.symm.trans ((QuotientGroup.eq_one_iff _).mpr hin))))
  have hφp_out : MulAut.outAutMk (Orientable g r) (φ ^ p) = 1 := by
    rw [map_pow, hφ]; exact congrArg (fun z : cappedTorelliSubgroup g r ↦ z.1.1) hyp
  obtain ⟨w, hw⟩ := MulAut.mem_innerAut_iff.mp ((QuotientGroup.eq_one_iff _).mp hφp_out)
  have hφ_pres : MulAut.PreservesFamilyUpToConj (peripheralSubgroupFamily g r) φ :=
    (outAutMk_mem_peripheralOuterSubgroup_iff φ).mp (hφ ▸ y.1.2)
  have hφ_end : cappedHomologyEnd g r φ = LinearMap.id :=
    (outAutMk_mem_cappedTorelliSubgroup_iff hφ_pres).mp
      ((Subtype.ext hφ : (⟨MulAut.outAutMk (Orientable g r) φ,
        (outAutMk_mem_peripheralOuterSubgroup_iff φ).mpr hφ_pres⟩ :
        peripheralOuterSubgroup g r) = y.1).symm ▸ y.2)
  have hφ_hom (u) : cappedHomologyHom g r (φ u) = cappedHomologyHom g r u :=
    Multiplicative.toAdd.injective <| by
      rw [← cappedHomologyEnd_apply_toAdd g r hφ_pres u, hφ_end, LinearMap.id_apply]
  exact ⟨p, hp, φ, w, hφ_out, apply_eq_self_of_pow_eq_conj hZ hw.symm, hw.symm, hφ_hom,
    fun u ↦ mem_commutator_of_cappedHomologyHom_eq_one hr
      (by rw [map_mul, map_inv, hφ_hom u, inv_mul_cancel])⟩

private theorem foxDeriv_sum_mul_sub_one {α : Type*} [Fintype α]
    (v : α → MA (FreeGroup α)) (k : α) :
    foxDeriv k (∑ j : α, v j * (of ℤ (FreeGroup α) (FreeGroup.of j) - 1)) = v k := by
  classical
  rw [map_sum]
  have hterm (j : α) :
      foxDeriv k (v j * (of ℤ (FreeGroup α) (FreeGroup.of j) - 1)) = if j = k then v j else 0 := by
    rw [FreeGroup.foxDeriv_mul, map_sub, augmentation_of, map_one, sub_self, zero_smul, zero_add,
      map_sub, FreeGroup.foxDeriv_of_generator, FreeGroup.foxDeriv_one, sub_zero]
    split_ifs <;> simp
  simp_rw [hterm]; rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [h]) (by simp)]; simp

private noncomputable def augFoxDerivHom {α : Type*} (j : α) : FreeGroup α →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (aug (FreeGroup α) (foxGroupDeriv j u))
  map_one' := by simp
  map_mul' _ _ := by
    simp only [FreeGroup.foxGroupDeriv_mul, map_add, map_mul, augmentation_of, one_mul, ofAdd_add]

private theorem map_eq_one_of_mem_commutator {G A : Type*} [Group G] [CommGroup A]
    (f : G →* A) {x : G} (hx : x ∈ commutator G) : f x = 1 :=
  (Subgroup.commutator_le.mpr fun a _ b _ ↦ by
    change f ⁅a, b⁆ = 1
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (f a) (f b)]
    group : commutator G ≤ f.ker) hx

private theorem isMulTorsionFree_cappedTorelliSubgroup_of_r_eq_one {g : ℕ} (hg : 1 ≤ g) :
    IsMulTorsionFree (cappedTorelliSubgroup g 1) := by
  by_contra hnot
  obtain ⟨p, hp, φ, w, hφ_out, hφw, hφp, _, hφ_ab⟩ :=
    exists_prime_aut_of_not_isMulTorsionFree (le_refl 1) (center_eq_bot_of_one hg) hnot
  have hE_tf := isMulTorsionFree_cyclicExt (isFullyResiduallyFree_one g).isResiduallyFree
    (center_eq_bot_of_one hg) hp hφ_out hφp hφ_ab
  let G := Orientable g 1; let F := FreeGroup (Fin (2 * g + 0))
  let eG : G ≃* F := borderedEquivFreeGroupFin g 0
  let eR := mapDomainRingHom ℤ eG.symm.toMonoidHom
  let gens (j : Fin (2 * g + 0)) : G := eG.symm (.of j)
  have hfox_sum (u : G) :
      ∑ j, eR (foxGroupDeriv j (eG u)) * (of ℤ G (gens j) - 1) = of ℤ G u - 1 := by
    have h := FreeGroup.sum_map_foxGroupDeriv_mul_sub_one eR (eG u)
    have he (x : FreeGroup (Fin (2 * g + 0))) :
        eR (of ℤ (FreeGroup (Fin (2 * g + 0))) x) = of ℤ G (eG.symm x) := mapDomainRingHom_of _ x
    simp_rw [he, MulEquiv.symm_apply_apply] at h; exact h
  let d0 := foxD0 gens; let d1 : (Fin 0 → MA G) →ₗ[MA G] (Fin (2 * g + 0) → MA G) := 0
  have hex1 : LinearMap.range d1 = LinearMap.ker d0 := by
    rw [LinearMap.range_zero]; symm; rw [Submodule.eq_bot_iff]; intro v hv; funext k
    let fR := mapDomainRingHom ℤ eG.toMonoidHom
    have h0 : ∑ j, fR (v j) * (of ℤ F (.of j) - 1) = 0 := by
      have h := congrArg fR (LinearMap.mem_ker.mp hv)
      simp only [d0, foxD0, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, map_sub, map_one,
        fR, mapDomainRingHom_of, map_zero, gens, MulEquiv.coe_toMonoidHom,
        MulEquiv.apply_symm_apply] at h
      exact h
    have hk := foxDeriv_sum_mul_sub_one (fun j ↦ fR (v j)) k
    rw [h0, map_zero] at hk
    have hinv : eR (fR (v k)) = v k := by
      rw [mapDomainRingHom_comp_apply, show eG.symm.toMonoidHom.comp eG.toMonoidHom = .id G from
        MonoidHom.ext fun _ ↦ eG.symm_apply_apply _, MonoidAlgebra.mapDomainRingHom_id]; rfl
    rw [← hinv, ← hk, map_zero]; rfl
  let M (i j : Fin (2 * g + 0)) : MA G := eR (foxGroupDeriv j (eG (φ (gens i))))
  let τ1 := semilinMat (mapDomainRingHom ℤ φ.toMonoidHom) M
  have hτ1_aug (i j : Fin (2 * g + 0)) : aug G (τ1 (Pi.single i 1) j) = if i = j then 1 else 0 := by
    rw [semilinMat_single, show M i j = _ from rfl, augmentation_mapDomainRingHom_int]
    have h1 := map_eq_one_of_mem_commutator ((augFoxDerivHom j).comp eG.toMonoidHom)
      (hφ_ab (gens i))
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    have h2 : aug F (foxGroupDeriv j (eG (φ (gens i)))) = aug F (foxGroupDeriv j (.of i)) := by
      have h1' := congrArg Multiplicative.toAdd h1.symm
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, gens,
        MulEquiv.apply_symm_apply, augFoxDerivHom, MonoidHom.coe_mk, OneHom.coe_mk,
        toAdd_ofAdd] at h1'
      exact h1'
    rw [h2, FreeGroup.foxGroupDeriv_of]; split_ifs <;> simp
  have hchi := euler_char_eq_zero_of_torsionFree_cyclicExt φ w p hp hφw hφp hE_tf d0 d1
    (aug_foxD0 _) (fun u ↦ ⟨fun j ↦ eR (foxGroupDeriv j (eG u)), hfox_sum u⟩)
    (fun _ _ _ ↦ funext fun i ↦ Fin.elim0 i) hex1 τ1 0
    (foxD0_semilinMat gens φ M fun i ↦ hfox_sum (φ (gens i)))
    (fun _ ↦ by change τ1 0 = 0; exact map_zero τ1) hτ1_aug (fun i ↦ Fin.elim0 i)
  omega

private def closedRelator (g : ℕ) : FreeGroup (OrientableGenerator g 0) :=
  orientableWord (fun i ↦ FreeGroup.of (.a i)) (fun i ↦ FreeGroup.of (.b i)) Fin.elim0

private def closedQuot (g : ℕ) : FreeGroup (OrientableGenerator g 0) →* Orientable g 0 :=
  FreeGroup.lift fun | .a i => a g 0 i | .b i => b g 0 i | .peripheral j => Fin.elim0 j

private theorem closedQuot_relator (g : ℕ) : closedQuot g (closedRelator g) = 1 := by
  rw [closedRelator, map_orientableWord,
    show (fun i ↦ closedQuot g (.of (.a i))) = a g 0 from funext fun _ ↦ FreeGroup.lift_apply_of,
    show (fun i ↦ closedQuot g (.of (.b i))) = b g 0 from funext fun _ ↦ FreeGroup.lift_apply_of,
    show (fun j ↦ closedQuot g (Fin.elim0 j)) = peripheral g 0 from funext fun j ↦ Fin.elim0 j]
  exact orientableWord_a_b_peripheral g 0

private theorem closedQuot_surjective (g : ℕ) : Function.Surjective (closedQuot g) := fun x ↦ by
  let f : Orientable g 0 →* (closedQuot g).range :=
    Orientable.lift (fun i ↦ ⟨a g 0 i, .of (.a i), FreeGroup.lift_apply_of⟩)
      (fun i ↦ ⟨b g 0 i, .of (.b i), FreeGroup.lift_apply_of⟩) Fin.elim0
      (Subtype.ext <| by
        change (closedQuot g).range.subtype (orientableWord _ _ _) = 1
        rw [map_orientableWord,
          show (fun j ↦ (closedQuot g).range.subtype (Fin.elim0 j)) = peripheral g 0 from
            funext fun j ↦ Fin.elim0 j]
        exact orientableWord_a_b_peripheral g 0)
  have h : (closedQuot g).range.subtype.comp f = MonoidHom.id _ :=
    Orientable.hom_ext (fun _ ↦ by simp [f]) (fun _ ↦ by simp [f]) fun j ↦ Fin.elim0 j
  exact (show (f x).1 = x from DFunLike.congr_fun h x) ▸ (f x).2

private theorem exists_factor_closedQuot {g : ℕ} {H : Type*} [Group H]
    (f : FreeGroup (OrientableGenerator g 0) →* H) (hf : f (closedRelator g) = 1) :
    ∃ fG : Orientable g 0 →* H, fG.comp (closedQuot g) = f :=
  ⟨Orientable.lift (fun i ↦ f (.of (.a i))) (fun i ↦ f (.of (.b i))) Fin.elim0 (by
      rw [show (Fin.elim0 : Fin 0 → H) = f ∘ Fin.elim0 from funext fun j ↦ Fin.elim0 j]
      simpa [closedRelator, Function.comp_def] using (map_orientableWord f _ _ _).symm.trans hf),
    FreeGroup.ext_hom _ _ fun
      | .a i => by simp [closedQuot]
      | .b i => by simp [closedQuot]
      | .peripheral j => Fin.elim0 j⟩

private def orientableGenEquiv (g : ℕ) : Fin (2 * g) ≃ OrientableGenerator g 0 :=
  (finCongr (two_mul g)).trans <| finSumFinEquiv.symm.trans
    { toFun := Sum.elim OrientableGenerator.a OrientableGenerator.b
      invFun := fun | .a i => .inl i | .b i => .inr i | .peripheral j => Fin.elim0 j
      left_inv := fun | .inl _ => rfl | .inr _ => rfl
      right_inv := fun | .a _ => rfl | .b _ => rfl | .peripheral j => Fin.elim0 j }

private def heisenbergRelHom (g : ℕ) (hg : 1 ≤ g) :
    FreeGroup (OrientableGenerator g 0) →* TauCeti.HeisenbergGroup ℤ :=
  FreeGroup.lift fun
    | .a i => if i = ⟨0, hg⟩ then ⟨1, 0, 0⟩ else 1
    | .b i => if i = ⟨0, hg⟩ then ⟨0, 1, 0⟩ else 1
    | .peripheral j => Fin.elim0 j

private theorem heisenberg_orientableComm (a b : TauCeti.HeisenbergGroup ℤ) :
    a⁻¹ * b⁻¹ * a * b = ⟨0, 0, a.x * b.y - b.x * a.y⟩ := by ext <;> simp; ring

private theorem heisenbergRelHom_relator {g : ℕ} (hg : 1 ≤ g) :
    heisenbergRelHom g hg (closedRelator g) = ⟨0, 0, 1⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  rw [closedRelator, orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one,
    List.ofFn_succ, List.prod_cons, map_mul]
  have hrest : heisenbergRelHom (m + 1) hg (List.ofFn fun i : Fin m ↦
      (FreeGroup.of (.a i.succ))⁻¹ * (FreeGroup.of (.b i.succ))⁻¹ *
        FreeGroup.of (.a i.succ) * FreeGroup.of (.b i.succ)).prod = 1 := by
    rw [map_list_prod, List.map_ofFn]
    refine List.prod_eq_one fun _ hx ↦ ?_
    rcases List.mem_ofFn.mp hx with ⟨_, rfl⟩; simp [heisenbergRelHom]
  rw [hrest, mul_one, map_mul, map_mul, map_mul, map_inv, map_inv]
  simp only [heisenbergRelHom, FreeGroup.lift_apply_of, show (0 : Fin (m + 1)) = ⟨0, hg⟩ from rfl,
    ↓reduceIte, heisenberg_orientableComm]
  ext <;> simp

private theorem foxGroupDeriv_relator_a0 {g : ℕ} (hg : 1 ≤ g) :
    foxGroupDeriv (OrientableGenerator.a (m := 0) ⟨0, hg⟩) (closedRelator g) =
      of ℤ (FreeGroup (OrientableGenerator g 0)) (FreeGroup.of (.a ⟨0, hg⟩))⁻¹ *
        (of ℤ (FreeGroup (OrientableGenerator g 0)) (FreeGroup.of (.b ⟨0, hg⟩))⁻¹ - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  rw [closedRelator, orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one,
    List.ofFn_succ, List.prod_cons, FreeGroup.foxGroupDeriv_mul]
  have hprod0 : ∀ {n : ℕ} (f : Fin n → FreeGroup (OrientableGenerator (m + 1) 0)),
      (∀ i, foxGroupDeriv (.a ⟨0, hg⟩) (f i) = 0) →
        foxGroupDeriv (.a ⟨0, hg⟩) (List.ofFn f).prod = 0 := by
    intro n; induction n with
    | zero => intro _ _; simp
    | succ n ih =>
        intro f hf
        rw [List.ofFn_succ, List.prod_cons, FreeGroup.foxGroupDeriv_mul, hf 0,
          ih _ (fun i ↦ hf i.succ), mul_zero, add_zero]
  rw [hprod0 _ (fun i ↦ by simp), mul_zero, add_zero, show (0 : Fin (m + 1)) = ⟨0, hg⟩ from rfl]
  have hba : OrientableGenerator.b (m := 0) (⟨0, hg⟩ : Fin (m + 1)) ≠ .a ⟨0, hg⟩ := by rintro ⟨⟩
  simp only [FreeGroup.foxGroupDeriv_mul, FreeGroup.foxGroupDeriv_inv,
    FreeGroup.foxGroupDeriv_of_self, FreeGroup.foxGroupDeriv_of_ne hba,
    mul_zero, add_zero, mul_one, _root_.map_mul, mul_sub]
  abel

private theorem exists_relator_factor_and_heisenberg {g : ℕ} (hg : 1 ≤ g)
    {w : FreeGroup (OrientableGenerator g 0)} (hw : closedQuot g w = 1) :
    ∃ u : MA (Orientable g 0),
      (∀ x : OrientableGenerator g 0,
        mapDomainRingHom ℤ (closedQuot g) (foxGroupDeriv x w) =
          u * mapDomainRingHom ℤ (closedQuot g) (foxGroupDeriv x (closedRelator g))) ∧
      heisenbergRelHom g hg w = ⟨0, 0, aug (Orientable g 0) u⟩ := by
  let q := closedQuot g; let qR := mapDomainRingHom ℤ q; let η := heisenbergRelHom g hg
  let N : Subgroup (FreeGroup (OrientableGenerator g 0)) :=
    { carrier := {t | q t = 1 ∧ ∃ u : MA (Orientable g 0),
        (∀ x, qR (foxGroupDeriv x t) = u * qR (foxGroupDeriv x (closedRelator g))) ∧
        η t = ⟨0, 0, aug (Orientable g 0) u⟩}
      one_mem' := ⟨map_one _, 0, fun _ ↦ by simp, by simp [η]; rfl⟩
      mul_mem' := by
        rintro t₁ t₂ ⟨ht₁, u₁, h₁, hη₁⟩ ⟨ht₂, u₂, h₂, hη₂⟩
        refine ⟨by rw [map_mul, ht₁, ht₂, mul_one], u₁ + u₂, fun x ↦ ?_, ?_⟩
        · rw [FreeGroup.map_foxGroupDeriv_mul_of_map_left_eq_one qR x t₁ t₂
            (by rw [mapDomainRingHom_of, ht₁, map_one]), h₁ x, h₂ x, add_mul]
        · rw [map_mul, hη₁, hη₂, map_add]; ext <;> simp
      inv_mem' := by
        rintro t ⟨ht, u, h, hη⟩
        refine ⟨by rw [map_inv, ht, inv_one], -u, fun x ↦ ?_, ?_⟩
        · rw [FreeGroup.foxGroupDeriv_inv, map_mul, map_neg,
            show qR (of ℤ _ t⁻¹) = 1 by rw [mapDomainRingHom_of, map_inv, ht, inv_one, map_one],
            h x, neg_one_mul, neg_mul]
        · rw [map_inv, hη, map_neg]; ext <;> simp }
  have : N.Normal := ⟨by
    rintro t ⟨ht, u, h, hη⟩ s
    refine ⟨by rw [map_mul, map_mul, map_inv, ht, mul_one, mul_inv_cancel],
      of ℤ (Orientable g 0) (q s) * u, fun x ↦ ?_, ?_⟩
    · rw [FreeGroup.map_foxGroupDeriv_conj_of_map_eq_one qR x s t
        (by rw [mapDomainRingHom_of, ht, map_one]), mapDomainRingHom_of, h x, mul_assoc]
    · rw [map_mul, map_mul, map_inv, hη, map_mul, augmentation_of, one_mul]; ext <;> simp; ring⟩
  have hR_mem : closedRelator g ∈ N :=
    ⟨closedQuot_relator g, 1, fun _ ↦ by simp, by rw [map_one]; exact heisenbergRelHom_relator hg⟩
  obtain ⟨f, hfq⟩ := exists_factor_closedQuot (QuotientGroup.mk' N)
    ((QuotientGroup.eq_one_iff _).mpr hR_mem)
  have hwN : w ∈ N := (QuotientGroup.eq_one_iff w).mp <| by
    have h := DFunLike.congr_fun hfq w; simp only [MonoidHom.comp_apply] at h
    change (QuotientGroup.mk' N) w = 1; rw [← h, hw, map_one]
  exact hwN.2

private theorem ker_mapDomain_foxDeriv {g : ℕ} (hg : 1 ≤ g)
    {y : MA (FreeGroup (OrientableGenerator g 0))} (hy : mapDomainRingHom ℤ (closedQuot g) y = 0) :
    ∃ u : MA (Orientable g 0), ∀ x : OrientableGenerator g 0,
      mapDomainRingHom ℤ (closedQuot g) (foxDeriv x y) =
        u * mapDomainRingHom ℤ (closedQuot g) (foxGroupDeriv x (closedRelator g)) := by
  let F := FreeGroup (OrientableGenerator g 0)
  let q := closedQuot g; let qR := mapDomainRingHom ℤ q
  let sec : Orientable g 0 → F := fun a ↦ Classical.choose (closedQuot_surjective g a)
  have hsec : ∀ a, q (sec a) = a := fun a ↦ Classical.choose_spec (closedQuot_surjective g a)
  let S : MA (Orientable g 0) →ₗ[ℤ] MA F :=
    (Finsupp.linearCombination ℤ fun a ↦ of ℤ F (sec a)).comp
      (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap
  have hmain : ∀ r : MA F, ∃ u : MA (Orientable g 0), ∀ x,
      qR (foxDeriv x (r - S (qR r))) = u * qR (foxGroupDeriv x (closedRelator g)) := fun r ↦ by
    induction r using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, fun _ ↦ by simp⟩
    | add _ _ h₁ h₂ =>
        rcases h₁ with ⟨u₁, hu₁⟩; rcases h₂ with ⟨u₂, hu₂⟩
        refine ⟨u₁ + u₂, fun x ↦ ?_⟩
        rw [map_add, map_add, add_sub_add_comm, map_add, map_add, hu₁ x, hu₂ x, add_mul]
    | single f c =>
        let w : F := (sec (q f))⁻¹ * f
        obtain ⟨uw, huw, _⟩ := exists_relator_factor_and_heisenberg hg
          (show q w = 1 by simp [w, hsec])
        have hS : S (qR (single f c)) = c • of ℤ F (sec (q f)) := by
          change Finsupp.linearCombination ℤ _ ((MonoidAlgebra.mapDomain q (single f c)).coeff) = _
          rw [MonoidAlgebra.mapDomain_single]; exact Finsupp.linearCombination_single ℤ c (q f)
        have hdiff : single f c - S (qR (single f c)) =
            c • (of ℤ F (sec (q f)) * (of ℤ F w - 1)) := by
          rw [hS, mul_sub, mul_one, ← map_mul, mul_inv_cancel_left, smul_sub]
          simp only [MonoidAlgebra.smul_of]
        refine ⟨c • (of ℤ (Orientable g 0) (q f) * uw), fun x ↦ ?_⟩
        rw [hdiff, map_zsmul, map_zsmul, FreeGroup.foxDeriv_mul, map_sub, augmentation_of, map_one,
          sub_self, zero_smul, zero_add, map_sub, FreeGroup.foxDeriv_of, FreeGroup.foxDeriv_one,
          sub_zero, map_mul, mapDomainRingHom_of, hsec, huw x, ← mul_assoc, smul_mul_assoc]
  have h := hmain y; rwa [show qR y = 0 from hy, map_zero, sub_zero] at h

private theorem isMulTorsionFree_cappedTorelliSubgroup_of_r_eq_zero {g : ℕ} (hg : 2 ≤ g) :
    IsMulTorsionFree (cappedTorelliSubgroup g 0) := by
  by_contra hnot
  have hg1 : 1 ≤ g := by omega
  obtain ⟨p, hp, φ, w, hφ_out, hφw, hφp, hφ_hom, hφ_ab⟩ :=
    exists_prime_aut_of_not_isMulTorsionFree (Nat.zero_le 1) (center_eq_bot_of_zero hg) hnot
  have hE_tf := isMulTorsionFree_cyclicExt (isFullyResiduallyFree_zero hg).isResiduallyFree
    (center_eq_bot_of_zero hg) hp hφ_out hφp hφ_ab
  let F := FreeGroup (OrientableGenerator g 0); let G := Orientable g 0
  let q : F →* G := closedQuot g; let qR := mapDomainRingHom ℤ q
  let R_rel : F := closedRelator g; let eGen := orientableGenEquiv g
  have : Fintype (OrientableGenerator g 0) := Fintype.ofEquiv (Fin (2 * g)) eGen
  have : DecidableEq (OrientableGenerator g 0) := fun a b ↦
    decidable_of_iff (eGen.symm a = eGen.symm b) eGen.symm.injective.eq_iff
  have hsumE (f : OrientableGenerator g 0 → MA G) :
      ∑ j : Fin (2 * g), f (eGen j) = ∑ x : OrientableGenerator g 0, f x :=
    Fintype.sum_equiv eGen _ f fun _ ↦ rfl
  let gens (j : Fin (2 * g)) : G := q (FreeGroup.of (eGen j))
  have hfox_sum (t : F) :
      ∑ j : Fin (2 * g), qR (foxGroupDeriv (eGen j) t) * (of ℤ G (gens j) - 1) =
        of ℤ G (q t) - 1 := by
    simp_rw [gens, ← mapDomainRingHom_of q]
    rw [hsumE (fun x ↦ qR (foxGroupDeriv x t) * (qR (of ℤ F (FreeGroup.of x)) - 1)),
      FreeGroup.sum_map_foxGroupDeriv_mul_sub_one qR t, mapDomainRingHom_of]
  let d0 := foxD0 gens
  let d1 : (Fin 1 → MA G) →ₗ[MA G] (Fin (2 * g) → MA G) :=
    { toFun := fun u j ↦ u 0 * qR (foxGroupDeriv (eGen j) R_rel)
      map_add' := fun _ _ ↦ by funext j; simp [add_mul]
      map_smul' := fun _ _ ↦ by funext j; simp [mul_assoc] }
  have hq_surj : Function.Surjective q := closedQuot_surjective g
  have hgen (x : G) : ∃ y, d0 y = of ℤ G x - 1 := by
    obtain ⟨t, rfl⟩ := hq_surj x; exact ⟨fun j ↦ qR (foxGroupDeriv (eGen j) t), hfox_sum t⟩
  have hd1_inj : Function.Injective d1 := by
    have : NoZeroDivisors (MA G) := noZeroDivisors_monoidAlgebra_of_isLeftOrderable
      (isFullyResiduallyFree_zero hg).isBiOrderable.isLeftOrderable
    intro u₁ u₂ hu
    have h0 : (u₁ 0 - u₂ 0) * qR (foxGroupDeriv (.a ⟨0, hg1⟩) R_rel) = 0 := by
      have hj := congrFun hu (eGen.symm (.a ⟨0, hg1⟩))
      change u₁ 0 * qR (foxGroupDeriv (eGen (eGen.symm _)) R_rel) =
        u₂ 0 * qR (foxGroupDeriv (eGen (eGen.symm _)) R_rel) at hj
      rw [Equiv.apply_symm_apply] at hj; rw [sub_mul, hj, sub_self]
    have hne : qR (foxGroupDeriv (.a ⟨0, hg1⟩) R_rel) ≠ 0 := fun hzero ↦ by
      rw [foxGroupDeriv_relator_a0 hg1, map_mul, map_sub, map_one, mapDomainRingHom_of,
        mapDomainRingHom_of] at hzero
      have hsub0 : of ℤ G (b g 0 ⟨0, hg1⟩)⁻¹ - 1 = 0 := by
        have hm := congrArg (of ℤ G (q (FreeGroup.of (.a ⟨0, hg1⟩))) * ·) hzero
        rwa [mul_zero, ← mul_assoc, ← map_mul, map_inv, mul_inv_cancel, map_one, one_mul,
          map_inv, show q (.of (.b ⟨0, hg1⟩)) = b g 0 ⟨0, hg1⟩ from FreeGroup.lift_apply_of] at hm
      have hb_ne1 : (b g 0 ⟨0, hg1⟩)⁻¹ ≠ 1 := fun hb1 ↦ by
        have := congrArg (fun t ↦ Multiplicative.toAdd (cappedHomologyHom g 0 t) (.inr ⟨0, hg1⟩))
          (inv_eq_one.mp hb1)
        simp at this
      have hc := congrArg (fun r : MA G ↦ r.coeff 1) (sub_eq_zero.mp hsub0)
      rw [MonoidAlgebra.one_def, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
        MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hb_ne1.symm] at hc; omega
    have heq0 : u₁ 0 = u₂ 0 := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hne)
    funext i; fin_cases i; exact heq0
  have hex1 : LinearMap.range d1 = LinearMap.ker d0 := by
    ext v; constructor
    · rintro ⟨u, rfl⟩; rw [LinearMap.mem_ker]
      change ∑ j, u 0 * qR (foxGroupDeriv (eGen j) R_rel) * (of ℤ G (gens j) - 1) = 0
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [hfox_sum R_rel, closedQuot_relator g, map_one, sub_self, mul_zero]
    · intro hv
      have hqR_surj := mapDomainRingHom_surjective hq_surj
      let vhat : Fin (2 * g) → MA F := fun j ↦ Classical.choose (hqR_surj (v j))
      have hvhat (j : Fin (2 * g)) : qR (vhat j) = v j := Classical.choose_spec (hqR_surj (v j))
      let y := ∑ j : Fin (2 * g), vhat j * (of ℤ F (FreeGroup.of (eGen j)) - 1)
      have hy0 : qR y = 0 := by
        rw [show qR y = d0 v by
          change qR (∑ j, vhat j * (of ℤ F (FreeGroup.of (eGen j)) - 1)) = _
          rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
            rw [map_mul, map_sub, map_one, hvhat j, mapDomainRingHom_of]]
        exact LinearMap.mem_ker.mp hv
      obtain ⟨u, hu⟩ := ker_mapDomain_foxDeriv hg1 hy0
      refine ⟨fun _ ↦ u, funext fun j ↦ ?_⟩
      have hy_eq : y = ∑ x : OrientableGenerator g 0,
          vhat (eGen.symm x) * (of ℤ F (FreeGroup.of x) - 1) := by
        simpa [y] using Fintype.sum_equiv eGen
          (fun k ↦ vhat k * (of ℤ F (FreeGroup.of (eGen k)) - 1))
          (fun x ↦ vhat (eGen.symm x) * (of ℤ F (FreeGroup.of x) - 1)) fun _ ↦ by simp
      have hval := hu (eGen j)
      rw [hy_eq, foxDeriv_sum_mul_sub_one, Equiv.symm_apply_apply, hvhat j] at hval
      exact hval.symm
  let sec : G → F := fun x ↦ Classical.choose (hq_surj x)
  have hsec (x : G) : q (sec x) = x := Classical.choose_spec (hq_surj x)
  let φhat : F →* F := FreeGroup.lift fun x ↦ sec (φ (q (FreeGroup.of x)))
  have hqφ_hom : q.comp φhat = φ.toMonoidHom.comp q :=
    FreeGroup.ext_hom _ _ fun x ↦ by simp [φhat, hsec]
  have hqφ (t : F) : q (φhat t) = φ (q t) := DFunLike.congr_fun hqφ_hom t
  let φR := mapDomainRingHom ℤ φ.toMonoidHom
  have hqRφ (r : MA F) : qR (mapDomainRingHom ℤ φhat r) = φR (qR r) := by
    rw [mapDomainRingHom_comp_apply, mapDomainRingHom_comp_apply, hqφ_hom]
  let M (i j : Fin (2 * g)) : MA G := qR (foxGroupDeriv (eGen j) (φhat (FreeGroup.of (eGen i))))
  let τ1 := semilinMat φR M
  have hτ1_aug (i j : Fin (2 * g)) : aug G (τ1 (Pi.single i 1) j) = if i = j then 1 else 0 := by
    rw [semilinMat_single, show M i j = _ from rfl, augmentation_mapDomainRingHom_int]
    have hR_one : augFoxDerivHom (eGen j) R_rel = 1 := by
      rw [show R_rel = closedRelator g from rfl, closedRelator, map_orientableWord,
        orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one]
      refine List.prod_eq_one fun _ hx ↦ ?_
      rcases List.mem_ofFn.mp hx with ⟨_, rfl⟩
      rw [mul_right_comm _ _ (augFoxDerivHom _ _), mul_assoc (_⁻¹), inv_mul_cancel, mul_one,
        inv_mul_cancel]
    obtain ⟨fJ, hfJ⟩ := exists_factor_closedQuot (augFoxDerivHom (eGen j)) hR_one
    have hfJ_q : ∀ t, fJ (q t) = augFoxDerivHom (eGen j) t := DFunLike.congr_fun hfJ
    have h1 := map_eq_one_of_mem_commutator fJ (hφ_ab (gens i))
    rw [map_mul, map_inv, inv_mul_eq_one, show φ (gens i) = q (φhat (.of (eGen i))) from
      (hqφ _).symm, hfJ_q, hfJ_q] at h1
    have h2 : aug F (foxGroupDeriv (eGen j) (φhat (.of (eGen i)))) =
        aug F (foxGroupDeriv (eGen j) (.of (eGen i))) := congrArg Multiplicative.toAdd h1.symm
    rw [h2, FreeGroup.foxGroupDeriv_of]; by_cases hij : i = j <;> simp [hij]
  obtain ⟨uφ, huφ_fox, huφ_heis⟩ := exists_relator_factor_and_heisenberg hg1
    (by rw [hqφ, closedQuot_relator g, map_one])
  let τ2 : (Fin 1 → MA G) →ₛₗ[φR] (Fin 1 → MA G) :=
    { toFun := fun u _ ↦ φR (u 0) * uφ
      map_add' := fun _ _ ↦ by funext _; simp [map_add, add_mul]
      map_smul' := fun _ _ ↦ by funext _; simp [map_mul, mul_assoc] }
  have hτ1 (u : Fin 1 → MA G) : τ1 (d1 u) = d1 (τ2 u) := funext fun j ↦ by
    change ∑ i, φR (u 0 * qR (foxGroupDeriv (eGen i) R_rel)) * M i j =
      (φR (u 0) * uφ) * qR (foxGroupDeriv (eGen j) R_rel)
    simp_rw [map_mul, mul_assoc, ← Finset.mul_sum, ← hqRφ]; congr 1
    rw [hsumE (fun x ↦ qR (mapDomainRingHom ℤ φhat (foxGroupDeriv x R_rel)) *
      qR (foxGroupDeriv (eGen j) (φhat (FreeGroup.of x))))]
    simp_rw [← map_mul, ← map_sum]
    have hchain := FreeGroup.foxGroupDeriv_lift
      (fun x ↦ sec (φ (q (FreeGroup.of x)))) R_rel (eGen j)
    have hsec_eq (x : OrientableGenerator g 0) : φhat (FreeGroup.of x) =
        sec (φ (q (FreeGroup.of x))) := FreeGroup.lift_apply_of
    simp_rw [hsec_eq]; rw [← hchain, huφ_fox (eGen j)]
  have hτ2_aug (i j : Fin 1) : aug G (τ2 (Pi.single i 1) j) = if i = j then 1 else 0 := by
    fin_cases i; fin_cases j
    change aug G (φR 1 * uφ) = 1; rw [map_one, one_mul]
    let pxy : TauCeti.HeisenbergGroup ℤ →* Multiplicative (ℤ × ℤ) :=
      { toFun := fun h ↦ .ofAdd (h.x, h.y), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    let cxy : Multiplicative (Fin g ⊕ Fin g → ℤ) →* Multiplicative (ℤ × ℤ) :=
      { toFun := fun v ↦ .ofAdd (Multiplicative.toAdd v (.inl ⟨0, hg1⟩),
          Multiplicative.toAdd v (.inr ⟨0, hg1⟩)), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    have hqa (k : Fin g) : q (.of (.a k)) = a g 0 k := FreeGroup.lift_apply_of
    have hqb (k : Fin g) : q (.of (.b k)) = b g 0 k := FreeGroup.lift_apply_of
    have hηxy : pxy.comp (heisenbergRelHom g hg1) = cxy.comp ((cappedHomologyHom g 0).comp q) :=
      FreeGroup.ext_hom _ _ fun
        | .a k => by
            change Multiplicative.ofAdd _ = Multiplicative.ofAdd _
            by_cases hk : k = ⟨0, hg1⟩
            · subst hk; simp [heisenbergRelHom, hqa]
            · simp [heisenbergRelHom, hqa, hk, Ne.symm hk]
        | .b k => by
            change Multiplicative.ofAdd _ = Multiplicative.ofAdd _
            by_cases hk : k = ⟨0, hg1⟩
            · subst hk; simp [heisenbergRelHom, hqb]
            · simp [heisenbergRelHom, hqb, hk, Ne.symm hk]
        | .peripheral k => Fin.elim0 k
    have hxy (t : F) :
        (heisenbergRelHom g hg1 t).x =
          Multiplicative.toAdd (cappedHomologyHom g 0 (q t)) (.inl ⟨0, hg1⟩) ∧
        (heisenbergRelHom g hg1 t).y =
          Multiplicative.toAdd (cappedHomologyHom g 0 (q t)) (.inr ⟨0, hg1⟩) :=
      Prod.mk.inj (Multiplicative.ofAdd.injective (DFunLike.congr_fun hηxy t))
    have hη_rel : heisenbergRelHom g hg1 (φhat R_rel) = heisenbergRelHom g hg1 R_rel := by
      rw [show R_rel = closedRelator g from rfl, closedRelator, map_orientableWord,
        map_orientableWord, map_orientableWord]
      simp only [orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one]
      congr 1; exact congrArg List.ofFn <| funext fun k ↦ by
        simp only [heisenberg_orientableComm, (hxy _).1, (hxy _).2, hqφ, hφ_hom]
    rw [hη_rel, heisenbergRelHom_relator hg1] at huφ_heis
    exact (congrArg TauCeti.HeisenbergGroup.z huφ_heis).symm
  have hchi := euler_char_eq_zero_of_torsionFree_cyclicExt φ w p hp hφw hφp hE_tf
    d0 d1 (aug_foxD0 _) hgen hd1_inj hex1 τ1 τ2
    (foxD0_semilinMat gens φ M fun i ↦ by rw [hfox_sum, hqφ]) hτ1 hτ1_aug hτ2_aug
  omega

end FoxResolution

end TauCeti.SurfaceGroup.Orientable

public section

/-! ### 1. Ivanov's Torelli Torsion-Freeness Megatheorem -/

namespace TauCeti.SurfaceGroup.Orientable

section IvanovMegatheorem

/-- **Ivanov's Torelli Torsion-Freeness Theorem for Bordered Orientable Surface Groups**
(Ivanov 1992, *Subgroups of Teichmüller Modular Groups*; Baumslag--Taylor 1968;
Hurwitz 1893; Nielsen 1942; Serre 1960): for every genus `g : ℕ` and boundary count `r ≤ 1`,
the capped homological Torelli subgroup `cappedTorelliSubgroup g r` of the peripheral outer
automorphism group `peripheralOuterSubgroup g r ≤ Out(S⁺(g, r))` is torsion-free.

The hypothesis `r ≤ 1` is sharp: `not_isMulTorsionFree_cappedTorelliSubgroup_one_two` exhibits
an explicit order-`2` boundary-swapping involution in `cappedTorelliSubgroup 1 2`. Base cases (under
standard Lean axioms) are proved in `SurfaceGroupTorelli.lean` for `(0, 0)`, `(0, 1)`, and `(1, 0)`,
together with infinitude of `cappedTorelliSubgroup 2 r` for every `r`. -/
theorem ivanov_isMulTorsionFree_cappedTorelliSubgroup {g r : ℕ} (hr : r ≤ 1) :
    IsMulTorsionFree (cappedTorelliSubgroup g r) := by
  match r, hr with
  | 0, _ =>
    match g with
    | 0 => exact isMulTorsionFree_cappedTorelliSubgroup_zero_zero
    | 1 => exact isMulTorsionFree_cappedTorelliSubgroup_one_zero
    | g + 2 => exact isMulTorsionFree_cappedTorelliSubgroup_of_r_eq_zero (by omega)
  | 1, _ =>
    match g with
    | 0 => exact isMulTorsionFree_cappedTorelliSubgroup_zero_one
    | g + 1 => exact isMulTorsionFree_cappedTorelliSubgroup_of_r_eq_one (by omega)
  | _ + 2, hr => omega

end IvanovMegatheorem

/-! ### 2. Torelli Rigidity and Finite-Subgroup Corollaries on `Orientable g r` -/

section CappedTorelliCorollaries

/-- For `r ≤ 1`, every finite-order element of `peripheralOuterSubgroup g r` lying in
`cappedTorelliSubgroup g r` is trivial. -/
theorem eq_one_of_isOfFinOrder_of_mem_cappedTorelliSubgroup {g r : ℕ} (hr : r ≤ 1)
    {x : peripheralOuterSubgroup g r} (hmem : x ∈ cappedTorelliSubgroup g r)
    (hfin : IsOfFinOrder x) : x = 1 :=
  (MonoidHom.isMulTorsionFree_torelliSubgroup_iff_forall_isOfFinOrder
    (cappedHomologyRep g r)).mp (ivanov_isMulTorsionFree_cappedTorelliSubgroup hr)
    x hfin (mem_cappedTorelliSubgroup_iff.mp hmem)

/-- For `r ≤ 1`, every nontrivial finite-order element of `peripheralOuterSubgroup g r` acts
nontrivially under `cappedHomologyRep g r`. -/
theorem cappedHomologyRep_ne_one_of_ne_one_of_isOfFinOrder {g r : ℕ} (hr : r ≤ 1)
    {x : peripheralOuterSubgroup g r} (hx : x ≠ 1) (hfin : IsOfFinOrder x) :
    cappedHomologyRep g r x ≠ 1 := fun h1 ↦
  hx (eq_one_of_isOfFinOrder_of_mem_cappedTorelliSubgroup hr
    (mem_cappedTorelliSubgroup_iff.mpr h1) hfin)

/-- For `r ≤ 1`, every finite subgroup `K ≤ cappedTorelliSubgroup g r` is trivial. -/
theorem eq_bot_of_finite_subgroup_cappedTorelliSubgroup {g r : ℕ} (hr : r ≤ 1)
    (K : Subgroup (cappedTorelliSubgroup g r)) [Finite K] : K = ⊥ :=
  @MonoidHom.eq_bot_of_finite_subgroup_torelliSubgroup _ _ _ _ (cappedHomologyRep g r)
    (ivanov_isMulTorsionFree_cappedTorelliSubgroup hr) K ‹_›

/-- For `r ≤ 1`, every finite subgroup `K ≤ peripheralOuterSubgroup g r` meets
`cappedTorelliSubgroup g r` trivially. -/
theorem inf_cappedTorelliSubgroup_eq_bot_of_finite {g r : ℕ} (hr : r ≤ 1)
    (K : Subgroup (peripheralOuterSubgroup g r)) [Finite K] :
    K ⊓ cappedTorelliSubgroup g r = ⊥ :=
  MonoidHom.inf_torelliSubgroup_eq_bot_of_finite
    (ivanov_isMulTorsionFree_cappedTorelliSubgroup hr) K

/-- For `r ≤ 1`, `cappedHomologyRep g r` restricts injectively to every finite subgroup
`K ≤ peripheralOuterSubgroup g r`. -/
theorem injective_domRestrict_cappedHomologyRep_of_finite {g r : ℕ} (hr : r ≤ 1)
    (K : Subgroup (peripheralOuterSubgroup g r)) [Finite K] :
    Function.Injective ((cappedHomologyRep g r).domRestrict K) :=
  MonoidHom.injective_domRestrict_of_finite_of_isMulTorsionFree_torelliSubgroup
    (ivanov_isMulTorsionFree_cappedTorelliSubgroup hr) K

/-- For `r ≤ 1` and any injective homomorphism `Θ : G →* peripheralOuterSubgroup g r`, the
pulled-back capped Torelli subgroup `((cappedHomologyRep g r).comp Θ).torelliSubgroup` is
torsion-free. -/
theorem isMulTorsionFree_torelliSubgroup_comp_of_injective {G : Type*} [Group G]
    {g r : ℕ} (hr : r ≤ 1) {Θ : G →* peripheralOuterSubgroup g r}
    (hΘ : Function.Injective Θ) :
    IsMulTorsionFree ((cappedHomologyRep g r).comp Θ).torelliSubgroup := by
  rw [MonoidHom.isMulTorsionFree_torelliSubgroup_iff_forall_isOfFinOrder]
  intro x hfin hker
  have h1 : Θ x = 1 := eq_one_of_isOfFinOrder_of_mem_cappedTorelliSubgroup hr
    (mem_cappedTorelliSubgroup_iff.mpr hker) (Θ.isOfFinOrder hfin)
  exact hΘ (h1.trans (map_one Θ).symm)

/-- For `r ≤ 1` and any injective homomorphism `Θ : G →* peripheralOuterSubgroup g r`, every
finite-order element of `G` killed by `(cappedHomologyRep g r).comp Θ` is trivial. -/
theorem eq_one_of_isOfFinOrder_of_comp_eq_one_of_injective {G : Type*} [Group G]
    {g r : ℕ} (hr : r ≤ 1) {Θ : G →* peripheralOuterSubgroup g r}
    (hΘ : Function.Injective Θ) {x : G} (hfin : IsOfFinOrder x)
    (hker : (cappedHomologyRep g r).comp Θ x = 1) : x = 1 :=
  (MonoidHom.isMulTorsionFree_torelliSubgroup_iff_forall_isOfFinOrder _).mp
    (isMulTorsionFree_torelliSubgroup_comp_of_injective hr hΘ) x hfin hker

/-- For `r ≤ 1` and any injective homomorphism `Θ : G →* peripheralOuterSubgroup g r`, every
finite subgroup of `((cappedHomologyRep g r).comp Θ).torelliSubgroup` is trivial. -/
theorem eq_bot_of_finite_subgroup_torelliSubgroup_comp_of_injective {G : Type*} [Group G]
    {g r : ℕ} (hr : r ≤ 1) {Θ : G →* peripheralOuterSubgroup g r}
    (hΘ : Function.Injective Θ)
    (K : Subgroup ((cappedHomologyRep g r).comp Θ).torelliSubgroup) [Finite K] :
    K = ⊥ :=
  MonoidHom.eq_bot_of_finite_subgroup_torelliSubgroup
    (isMulTorsionFree_torelliSubgroup_comp_of_injective hr hΘ) K

/-- For `r ≤ 1` and any injective homomorphism `Θ : G →* peripheralOuterSubgroup g r`, the
composite representation `(cappedHomologyRep g r).comp Θ` restricts injectively to every finite
subgroup `K ≤ G`. -/
theorem injective_domRestrict_comp_of_finite_of_injective {G : Type*} [Group G]
    {g r : ℕ} (hr : r ≤ 1) {Θ : G →* peripheralOuterSubgroup g r}
    (hΘ : Function.Injective Θ) (K : Subgroup G) [Finite K] :
    Function.Injective (((cappedHomologyRep g r).comp Θ).domRestrict K) :=
  MonoidHom.injective_domRestrict_of_finite_of_isMulTorsionFree_torelliSubgroup
    (isMulTorsionFree_torelliSubgroup_comp_of_injective hr hΘ) K

/-- For `r ≤ 1`, the oriented capped Torelli subgroup of `orientedPeripheralOuterSubgroup g r` is
torsion-free. -/
theorem isMulTorsionFree_orientedCappedTorelliSubgroup {g r : ℕ} (hr : r ≤ 1) :
    IsMulTorsionFree
      (((cappedHomologyRep g r).comp
        (Subgroup.inclusion
          (orientedPeripheralOuterSubgroup_le_peripheralOuterSubgroup g r))).torelliSubgroup) :=
  isMulTorsionFree_torelliSubgroup_comp_of_injective hr (Subgroup.inclusion_injective _)

/-- For `r ≤ 1`, the capped homology representation restricted to
`orientedPeripheralOuterSubgroup g r` is injective on every finite subgroup
`K ≤ orientedPeripheralOuterSubgroup g r`. -/
theorem injective_domRestrict_orientedCappedHomologyRep_of_finite {g r : ℕ} (hr : r ≤ 1)
    (K : Subgroup (orientedPeripheralOuterSubgroup g r)) [Finite K] :
    Function.Injective
      (((cappedHomologyRep g r).comp
        (Subgroup.inclusion
          (orientedPeripheralOuterSubgroup_le_peripheralOuterSubgroup g r))).domRestrict K) :=
  injective_domRestrict_comp_of_finite_of_injective hr (Subgroup.inclusion_injective _) K

end CappedTorelliCorollaries

/-! ### 3. Serre Level-`ℓ` Congruence Torsion-Freeness and Finite-Subgroup Bounds -/

section SerreCongruence

/-- **Serre level-`ℓ` congruence torsion-freeness for `peripheralOuterSubgroup g r`**:
for `r ≤ 1` and `3 ≤ ℓ`, the pullback of
`principalCongruenceSubgroupZMod (Fin g ⊕ Fin g) ℓ` along `cappedHomologyRep g r` is
torsion-free. -/
theorem isMulTorsionFree_comap_principalCongruenceSubgroupZMod {g r ℓ : ℕ}
    (hr : r ≤ 1) (hℓ : 3 ≤ ℓ) :
    IsMulTorsionFree
      ((Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin g ⊕ Fin g) ℓ).comap
        (cappedHomologyRep g r)) := by
  refine isMulTorsionFree_iff_not_isOfFinOrder.mpr fun x hx1 hfin ↦ hx1 (Subtype.ext ?_)
  have hfin' : IsOfFinOrder x.1 :=
    ((Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin g ⊕ Fin g) ℓ).comap
      (cappedHomologyRep g r)).subtype.isOfFinOrder hfin
  have hgl : cappedHomologyRep g r x.1 = 1 :=
    Matrix.GeneralLinearGroup.eq_one_of_mem_principalCongruenceSubgroupZMod_of_isOfFinOrder
      hℓ x.2 ((cappedHomologyRep g r).isOfFinOrder hfin')
  exact eq_one_of_isOfFinOrder_of_mem_cappedTorelliSubgroup hr
    (mem_cappedTorelliSubgroup_iff.mpr hgl) hfin'

/-- For `r ≤ 1` and `3 ≤ ℓ`, the level-`ℓ` principal congruence pullback in
`peripheralOuterSubgroup g r` is normal, of finite index, and torsion-free. -/
theorem normal_finiteIndex_isMulTorsionFree_comap_principalCongruenceSubgroupZMod {g r ℓ : ℕ}
    (hr : r ≤ 1) (hℓ : 3 ≤ ℓ) :
    ((Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin g ⊕ Fin g) ℓ).comap
        (cappedHomologyRep g r)).Normal ∧
      ((Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin g ⊕ Fin g) ℓ).comap
        (cappedHomologyRep g r)).FiniteIndex ∧
      IsMulTorsionFree
        ((Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin g ⊕ Fin g) ℓ).comap
          (cappedHomologyRep g r)) := by
  have : NeZero ℓ := ⟨by omega⟩
  refine ⟨Subgroup.normal_comap _, ?_,
    isMulTorsionFree_comap_principalCongruenceSubgroupZMod hr hℓ⟩
  rw [Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod_def]
  exact Subgroup.finiteIndex_ker
    ((Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod ℓ))).comp (cappedHomologyRep g r))

/-- **Serre finite-subgroup rigidity (modulo-`ℓ` injectivity)**: for `r ≤ 1`, `3 ≤ ℓ`, and
every finite subgroup `K ≤ peripheralOuterSubgroup g r`, the modulo-`ℓ` capped homology
representation restricts injectively to `K`. -/
theorem injective_domRestrict_modZMod_cappedHomologyRep_of_finite {g r ℓ : ℕ}
    (hr : r ≤ 1) (hℓ : 3 ≤ ℓ)
    (K : Subgroup (peripheralOuterSubgroup g r)) [Finite K] :
    Function.Injective
      (((Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod ℓ))).comp
        (cappedHomologyRep g r)).domRestrict K) := by
  refine MonoidHom.injective_domRestrict_of_finite_of_isMulTorsionFree_torelliSubgroup ?_ K
  have hker :
      ((Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod ℓ))).comp
        (cappedHomologyRep g r)).torelliSubgroup =
      (Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin g ⊕ Fin g) ℓ).comap
        (cappedHomologyRep g r) := by
    rw [Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod_def]; rfl
  rw [hker]
  exact isMulTorsionFree_comap_principalCongruenceSubgroupZMod hr hℓ

/-- **Serre finite-subgroup rigidity (order divisibility)**: for `r ≤ 1` and `3 ≤ ℓ`, the
cardinality of every finite subgroup `K ≤ peripheralOuterSubgroup g r` divides
`Nat.card (GL (Fin g ⊕ Fin g) (ZMod ℓ))`. -/
theorem card_subgroup_dvd_card_gl_zmod {g r ℓ : ℕ} (hr : r ≤ 1) (hℓ : 3 ≤ ℓ)
    (K : Subgroup (peripheralOuterSubgroup g r)) [Finite K] :
    Nat.card K ∣ Nat.card (GL (Fin g ⊕ Fin g) (ZMod ℓ)) :=
  Subgroup.card_dvd_of_injective _
    (injective_domRestrict_modZMod_cappedHomologyRep_of_finite hr hℓ K)

/-- For `r ≤ 1` and `3 ≤ ℓ`, the multiplicative order of every finite-order element
`x : peripheralOuterSubgroup g r` divides `Nat.card (GL (Fin g ⊕ Fin g) (ZMod ℓ))`. -/
theorem orderOf_dvd_card_gl_zmod {g r ℓ : ℕ} (hr : r ≤ 1) (hℓ : 3 ≤ ℓ)
    {x : peripheralOuterSubgroup g r} (hfin : IsOfFinOrder x) :
    orderOf x ∣ Nat.card (GL (Fin g ⊕ Fin g) (ZMod ℓ)) := by
  have : Finite (Subgroup.zpowers x) := hfin.finite_zpowers
  rw [← Nat.card_zpowers]
  exact card_subgroup_dvd_card_gl_zmod hr hℓ (Subgroup.zpowers x)

/-- **Virtual torsion-freeness of `peripheralOuterSubgroup g r`** (Serre 1960; Ivanov 1992):
for `r ≤ 1`, `peripheralOuterSubgroup g r` contains a normal, finite-index, torsion-free subgroup
(witnessed at level `ℓ = 3`). -/
theorem exists_normal_finiteIndex_isMulTorsionFree_peripheralOuterSubgroup {g r : ℕ}
    (hr : r ≤ 1) :
    ∃ N : Subgroup (peripheralOuterSubgroup g r),
      N.Normal ∧ N.FiniteIndex ∧ IsMulTorsionFree N :=
  ⟨(Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin g ⊕ Fin g) 3).comap
      (cappedHomologyRep g r),
    normal_finiteIndex_isMulTorsionFree_comap_principalCongruenceSubgroupZMod hr (le_refl 3)⟩

end SerreCongruence

end TauCeti.SurfaceGroup.Orientable

/-! ### 4. Closed Topological Surface `homologicalTorelliSubgroup` Corollaries -/

namespace Homeomorph.MappingClassGroup

section ClosedSurfaceTorelliCorollaries

/-- On a closed orientable surface of genus at least `1`, every nontrivial finite-order mapping
class acts nontrivially on `Abelianization (FundamentalGroup S x₀)`. -/
@[megatheorem_corollary]
theorem toAbelianizationAut_ne_one_of_ne_one_of_isOfFinOrder
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (ho : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (hg : 1 ≤ TauCeti.surfaceGenus S) {x₀ : S} {g : MappingClassGroup S}
    (hg1 : g ≠ 1) (hfin : IsOfFinOrder g) :
    toAbelianizationAut x₀ g ≠ 1 := fun h1 ↦
  hg1 (eq_one_of_isOfFinOrder_of_mem_homologicalTorelliSubgroup hE ho hg
    (mem_homologicalTorelliSubgroup_iff.mpr h1) hfin)

/-- On a closed orientable surface of genus at least `1`, every finite subgroup of
`homologicalTorelliSubgroup x₀` is trivial. -/
@[megatheorem_corollary]
theorem eq_bot_of_finite_subgroup_homologicalTorelliSubgroup
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (ho : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (hg : 1 ≤ TauCeti.surfaceGenus S) (x₀ : S)
    (K : Subgroup (homologicalTorelliSubgroup x₀)) [Finite K] :
    K = ⊥ :=
  @MonoidHom.eq_bot_of_finite_subgroup_torelliSubgroup _ _ _ _ (toAbelianizationAut x₀)
    (torelli_isMulTorsionFree hE ho hg x₀) K ‹_›

/-- On a closed orientable surface of genus at least `1`, every finite subgroup
`K ≤ MappingClassGroup S` meets `homologicalTorelliSubgroup x₀` trivially. -/
@[megatheorem_corollary]
theorem inf_homologicalTorelliSubgroup_eq_bot_of_finite
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (ho : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (hg : 1 ≤ TauCeti.surfaceGenus S) (x₀ : S)
    (K : Subgroup (MappingClassGroup S)) [Finite K] :
    K ⊓ homologicalTorelliSubgroup x₀ = ⊥ :=
  MonoidHom.inf_torelliSubgroup_eq_bot_of_finite
    (torelli_isMulTorsionFree hE ho hg x₀) K

/-- For any symplectic representation `ρ : MappingClassGroup S →* TauCeti.GLSymplecticFin m ℤ`
on a closed orientable surface of genus at least `1` with
`torelliSubgroup ρ ≤ homologicalTorelliSubgroup x₀`, every finite subgroup of
`torelliSubgroup ρ` is trivial. -/
@[megatheorem_corollary]
theorem eq_bot_of_finite_subgroup_torelliSubgroup_of_le_homologicalTorelliSubgroup
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (ho : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (hg : 1 ≤ TauCeti.surfaceGenus S) {x₀ : S} {m : ℕ}
    {ρ : MappingClassGroup S →* TauCeti.GLSymplecticFin m ℤ}
    (hρ : TauCeti.GLSymplecticFin.torelliSubgroup ρ ≤ homologicalTorelliSubgroup x₀)
    (K : Subgroup (TauCeti.GLSymplecticFin.torelliSubgroup ρ)) [Finite K] :
    K = ⊥ :=
  @MonoidHom.eq_bot_of_finite_subgroup_torelliSubgroup _ _ _ _ ρ
    (isMulTorsionFree_torelliSubgroup_of_le_homologicalTorelliSubgroup hE ho hg hρ) K ‹_›

end ClosedSurfaceTorelliCorollaries

end Homeomorph.MappingClassGroup
