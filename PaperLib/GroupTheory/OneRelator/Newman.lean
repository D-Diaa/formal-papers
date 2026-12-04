module

public import PaperLib.GroupTheory.OneRelator.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Centralizer Cyclicity and Sharpness Witnesses for One-Relator Groups with Torsion

This module proves the finite one-relator special case and hypothesis-sharpness witnesses
associated with centralizer cyclicity in one-relator groups with torsion:

1. `Group.isCyclic_centralizer_of_isOneRelatorGroup_of_finite`: cyclicity of all centralizers in
   finite one-relator groups.
2. `Group.not_isCyclic_centralizer_one_presentedGroup_fin2_sq`: sharpness of the `x ≠ 1`
   hypothesis on the two-generator one-relator group with torsion $\langle a, b \mid a^2 \rangle$.
3. `Group.newman_sharpness_zmod2_prod`: sharpness of `Group.IsOneRelatorGroup` on the Klein four
   group $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$.

## Main declarations

* `Group.isCyclic_centralizer_of_isOneRelatorGroup_of_finite`
* `Group.not_isCyclic_centralizer_one_presentedGroup_fin2_sq`
* `Group.newman_sharpness_zmod2_prod`
-/

public section

universe u

namespace Group

/-- **Finite one-relator case of Newman's centralizer theorem**: in any finite one-relator group
`G`, the centralizer of every element `x : G` is cyclic. -/
theorem isCyclic_centralizer_of_isOneRelatorGroup_of_finite {G : Type u} [Group G]
    [IsOneRelatorGroup G] [Finite G] (x : G) :
    IsCyclic (Subgroup.centralizer ({x} : Set G)) := by
  have : IsCyclic G := isCyclic_of_isOneRelatorGroup_of_finite
  exact isCyclic_of_injective (Subgroup.centralizer ({x} : Set G)).subtype Subtype.val_injective

/-- **Sharpness witness for `x ≠ 1` in Newman's centralizer theorem**: the two-generator
one-relator group `G = PresentedGroup {FreeGroup.of 0 ^ 2}` ($\langle a, b \mid a^2 \rangle$) is
one-relator and contains a nonidentity element of finite order, yet
`Subgroup.centralizer ({(1 : G)} : Set G)` is not cyclic. -/
theorem not_isCyclic_centralizer_one_presentedGroup_fin2_sq :
    let r : FreeGroup (Fin 2) := FreeGroup.of 0 ^ 2
    let G := PresentedGroup ({r} : Set (FreeGroup (Fin 2)))
    IsOneRelatorGroup G ∧
      (∃ g : G, g ≠ 1 ∧ IsOfFinOrder g) ∧
      ¬ IsCyclic (Subgroup.centralizer ({(1 : G)} : Set G)) := by
  intro r G
  let f : Fin 2 → Equiv.Perm (Fin 3) := ![Equiv.swap 0 1, Equiv.swap 1 2]
  have hf : ∀ w ∈ ({r} : Set (FreeGroup (Fin 2))), FreeGroup.lift f w = 1 := by
    rintro _ rfl
    change FreeGroup.lift f (FreeGroup.of 0 ^ 2) = 1
    rw [map_pow, FreeGroup.lift_apply_of]
    decide
  let φ : G →* Equiv.Perm (Fin 3) := PresentedGroup.toGroup hf
  let a : G := PresentedGroup.of (0 : Fin 2)
  let b : G := PresentedGroup.of (1 : Fin 2)
  have ha_im : φ a = Equiv.swap 0 1 := PresentedGroup.toGroup.of hf
  have hb_im : φ b = Equiv.swap 1 2 := PresentedGroup.toGroup.of hf
  have ha_ne : a ≠ 1 := by
    intro ha1
    have h1 : φ a = 1 := by rw [ha1, map_one]
    rw [ha_im] at h1
    exact (by decide : Equiv.swap (0 : Fin 3) 1 ≠ 1) h1
  have ha_sq : a ^ 2 = 1 := by
    change (PresentedGroup.mk ({r} : Set (FreeGroup (Fin 2))) (FreeGroup.of 0)) ^ 2 = 1
    rw [← map_pow]
    exact PresentedGroup.one_of_mem rfl
  have ha_fin : IsOfFinOrder a := isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, ha_sq⟩
  refine ⟨isOneRelatorGroup_presentedGroup_singleton r, ⟨a, ha_ne, ha_fin⟩, ?_⟩
  intro hcyc
  have ha_mem : a ∈ Subgroup.centralizer ({(1 : G)} : Set G) :=
    Subgroup.mem_centralizer_singleton_iff.mpr (Commute.one_right a)
  have hb_mem : b ∈ Subgroup.centralizer ({(1 : G)} : Set G) :=
    Subgroup.mem_centralizer_singleton_iff.mpr (Commute.one_right b)
  have hcomm_sub : (⟨a, ha_mem⟩ : Subgroup.centralizer ({(1 : G)} : Set G)) * ⟨b, hb_mem⟩ =
      ⟨b, hb_mem⟩ * ⟨a, ha_mem⟩ :=
    (IsCyclic.commGroup (α := Subgroup.centralizer ({(1 : G)} : Set G))).mul_comm _ _
  have hcomm : a * b = b * a := congrArg Subtype.val hcomm_sub
  have him : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 =
      Equiv.swap 1 2 * Equiv.swap 0 1 := by
    rw [← ha_im, ← hb_im, ← map_mul, ← map_mul, hcomm]
  exact (by decide : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
    Equiv.swap 1 2 * Equiv.swap 0 1) him

/-- **Sharpness witness for `Group.IsOneRelatorGroup` in Newman's centralizer theorem**:
`Multiplicative (ZMod 2 × ZMod 2)` is nontrivial and has nontrivial torsion, yet contains a
nonidentity element whose centralizer is not cyclic, and is not a one-relator group. -/
theorem newman_sharpness_zmod2_prod :
    Nontrivial (Multiplicative (ZMod 2 × ZMod 2)) ∧
      (∃ g : Multiplicative (ZMod 2 × ZMod 2), g ≠ 1 ∧ IsOfFinOrder g) ∧
      (∃ x : Multiplicative (ZMod 2 × ZMod 2),
        x ≠ 1 ∧ ¬ IsCyclic (Subgroup.centralizer ({x} : Set _))) ∧
      ¬ IsOneRelatorGroup (Multiplicative (ZMod 2 × ZMod 2)) := by
  let x : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 0)
  let y : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0, 1)
  have hx_ne : x ≠ 1 := by decide
  have hy_ne : y ≠ 1 := by decide
  have hxy : x ≠ y := by decide
  have hx_sq : x ^ 2 = 1 := by decide
  have hx_fin : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hx_sq⟩
  have hnot_cyc : ¬ IsCyclic (Multiplicative (ZMod 2 × ZMod 2)) := by
    rintro ⟨⟨c, hc⟩⟩
    have hc_sq : c ^ (2 : ℤ) = 1 :=
      (by decide : ∀ z : Multiplicative (ZMod 2 × ZMod 2), z ^ (2 : ℤ) = 1) c
    have hpow (z : Multiplicative (ZMod 2 × ZMod 2)) : z = 1 ∨ z = c := by
      obtain ⟨k, hk_eq⟩ := hc z
      dsimp only at hk_eq
      have hmod : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
      have hr : k % 2 = 0 ∨ k % 2 = 1 := by omega
      have hk : c ^ k = c ^ (k % 2) := by
        conv_lhs => rw [hmod, zpow_add, zpow_mul, hc_sq, one_zpow, one_mul]
      rcases hr with h0 | h1
      · left; rw [← hk_eq, hk, h0, zpow_zero]
      · right; rw [← hk_eq, hk, h1, zpow_one]
    have hxc : x = c := (hpow x).resolve_left hx_ne
    have hyc : y = c := (hpow y).resolve_left hy_ne
    exact hxy (hxc.trans hyc.symm)
  have hnot_cyc_cent : ¬ IsCyclic (Subgroup.centralizer ({x} : Set _)) := by
    intro hcyc
    have htop : Subgroup.centralizer ({x} : Set (Multiplicative (ZMod 2 × ZMod 2))) = ⊤ := by
      ext z
      simp [Subgroup.mem_centralizer_iff, mul_comm]
    let e : Subgroup.centralizer ({x} : Set (Multiplicative (ZMod 2 × ZMod 2))) ≃*
        Multiplicative (ZMod 2 × ZMod 2) :=
      (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
    exact hnot_cyc (isCyclic_of_surjective e.toMonoidHom e.surjective)
  exact ⟨⟨⟨x, 1, hx_ne⟩⟩, ⟨x, hx_ne, hx_fin⟩, ⟨x, hx_ne, hnot_cyc_cent⟩,
    not_isOneRelatorGroup_of_finite_of_not_isCyclic hnot_cyc⟩

end Group

end
