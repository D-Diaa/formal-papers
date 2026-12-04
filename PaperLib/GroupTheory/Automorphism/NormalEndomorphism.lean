/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.GroupExtension.StemExtension
public import PaperLib.GroupTheory.Subgroup.NormalSubgroup
public import PaperLib.GroupTheory.Subgroup.CentralProduct

import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Order.OrderIsoNat

/-!
# Normal Endomorphisms, Fitting's Lemma, and Stem Groups

This module formalizes normal endomorphisms of monoids and groups, Fitting's decomposition lemma
under the maximal and minimal conditions on normal subgroups, and Philip Hall's class of stem
groups ($Z(G) \le [G, G]$). All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `MonoidHom.IsNormalEndomorphism`: predicate for a monoid endomorphism commuting with
  conjugation by every unit.
* `Group.IsStem`: predicate for a group whose center is contained in its derived subgroup.

## Main results

* `MonoidHom.isNormalEndomorphism_iff`, `MonoidHom.isNormalEndomorphism_iff_group`,
  `MonoidHom.isNormalEndomorphism_iff_comp_conj`: characterizations of normal endomorphisms.
* `MonoidHom.IsNormalEndomorphism.id`, `MonoidHom.IsNormalEndomorphism.one`,
  `MonoidHom.IsNormalEndomorphism.comp`, `MonoidHom.IsNormalEndomorphism.pow`,
  `MonoidHom.IsNormalEndomorphism.of_range_le_center`,
  `MonoidHom.IsNormalEndomorphism.normal_range`,
  `MonoidHom.IsNormalEndomorphism.normal_range_pow`,
  `MonoidHom.IsNormalEndomorphism.commutatorElement_left`,
  `MonoidHom.IsNormalEndomorphism.commutatorElement_right`,
  `MonoidHom.IsNormalEndomorphism.pow_two_commutatorElement`,
  `MonoidHom.IsNormalEndomorphism.pow_two_eq_self_on_commutator`: basic closure, range-normality,
  and commutator identities for normal endomorphisms.
* `MonoidHom.IsNormalEndomorphism.exists_pow_range_eq_and_ker_eq_and_compl`: Fitting's lemma
  for normal endomorphisms of groups satisfying Max-n (`WellFoundedGT (PaperLib.NormalSubgroup G)`)
  and Min-n (`WellFoundedLT (PaperLib.NormalSubgroup G)`).
* `Group.IsStem.mem_commutator_of_mem_center`, `Group.IsStem.of_center_eq_bot`,
  `Group.IsStem.of_mulEquiv`, `Group.IsStem.isStemExtension_quotientCenter`,
  `Group.IsStem.prod`: structural properties and closure of stem groups.
* `MonoidHom.isNormalEndomorphism_id_perm_fin_three`,
  `Equiv.Perm.not_isNormalEndomorphism_conj_swap_fin_three`, `QuaternionGroup.isStem_two`,
  `Multiplicative.not_isStem_zmod_two`: positive and negative witnesses.

## References

* Derek J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in
  Mathematics, vol. 80, Springer, 1996, §3.3 (normal endomorphisms and Fitting's lemma).
* Philip Hall, *The classification of prime-power groups*, *J. Reine Angew. Math.* **182**
  (1940), 130–141 (stem groups and isoclinism).
-/

public section

open Subgroup
open scoped commutatorElement

namespace MonoidHom

section MonoidDefs

/-- A monoid endomorphism `φ : G →* G` is **normal** if it commutes with conjugation by every unit
`u : Gˣ`. -/
@[expose] def IsNormalEndomorphism {G : Type*} [Monoid G] (φ : G →* G) : Prop :=
  ∀ (u : Gˣ) (x : G), φ (u * x * ↑u⁻¹) = u * φ x * ↑u⁻¹

/-- Definitional unfolding of `MonoidHom.IsNormalEndomorphism`. -/
theorem isNormalEndomorphism_def {G : Type*} [Monoid G] (φ : G →* G) :
    φ.IsNormalEndomorphism = ∀ (u : Gˣ) (x : G), φ (u * x * ↑u⁻¹) = u * φ x * ↑u⁻¹ :=
  rfl

/-- Logical characterization of `MonoidHom.IsNormalEndomorphism`. -/
@[grind =]
theorem isNormalEndomorphism_iff {G : Type*} [Monoid G] {φ : G →* G} :
    φ.IsNormalEndomorphism ↔ ∀ (u : Gˣ) (x : G), φ (u * x * ↑u⁻¹) = u * φ x * ↑u⁻¹ :=
  Iff.rfl

/-- The identity endomorphism is normal. -/
theorem IsNormalEndomorphism.id (G : Type*) [Monoid G] :
    (MonoidHom.id G).IsNormalEndomorphism :=
  fun _ _ ↦ rfl

/-- The trivial endomorphism of a monoid is normal. -/
theorem IsNormalEndomorphism.one (G : Type*) [Monoid G] :
    (1 : G →* G).IsNormalEndomorphism :=
  fun u _ ↦ by simp only [one_apply, mul_one, Units.mul_inv]

variable {G : Type*} [Monoid G]

/-- A normal endomorphism commutes with conjugation by any unit `u : Gˣ`. -/
theorem IsNormalEndomorphism.commute_conj {φ : G →* G} (hφ : φ.IsNormalEndomorphism)
    (u : Gˣ) (x : G) : φ (u * x * ↑u⁻¹) = u * φ x * ↑u⁻¹ :=
  hφ u x

/-- Composition of normal endomorphisms is normal. -/
theorem IsNormalEndomorphism.comp {φ ψ : G →* G} (hφ : φ.IsNormalEndomorphism)
    (hψ : ψ.IsNormalEndomorphism) : (φ.comp ψ).IsNormalEndomorphism :=
  fun u x ↦ by simp only [comp_apply, hφ.commute_conj, hψ.commute_conj]

/-- Every power `φ ^ n` in `Monoid.End G` of a normal endomorphism `φ` is normal. -/
theorem IsNormalEndomorphism.pow {φ : Monoid.End G} (hφ : φ.IsNormalEndomorphism) :
    ∀ n : ℕ, (φ ^ n).IsNormalEndomorphism
  | 0 => IsNormalEndomorphism.id G
  | n + 1 => by
    rw [pow_succ]
    exact (IsNormalEndomorphism.pow hφ n).comp hφ

end MonoidDefs

section GroupBasic

variable {G : Type*} [Group G]

/-- In a group `G`, an endomorphism `φ : G →* G` is normal if and only if
`φ (g * x * g⁻¹) = g * φ x * g⁻¹` for all `g, x : G`. -/
theorem isNormalEndomorphism_iff_group {φ : G →* G} :
    φ.IsNormalEndomorphism ↔ ∀ g x : G, φ (g * x * g⁻¹) = g * φ x * g⁻¹ := by
  refine ⟨fun h g x ↦ h (Units.mk g g⁻¹ (mul_inv_cancel g) (inv_mul_cancel g)) x,
    fun h u x ↦ ?_⟩
  simpa only [Units.val_inv_eq_inv_val] using h (u : G) x

/-- In a group `G`, an endomorphism `φ : G →* G` is normal if and only if it commutes with every
inner automorphism `MulAut.conj g`. -/
theorem isNormalEndomorphism_iff_comp_conj {φ : G →* G} :
    φ.IsNormalEndomorphism ↔
      ∀ g : G, φ.comp (MulAut.conj g).toMonoidHom = (MulAut.conj g).toMonoidHom.comp φ := by
  rw [isNormalEndomorphism_iff_group]
  simp only [MonoidHom.ext_iff, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]

/-- Group conjugation property of a normal endomorphism. -/
theorem IsNormalEndomorphism.conj {φ : G →* G} (hφ : φ.IsNormalEndomorphism) (g x : G) :
    φ (g * x * g⁻¹) = g * φ x * g⁻¹ :=
  isNormalEndomorphism_iff_group.mp hφ g x

/-- Any endomorphism whose range is contained in the center `Subgroup.center G` is normal. -/
theorem IsNormalEndomorphism.of_range_le_center {φ : G →* G}
    (hφ : φ.range ≤ Subgroup.center G) : φ.IsNormalEndomorphism := by
  rw [isNormalEndomorphism_iff_group]
  intro g x
  have hx : φ x ∈ Subgroup.center G := hφ ⟨x, rfl⟩
  rw [map_mul, map_mul, map_inv, Subgroup.mem_center_iff.mp hx (φ g), mul_inv_cancel_right,
    Subgroup.mem_center_iff.mp hx g, mul_inv_cancel_right]

/-- The image `φ.range` of a normal endomorphism `φ` is a normal subgroup of `G`. -/
theorem IsNormalEndomorphism.normal_range {φ : G →* G} (hφ : φ.IsNormalEndomorphism) :
    φ.range.Normal where
  conj_mem := by
    rintro _ ⟨x, rfl⟩ g
    exact ⟨g * x * g⁻¹, hφ.conj g x⟩

/-- For every `n : ℕ`, `(φ ^ n).range` is a normal subgroup when `φ : Monoid.End G` is normal. -/
theorem IsNormalEndomorphism.normal_range_pow {φ : Monoid.End G} (hφ : φ.IsNormalEndomorphism)
    (n : ℕ) : (φ ^ n).range.Normal :=
  (hφ.pow n).normal_range

/-- A normal endomorphism acts on a commutator `⁅x, y⁆` by acting on the left factor:
`φ ⁅x, y⁆ = ⁅φ x, y⁆`. -/
theorem IsNormalEndomorphism.commutatorElement_left {φ : G →* G} (hφ : φ.IsNormalEndomorphism)
    (x y : G) : φ ⁅x, y⁆ = ⁅φ x, y⁆ := by
  have h1 : ⁅x, y⁆ = x * (y * x⁻¹ * y⁻¹) := by simp only [commutatorElement_def, mul_assoc]
  rw [h1, map_mul, hφ.conj y x⁻¹, map_inv, commutatorElement_def]
  simp only [mul_assoc]

/-- A normal endomorphism acts on a commutator `⁅x, y⁆` by acting on the right factor:
`φ ⁅x, y⁆ = ⁅x, φ y⁆`. -/
theorem IsNormalEndomorphism.commutatorElement_right {φ : G →* G} (hφ : φ.IsNormalEndomorphism)
    (x y : G) : φ ⁅x, y⁆ = ⁅x, φ y⁆ := by
  rw [commutatorElement_def, map_mul, hφ.conj x y, map_inv, ← commutatorElement_def]

/-- For any normal endomorphism `φ`, `(φ ^ 2) ⁅x, y⁆ = φ ⁅x, y⁆` for all `x, y : G`. -/
theorem IsNormalEndomorphism.pow_two_commutatorElement {φ : G →* G} (hφ : φ.IsNormalEndomorphism)
    (x y : G) : φ (φ ⁅x, y⁆) = φ ⁅x, y⁆ := by
  calc
    φ (φ ⁅x, y⁆) = φ ⁅x, φ y⁆ := congrArg φ (hφ.commutatorElement_right x y)
    _ = ⁅φ x, φ y⁆ := hφ.commutatorElement_left x (φ y)
    _ = φ ⁅x, y⁆ := (map_commutatorElement φ x y).symm

/-- Every normal endomorphism `φ` is idempotent on the derived subgroup `[G, G]`. -/
theorem IsNormalEndomorphism.pow_two_eq_self_on_commutator {φ : G →* G}
    (hφ : φ.IsNormalEndomorphism) {w : G} (hw : w ∈ commutator G) : φ (φ w) = φ w := by
  change w ∈ Subgroup.closure { g : G | ∃ g₁ ∈ (⊤ : Subgroup G), ∃ g₂ ∈ (⊤ : Subgroup G),
    ⁅g₁, g₂⁆ = g } at hw
  refine Subgroup.closure_induction
    (fun _ ⟨g₁, _, g₂, _, h⟩ ↦ h ▸ hφ.pow_two_commutatorElement g₁ g₂)
    (by simp only [map_one])
    (fun _ _ _ _ ha hb ↦ by simp only [map_mul, ha, hb])
    (fun _ _ ha ↦ by simp only [map_inv, ha]) hw

end GroupBasic

section Fitting

variable {G : Type*} [Group G]

private def powHom (φ : Monoid.End G) (n : ℕ) : G →* G := φ ^ n

private lemma normalEndomorphism_ker_mono (φ : Monoid.End G) :
    Monotone fun n : ℕ ↦ PaperLib.NormalSubgroup.ofSubgroup (powHom φ n).ker := by
  intro m n hmn x hx
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [PaperLib.NormalSubgroup.mem_ofSubgroup, mem_ker] at hx ⊢
  change (φ ^ (m + k)) x = 1
  rw [add_comm, pow_add]
  change (φ ^ k) (powHom φ m x) = 1
  rw [hx, map_one]

private lemma normalEndomorphism_range_anti {φ : Monoid.End G} (hφ : φ.IsNormalEndomorphism) :
    Antitone fun n : ℕ ↦
      @PaperLib.NormalSubgroup.ofSubgroup G _ (powHom φ n).range (hφ.normal_range_pow n) := by
  rintro m n hmn y hy
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  obtain ⟨x, rfl⟩ := hy
  refine ⟨(φ ^ k) x, ?_⟩
  exact congrArg (fun f : Monoid.End G ↦ f x) (pow_add φ m k).symm

/-- **Fitting's lemma for normal endomorphisms**: if `G` satisfies both the maximal and minimal
conditions on normal subgroups and `φ : Monoid.End G` is a normal endomorphism, then there exists
`r > 0` such that `(φ ^ r).range` and `(φ ^ r).ker` stabilize for all higher powers and form an
internal direct product decomposition `G = im(φ ^ r) × ker(φ ^ r)`. -/
theorem IsNormalEndomorphism.exists_pow_range_eq_and_ker_eq_and_compl {φ : Monoid.End G}
    [WellFoundedGT (PaperLib.NormalSubgroup G)] [WellFoundedLT (PaperLib.NormalSubgroup G)]
    (hφ : φ.IsNormalEndomorphism) :
    ∃ r : ℕ, 0 < r ∧
      (∀ k : ℕ, (φ ^ (r + k) : G →* G).range = (φ ^ r : G →* G).range) ∧
      (∀ k : ℕ, (φ ^ (r + k) : G →* G).ker = (φ ^ r : G →* G).ker) ∧
      (φ ^ r : G →* G).range.IsCentralProduct (φ ^ r : G →* G).ker ∧
      (φ ^ r : G →* G).range ⊓ (φ ^ r : G →* G).ker = ⊥ := by
  -- Step 1: Stabilize the ascending kernel chain and descending range chain.
  obtain ⟨r₁, hr₁⟩ :=
    WellFoundedGT.monotone_chain_condition ⟨_, normalEndomorphism_ker_mono φ⟩
  obtain ⟨r₂, hr₂⟩ :=
    WellFoundedLT.antitone_chain_condition (normalEndomorphism_range_anti hφ)
  let r := max r₁ r₂ + 1
  have hr_pos : 0 < r := Nat.succ_pos _
  have hr_ker : ∀ k : ℕ, (powHom φ (r + k)).ker = (powHom φ r).ker := fun k ↦
    congrArg PaperLib.NormalSubgroup.toSubgroup
      ((hr₁ (r + k) (by omega)).symm.trans (hr₁ r (by omega)))
  have hr_range : ∀ k : ℕ, (powHom φ (r + k)).range = (powHom φ r).range := fun k ↦
    congrArg PaperLib.NormalSubgroup.toSubgroup
      ((hr₂ (r + k) (by omega)).symm.trans (hr₂ r (by omega)))
  -- Step 2: Show that `im(φ^r)` and `ker(φ^r)` intersect trivially.
  have hdisj : (powHom φ r).range ⊓ (powHom φ r).ker = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨⟨x, rfl⟩, hy⟩
    have hy1 : powHom φ r (powHom φ r x) = 1 := hy
    have hy2 : powHom φ (r + r) x = 1 := by
      change (φ ^ (r + r)) x = 1
      rw [pow_add]
      exact hy1
    have hxker : x ∈ (powHom φ r).ker := by
      rw [← hr_ker r, mem_ker]
      exact hy2
    exact mem_bot.mpr hxker
  -- Step 3: Show that `im(φ^r)` and `ker(φ^r)` generate `G`.
  have hsup : (powHom φ r).range ⊔ (powHom φ r).ker = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have hg : powHom φ r g ∈ (powHom φ (r + r)).range := by
      rw [hr_range r]
      exact ⟨g, rfl⟩
    obtain ⟨x, hx⟩ := hg
    rw [show g = powHom φ r x * ((powHom φ r x)⁻¹ * g) by simp only [mul_inv_cancel_left]]
    have hmem_range : powHom φ r x ∈ (powHom φ r).range ⊔ (powHom φ r).ker :=
      mem_sup_left ⟨x, rfl⟩
    have hmem_ker : (powHom φ r x)⁻¹ * g ∈ (powHom φ r).ker := by
      rw [mem_ker, map_mul, map_inv]
      have h2r : powHom φ r (powHom φ r x) = powHom φ (r + r) x :=
        congrArg (fun f : Monoid.End G ↦ f x) (pow_add φ r r).symm
      rw [h2r, hx, inv_mul_cancel]
    exact ((powHom φ r).range ⊔ (powHom φ r).ker).mul_mem hmem_range (mem_sup_right hmem_ker)
  -- Step 4: Deduce elementwise commutation from normality and trivial intersection.
  have hnormal_r : (powHom φ r).range.Normal := hφ.normal_range_pow r
  have hnormal_k : (powHom φ r).ker.Normal := MonoidHom.normal_ker _
  have hcp : (φ ^ r : G →* G).range.IsCentralProduct (φ ^ r : G →* G).ker := by
    rw [Subgroup.isCentralProduct_iff_sup_eq_top_and_commute]
    refine ⟨hsup, fun a ha b hb ↦ ?_⟩
    rw [commute_iff_eq]
    have h1 : a * b * a⁻¹ * b⁻¹ ∈ (powHom φ r).range := by
      simpa only [mul_assoc] using (powHom φ r).range.mul_mem ha
        (hnormal_r.conj_mem a⁻¹ (inv_mem ha) b)
    have h2 : a * b * a⁻¹ * b⁻¹ ∈ (powHom φ r).ker := by
      have hk := hnormal_k.conj_mem b hb a
      simpa only [mul_assoc] using (powHom φ r).ker.mul_mem hk (inv_mem hb)
    have hbot : a * b * a⁻¹ * b⁻¹ = 1 := mem_bot.mp (hdisj ▸ Subgroup.mem_inf.mpr ⟨h1, h2⟩)
    calc
      a * b = a * b * a⁻¹ * b⁻¹ * (b * a) := by group
      _ = 1 * (b * a) := by rw [hbot]
      _ = b * a := one_mul _
  exact ⟨r, hr_pos, hr_range, hr_ker, hcp, hdisj⟩

end Fitting

end MonoidHom

namespace Group

section Stem

/-- A group `G` is a **stem group** if its center lies inside its derived subgroup:
`Subgroup.center G ≤ commutator G`. -/
@[expose] def IsStem (G : Type*) [Group G] : Prop :=
  Subgroup.center G ≤ commutator G

/-- Definitional unfolding of `Group.IsStem`. -/
theorem isStem_def (G : Type*) [Group G] :
    IsStem G = (Subgroup.center G ≤ commutator G) :=
  rfl

/-- Logical characterization of `Group.IsStem`. -/
@[grind =]
theorem isStem_iff (G : Type*) [Group G] :
    IsStem G ↔ Subgroup.center G ≤ commutator G :=
  Iff.rfl

variable {G H : Type*} [Group G] [Group H]

/-- Every central element of a stem group belongs to the derived subgroup. -/
theorem IsStem.mem_commutator_of_mem_center (hG : IsStem G) {z : G} (hz : z ∈ center G) :
    z ∈ commutator G :=
  hG hz

/-- Every centerless group is a stem group. -/
theorem IsStem.of_center_eq_bot (hG : center G = ⊥) : IsStem G := by
  rw [isStem_iff, hG]
  exact bot_le

/-- Group isomorphisms preserve `Group.IsStem`. -/
theorem IsStem.of_mulEquiv (hG : IsStem G) (e : G ≃* H) : IsStem H := by
  intro y hy
  obtain ⟨x, rfl⟩ := e.surjective y
  have hx : x ∈ center G := by
    have hmap : e.symm (e x) ∈ (center H).map (e.symm : H →* G) :=
      Subgroup.mem_map_of_mem (e.symm : H →* G) hy
    rw [Subgroup.map_center_eq e.symm] at hmap
    simpa only [MulEquiv.symm_apply_apply] using hmap
  have hec : (commutator G).map e.toMonoidHom = commutator H := by
    change (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆).map e.toMonoidHom =
      ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆
    rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective e.toMonoidHom e.surjective]
  rw [← hec]
  exact ⟨x, hG hx, rfl⟩

/-- The quotient projection `G →* G ⧸ Z(G)` of a stem group `G` is a stem central extension. -/
theorem IsStem.isStemExtension_quotientCenter (hG : IsStem G) :
    (QuotientGroup.mk' (center G)).IsStemExtension where
  surjective := QuotientGroup.mk'_surjective (center G)
  ker_le_center := by rw [QuotientGroup.ker_mk']
  ker_le_commutator := by rw [QuotientGroup.ker_mk']; exact hG

/-- Direct products of stem groups are stem groups. -/
theorem IsStem.prod (hG : IsStem G) (hH : IsStem H) : IsStem (G × H) := by
  have hcomm : (commutator G).prod (commutator H) = commutator (G × H) := by
    change (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆).prod (⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆) =
      ⁅(⊤ : Subgroup (G × H)), (⊤ : Subgroup (G × H))⁆
    rw [← Subgroup.commutator_prod_prod, Subgroup.prod_top, Subgroup.comap_top]
  rw [isStem_iff, Subgroup.center_prod, ← hcomm]
  exact Subgroup.prod_mono hG hH

end Stem

end Group

/-! ### Positive and Negative Witnesses -/

/-- The identity endomorphism on `Equiv.Perm (Fin 3)` is a normal endomorphism. -/
theorem MonoidHom.isNormalEndomorphism_id_perm_fin_three :
    (MonoidHom.id (Equiv.Perm (Fin 3))).IsNormalEndomorphism :=
  MonoidHom.IsNormalEndomorphism.id (Equiv.Perm (Fin 3))

/-- Conjugation by the transposition `(0 1)` in `S₃` is not a normal endomorphism. -/
theorem Equiv.Perm.not_isNormalEndomorphism_conj_swap_fin_three :
    ¬ (MulAut.conj (Equiv.swap (0 : Fin 3) 1)).toMonoidHom.IsNormalEndomorphism := by
  intro h
  have h1 := MonoidHom.isNormalEndomorphism_iff_group.mp h (Equiv.swap 1 2) (Equiv.swap 0 1)
  have hc :
      (MulAut.conj (Equiv.swap (0 : Fin 3) 1))
          (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹) ≠
        Equiv.swap (1 : Fin 3) 2 *
          (MulAut.conj (Equiv.swap (0 : Fin 3) 1)) (Equiv.swap 0 1) *
          (Equiv.swap 1 2)⁻¹ := by
    decide
  exact hc h1

/-- The quaternion group `Q₈` is a stem group with nontrivial center equal to its derived
subgroup. -/
theorem QuaternionGroup.isStem_two : Group.IsStem (QuaternionGroup 2) := by
  intro z hz
  have hz' : z = QuaternionGroup.a 0 ∨ z = QuaternionGroup.a 2 := by
    have hmem : ∀ g : QuaternionGroup 2, g * z = z * g := Subgroup.mem_center_iff.mp hz
    fin_cases z <;> first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | exact absurd (hmem (QuaternionGroup.xa 0)) (by decide)
      | exact absurd (hmem (QuaternionGroup.a 1)) (by decide)
  rcases hz' with rfl | rfl
  · exact (commutator (QuaternionGroup 2)).one_mem
  · have hcomm :
        ⁅(QuaternionGroup.a 1 : QuaternionGroup 2),
          (QuaternionGroup.xa 0 : QuaternionGroup 2)⁆ =
        QuaternionGroup.a 2 := by
      decide
    rw [← hcomm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- The cyclic group `ZMod 2` of order $2$ is abelian and nontrivial, hence not a stem group. -/
theorem Multiplicative.not_isStem_zmod_two :
    ¬ Group.IsStem (Multiplicative (ZMod 2)) := by
  intro h
  have h1 : (Multiplicative.ofAdd (1 : ZMod 2)) ∈ Subgroup.center (Multiplicative (ZMod 2)) :=
    Subgroup.mem_center_iff.mpr fun g ↦ mul_comm g _
  have hcomm : commutator (Multiplicative (ZMod 2)) = ⊥ :=
    Subgroup.commutator_eq_bot_iff_le_centralizer.mpr fun _ _ _ _ ↦ mul_comm _ _
  have hbot : (Multiplicative.ofAdd (1 : ZMod 2)) ∈ (⊥ : Subgroup (Multiplicative (ZMod 2))) :=
    hcomm ▸ h h1
  exact absurd (Subgroup.mem_bot.mp hbot) (by decide)
