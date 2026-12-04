module

public import PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Data.ZMod.Basic
import PaperLib.GroupTheory.FiniteSimpleGroup.AffineEight
import PaperLib.GroupTheory.FiniteSimpleGroup.DegreeSix
import PaperLib.GroupTheory.FiniteSimpleGroup.PermSupport
import PaperLib.GroupTheory.FiniteSimpleGroup.WreathBound
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.NormNum.Prime
import TauCeti.GroupTheory.Perm.Jordan

/-!
# Isomorphism `K ≃* AGL(3, 2)` for Transitive Degree-8 Subgroups of Order 1344

This module proves that every transitive subgroup of `Perm (Fin 8)` of order `1344` contains a
regular normal elementary abelian subgroup of order `8` and is therefore isomorphic to
`AGL(3, 2) = ((Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2))`.

## Main declarations

- `Equiv.Perm.exists_regular_elemAbelian_normal_eight_of_card_1344`: every transitive subgroup
  `K ≤ Perm (Fin 8)` of order `1344` contains a regular normal elementary abelian subgroup
  `V ⊴ K` of order `8`.
- `Equiv.Perm.mulEquiv_agl32_of_card_1344`: every transitive subgroup `K ≤ Perm (Fin 8)` of
  order `1344` is isomorphic to `((Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2))`.
-/

@[expose] public section

open scoped Pointwise

namespace Equiv.Perm

section AffineEightIsomorphism

/-- Every transitive subgroup `K ≤ Perm (Fin 8)` of order `1344` contains a regular normal
elementary abelian subgroup `V ⊴ K` of order `8`. -/
theorem exists_regular_elemAbelian_normal_eight_of_card_1344 {K : Subgroup (Perm (Fin 8))}
    (hKtr : MulAction.IsPretransitive K (Fin 8)) (hKcard : Nat.card K = 1344) :
    ∃ V : Subgroup K, V.Normal ∧ MulAction.IsRegular V (Fin 8) ∧ Nat.card V = 8 ∧
      ∀ v : V, v * v = 1 := by
  classical
  have h7K : 7 ∣ Nat.card K := by rw [hKcard]; decide
  have hA8_card : Nat.card (alternatingGroup (Fin 8)) = 20160 := by
    have hmul := Subgroup.card_mul_index (alternatingGroup (Fin 8))
    rw [alternatingGroup.index_eq_two, Nat.card_perm, Nat.card_eq_fintype_card (α := Fin 8),
      Fintype.card_fin] at hmul
    have h8 : (8 : ℕ).factorial = 40320 := by decide
    rw [h8] at hmul; omega
  have hno_A8 : ¬ alternatingGroup (Fin 8) ≤ K := fun hle ↦ by
    have := Subgroup.card_le_of_le hle; omega
  have hKleA : K ≤ alternatingGroup (Fin 8) := by
    rcases card_dvd_336_or_eq_1344_of_transitive_eight (Fintype.card_fin 8) hKtr h7K hno_A8 with
      ⟨h336, _⟩ | ⟨_, hle⟩
    · exfalso; rw [hKcard] at h336; omega
    · exact hle
  have hKprim : MulAction.IsPreprimitive K (Fin 8) :=
    isPreprimitive_of_prime_dvd_card_gt_half (by norm_num : Nat.Prime 7) (by decide) h7K
  have hno_swap : ∀ s ∈ K, ¬ s.IsSwap := fun s hsK hs ↦
    hno_A8 ((subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hKprim s hs hsK).symm ▸ le_top)
  have hno_3cyc : ∀ s ∈ K, ¬ s.IsThreeCycle := fun s hsK hs ↦
    hno_A8 (alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hKprim hs hsK)
  -- Step 1: `K` is 2-transitive, `|K_0| = 168`, `|K_{0,1}| = 24`,
  -- `M := stab({0,1}) ⊓ K` has order 48
  have hK0_card : Nat.card (MulAction.stabilizer K (0 : Fin 8)) = 168 := by
    have hmul := Subgroup.card_mul_index (MulAction.stabilizer K (0 : Fin 8))
    have hidx : (MulAction.stabilizer K (0 : Fin 8)).index = 8 := by
      rw [Subgroup.index_eq_card,
        ← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer K (0 : Fin 8))]
      rw [MulAction.orbit_eq_univ, Nat.card_eq_fintype_card]; simp
    rw [hidx, hKcard] at hmul; omega
  let S0 : Finset (Fin 8) := ({(0 : Fin 8)} : Finset (Fin 8))ᶜ
  have hK0_tr_S0 : ∀ x y : Fin 8, x ≠ 0 → y ≠ 0 →
      ∃ g : MulAction.stabilizer K (0 : Fin 8), g.1.1 x = y := by
    let M0 : Subgroup (Perm (Fin 8)) := finsetStab S0 ⊓ K
    have hM0_fix : ∀ g : M0, g.1 0 = 0 := fun g ↦ by
      by_contra hne
      have hmem : g.1 0 ∈ S0 := Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr hne)
      exact (Finset.mem_compl.mp (((mem_finsetStab_iff S0 g.1).mp g.2.1 0).mpr hmem))
        (Finset.mem_singleton_self 0)
    let φ0 := restrictStabHom S0 M0 (fun g hg ↦ (mem_finsetStab_iff S0 g).mp hg.1)
    have hφ0_inj : Function.Injective φ0 := fun a b hab ↦ by
      apply Subtype.ext; apply Equiv.ext; intro x
      by_cases hx : x ∈ S0
      · exact congrArg (fun f : Perm S0 ↦ (f ⟨x, hx⟩ : Fin 8)) hab
      · have hx0 : x = 0 := Finset.mem_singleton.mp (by simpa [S0] using hx)
        rw [hx0, hM0_fix a, hM0_fix b]
    have hM0_card : Nat.card M0 = 168 := by
      rw [← hK0_card]
      refine Nat.card_congr ⟨fun g ↦ ⟨⟨g.1, g.2.2⟩, hM0_fix g⟩, fun g ↦ ⟨g.1.1, ?_, g.1.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
      change g.1.1 ∈ finsetStab S0
      rw [mem_finsetStab_iff]; intro a
      simp only [S0, Finset.mem_compl, Finset.mem_singleton, not_iff_not]
      exact ⟨fun h ↦ h ▸ g.2, fun h ↦ g.1.1.injective (h.trans g.2.symm)⟩
    have h7_φ0 : 7 ∣ Nat.card φ0.range := by
      have hcard : Nat.card M0 = Nat.card φ0.range := Nat.card_congr (Equiv.ofBijective
        φ0.rangeRestrict ⟨fun a b h ↦ hφ0_inj (congrArg Subtype.val h),
          φ0.rangeRestrict_surjective⟩)
      rw [← hcard, hM0_card]; decide
    have hS0card : Fintype.card S0 = 7 := by
      rw [Fintype.card_coe, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    obtain ⟨s', hs'_rng, hs'_cyc, hs'_card⟩ :=
      exists_isCycle_of_prime_dvd_card_gt_half (by norm_num : Nat.Prime 7) (by omega) h7_φ0
    have hsupp : s'.support = Finset.univ :=
      Finset.eq_univ_of_card s'.support (by omega)
    intro x y hx hy
    have hxS : x ∈ S0 := Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr hx)
    have hyS : y ∈ S0 := Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr hy)
    obtain ⟨k, hk⟩ := hs'_cyc.sameCycle
      (Perm.mem_support.mp (hsupp ▸ Finset.mem_univ (⟨x, hxS⟩ : S0)))
      (Perm.mem_support.mp (hsupp ▸ Finset.mem_univ (⟨y, hyS⟩ : S0)))
    obtain ⟨g, hg_eq⟩ := φ0.range.zpow_mem hs'_rng k
    refine ⟨⟨⟨g.1, g.2.2⟩, hM0_fix g⟩, ?_⟩
    have h1 := congrArg (fun f : Perm S0 ↦ (f ⟨x, hxS⟩ : Fin 8)) hg_eq
    exact h1.trans (congrArg Subtype.val hk)
  -- `K` is 2-transitive, so there exists `σ₀₁ ∈ K` swapping `0 ↔ 1`, and `|K_{0,1}| = 24`
  have h2tr : ∀ a b : Fin 8, a ≠ b → ∃ g ∈ K, g 0 = a ∧ g 1 = b := fun a b hab ↦ by
    obtain ⟨g₁, hg₁⟩ := MulAction.exists_smul_eq K (0 : Fin 8) a
    have hg₁' : g₁.1 0 = a := hg₁
    have hne : g₁.1⁻¹ b ≠ 0 := fun h ↦
      hab (by rw [← hg₁']; exact g₁.1.eq_symm_apply.mp h.symm)
    obtain ⟨g₂, hg₂⟩ := hK0_tr_S0 1 (g₁.1⁻¹ b) (by decide) hne
    refine ⟨g₁.1 * g₂.1.1, K.mul_mem g₁.2 g₂.1.2, ?_, ?_⟩
    · change g₁.1 (g₂.1.1 0) = a
      have hg₂0 : g₂.1.1 0 = 0 := g₂.2
      rw [hg₂0]; exact hg₁'
    · change g₁.1 (g₂.1.1 1) = b
      rw [hg₂, Perm.inv_def, Equiv.apply_symm_apply]
  let P₀ : Finset (Fin 8) := {0, 1}
  let S : Finset (Fin 8) := P₀ᶜ
  have hScard : S.card = 6 := by decide
  let K01 : Subgroup (Perm (Fin 8)) :=
    { carrier := {g | g ∈ K ∧ g 0 = 0 ∧ g 1 = 1}
      mul_mem' := fun ha hb ↦ ⟨K.mul_mem ha.1 hb.1, by simp [ha.2.1, hb.2.1],
        by simp [ha.2.2, hb.2.2]⟩
      one_mem' := ⟨K.one_mem, rfl, rfl⟩
      inv_mem' := fun {g} ha ↦ ⟨K.inv_mem ha.1,
        by change g.symm 0 = 0; exact g.symm_apply_eq.mpr ha.2.1.symm,
        by change g.symm 1 = 1; exact g.symm_apply_eq.mpr ha.2.2.symm⟩ }
  have hK01_card : Nat.card K01 = 24 := by
    let stab1 : Subgroup (MulAction.stabilizer K (0 : Fin 8)) :=
      { carrier := {g | g.1.1 1 = 1}
        mul_mem' := fun {a b} ha hb ↦ by change a.1.1 (b.1.1 1) = 1; rw [hb, ha]
        one_mem' := rfl
        inv_mem' := fun {g} ha ↦ by
          change g.1.1.symm 1 = 1
          exact g.1.1.symm_apply_eq.mpr ha.symm }
    have hidx7 : stab1.index = 7 := by
      -- Map cosets to `S0` via `g ↦ g 1`
      let e : (MulAction.stabilizer K (0 : Fin 8) ⧸ stab1) ≃ S0 :=
        Equiv.ofBijective (Quotient.lift (fun g : MulAction.stabilizer K (0 : Fin 8) ↦
          ⟨g.1.1 1, Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr fun h ↦ by
            have := g.1.1.injective (h.trans g.2.symm); exact absurd this (by decide))⟩)
          (fun a b hab ↦ by
            apply Subtype.ext
            have hmem : a⁻¹ * b ∈ stab1 := QuotientGroup.leftRel_apply.mp hab
            change (a.1.1⁻¹ * b.1.1) 1 = 1 at hmem
            have h2 := congrArg a.1.1 hmem
            simpa using h2.symm))
          ⟨fun x y hxy ↦ Quotient.inductionOn₂' x y (fun a b h ↦ by
            rw [QuotientGroup.eq]
            change (a.1.1⁻¹ * b.1.1) 1 = 1
            have h1 : a.1.1 1 = b.1.1 1 := congrArg Subtype.val h
            change a.1.1⁻¹ (b.1.1 1) = 1
            rw [← h1, Perm.inv_def, Equiv.symm_apply_apply]) hxy,
          fun ⟨y, hy⟩ ↦ by
            have hy0 : y ≠ 0 := Finset.mem_singleton.not.mp (Finset.mem_compl.mp hy)
            obtain ⟨g, hg⟩ := hK0_tr_S0 1 y (by decide) hy0
            exact ⟨QuotientGroup.mk g, Subtype.ext hg⟩⟩
      rw [Subgroup.index_eq_card, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
      decide
    have hmul := Subgroup.card_mul_index stab1
    rw [hK0_card, hidx7] at hmul
    have hcard_eq : Nat.card K01 = Nat.card stab1 :=
      Nat.card_congr ⟨fun g ↦ ⟨⟨⟨g.1, g.2.1⟩, g.2.2.1⟩, g.2.2.2⟩,
        fun g ↦ ⟨g.1.1.1, g.1.1.2, g.1.2, g.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    omega
  let M : Subgroup (Perm (Fin 8)) := finsetStab P₀ ⊓ K
  have hM_mem_iff : ∀ g : Perm (Fin 8), g ∈ M ↔ g ∈ K ∧
      ((g 0 = 0 ∧ g 1 = 1) ∨ (g 0 = 1 ∧ g 1 = 0)) := fun g ↦ by
    constructor
    · rintro ⟨hstab, hgK⟩
      refine ⟨hgK, ?_⟩
      have h0 : g 0 ∈ P₀ := (hstab 0).mp (by decide)
      have h1 : g 1 ∈ P₀ := (hstab 1).mp (by decide)
      have hne : g 0 ≠ g 1 := fun h ↦ absurd (g.injective h) (by decide)
      simp only [P₀, Finset.mem_insert, Finset.mem_singleton] at h0 h1
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp_all
    · rintro ⟨hgK, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
      · refine ⟨fun x ↦ ?_, hgK⟩
        simp only [P₀, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · exact Or.inl h0
          · exact Or.inr h1
        · rintro (hx | hx)
          · exact Or.inl (g.injective (hx.trans h0.symm))
          · exact Or.inr (g.injective (hx.trans h1.symm))
      · refine ⟨fun x ↦ ?_, hgK⟩
        simp only [P₀, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · exact Or.inr h0
          · exact Or.inl h1
        · rintro (hx | hx)
          · exact Or.inr (g.injective (hx.trans h1.symm))
          · exact Or.inl (g.injective (hx.trans h0.symm))
  have hK01_le_M : K01 ≤ M := fun g hg ↦ (hM_mem_iff g).mpr ⟨hg.1, Or.inl hg.2⟩
  have hM_card : Nat.card M = 48 := by
    obtain ⟨σ, hσK, hσ0, hσ1⟩ := h2tr 1 0 (by decide)
    have hσM : σ ∈ M := (hM_mem_iff σ).mpr ⟨hσK, Or.inr ⟨hσ0, hσ1⟩⟩
    let eM : M ≃ K01 ⊕ K01 :=
      { toFun := fun g ↦
          if h : g.1 0 = 0 then
            .inl ⟨g.1, g.2.2, h, by
              rcases ((hM_mem_iff g.1).mp g.2).2 with ⟨_, h1⟩ | ⟨h0, _⟩
              · exact h1
              · rw [h] at h0; exact absurd h0 (by decide)⟩
          else
            .inr ⟨g.1 * σ⁻¹, K.mul_mem g.2.2 (K.inv_mem hσK), by
              rcases ((hM_mem_iff g.1).mp g.2).2 with ⟨h0, _⟩ | ⟨h0, h1⟩
              · exact absurd h0 h
              · change g.1 (σ.symm 0) = 0
                have : σ.symm 0 = 1 := σ.symm_apply_eq.mpr hσ1.symm
                rw [this, h1], by
              rcases ((hM_mem_iff g.1).mp g.2).2 with ⟨h0, _⟩ | ⟨h0, h1⟩
              · exact absurd h0 h
              · change g.1 (σ.symm 1) = 1
                have : σ.symm 1 = 0 := σ.symm_apply_eq.mpr hσ0.symm
                rw [this, h0]⟩
        invFun := fun z ↦ match z with
          | .inl a => ⟨a.1, hK01_le_M a.2⟩
          | .inr a => ⟨a.1 * σ, M.mul_mem (hK01_le_M a.2) hσM⟩
        left_inv := fun g ↦ by
          by_cases h : g.1 0 = 0
          · simp [h]
          · simp [h]
        right_inv := fun z ↦ by
          cases z with
          | inl a => simp [a.2.2.1]
          | inr a =>
            have hne : a.1 (σ 0) ≠ 0 := by rw [hσ0, a.2.2.2]; decide
            simp [hne] }
    rw [Nat.card_congr eM, Nat.card_sum, hK01_card]
  -- Restrict `M` to `S = {0, 1}ᶜ` (`|S| = 6`): injective because `K ≤ A_8`!
  have hM_stabS : ∀ g ∈ M, ∀ x : Fin 8, x ∈ S ↔ g x ∈ S := fun g hg x ↦ by
    simp only [S, Finset.mem_compl, not_iff_not]
    exact hg.1 x
  let φ := restrictStabHom S M hM_stabS
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by
    apply Subtype.ext
    have hker : a.1 * b.1⁻¹ = 1 := by
      apply eq_one_of_mem_alternatingGroup_of_card_support_le_two
        (hKleA (K.mul_mem a.2.2 (K.inv_mem b.2.2)))
      have hsub : (a.1 * b.1⁻¹).support ⊆ P₀ := fun x hx ↦ by
        by_contra hxP
        have hxS : x ∈ S := Finset.mem_compl.mpr hxP
        have hbxS : b.1⁻¹ x ∈ S := (hM_stabS b.1⁻¹ (M.inv_mem b.2) x).mp hxS
        have h1 := congrArg (fun f : Perm S ↦ (f ⟨b.1⁻¹ x, hbxS⟩ : Fin 8)) hab
        change a.1 (b.1⁻¹ x) = b.1 (b.1⁻¹ x) at h1
        rw [Perm.inv_def, Equiv.apply_symm_apply] at h1
        exact (Perm.mem_support.mp hx) h1
      exact (Finset.card_le_card hsub).trans (by decide)
    exact mul_inv_eq_one.mp hker
  let M' : Subgroup (Perm S) := φ.range
  have hM'_card : Nat.card M' = 48 := by
    rw [← hM_card]
    exact (Nat.card_congr (Equiv.ofBijective φ.rangeRestrict
      ⟨fun a b h ↦ hφ_inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩)).symm
  -- Step 2: Pick `r ∈ K01` of order 3; `r` has cycleType `{3, 3}`, making `M'` transitive on `S`
  have h3_K01 : 3 ∣ Fintype.card K01 := by rw [← Nat.card_eq_fintype_card, hK01_card]; decide
  obtain ⟨r0, hr0_ord⟩ := exists_prime_orderOf_dvd_card 3 h3_K01
  let r : M := ⟨r0.1, hK01_le_M r0.2⟩
  have hr_ord : orderOf r.1 = 3 := by simpa [r, Subgroup.orderOf_coe] using hr0_ord
  have hr_ct : r.1.cycleType = {3, 3} := by
    obtain ⟨m, hm1, hms, hct⟩ := cycleType_eq_replicate_of_orderOf_eq_prime Nat.prime_three hr_ord
    have hm_le2 : m ≤ 2 := by
      have hsub : r.1.support ⊆ S := fun x hx ↦ by
        by_contra hxS
        have hxP : x ∈ P₀ := by simpa [S] using hxS
        simp only [P₀, Finset.mem_insert, Finset.mem_singleton] at hxP
        rcases hxP with rfl | rfl
        · exact (Perm.mem_support.mp hx) r0.2.2.1
        · exact (Perm.mem_support.mp hx) r0.2.2.2
      have := Finset.card_le_card hsub; omega
    have hm_ne1 : m ≠ 1 := fun h1 ↦ by
      subst h1; exact hno_3cyc r.1 r.2.2 (by rw [Perm.IsThreeCycle, hct]; rfl)
    have hm2 : m = 2 := by omega
    subst hm2; exact hct
  have hr_supp : r.1.support = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      by_contra hxS
      have hxP : x ∈ P₀ := by simpa [S] using hxS
      simp only [P₀, Finset.mem_insert, Finset.mem_singleton] at hxP
      rcases hxP with rfl | rfl
      · exact (Perm.mem_support.mp hx) r0.2.2.1
      · exact (Perm.mem_support.mp hx) r0.2.2.2
    · have hsum : r.1.support.card = 6 := by rw [← Perm.sum_cycleType, hr_ct]; decide
      omega
  have hM'_tr : MulAction.IsPretransitive M' S := by
    by_contra hntr
    -- Every orbit of `M'` on `S` is a union of 3-orbits of `φ r`, hence has size divisible by 3
    have horb3 : ∀ u : S, 3 ∣ (MulAction.orbit M' u).ncard := fun u ↦ by
      have hru : (φ r) u ≠ u := fun h ↦ by
        have h1 : r.1 u.1 = u.1 := congrArg Subtype.val h
        exact (Perm.mem_support.mp (hr_supp.symm ▸ u.2)) h1
      -- `zpowers ⟨φ r, ...⟩` acts freely of order 3 on `orbit M' u`
      let R3 : Subgroup M' := Subgroup.zpowers ⟨φ r, ⟨r, rfl⟩⟩
      have hφr_ord : orderOf (φ r) = 3 := by
        have h1 : orderOf r = 3 := by simpa [Subgroup.orderOf_coe] using hr_ord
        rw [← h1]
        exact orderOf_injective φ hφ_inj r
      have hR3_ord : orderOf (⟨φ r, ⟨r, rfl⟩⟩ : M') = 3 := by
        exact (Subgroup.orderOf_coe (⟨φ r, ⟨r, rfl⟩⟩ : M')).symm.trans hφr_ord
      have hR3_card : Nat.card R3 = 3 := by rw [Nat.card_zpowers, hR3_ord]
      -- Every orbit of `R3` on `orbit M' u` has size 3!
      have hfree : ∀ (g : R3) (v : MulAction.orbit M' u), g • v = v → g = 1 := fun g v hgv ↦ by
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp g.2
        have hg_eq : g.1.1 = φ r ^ k := by
          have := congrArg Subtype.val hk; simpa using this.symm
        have hfix : (φ r ^ k) v.1 = v.1 := by
          have := congrArg Subtype.val hgv
          change g.1.1 v.1 = v.1 at this
          rwa [hg_eq] at this
        have hfix_r : (r.1 ^ k) v.1.1 = v.1.1 := by
          have : φ (r ^ k) = φ r ^ k := map_zpow φ r k
          have h1 := congrArg (fun f : Perm S ↦ (f v.1 : Fin 8)) this
          exact h1.trans (congrArg Subtype.val hfix)
        have h3dvd : (3 : ℤ) ∣ k := by
          -- Since `r.1` has order 3 and moves `v.1.1`, `r.1 ^ k` fixing `v.1.1` forces `3 ∣ k`
          have hr3 : r.1 ^ (3 : ℤ) = 1 := by exact_mod_cast (hr_ord ▸ pow_orderOf_eq_one r.1)
          have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
          rcases hmod with h0 | h1 | h2
          · exact Int.dvd_of_emod_eq_zero h0
          · exfalso
            have hk_eq : k = 3 * (k / 3) + 1 := by omega
            rw [hk_eq, zpow_add_one, zpow_mul, hr3, one_zpow, one_mul] at hfix_r
            exact (Perm.mem_support.mp (hr_supp.symm ▸ v.1.2)) hfix_r
          · exfalso
            have hk_eq : k = 3 * (k / 3) + 2 := by omega
            have hinv_r : r.1 ^ (2 : ℤ) = r.1⁻¹ := by
              have : r.1 ^ (2 : ℤ) * r.1 = 1 := by
                rw [← zpow_add_one]; exact hr3
              exact eq_inv_of_mul_eq_one_left this
            rw [hk_eq, zpow_add, zpow_mul, hr3, one_zpow, one_mul, hinv_r] at hfix_r
            have := congrArg r.1 hfix_r
            rw [Perm.inv_def, Equiv.apply_symm_apply] at this
            exact (Perm.mem_support.mp (hr_supp.symm ▸ v.1.2)) this.symm
        obtain ⟨q, rfl⟩ := h3dvd
        apply Subtype.ext; apply Subtype.ext
        rw [hg_eq, zpow_mul]
        have hφ3 : φ r ^ (3 : ℤ) = 1 := by
          exact_mod_cast (hφr_ord ▸ pow_orderOf_eq_one (φ r))
        rw [hφ3, one_zpow]; rfl
      -- Orbit-stabilizer of `R3` on `orbit M' u`: every orbit has card 3, so `3 ∣ card`
      let O := MulAction.orbit M' u
      have hcard_O : Fintype.card O = O.ncard := by
        rw [← Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card']
        rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
      rw [← hcard_O, Fintype.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer R3 O),
        Fintype.card_sigma]
      refine Finset.dvd_sum fun ω _ ↦ ?_
      have hstab_bot : MulAction.stabilizer R3 ω.out = ⊥ :=
        eq_bot_iff.mpr fun g hg ↦ Subgroup.mem_bot.mpr (hfree g ω.out hg)
      have hcard_orb : Fintype.card (R3 ⧸ MulAction.stabilizer R3 ω.out) = 3 := by
        rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hstab_bot,
          Subgroup.index_bot, hR3_card]
      rw [hcard_orb]
    -- Pick a non-full orbit `O` of `M'` on `S`; `3 ∣ O.ncard` and `0 < O.ncard < 6`, so card 3
    have hex_ne : ∃ u : S, MulAction.orbit M' u ≠ _root_.Set.univ := by
      by_contra hall; push Not at hall
      apply hntr; constructor; intro u v
      have hv : v ∈ MulAction.orbit M' u := (hall u) ▸ Set.mem_univ v
      exact hv
    obtain ⟨u, hu⟩ := hex_ne
    let O : Finset S := (MulAction.orbit M' u).toFinset
    have hO_card : O.card = 3 := by
      have hpos : 0 < O.card :=
        Finset.card_pos.mpr ⟨u, Set.mem_toFinset.mpr (MulAction.mem_orbit_self u)⟩
      have hlt : O.card < 6 := by
        by_contra hge
        have hcardS : Fintype.card S = 6 := by simpa using hScard
        have hle_card : O.card ≤ 6 := by simpa [hcardS] using Finset.card_le_univ O
        have huniv : O = Finset.univ := Finset.eq_univ_of_card O (by omega)
        apply hu; ext v; simp only [Set.mem_univ, iff_true]
        exact Set.mem_toFinset.mp (by change v ∈ O; rw [huniv]; exact Finset.mem_univ v)
      have hd3 : 3 ∣ O.card := by simpa [O, Set.ncard_eq_toFinset_card'] using horb3 u
      omega
    -- `M'` preserves `O` and `Oᶜ`, so `M'` embeds into `Perm O × Perm Oᶜ` (card `36`)
    have hO_stab : ∀ g ∈ M', ∀ x : S, x ∈ O ↔ g x ∈ O := fun g hg x ↦ by
      simp only [O, Set.mem_toFinset]
      constructor
      · rintro ⟨a, rfl⟩; exact ⟨⟨g, hg⟩ * a, rfl⟩
      · rintro ⟨a, ha⟩
        refine ⟨⟨g, hg⟩⁻¹ * a, ?_⟩
        change a.1 u = g x at ha
        change g⁻¹ (a.1 u) = x
        rw [ha, Perm.inv_def, Equiv.symm_apply_apply]
    have hOc_stab : ∀ g ∈ M', ∀ x : S, x ∈ Oᶜ ↔ g x ∈ Oᶜ := fun g hg x ↦ by
      simp only [Finset.mem_compl, not_iff_not]; exact hO_stab g hg x
    let ψ : M' →* Perm O × Perm (Oᶜ : Finset S) :=
      (restrictStabHom O M' hO_stab).prod (restrictStabHom Oᶜ M' hOc_stab)
    have hψ_inj : Function.Injective ψ := fun a b hab ↦ by
      apply Subtype.ext; apply Equiv.ext; intro x
      by_cases hx : x ∈ O
      · exact congrArg Subtype.val
          (congrArg (fun p : Perm O × Perm (Oᶜ : Finset S) ↦ p.1 ⟨x, hx⟩) hab)
      · exact congrArg Subtype.val
          (congrArg (fun p : Perm O × Perm (Oᶜ : Finset S) ↦
            p.2 ⟨x, Finset.mem_compl.mpr hx⟩) hab)
    have hdvd36 : 48 ∣ 36 := by
      have hd := Subgroup.card_dvd_of_injective ψ hψ_inj
      rw [hM'_card, Nat.card_prod, Nat.card_perm, Nat.card_perm,
        Nat.card_eq_fintype_card (α := O), Nat.card_eq_fintype_card (α := (Oᶜ : Finset S)),
        Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Fintype.card_coe,
        hScard, hO_card] at hd
      exact hd
    omega
  -- Step 3: `M'` is imprimitive on `S` (has a swap from `16 ∣ 48`, not `S_6`), block size `2`!
  have hM'_imprim : ¬ MulAction.IsPreprimitive M' S := by
    intro hprim
    have h16 : 16 ∣ Nat.card M' := by rw [hM'_card]; decide
    obtain ⟨sw, hswM', hsw⟩ := exists_isSwap_of_sixteen_dvd_card_six (by simpa using hScard) h16
    have htop := subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hprim sw hsw hswM'
    have h720 : Nat.card M' = 720 := by
      rw [htop, Subgroup.card_top, Nat.card_perm, Nat.card_eq_fintype_card,
        Fintype.card_coe, hScard]
      decide
    omega
  have hex_block : ∃ B : Set S, MulAction.IsBlock M' B ∧ B.ncard = 2 := by
    have hex_nt : ∃ B : Set S, MulAction.IsBlock M' B ∧ ¬ MulAction.IsTrivialBlock B := by
      by_contra hall; push Not at hall
      exact hM'_imprim ⟨fun hB ↦ hall _ hB⟩
    obtain ⟨B, hB, hnt⟩ := hex_nt
    have hBne : B.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hnt (Or.inl (hempty ▸ Set.subsingleton_empty))
    have hmul6 : B.ncard * (MulAction.orbit M' B).ncard = 6 := by
      have h := hB.ncard_block_mul_ncard_orbit_eq hBne
      rwa [Nat.card_eq_fintype_card, Fintype.card_coe, hScard] at h
    have hgt1 : 1 < B.ncard := by
      by_contra hle
      have h1 : B.ncard = 1 := by
        have := (Set.ncard_pos (s := B)).mpr hBne; omega
      obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp h1
      exact hnt (Or.inl Set.subsingleton_singleton)
    have hlt6 : B.ncard < 6 := by
      by_contra hge
      have h6 : B.ncard = 6 := by
        have hle := Set.ncard_le_ncard (Set.subset_univ B)
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe, hScard] at hle; omega
      have huniv : B = _root_.Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ B)
        (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe, hScard]; omega)
      exact hnt (Or.inr huniv)
    have hcases : B.ncard = 2 ∨ B.ncard = 3 := by
      have h4 : B.ncard = 2 ∨ B.ncard = 3 ∨ B.ncard = 4 ∨ B.ncard = 5 := by omega
      rcases h4 with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; rw [h] at hmul6; omega
      · exfalso; rw [h] at hmul6; omega
    rcases hcases with h2 | h3
    · exact ⟨B, hB, h2⟩
    · exfalso
      have horb2 : (MulAction.orbit M' B).ncard = 2 := by rw [h3] at hmul6; omega
      have hd := card_dvd_wreath_of_nonempty (H := M') hBne
      rw [hM'_card, h3, horb2] at hd
      exact absurd hd (by decide)
  obtain ⟨B, hB, hB2⟩ := hex_block
  have hBne : B.Nonempty := (Set.ncard_pos (s := B)).mp (by omega)
  have hOrb3 : (MulAction.orbit M' B).ncard = 3 := by
    have h := hB.ncard_block_mul_ncard_orbit_eq hBne
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, hScard, hB2] at h; omega
  -- Define `blockOf x` = unique translate of `B` containing `x`, and `tS` swapping each block
  have hex_blk : ∀ x : S, ∃ g : M', x ∈ g • B := fun x ↦ by
    obtain ⟨b₀, hb₀⟩ := hBne
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq M' b₀ x
    exact ⟨g, Set.smul_mem_smul_set hb₀⟩
  let blockOf : S → Set S := fun x ↦ (hex_blk x).choose • B
  have hmem_blockOf : ∀ x : S, x ∈ blockOf x := fun x ↦ (hex_blk x).choose_spec
  have hblockOf_eq : ∀ (x : S) (g : M'), x ∈ g • B → blockOf x = g • B := fun x g hxg ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hB hne) (hmem_blockOf x) hxg
  have hblockOf_ncard : ∀ x : S, (blockOf x).ncard = 2 := fun x ↦ by
    have himg : blockOf x = (hex_blk x).choose.1 '' B := rfl
    rw [himg, Set.ncard_image_of_injective B (hex_blk x).choose.1.injective, hB2]
  have hblockOf_smul : ∀ (g : M') (x : S), blockOf (g • x) = g • blockOf x := fun g x ↦ by
    have hmem : g • x ∈ (g * (hex_blk x).choose) • B := by
      rw [mul_smul]; exact Set.smul_mem_smul_set (hmem_blockOf x)
    rw [hblockOf_eq (g • x) (g * (hex_blk x).choose) hmem, mul_smul]
  -- Define the wreath product `W ≤ Perm S` of all perms preserving `blockOf`
  let W : Subgroup (Perm S) :=
    { carrier := {g | ∀ x : S, blockOf (g x) = g '' blockOf x}
      mul_mem' := fun {a b} ha hb x ↦ by
        change blockOf (a (b x)) = (a * b) '' blockOf x
        rw [ha (b x), hb x, ← Set.image_comp]; rfl
      one_mem' := fun x ↦ by simp
      inv_mem' := fun {a} ha x ↦ by
        have h := ha (a⁻¹ x)
        rw [Perm.inv_def, Equiv.apply_symm_apply] at h
        rw [h]
        ext y; simp only [Set.mem_image]
        constructor
        · intro hy; exact ⟨a y, ⟨y, hy, rfl⟩, a.symm_apply_apply y⟩
        · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw }
  have hM'_le_W : M' ≤ W := fun g hg x ↦ hblockOf_smul ⟨g, hg⟩ x
  have hB_W_orb : ∀ g ∈ W, g '' B ∈ MulAction.orbit M' B := fun g hg ↦ by
    obtain ⟨b₀, hb₀⟩ := hBne
    have hB_eq : B = blockOf b₀ := by
      have := hblockOf_eq b₀ 1 (by simpa using hb₀); simpa using this.symm
    have h1 : g '' B = blockOf (g b₀) := by rw [hB_eq, ← hg b₀]
    rw [h1]
    exact ⟨(hex_blk (g b₀)).choose, rfl⟩
  have hW_card_le : Nat.card W ≤ 48 := by
    have : MulAction.IsPretransitive W S := by
      constructor; intro x y
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq M' x y
      exact ⟨⟨g.1, hM'_le_W g.2⟩, rfl⟩
    have horb_eq : MulAction.orbit W B = MulAction.orbit M' B := by
      ext C; constructor
      · rintro ⟨g, rfl⟩; exact hB_W_orb g.1 g.2
      · rintro ⟨m, rfl⟩; exact ⟨⟨m.1, hM'_le_W m.2⟩, rfl⟩
    have hd := card_dvd_wreath_of_nonempty (H := W) hBne
    rw [hB2, horb_eq, hOrb3] at hd
    exact Nat.le_of_dvd (by decide) hd
  have hM'_eq_W : M' = W := Subgroup.eq_of_le_of_card_ge hM'_le_W (by omega)
  have hex_other : ∀ x : S, ∃! y : S, y ∈ blockOf x ∧ y ≠ x := fun x ↦ by
    obtain ⟨a, b, hab, hpair⟩ := Set.ncard_eq_two.mp (hblockOf_ncard x)
    have hx : x ∈ ({a, b} : Set S) := hpair ▸ hmem_blockOf x
    rcases hx with rfl | rfl
    · refine ⟨b, ⟨hpair ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _), hab.symm⟩,
        fun y ⟨hy, hne⟩ ↦ ?_⟩
      rw [hpair] at hy
      rcases hy with rfl | rfl <;> tauto
    · refine ⟨a, ⟨hpair ▸ Set.mem_insert _ _, hab⟩, fun y ⟨hy, hne⟩ ↦ ?_⟩
      rw [hpair] at hy
      rcases hy with rfl | rfl <;> tauto
  let tS_fun : S → S := fun x ↦ (hex_other x).choose
  have htS_mem : ∀ x : S, tS_fun x ∈ blockOf x := fun x ↦ (hex_other x).choose_spec.1.1
  have htS_ne : ∀ x : S, tS_fun x ≠ x := fun x ↦ (hex_other x).choose_spec.1.2
  have htS_blk : ∀ x : S, blockOf (tS_fun x) = blockOf x := fun x ↦
    hblockOf_eq (tS_fun x) (hex_blk x).choose (htS_mem x)
  have htS_inv : ∀ x : S, tS_fun (tS_fun x) = x := fun x ↦
    ((hex_other (tS_fun x)).choose_spec.2 x ⟨htS_blk x ▸ hmem_blockOf x, (htS_ne x).symm⟩).symm
  let tS : Perm S := ⟨tS_fun, tS_fun, htS_inv, htS_inv⟩
  have htS_W : tS ∈ W := fun x ↦ by
    change blockOf (tS_fun x) = tS_fun '' blockOf x
    rw [htS_blk x]
    ext y; constructor
    · intro hy
      refine ⟨tS_fun y, ?_, htS_inv y⟩
      have hby : blockOf y = blockOf x := hblockOf_eq y (hex_blk x).choose hy
      exact hby ▸ htS_mem y
    · rintro ⟨z, hz, rfl⟩
      have hbz : blockOf z = blockOf x := hblockOf_eq z (hex_blk x).choose hz
      exact hbz ▸ htS_mem z
  have htS_M' : tS ∈ M' := hM'_eq_W.symm ▸ htS_W
  have htS_comm : ∀ g ∈ W, g * tS = tS * g := fun g hg ↦ by
    apply Equiv.ext; intro x
    change g (tS_fun x) = tS_fun (g x)
    have hmem : g (tS_fun x) ∈ blockOf (g x) := by
      rw [hg x]; exact Set.mem_image_of_mem g (htS_mem x)
    have hne : g (tS_fun x) ≠ g x := fun h ↦ htS_ne x (g.injective h)
    exact (hex_other (g x)).choose_spec.2 (g (tS_fun x)) ⟨hmem, hne⟩
  have htS_sq : tS * tS = 1 := Equiv.ext fun x ↦ htS_inv x
  have htS_ord : orderOf tS = 2 := by
    have hd : orderOf tS ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (by rw [sq]; exact htS_sq)
    have hne1 : orderOf tS ≠ 1 := fun h1 ↦ by
      obtain ⟨u, _⟩ := hBne
      have : tS u = u := by rw [orderOf_eq_one_iff.mp h1]; rfl
      exact htS_ne u this
    have hpos : 0 < orderOf tS := orderOf_pos tS
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  have htS_sign : Perm.sign tS = -1 := by
    obtain ⟨m, hm1, hms, hct⟩ := cycleType_eq_replicate_of_orderOf_eq_prime Nat.prime_two htS_ord
    have hsupp : tS.support = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦
      Perm.mem_support.mpr (htS_ne x)
    have hm3 : m = 3 := by
      have : tS.support.card = 6 := by rw [hsupp, Finset.card_univ, Fintype.card_coe, hScard]
      omega
    rw [Perm.sign_of_cycleType, hct, hm3]; decide
  -- Step 4: Lift `tS` to `t ∈ M` (`t ∈ Z(M)`, `t * t = 1`, `t` f.p.f. on `Fin 8`)
  obtain ⟨t, ht_eq⟩ := htS_M'
  have ht_sq : t * t = 1 := hφ_inj (by rw [map_mul, ht_eq, htS_sq, map_one])
  have ht_comm_M : ∀ g : M, g * t = t * g := fun g ↦
    hφ_inj (by rw [map_mul, map_mul, ht_eq]; exact htS_comm (φ g) (hM'_le_W ⟨g, rfl⟩))
  have ht_swap01 : t.1 0 = 1 ∧ t.1 1 = 0 := by
    rcases ((hM_mem_iff t.1).mp t.2).2 with ⟨h0, h1⟩ | h01
    · exfalso
      let e : S ⊕ P₀ ≃ Fin 8 :=
        { toFun := fun z ↦ match z with | .inl u => u.1 | .inr v => v.1
          invFun := fun a ↦ if h : a ∈ S then .inl ⟨a, h⟩ else .inr ⟨a, by simpa [S] using h⟩
          left_inv := fun z ↦ by
            cases z with
            | inl u => simp [u.2]
            | inr v =>
              have hnot : v.1 ∉ S := by simp [S, v.2]
              simp [hnot]
          right_inv := fun a ↦ by by_cases h : a ∈ S <;> simp [h] }
      have hconj : Equiv.permCongr e (Equiv.Perm.sumCongr tS (Equiv.refl P₀)) = t.1 := by
        apply Equiv.ext; intro a
        simp only [Equiv.permCongr_apply]
        by_cases h : a ∈ S
        · simp only [e, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, h, ↓reduceDIte,
            Equiv.Perm.sumCongr_apply, Sum.map_inl]
          exact (congrArg (fun f : Perm S ↦ (f ⟨a, h⟩ : Fin 8)) ht_eq).symm
        · simp only [e, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, h, ↓reduceDIte,
            Equiv.Perm.sumCongr_apply, Sum.map_inr]
          have haP : a ∈ P₀ := by simpa [S] using h
          simp only [P₀, Finset.mem_insert, Finset.mem_singleton] at haP
          rcases haP with rfl | rfl
          · exact h0.symm
          · exact h1.symm
      have hsg := congrArg Perm.sign hconj
      rw [Perm.sign_permCongr, Perm.sign_sumCongr, Perm.sign_refl, mul_one, htS_sign] at hsg
      have h1 : Perm.sign t.1 = 1 := mem_alternatingGroup.mp (hKleA t.2.2)
      rw [h1] at hsg; exact absurd hsg (by decide)
    · exact h01
  have ht_fpf : ∀ x : Fin 8, t.1 x ≠ x := fun x ↦ by
    by_cases hx : x ∈ S
    · intro hfix
      apply htS_ne ⟨x, hx⟩
      apply Subtype.ext
      have h1 := congrArg (fun f : Perm S ↦ (f ⟨x, hx⟩ : Fin 8)) ht_eq
      exact h1.symm.trans hfix
    · have hxP : x ∈ P₀ := by simpa [S] using hx
      simp only [P₀, Finset.mem_insert, Finset.mem_singleton] at hxP
      rcases hxP with rfl | rfl
      · rw [ht_swap01.1]; decide
      · rw [ht_swap01.2]; decide
  -- Step 5: Sylow 2 `P ≤ M` (order 16) embeds into Sylow 2 `Q ≤ K` (order 64); `t` is the UNIQUE
  -- fixed-point-free element of `Z(P)`!
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨PM⟩ := Sylow.nonempty (p := 2) (G := M)
  have hPM_card : Nat.card PM = 16 := by
    rw [PM.card_eq_multiplicity, hM_card]
    exact pow_factorization_eq_of_dvd_of_not_dvd (k := 4) Nat.prime_two (by decide)
      (by decide) (by decide)
  let KW : Subgroup (Perm S) :=
    { carrier := {g | ∀ x : S, g x ∈ blockOf x}
      mul_mem' := fun {a b} ha hb x ↦ by
        have hbx : blockOf (b x) = blockOf x := hblockOf_eq (b x) (hex_blk x).choose (hb x)
        exact hbx ▸ ha (b x)
      one_mem' := fun x ↦ hmem_blockOf x
      inv_mem' := fun {a} ha x ↦ by
        have hax : blockOf (a (a⁻¹ x)) = blockOf (a⁻¹ x) :=
          hblockOf_eq _ (hex_blk (a⁻¹ x)).choose (ha (a⁻¹ x))
        rw [Perm.inv_def, Equiv.apply_symm_apply] at hax
        exact hax ▸ hmem_blockOf (a⁻¹ x) }
  have hKW_le_M' : KW ≤ M' := by
    rw [hM'_eq_W]
    intro g hg x
    have hgx : blockOf (g x) = blockOf x := hblockOf_eq (g x) (hex_blk x).choose (hg x)
    rw [hgx]
    ext y; constructor
    · intro hy
      refine ⟨g⁻¹ y, ?_, g.apply_symm_apply y⟩
      have hgy : g⁻¹ y ∈ blockOf y := (KW.inv_mem hg) y
      have hby : blockOf y = blockOf x := hblockOf_eq y (hex_blk x).choose hy
      exact hby ▸ hgy
    · rintro ⟨z, hz, rfl⟩
      have hbz : blockOf z = blockOf x := hblockOf_eq z (hex_blk x).choose hz
      exact hbz ▸ hg z
  have hKW_norm_M' : (KW.subgroupOf M').Normal := by
    constructor; intro n hn g
    change g.1 * n.1 * g.1⁻¹ ∈ KW
    intro x
    have h1 := hn (g.1⁻¹ x)
    have h2 : g.1 (n.1 (g.1⁻¹ x)) ∈ g.1 '' blockOf (g.1⁻¹ x) := Set.mem_image_of_mem g.1 h1
    have h3 : g.1 '' blockOf (g.1⁻¹ x) = blockOf x := by
      have hgW : g.1 ∈ W := hM'_le_W g.2
      have := hgW (g.1⁻¹ x)
      rw [Perm.inv_def, Equiv.apply_symm_apply] at this; exact this.symm
    exact h3 ▸ h2
  have hKW_is2 : IsPGroup 2 (KW.subgroupOf M') := by
    have hKW_sq : ∀ g ∈ KW, g * g = 1 := fun g hg ↦ by
      apply Equiv.ext; intro x
      have hgx : g x ∈ blockOf x := hg x
      have hggx : g (g x) ∈ blockOf x := (KW.mul_mem hg hg) x
      by_cases h1 : g x = x
      · change g (g x) = x; rw [h1, h1]
      · have hgx_eq : g x = tS_fun x := (hex_other x).choose_spec.2 (g x) ⟨hgx, h1⟩
        have hne : g (g x) ≠ g x := fun h ↦ h1 (g.injective h)
        change g (g x) = x
        have hblk_eq : blockOf (g x) = blockOf x := by rw [hgx_eq, htS_blk x]
        have hgg_mem : g (g x) ∈ blockOf (g x) := hblk_eq.symm ▸ hggx
        have hgg_eq : g (g x) = tS_fun (g x) :=
          (hex_other (g x)).choose_spec.2 (g (g x)) ⟨hgg_mem, hne⟩
        rw [hgg_eq, hgx_eq, htS_inv]
    intro g
    refine ⟨1, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    simpa [sq] using hKW_sq g.1.1 g.2
  have hKW_le_PM : ∀ s ∈ KW, ∃ g ∈ PM.toSubgroup, φ g = s := fun s hs ↦ by
    let PM' : Subgroup M' := (PM.toSubgroup.map φ).subgroupOf M'
    have hPM'_card : Nat.card PM' = 16 := by
      have h1 : Nat.card (PM.toSubgroup.map φ) = 16 :=
        (Nat.card_congr (Subgroup.equivMapOfInjective PM.toSubgroup φ hφ_inj).symm.toEquiv).trans
          hPM_card
      have hle : PM.toSubgroup.map φ ≤ M' := by rintro y ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
      exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv).trans h1
    have hKW_le_PM' : KW.subgroupOf M' ≤ PM' := by
      have hsup_card : Nat.card (KW.subgroupOf M' ⊔ PM' : Subgroup M') *
          Nat.card (KW.subgroupOf M' ⊓ PM' : Subgroup M') =
          Nat.card (KW.subgroupOf M') * Nat.card PM' := by
        have hquo := QuotientGroup.quotientInfEquivProdNormalQuotient PM' (KW.subgroupOf M')
        have h1 : Nat.card (KW.subgroupOf M' ⊔ PM' : Subgroup M') =
            Nat.card (KW.subgroupOf M') *
              Nat.card ((KW.subgroupOf M' ⊔ PM' : Subgroup M') ⧸
                (KW.subgroupOf M').subgroupOf (KW.subgroupOf M' ⊔ PM')) := by
          have := Subgroup.card_mul_index ((KW.subgroupOf M').subgroupOf (KW.subgroupOf M' ⊔ PM'))
          rw [Subgroup.index_eq_card,
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_left).toEquiv] at this
          exact this.symm
        have h2 : Nat.card PM' = Nat.card (KW.subgroupOf M' ⊓ PM' : Subgroup M') *
            Nat.card (PM' ⧸ (KW.subgroupOf M' ⊓ PM').subgroupOf PM') := by
          have := Subgroup.card_mul_index ((KW.subgroupOf M' ⊓ PM').subgroupOf PM')
          rw [Subgroup.index_eq_card,
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv] at this
          exact this.symm
        have hsub_eq : (KW.subgroupOf M' ⊓ PM').subgroupOf PM' =
            (KW.subgroupOf M').subgroupOf PM' := by
          ext ⟨x, _⟩; simp
        have hq : Nat.card (PM' ⧸ (KW.subgroupOf M' ⊓ PM').subgroupOf PM') =
            Nat.card ((KW.subgroupOf M' ⊔ PM' : Subgroup M') ⧸
              (KW.subgroupOf M').subgroupOf (KW.subgroupOf M' ⊔ PM')) := by
          rw [hsub_eq, sup_comm]
          exact Nat.card_congr hquo.toEquiv
        rw [h1, ← hq, h2]; ring
      obtain ⟨k, hk⟩ := (IsPGroup.iff_card).mp hKW_is2
      have hsup_2 : ∃ j, Nat.card (KW.subgroupOf M' ⊔ PM' : Subgroup M') = 2 ^ j := by
        have hdiv : Nat.card (KW.subgroupOf M' ⊔ PM' : Subgroup M') ∣ 2 ^ (k + 4) := by
          refine ⟨Nat.card (KW.subgroupOf M' ⊓ PM' : Subgroup M'), ?_⟩
          rw [hsup_card, hk, hPM'_card, pow_add]; norm_num
        obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
        exact ⟨j, hj⟩
      obtain ⟨j, hj⟩ := hsup_2
      have hd48 : 2 ^ j ∣ 48 := hj ▸ hM'_card ▸ Subgroup.card_subgroup_dvd_card _
      have hj_le4 : j ≤ 4 := by
        by_contra hgt
        have h32 : 32 ∣ 2 ^ j := by
          have : 5 ≤ j := by omega
          exact Nat.pow_dvd_pow 2 this
        have := h32.trans hd48; omega
      have hle16 : Nat.card (KW.subgroupOf M' ⊔ PM' : Subgroup M') ≤ 16 := by
        rw [hj]; exact Nat.pow_le_pow_right (by omega) hj_le4
      have heq : PM' = KW.subgroupOf M' ⊔ PM' :=
        Subgroup.eq_of_le_of_card_ge le_sup_right (by omega)
      exact le_sup_left.trans heq.symm.le
    have hs_mem : (⟨s, hKW_le_M' hs⟩ : M') ∈ PM' := hKW_le_PM' hs
    obtain ⟨g, hgPM, hg_eq⟩ := hs_mem
    exact ⟨g, hgPM, hg_eq⟩
  -- Push `PM` into `K` as `P_K` and embed into a Sylow 2-subgroup `Q` of `K` (card `64`)
  let PK : Subgroup K := (PM.toSubgroup.map M.subtype).subgroupOf K
  have hPK_card : Nat.card PK = 16 := by
    have hle : PM.toSubgroup.map M.subtype ≤ K := by rintro x ⟨g, _, rfl⟩; exact g.2.2
    have h1 := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
    have h2 := Nat.card_congr (Subgroup.equivMapOfInjective PM.toSubgroup M.subtype
      (Subgroup.subtype_injective M)).symm.toEquiv
    exact h1.trans (h2.trans hPM_card)
  have hPK_is2 : IsPGroup 2 PK := (IsPGroup.iff_card).mpr ⟨4, by rw [hPK_card]; norm_num⟩
  obtain ⟨Q, hPK_le_Q⟩ := hPK_is2.exists_le_sylow
  have hQ_card : Nat.card Q = 64 := by
    rw [Q.card_eq_multiplicity, hKcard]
    exact pow_factorization_eq_of_dvd_of_not_dvd (k := 6) Nat.prime_two (by decide)
      (by decide) (by decide)
  -- `tK := ⟨t.1, t.2.2⟩` lies in `PK`, and is the UNIQUE f.p.f. element of `Z(PK)`!
  let tK : K := ⟨t.1, t.2.2⟩
  have ht_in_PM : t ∈ PM.toSubgroup := by
    have htS_KW : tS ∈ KW := fun x ↦ htS_mem x
    obtain ⟨g, hgPM, hg_eq⟩ := hKW_le_PM tS htS_KW
    have : g = t := hφ_inj (hg_eq.trans ht_eq.symm)
    exact this ▸ hgPM
  have htK_in_PK : tK ∈ PK := ⟨t, ht_in_PM, rfl⟩
  have htK_center_PK : ∀ x ∈ PK, x * tK = tK * x := fun x hx ↦ by
    obtain ⟨g, _, hg_eq⟩ := hx
    apply Subtype.ext
    have h := congrArg Subtype.val (ht_comm_M g)
    change g.1 * t.1 = t.1 * g.1 at h
    have hxg : x.1 = g.1 := hg_eq.symm
    change x.1 * t.1 = t.1 * x.1
    rw [hxg]; exact h
  have htK_unique : ∀ z ∈ PK, (∀ x ∈ PK, x * z = z * x) → (∀ a : Fin 8, z.1 a ≠ a) → z = tK := by
    intro z hzPK hzCent hzFpf
    obtain ⟨g, _, hg_eq⟩ := hzPK
    have hzg : z.1 = g.1 := hg_eq.symm
    have hφg_eq : φ g = tS := by
      apply Equiv.ext; intro u
      -- `swap u (tS u) ∈ KW`, so it lies in `φ(PM)`, hence commutes with `φ g`!
      have hsw_KW : Equiv.swap u (tS u) ∈ KW := fun y ↦ by
        by_cases hy : y = u
        · rw [hy, Equiv.swap_apply_left]; exact htS_mem u
        · by_cases hyt : y = tS u
          · rw [hyt, Equiv.swap_apply_right]; exact htS_blk u ▸ hmem_blockOf u
          · rw [Equiv.swap_apply_of_ne_of_ne hy hyt]; exact hmem_blockOf y
      obtain ⟨h, hhPM, hh_eq⟩ := hKW_le_PM (Equiv.swap u (tS u)) hsw_KW
      have hcomm_hg : h * g = g * h := by
        apply Subtype.ext
        have h1 := congrArg Subtype.val (hzCent ⟨h.1, h.2.2⟩ ⟨h, hhPM, rfl⟩)
        change h.1 * z.1 = z.1 * h.1 at h1
        rwa [hzg] at h1
      have hcomm_sw : Equiv.swap u (tS u) * φ g = φ g * Equiv.swap u (tS u) := by
        rw [← hh_eq, ← map_mul, hcomm_hg, map_mul]
      have hgu_ne : φ g u ≠ u := fun heq ↦
        hzFpf u.1 (hzg ▸ (congrArg Subtype.val heq))
      have hgu_mem : φ g u = tS u := by
        have h1 := Equiv.Perm.congr_fun hcomm_sw u
        simp only [Perm.mul_apply, Equiv.swap_apply_left] at h1
        have hne_fix : Equiv.swap u (tS u) (φ g u) ≠ φ g u := by
          rw [h1]; exact fun h ↦ htS_ne u ((φ g).injective h)
        by_contra hne_t
        exact hne_fix (Equiv.swap_apply_of_ne_of_ne hgu_ne hne_t)
      exact hgu_mem
    have hgt : g = t := hφ_inj (hφg_eq.trans ht_eq.symm)
    apply Subtype.ext; rw [hzg, hgt]
  -- Step 6: `Q` is nilpotent (`|Q| = 64`), so `PK < N_Q(PK) ≤ C_K(tK)`, giving `32 ∣ |C_K(tK)|`!
  let CK : Subgroup K := Subgroup.centralizer ({tK} : Set K)
  have h32_CK : 32 ∣ Nat.card CK := by
    have hQ_nilp : Group.IsNilpotent Q := Q.isPGroup.isNilpotent
    let PQ : Subgroup Q := PK.subgroupOf Q.toSubgroup
    have hPQ_card : Nat.card PQ = 16 :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPK_le_Q).toEquiv).trans hPK_card
    have hPQ_ne_top : PQ ≠ ⊤ := fun htop ↦ by
      have : Nat.card PQ = 64 := by rw [htop, Subgroup.card_top, hQ_card]
      omega
    have hlt : PQ < Subgroup.normalizer (PQ : Set Q) :=
      Group.normalizerCondition_of_isNilpotent PQ (lt_top_iff_ne_top.mpr hPQ_ne_top)
    have hN_card_gt : 16 < Nat.card (Subgroup.normalizer (PQ : Set Q)) := by
      have hle : Nat.card PQ ≤ Nat.card (Subgroup.normalizer (PQ : Set Q)) :=
        Nat.le_of_dvd (Nat.card_pos) (Subgroup.card_dvd_of_le hlt.le)
      have hne : Nat.card PQ ≠ Nat.card (Subgroup.normalizer (PQ : Set Q)) := fun heq ↦
        hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le heq.ge)
      omega
    have hN_dvd64 : Nat.card (Subgroup.normalizer (PQ : Set Q)) ∣ 64 :=
      hQ_card ▸ Subgroup.card_subgroup_dvd_card _
    have h32_N : 32 ∣ Nat.card (Subgroup.normalizer (PQ : Set Q)) := by
      have hpow := (Nat.dvd_prime_pow Nat.prime_two).mp (hN_dvd64.trans (by decide : 64 ∣ 2 ^ 6))
      obtain ⟨j, hj6, hj⟩ := hpow
      have hj5 : 5 ≤ j := by
        by_contra hlt5
        have hle4 : j ≤ 4 := by omega
        have hle16 : 2 ^ j ≤ 16 := (Nat.pow_le_pow_right (by omega) hle4).trans (by decide)
        omega
      rw [hj]; exact Nat.pow_dvd_pow 2 hj5
    -- Every `q ∈ N_Q(PQ)` fixes `tK` under conjugation (by `htK_unique`)!
    let NK : Subgroup K := (Subgroup.normalizer (PQ : Set Q)).map Q.toSubgroup.subtype
    have hNK_le_CK : NK ≤ CK := by
      rintro x ⟨q, hqN, rfl⟩
      rw [Subgroup.mem_centralizer_iff]
      rintro y rfl
      have hconj_PK : q.1 * tK * q.1⁻¹ ∈ PK := by
        have htQ : (⟨tK, hPK_le_Q htK_in_PK⟩ : Q) ∈ PQ := htK_in_PK
        exact (Subgroup.mem_normalizer_iff.mp hqN ⟨tK, hPK_le_Q htK_in_PK⟩).mp htQ
      have hconj_cent : ∀ w ∈ PK, w * (q.1 * tK * q.1⁻¹) = (q.1 * tK * q.1⁻¹) * w := fun w hw ↦ by
        have hw' : q.1⁻¹ * w * q.1 ∈ PK := by
          have h1 : q⁻¹ * ⟨w, hPK_le_Q hw⟩ * (q⁻¹)⁻¹ ∈ PQ :=
            (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hqN) ⟨w, hPK_le_Q hw⟩).mp hw
          change ((q⁻¹ * ⟨w, hPK_le_Q hw⟩ * (q⁻¹)⁻¹ : Q) : K) ∈ PK at h1
          simpa using h1
        have hc := htK_center_PK (q.1⁻¹ * w * q.1) hw'
        calc w * (q.1 * tK * q.1⁻¹) = q.1 * ((q.1⁻¹ * w * q.1) * tK) * q.1⁻¹ := by group
          _ = q.1 * (tK * (q.1⁻¹ * w * q.1)) * q.1⁻¹ := by rw [hc]
          _ = q.1 * tK * q.1⁻¹ * w := by group
      have hconj_fpf : ∀ a : Fin 8, (q.1 * tK * q.1⁻¹).1 a ≠ a := fun a hfix ↦ by
        have h1 : t.1 (q.1.1⁻¹ a) = q.1.1⁻¹ a := by
          have h2 : q.1.1⁻¹ ((q.1 * tK * q.1⁻¹).1 a) = q.1.1⁻¹ a := congrArg (⇑(q.1.1⁻¹)) hfix
          simpa [Perm.mul_apply] using h2
        exact ht_fpf (q.1.1⁻¹ a) h1
      have heq : q.1 * tK * q.1⁻¹ = tK :=
        htK_unique (q.1 * tK * q.1⁻¹) hconj_PK hconj_cent hconj_fpf
      calc tK * q.1 = (q.1 * tK * q.1⁻¹) * q.1 := by rw [heq]
        _ = q.1 * tK := by group
    have hNK_card : Nat.card NK = Nat.card (Subgroup.normalizer (PQ : Set Q)) :=
      Nat.card_congr (Subgroup.equivMapOfInjective _ Q.toSubgroup.subtype
        (Subgroup.subtype_injective Q.toSubgroup)).symm.toEquiv
    exact h32_N.trans (hNK_card ▸ Subgroup.card_dvd_of_le hNK_le_CK)
  -- Step 7: `CK` acts transitively on the 4 pairs `Pairs := { {x, t x} | x : Fin 8 }` with
  -- stabilizer `M.subgroupOf K` (card `48`), so `|CK| = 4 * 48 = 192`!
  let pairOf : Fin 8 → Finset (Fin 8) := fun x ↦ {x, t.1 x}
  let Pairs : Finset (Finset (Fin 8)) := Finset.univ.image pairOf
  have hpair_eq : ∀ x y : Fin 8, pairOf x = pairOf y ↔ y = x ∨ y = t.1 x := fun x y ↦ by
    constructor
    · intro h
      have hy : y ∈ pairOf x := h ▸ Finset.mem_insert_self y _
      simpa [pairOf] using hy
    · rintro (rfl | rfl)
      · rfl
      · simp only [pairOf]
        have htt : t.1 (t.1 x) = x := by
          have := congrArg Subtype.val ht_sq; exact Equiv.Perm.congr_fun this x
        rw [htt, Finset.pair_comm]
  have hPairs_card : Pairs.card = 4 := by
    -- Partition `Fin 8` into 4 pairs of size 2
    have hsum : ∑ P ∈ Pairs, P.card = 8 := by
      have hbi : Pairs.biUnion id = Finset.univ := by
        ext x; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
        exact ⟨pairOf x, Finset.mem_image_of_mem pairOf (Finset.mem_univ x),
          Finset.mem_insert_self x _⟩
      have hdisj : (Pairs : Set (Finset (Fin 8))).PairwiseDisjoint id := by
        rintro P₁ hP₁ P₂ hP₂ hne
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hP₁
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hP₂
        rw [Function.onFun, Finset.disjoint_left]
        intro z hz1 hz2
        have h1 : pairOf x = pairOf z := ((hpair_eq x z).mpr (by simpa [pairOf] using hz1))
        have h2 : pairOf y = pairOf z := ((hpair_eq y z).mpr (by simpa [pairOf] using hz2))
        exact hne (h1.trans h2.symm)
      have hcard := Finset.card_biUnion hdisj
      rw [hbi, Finset.card_univ, Fintype.card_fin] at hcard
      simpa using hcard.symm
    have h2 : ∀ P ∈ Pairs, P.card = 2 := fun P hP ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hP
      exact Finset.card_pair (ht_fpf x).symm
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul] at hsum; omega
  have hP0_pair : pairOf 0 = P₀ := by simp [pairOf, P₀, ht_swap01.1]
  have hP0_mem : P₀ ∈ Pairs := hP0_pair ▸ Finset.mem_image_of_mem pairOf (Finset.mem_univ 0)
  have hCK_pres : ∀ (g : CK) (P : Finset (Fin 8)), P ∈ Pairs → P.image g.1.1 ∈ Pairs := by
    intro g P hP
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hP
    have hcomm : g.1.1 * t.1 = t.1 * g.1.1 := by
      have := Subgroup.mem_centralizer_iff.mp g.2 tK rfl
      exact (congrArg Subtype.val this).symm
    have himg : (pairOf x).image g.1.1 = pairOf (g.1.1 x) := by
      ext y; simp only [pairOf, Finset.image_insert, Finset.image_singleton]
      have hgt : g.1.1 (t.1 x) = t.1 (g.1.1 x) := Equiv.Perm.congr_fun hcomm x
      rw [hgt]
    rw [himg]; exact Finset.mem_image_of_mem pairOf (Finset.mem_univ (g.1.1 x))
  let MK : Subgroup K := M.subgroupOf K
  have hMK_card : Nat.card MK = 48 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : M ≤ K)).toEquiv).trans hM_card
  have hMK_le_CK : MK ≤ CK := fun g hg ↦ Subgroup.mem_centralizer_iff.mpr <| by
    rintro y rfl; apply Subtype.ext; exact (congrArg Subtype.val (ht_comm_M ⟨g.1, hg⟩)).symm
  -- Show `CK` moves `P₀` to EVERY element of `Pairs` (since `32 ∣ |CK|` forces `CK > MK`, and
  -- `r ∈ MK` cycles the other 3 pairs!)
  have hCK_tr_Pairs : ∀ P ∈ Pairs, ∃ g : CK, P₀.image g.1.1 = P := by
    have hMK_ne_CK : ¬ CK ≤ MK := fun hle ↦ by
      have hd := h32_CK.trans (Subgroup.card_dvd_of_le hle)
      rw [hMK_card] at hd; omega
    obtain ⟨g₀, hg₀CK, hg₀MK⟩ : ∃ g ∈ CK, g ∉ MK := by
      by_contra hall; push Not at hall; exact hMK_ne_CK hall
    have hg₀_ne_P0 : P₀.image g₀.1 ≠ P₀ := fun heq ↦ by
      apply hg₀MK
      refine ⟨fun x ↦ ?_, g₀.2⟩
      constructor
      · intro hx; rw [← heq]; exact Finset.mem_image_of_mem g₀.1 hx
      · intro hgx; rw [← heq] at hgx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hgx
        exact g₀.1.injective hyx ▸ hy
    -- The other 3 pairs `Pairs \ {P₀}` form a single orbit of `r ∈ MK`!
    have hr_no_fix_pair : ∀ P ∈ Pairs, P ≠ P₀ → P.image r.1 ≠ P := fun P hP hne hfix ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hP
      have hxS : x ∈ S := by
        by_contra hx
        have hxP : x ∈ P₀ := by simpa [S] using hx
        simp only [P₀, Finset.mem_insert, Finset.mem_singleton] at hxP
        rcases hxP with rfl | rfl
        · exact hne hP0_pair
        · apply hne; rw [← hP0_pair]; exact ((hpair_eq 0 1).mpr (Or.inr ht_swap01.1.symm)).symm
      have hr_mem : r.1 x ∈ pairOf x :=
        hfix ▸ Finset.mem_image_of_mem r.1 (Finset.mem_insert_self x _)
      have hrx_ne : r.1 x ≠ x := Perm.mem_support.mp (hr_supp.symm ▸ hxS)
      have hrx_eq : r.1 x = t.1 x := by
        simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hr_mem
        rcases hr_mem with h | h
        · exact absurd h hrx_ne
        · exact h
      -- Then `r.1 (t.1 x) = x` since `r.1` preserves `{x, t.1 x}` and is injective, so `r.1^2 x=x`
      have hrt_mem : r.1 (t.1 x) ∈ pairOf x :=
        hfix ▸ Finset.mem_image_of_mem r.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hrt_eq : r.1 (t.1 x) = x := by
        simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hrt_mem
        rcases hrt_mem with h | h
        · exact h
        · exact absurd (r.1.injective (h.trans hrx_eq.symm)) (ht_fpf x)
      have hr2x : (r.1 ^ 2) x = x := by change r.1 (r.1 x) = x; rw [hrx_eq, hrt_eq]
      have hr3x : (r.1 ^ 3) x = x := by rw [← hr_ord, pow_orderOf_eq_one]; rfl
      have hrx_fix : r.1 x = x := by
        have : (r.1 ^ 3) x = r.1 ((r.1 ^ 2) x) := by rw [pow_succ']; rfl
        rw [hr2x] at this; exact this.symm.trans hr3x
      exact hrx_ne hrx_fix
    -- `P₁ := P₀.image g₀.1`, `P₂ := P₁.image r.1`, `P₃ := P₂.image r.1` are 3 distinct pairs
    let P₁ := P₀.image g₀.1
    let rCK : CK := ⟨⟨r.1, r.2.2⟩, hMK_le_CK r.2⟩
    have hP1_mem : P₁ ∈ Pairs := hCK_pres ⟨g₀, hg₀CK⟩ P₀ hP0_mem
    let P₂ := P₁.image r.1
    let P₃ := P₂.image r.1
    have hP2_mem : P₂ ∈ Pairs := hCK_pres rCK P₁ hP1_mem
    have hP3_mem : P₃ ∈ Pairs := hCK_pres rCK P₂ hP2_mem
    have hr0_fix0 : r.1 0 = 0 := r0.2.2.1
    have hr0_fix1 : r.1 1 = 1 := r0.2.2.2
    have hr_P0 : P₀.image r.1 = P₀ := by
      ext y; simp only [P₀, Finset.image_insert, Finset.image_singleton, hr0_fix0, hr0_fix1]
    have hr_inv_P0 : P₀.image ⇑(r.1⁻¹) = P₀ := by
      have h := congrArg (Finset.image ⇑(r.1⁻¹)) hr_P0
      simpa [Finset.image_image] using h.symm
    have hP2_ne_P0 : P₂ ≠ P₀ := fun h ↦ hg₀_ne_P0 (by
      have h1 : P₂.image ⇑(r.1⁻¹) = P₀.image ⇑(r.1⁻¹) := congrArg (Finset.image ⇑(r.1⁻¹)) h
      rw [hr_inv_P0] at h1
      simpa [P₂, Finset.image_image] using h1)
    have hP3_ne_P0 : P₃ ≠ P₀ := fun h ↦ hP2_ne_P0 (by
      have h1 : P₃.image ⇑(r.1⁻¹) = P₀.image ⇑(r.1⁻¹) := congrArg (Finset.image ⇑(r.1⁻¹)) h
      rw [hr_inv_P0] at h1
      simpa [P₃, Finset.image_image] using h1)
    have h12 : P₁ ≠ P₂ := (hr_no_fix_pair P₁ hP1_mem hg₀_ne_P0).symm
    have h23 : P₂ ≠ P₃ := (hr_no_fix_pair P₂ hP2_mem hP2_ne_P0).symm
    have h13 : P₁ ≠ P₃ := fun h ↦ by
      have h31 : P₃.image r.1 = P₁ := by
        have hr3 : r.1 * (r.1 * r.1) = 1 := by
          have := pow_orderOf_eq_one r.1; rw [hr_ord, pow_three] at this; exact this
        have : P₃.image r.1 = P₁.image (r.1 * (r.1 * r.1)) := by
          simp only [P₃, P₂, Finset.image_image]; rfl
        rw [this, hr3]; simp
      rw [← h] at h31
      exact hr_no_fix_pair P₁ hP1_mem hg₀_ne_P0 h31
    have hP1_ne_P0 : P₁ ≠ P₀ := hg₀_ne_P0
    have hPairs_eq : ({P₀, P₁, P₂, P₃} : Finset (Finset (Fin 8))) = Pairs := by
      apply Finset.eq_of_subset_of_card_le
      · intro P hP
        simp only [Finset.mem_insert, Finset.mem_singleton] at hP
        rcases hP with rfl | rfl | rfl | rfl <;> assumption
      · rw [hPairs_card, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · exact Finset.notMem_singleton.mpr h23
        · simp [h12, h13]
        · simp [hP1_ne_P0.symm, hP2_ne_P0.symm, hP3_ne_P0.symm]
    intro P hP
    rw [← hPairs_eq] at hP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨⟨g₀, hg₀CK⟩, rfl⟩
    · refine ⟨rCK * ⟨g₀, hg₀CK⟩, ?_⟩
      change P₀.image (r.1 * g₀.1) = P₂
      simp only [P₂, P₁, Finset.image_image]; rfl
    · refine ⟨rCK * (rCK * ⟨g₀, hg₀CK⟩), ?_⟩
      change P₀.image (r.1 * (r.1 * g₀.1)) = P₃
      simp only [P₃, P₂, P₁, Finset.image_image]; rfl
  have hCK_card : Nat.card CK = 192 := by
    let MKC : Subgroup CK := MK.subgroupOf CK
    have hMKC_card : Nat.card MKC = 48 :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hMK_le_CK).toEquiv).trans hMK_card
    have hidx4 : MKC.index = 4 := by
      let e : (CK ⧸ MKC) ≃ Pairs :=
        Equiv.ofBijective (Quotient.lift (fun g : CK ↦ ⟨P₀.image g.1.1, hCK_pres g P₀ hP0_mem⟩)
          (fun a b hab ↦ by
            apply Subtype.ext
            have hmem : a⁻¹ * b ∈ MKC := QuotientGroup.leftRel_apply.mp hab
            have hstab : P₀.image (a.1.1⁻¹ * b.1.1) = P₀ := by
              ext y; simp only [Finset.mem_image]
              constructor
              · rintro ⟨x, hx, rfl⟩
                exact (hmem.1 x).mp hx
              · intro hy
                refine ⟨(a.1.1⁻¹ * b.1.1)⁻¹ y, ?_, Equiv.apply_symm_apply _ y⟩
                exact ((M.inv_mem hmem).1 y).mp hy
            have h1 := congrArg (Finset.image a.1.1) hstab
            simpa [Finset.image_image, Function.comp_def] using h1.symm))
          ⟨fun x y hxy ↦ Quotient.inductionOn₂' x y (fun a b h ↦ by
            rw [QuotientGroup.eq]
            have h1 : P₀.image a.1.1 = P₀.image b.1.1 := congrArg Subtype.val h
            refine ⟨fun x ↦ ?_, (a⁻¹ * b).1.2⟩
            change x ∈ P₀ ↔ a.1.1⁻¹ (b.1.1 x) ∈ P₀
            constructor
            · intro hx
              have hbx : b.1.1 x ∈ P₀.image a.1.1 := h1 ▸ Finset.mem_image_of_mem b.1.1 hx
              obtain ⟨z, hz, hza⟩ := Finset.mem_image.mp hbx
              exact (a.1.1.symm_apply_eq.mpr hza.symm) ▸ hz
            · intro hax
              have hbx : b.1.1 x ∈ P₀.image b.1.1 := by
                rw [← h1]
                have := Finset.mem_image_of_mem a.1.1 hax
                simpa using this
              obtain ⟨z, hz, hzb⟩ := Finset.mem_image.mp hbx
              exact (b.1.1.injective hzb) ▸ hz) hxy,
          fun ⟨P, hP⟩ ↦ by
            obtain ⟨g, hg⟩ := hCK_tr_Pairs P hP
            exact ⟨QuotientGroup.mk g, Subtype.ext hg⟩⟩
      rw [Subgroup.index_eq_card, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
        hPairs_card]
    have hmul := Subgroup.card_mul_index MKC
    rw [hMKC_card, hidx4] at hmul; exact hmul.symm
  -- Step 8: Conjugacy class `Cl` of `tK` in `K` has size `1344 / 192 = 7`; conjugation action
  -- `K →* Perm Cl` has nontrivial kernel `N ◁ K`, commuting with `V := closure Cl ◁ K`;
  -- mutual regularity gives `|V| = 8`, `V = insert 1 Cl`, so `V` is elem. abelian of order `8`!
  let Cl : Set K := {x | ∃ g : K, g * tK * g⁻¹ = x}
  have hCl_card : Nat.card Cl = 7 := by
    let eCl : (K ⧸ CK) ≃ Cl :=
      Equiv.ofBijective (Quotient.lift (fun g : K ↦ ⟨g * tK * g⁻¹, ⟨g, rfl⟩⟩)
        (fun a b hab ↦ by
          apply Subtype.ext
          have hmem : a⁻¹ * b ∈ CK := QuotientGroup.leftRel_apply.mp hab
          have hcomm : tK * (a⁻¹ * b) = (a⁻¹ * b) * tK :=
            Subgroup.mem_centralizer_iff.mp hmem tK rfl
          calc a * tK * a⁻¹ = a * (a⁻¹ * b * tK * (a⁻¹ * b)⁻¹) * a⁻¹ := by
                rw [← hcomm]; group
            _ = b * tK * b⁻¹ := by group))
        ⟨fun x y hxy ↦ Quotient.inductionOn₂' x y (fun a b h ↦ by
          rw [QuotientGroup.eq]
          have h1 : a * tK * a⁻¹ = b * tK * b⁻¹ := congrArg Subtype.val h
          rw [Subgroup.mem_centralizer_iff]; rintro z rfl
          calc tK * (a⁻¹ * b) = a⁻¹ * (a * tK * a⁻¹) * b := by group
            _ = a⁻¹ * (b * tK * b⁻¹) * b := by rw [h1]
            _ = a⁻¹ * b * tK := by group) hxy,
        fun ⟨y, g, hg⟩ ↦ ⟨QuotientGroup.mk g, Subtype.ext hg⟩⟩
    rw [← Nat.card_congr eCl, ← Subgroup.index_eq_card]
    have hmul := Subgroup.card_mul_index CK
    rw [hCK_card, hKcard] at hmul; omega
  have hconj_Cl : ∀ (g : K) (x : Cl), g * x.1 * g⁻¹ ∈ Cl := fun g x ↦ by
    obtain ⟨h, hx⟩ := x.2
    exact ⟨g * h, by rw [← hx]; group⟩
  let conjCl : K →* Perm Cl :=
    { toFun := fun g ↦
        { toFun := fun x ↦ ⟨g * x.1 * g⁻¹, hconj_Cl g x⟩
          invFun := fun x ↦ ⟨g⁻¹ * x.1 * g, by simpa using hconj_Cl g⁻¹ x⟩
          left_inv := fun x ↦ Subtype.ext (by group)
          right_inv := fun x ↦ Subtype.ext (by group) }
      map_one' := Equiv.ext fun x ↦ Subtype.ext (by change 1 * x.1 * 1⁻¹ = x.1; group)
      map_mul' := fun g₁ g₂ ↦ Equiv.ext fun x ↦ Subtype.ext (by
        change (g₁ * g₂) * x.1 * (g₁ * g₂)⁻¹ = g₁ * (g₂ * x.1 * g₂⁻¹) * g₁⁻¹; group) }
  let N : Subgroup K := conjCl.ker
  have hN_ne_bot : N ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective conjCl := (MonoidHom.ker_eq_bot_iff conjCl).mp hbot
    have hd : 1344 ∣ 5040 := by
      have h1 := Subgroup.card_dvd_of_injective conjCl hinj
      rw [hKcard, Nat.card_perm, hCl_card] at h1
      exact h1
    omega
  let V : Subgroup K := Subgroup.closure Cl
  have hV_norm : V.Normal := by
    constructor; intro v hv g
    refine Subgroup.closure_induction (p := fun x _ ↦ g * x * g⁻¹ ∈ V) ?_ ?_ ?_ ?_ hv
    · intro x hx; exact Subgroup.subset_closure (hconj_Cl g ⟨x, hx⟩)
    · simp
    · intro x y _ _ hx hy
      have : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
      rw [this]; exact V.mul_mem hx hy
    · intro x _ hx
      have : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
      rw [this]; exact V.inv_mem hx
  have hN_le_centV : N ≤ Subgroup.centralizer (V : Set K) := by
    intro n hn
    rw [Subgroup.mem_centralizer_iff]
    intro v hv
    refine Subgroup.closure_induction (p := fun x _ ↦ x * n = n * x) ?_ ?_ ?_ ?_ hv
    · intro x hx
      have h1 := congrArg (fun f : Perm Cl ↦ (f ⟨x, hx⟩).1) (MonoidHom.mem_ker.mp hn)
      change n * x * n⁻¹ = x at h1
      calc x * n = (n * x * n⁻¹) * n := by rw [h1]
        _ = n * x := by group
    · simp
    · intro x y _ _ hx hy
      calc (x * y) * n = x * (y * n) := mul_assoc _ _ _
        _ = x * (n * y) := by rw [hy]
        _ = (x * n) * y := (mul_assoc _ _ _).symm
        _ = (n * x) * y := by rw [hx]
        _ = n * (x * y) := mul_assoc _ _ _
    · intro x _ hx
      calc x⁻¹ * n = x⁻¹ * (n * x) * x⁻¹ := by group
        _ = x⁻¹ * (x * n) * x⁻¹ := by rw [← hx]
        _ = n * x⁻¹ := by group
  have hN_nontriv : MulAction.fixedPoints N (Fin 8) ≠ _root_.Set.univ := fun hfix ↦ by
    apply hN_ne_bot; rw [eq_bot_iff]; intro g hg
    rw [Subgroup.mem_bot]; apply Subtype.ext; apply Equiv.ext; intro a
    exact (hfix ▸ Set.mem_univ a : a ∈ MulAction.fixedPoints N (Fin 8)) ⟨g, hg⟩
  have hV_nontriv : MulAction.fixedPoints V (Fin 8) ≠ _root_.Set.univ := fun hfix ↦ by
    have htV : tK ∈ V := Subgroup.subset_closure ⟨1, by simp⟩
    have := (hfix ▸ Set.mem_univ (0 : Fin 8) : (0 : Fin 8) ∈ MulAction.fixedPoints V (Fin 8))
      ⟨tK, htV⟩
    exact ht_fpf 0 this
  have : N.Normal := conjCl.normal_ker
  have hN_tr : MulAction.IsPretransitive N (Fin 8) :=
    hKprim.isQuasiPreprimitive.isPretransitive_of_normal (N := N) hN_nontriv
  have hV_tr : MulAction.IsPretransitive V (Fin 8) :=
    hKprim.isQuasiPreprimitive.isPretransitive_of_normal (N := V) hV_nontriv
  have hV_reg : MulAction.IsRegular V (Fin 8) :=
    (MulAction.isRegular_of_isPretransitive_of_le_centralizer hN_le_centV).1
  have hV_card : Nat.card V = 8 := by
    have := hV_reg.natCard_eq
    simpa [Nat.card_eq_fintype_card] using this
  have hCl_sq : ∀ x ∈ Cl, x * x = 1 := by
    rintro x ⟨g, rfl⟩
    have htK_sq : tK * tK = 1 := Subtype.ext (congrArg (fun u : M ↦ u.1) ht_sq)
    calc (g * tK * g⁻¹) * (g * tK * g⁻¹) = g * (tK * tK) * g⁻¹ := by group
      _ = 1 := by rw [htK_sq]; group
  have h1_notMem_Cl : (1 : K) ∉ Cl := by
    rintro ⟨g, hg⟩
    have ht1 : tK = 1 := by
      calc tK = g⁻¹ * (g * tK * g⁻¹) * g := by group
        _ = g⁻¹ * 1 * g := by rw [hg]
        _ = 1 := by group
    exact ht_fpf 0 (congrArg (fun u : K ↦ u.1 0) ht1)
  have hV_sq : ∀ v : V, v * v = 1 := by
    let S_Cl : Finset K := insert 1 Cl.toFinset
    have hS_Cl_sub : S_Cl ⊆ (V : Set K).toFinset := fun x hx ↦ by
      rw [Set.mem_toFinset]
      rcases Finset.mem_insert.mp hx with rfl | hxCl
      · exact V.one_mem
      · exact Subgroup.subset_closure (Set.mem_toFinset.mp hxCl)
    have hS_Cl_card : S_Cl.card = 8 := by
      rw [Finset.card_insert_of_notMem (by simpa using h1_notMem_Cl)]
      have h7 : Cl.toFinset.card = 7 := by
        rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, hCl_card]
      omega
    have hV_fin_card : (V : Set K).toFinset.card = 8 := by
      rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
      exact hV_card
    have hS_eq : S_Cl = (V : Set K).toFinset :=
      Finset.eq_of_subset_of_card_le hS_Cl_sub (by omega)
    intro v
    have hv_mem : v.1 ∈ S_Cl := hS_eq.symm ▸ Set.mem_toFinset.mpr v.2
    apply Subtype.ext
    rcases Finset.mem_insert.mp hv_mem with h1 | hvCl
    · simp [h1]
    · exact hCl_sq v.1 (Set.mem_toFinset.mp hvCl)
  exact ⟨V, hV_norm, hV_reg, hV_card, hV_sq⟩

/-- Every transitive subgroup `K ≤ Perm (Fin 8)` of order `1344` is isomorphic to
`AGL(3, 2) = ((Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2))`. -/
theorem mulEquiv_agl32_of_card_1344 {K : Subgroup (Perm (Fin 8))}
    (hKtr : MulAction.IsPretransitive K (Fin 8)) (hKcard : Nat.card K = 1344) :
    Nonempty (K ≃* ((Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2))) := by
  obtain ⟨V, hV_norm, hV_reg, hV_card, hV_sq⟩ :=
    exists_regular_elemAbelian_normal_eight_of_card_1344 hKtr hKcard
  exact mulEquiv_agl32_of_regular_elemAbelian_eight hKcard hV_norm hV_reg hV_card hV_sq

end AffineEightIsomorphism

end Equiv.Perm
