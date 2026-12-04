module

public import PaperLib.GroupTheory.FiniteSimpleGroup.DegreeSixSub
public import PaperLib.GroupTheory.FiniteSimpleGroup.WreathBound

import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Liebeck–Praeger–Saxl Alternating Factorization Theorem: Degree 6

Proves the degree-`6` case of the unconditional Liebeck–Praeger–Saxl alternating factorization
theorem.

## Main declarations

- `Equiv.Perm.lps_alternating_deg_six`: for $A_6 \le G \le S_6$ and a factorization $G = H K$
  with $A_6 \not\le K$ and $H$ solvable, either `HasHomogeneousSubfactorPair 6 H K` holds, or
  both `H, K` are transitive with `|H ⊓ G ⊓ A_6| ∣ 36` and `K ⊓ A_6 ≃* A_5`.
-/

@[expose] public section

open scoped Pointwise

namespace Equiv.Perm

section DegreeSixCaseHelpers

/-- Transitive solvable factor `H` at degree 6 with a block of size `2`: forces
`|H ⊓ G ⊓ A_6| ∣ 36`. -/
private lemma deg_six_transitive_H_block_two {G H K : Subgroup (Perm (Fin 6))}
    (hAG : alternatingGroup (Fin 6) ≤ G) (hHG : H ≤ G) (hKG : K ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    (hHtr : MulAction.IsPretransitive H (Fin 6))
    (hKtr : MulAction.IsPretransitive K (Fin 6))
    (hKA_60 : Nat.card ↥(K ⊓ alternatingGroup (Fin 6)) = 60)
    (hKA_iso : Nonempty (↥(K ⊓ alternatingGroup (Fin 6)) ≃* alternatingGroup (Fin 5)))
    {B : Set (Fin 6)} (hB : MulAction.IsBlock H B) (hB2 : B.ncard = 2) :
    Nat.card ↥(H ⊓ G ⊓ alternatingGroup (Fin 6)) ∣ 36 := by
  classical
  have : MulAction.IsPretransitive H (Fin 6) := hHtr
  have hBne : B.Nonempty := (Set.ncard_pos (s := B)).mp (by omega)
  have hOrb3 : (MulAction.orbit H B).ncard = 3 := by
    have h := hB.ncard_block_mul_ncard_orbit_eq hBne
    rw [hB2, Nat.card_fin] at h; omega
  have hex_blk : ∀ x : Fin 6, ∃ h : H, x ∈ h • B := fun x ↦ by
    obtain ⟨b₀, hb₀⟩ := hBne
    obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq H b₀ x
    exact ⟨h, Set.smul_mem_smul_set hb₀⟩
  let blockOf : Fin 6 → Set (Fin 6) := fun x ↦ (hex_blk x).choose • B
  have hmem_blockOf : ∀ x : Fin 6, x ∈ blockOf x := fun x ↦ (hex_blk x).choose_spec
  have hblockOf_eq : ∀ (x : Fin 6) (h : H), x ∈ h • B → h • B = blockOf x :=
    fun x h hx ↦ by
      by_contra hne; exact Set.disjoint_left.mp (hB hne) hx (hmem_blockOf x)
  have hblockOf_smul : ∀ (h : H) (x : Fin 6), blockOf (h • x) = h.1 '' blockOf x := by
    intro h x
    have hx : h • x ∈ (h * (hex_blk x).choose) • B := by
      rw [mul_smul]; exact Set.smul_mem_smul_set (hmem_blockOf x)
    rw [← hblockOf_eq (h • x) (h * (hex_blk x).choose) hx, mul_smul]; rfl
  let W : Subgroup (Perm (Fin 6)) :=
    { carrier := {g : Perm (Fin 6) | ∀ x : Fin 6, blockOf (g x) = g '' blockOf x}
      one_mem' := fun x ↦ by simp
      mul_mem' := fun {g₁ g₂} h₁ h₂ x ↦ by
        change blockOf (g₁ (g₂ x)) = (g₁ * g₂) '' blockOf x
        rw [h₁ (g₂ x), h₂ x, ← Set.image_comp]; rfl
      inv_mem' := fun {g} hg x ↦ by
        have h1 := hg (g⁻¹ x)
        rw [Perm.inv_def, Equiv.apply_symm_apply] at h1
        rw [h1, ← Set.image_comp]
        ext y; simp [Perm.inv_def] }
  have hH_le_W : H ≤ W := fun g hg x ↦ hblockOf_smul ⟨g, hg⟩ x
  have hB_W_orb : ∀ g ∈ W, g '' B ∈ MulAction.orbit H B := fun g hg ↦ by
    obtain ⟨b₀, hb₀⟩ := hBne
    have hB_eq : B = blockOf b₀ := by
      simpa using hblockOf_eq b₀ 1 (by simpa using hb₀)
    have h1 : g '' B = blockOf (g b₀) := by rw [hB_eq, ← hg b₀]
    rw [h1]; exact ⟨(hex_blk (g b₀)).choose, rfl⟩
  have hW_dvd48 : Nat.card W ∣ 48 := by
    have : MulAction.IsPretransitive W (Fin 6) := by
      constructor; intro x y
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq H x y
      exact ⟨⟨g.1, hH_le_W g.2⟩, rfl⟩
    have horb_eq : MulAction.orbit W B = MulAction.orbit H B := by
      ext C; constructor
      · rintro ⟨g, rfl⟩; exact hB_W_orb g.1 g.2
      · rintro ⟨m, rfl⟩; exact ⟨⟨m.1, hH_le_W m.2⟩, rfl⟩
    have hd := card_dvd_wreath_of_nonempty (H := W) hBne
    rw [hB2, horb_eq, hOrb3] at hd
    exact hd
  have hW_nle_A : ¬ W ≤ alternatingGroup (Fin 6) := by
    obtain ⟨a, b, hab, hpair⟩ := Set.ncard_eq_two.mp hB2
    have hswapW : swap a b ∈ W := fun x ↦ by
      have hBa : blockOf a = B := by
        simpa using (hblockOf_eq a 1 (by simp [hpair])).symm
      have hBb : blockOf b = B := by
        simpa using (hblockOf_eq b 1 (by simp [hpair])).symm
      by_cases hxa : x = a
      · subst hxa
        rw [swap_apply_left, hBb, hBa, hpair]
        ext y
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.image_insert_eq,
          swap_apply_left, Set.image_singleton, swap_apply_right]
        tauto
      · by_cases hxb : x = b
        · subst hxb
          rw [swap_apply_right, hBa, hBb, hpair]
          ext y
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.image_insert_eq,
            swap_apply_left, Set.image_singleton, swap_apply_right]
          tauto
        · rw [swap_apply_of_ne_of_ne hxa hxb]
          have hdisj : _root_.Disjoint (blockOf x) B := by
            by_contra hnd
            rw [Set.not_disjoint_iff] at hnd
            obtain ⟨z, hz1, hz2⟩ := hnd
            have h1 : blockOf x = blockOf z := hblockOf_eq z (hex_blk x).choose hz1
            have h2 : B = blockOf z := by
              simpa using hblockOf_eq z 1 (by simpa using hz2)
            have hxB : x ∈ B := h2.symm ▸ h1 ▸ hmem_blockOf x
            rw [hpair] at hxB
            rcases hxB with rfl | rfl <;> contradiction
          ext y; constructor
          · intro hy
            have hyB : y ∉ B := fun h ↦ Set.disjoint_left.mp hdisj hy h
            have hya : y ≠ a := fun h ↦ hyB (hpair ▸ h ▸ Set.mem_insert _ _)
            have hyb : y ≠ b := fun h ↦
              hyB (hpair ▸ h ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))
            exact ⟨y, hy, swap_apply_of_ne_of_ne hya hyb⟩
          · rintro ⟨z, hz, rfl⟩
            have hzB : z ∉ B := fun h ↦ Set.disjoint_left.mp hdisj hz h
            have hza : z ≠ a := fun h ↦ hzB (hpair ▸ h ▸ Set.mem_insert _ _)
            have hzb : z ≠ b := fun h ↦
              hzB (hpair ▸ h ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))
            rwa [swap_apply_of_ne_of_ne hza hzb]
    intro hle
    have hsign := mem_alternatingGroup.mp (hle hswapW)
    rw [Perm.sign_swap hab] at hsign
    exact absurd hsign (by decide)
  let WA := W ⊓ alternatingGroup (Fin 6)
  have hWA_dvd24 : Nat.card WA ∣ 24 := by
    rcases card_inf_alternating_eq_or_two_mul W with ⟨hle, _⟩ | ⟨_, h2⟩
    · exact (hW_nle_A hle).elim
    · rw [← h2] at hW_dvd48
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hW_dvd48
  let HA := H ⊓ alternatingGroup (Fin 6)
  have hHG_eq : H ⊓ G = H := inf_of_le_left hHG
  rw [hHG_eq]
  have hHA_le_WA : HA ≤ WA := inf_le_inf_right _ hH_le_W
  have hHA_dvd24 : Nat.card HA ∣ 24 := (Subgroup.card_dvd_of_le hHA_le_WA).trans hWA_dvd24
  have h360_HK : 360 ∣ Nat.card H * Nat.card K := by
    have h := half_factorial_dvd_mul_card_of_factorization (by decide) hAG hHG hKG hFact
    have h6 : (6 : ℕ).factorial / 2 = 360 := by decide
    rwa [h6] at h
  have hK_cases : Nat.card K = 60 ∨ Nat.card K = 120 := by
    rcases card_inf_alternating_eq_or_two_mul K with ⟨_, heq⟩ | ⟨_, h2⟩
    · left; rw [← heq, hKA_60]
    · right; rw [← h2, hKA_60]
  have h3H : 3 ∣ Nat.card H := by
    obtain ⟨m, hm⟩ := h360_HK
    rcases hK_cases with hK | hK <;> rw [hK] at hm <;> omega
  have h3HA : 3 ∣ Nat.card HA := by
    rcases card_inf_alternating_eq_or_two_mul H with ⟨_, heq⟩ | ⟨_, h2⟩
    · rwa [heq]
    · rw [← h2] at h3H
      exact (Nat.Prime.dvd_mul Nat.prime_three).mp h3H |>.resolve_left (by decide)
  by_cases hHA24 : Nat.card HA = 24
  · exfalso
    have hWA24 : Nat.card WA = 24 :=
      Nat.le_antisymm (Nat.le_of_dvd (by decide) hWA_dvd24)
        (hHA24 ▸ Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hHA_le_WA))
    have hHA_eq_WA : HA = WA := Subgroup.eq_of_le_of_card_ge hHA_le_WA (by omega)
    let KA := K ⊓ alternatingGroup (Fin 6)
    let U := WA ⊓ KA
    have hU_eq : U = (H ⊓ K) ⊓ alternatingGroup (Fin 6) := by
      ext x; simp only [U, WA, KA, Subgroup.mem_inf, ← hHA_eq_WA, HA]; tauto
    have hG_cases : Nat.card G = 360 ∨ Nat.card G = 720 := by
      have hd1 : 360 ∣ Nat.card G := by
        have h := Subgroup.card_dvd_of_le hAG
        have h6 : (6 : ℕ).factorial / 2 = 360 := by decide
        rwa [card_alternatingGroup_fin (by decide), h6] at h
      have hd2 : Nat.card G ∣ 720 := by
        have h := Subgroup.card_subgroup_dvd_card G
        have h6 : (6 : ℕ).factorial = 720 := by decide
        rwa [Nat.card_perm, Nat.card_fin, h6] at h
      obtain ⟨m, hm⟩ := hd1
      have hle : m ≤ 2 := by have := Nat.le_of_dvd (by decide) hd2; omega
      have hpos : 0 < m := by have : 0 < Nat.card G := Nat.card_pos; omega
      rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl <;> [left; right] <;> omega
    have hHK_mul : Nat.card H * Nat.card K = Nat.card G * Nat.card ↥(H ⊓ K) :=
      card_mul_card_inf_of_factorization hHG hKG hFact
    have hU_dvd60 : Nat.card U ∣ 60 := hKA_60 ▸ Subgroup.card_dvd_of_le inf_le_right
    have hU4 : Nat.card U = 4 := by
      rcases hG_cases with hG360 | hG720
      · have hGA : G = alternatingGroup (Fin 6) :=
          (Subgroup.eq_of_le_of_card_ge hAG (by
            have h6 : (6 : ℕ).factorial / 2 = 360 := by decide
            rw [card_alternatingGroup_fin (by decide), h6]; omega)).symm
        have hHA_eq_H : H ≤ alternatingGroup (Fin 6) := hGA ▸ hHG
        have hKA_eq_K : K ≤ alternatingGroup (Fin 6) := hGA ▸ hKG
        have hH24 : Nat.card H = 24 := by
          have : HA = H := inf_of_le_left hHA_eq_H
          rwa [← this]
        have hK60 : Nat.card K = 60 := by
          have : KA = K := inf_of_le_left hKA_eq_K
          rwa [← this]
        have hHK4 : Nat.card ↥(H ⊓ K) = 4 := by
          rw [hH24, hK60, hG360] at hHK_mul; omega
        have hU_eq_HK : U = H ⊓ K := by
          rw [hU_eq]; exact inf_of_le_left (inf_le_left.trans hHA_eq_H)
        rw [hU_eq_HK, hHK4]
      · rcases card_inf_alternating_eq_or_two_mul H with ⟨hHle, hH24'⟩ | ⟨_, hH48'⟩ <;>
        rcases card_inf_alternating_eq_or_two_mul K with ⟨hKle, hK60'⟩ | ⟨_, hK120'⟩
        · exfalso
          have hGle : G ≤ alternatingGroup (Fin 6) := fun g hg ↦ by
            obtain ⟨h, hh, k, hk, hhk⟩ := hFact.exists_mul_eq ⟨g, hg⟩
            have hv : h.1 * k.1 = g := congrArg Subtype.val hhk
            rw [← hv]
            exact (alternatingGroup (Fin 6)).mul_mem (hHle hh) (hKle hk)
          have hle360 : Nat.card G ≤ 360 := by
            have h6 : (6 : ℕ).factorial / 2 = 360 := by decide
            have hd := Subgroup.card_dvd_of_le hGle
            rw [card_alternatingGroup_fin (by decide), h6] at hd
            exact Nat.le_of_dvd (by decide) hd
          omega
        · have hH24 : Nat.card H = 24 := by rw [← hH24', hHA24]
          have hK120 : Nat.card K = 120 := by rw [← hK120', hKA_60]
          have hHK4 : Nat.card ↥(H ⊓ K) = 4 := by
            rw [hH24, hK120, hG720] at hHK_mul; omega
          have hU_eq_HK : U = H ⊓ K := by
            rw [hU_eq]; exact inf_of_le_left (inf_le_left.trans hHle)
          rw [hU_eq_HK, hHK4]
        · have hH48 : Nat.card H = 48 := by rw [← hH48', hHA24]
          have hK60 : Nat.card K = 60 := by rw [← hK60', hKA_60]
          have hHK4 : Nat.card ↥(H ⊓ K) = 4 := by
            rw [hH48, hK60, hG720] at hHK_mul; omega
          have hU_eq_HK : U = H ⊓ K := by
            rw [hU_eq]; exact inf_of_le_left (inf_le_right.trans hKle)
          rw [hU_eq_HK, hHK4]
        · have hH48 : Nat.card H = 48 := by rw [← hH48', hHA24]
          have hK120 : Nat.card K = 120 := by rw [← hK120', hKA_60]
          have hHK8 : Nat.card ↥(H ⊓ K) = 8 := by
            rw [hH48, hK120, hG720] at hHK_mul; omega
          rcases card_inf_alternating_eq_or_two_mul (H ⊓ K) with ⟨_, heq⟩ | ⟨_, h2⟩
          · exfalso
            have hU8 : Nat.card U = 8 := by rw [hU_eq, heq, hHK8]
            rw [hU8] at hU_dvd60; omega
          · rw [← hU_eq] at h2; omega
    let P2 : Subgroup KA := U.subgroupOf KA
    have hP2_card : Nat.card P2 = 4 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv, hU4]
    obtain ⟨eA5⟩ := hKA_iso
    obtain ⟨hP2_sq, hP2_comm, h12_norm⟩ := sylow_two_a5_props eA5 hP2_card
    let Orb := MulAction.orbit H B
    have hP2_W : ∀ u : P2, u.1.1 ∈ W := fun u ↦ u.2.1.1
    let ψ : P2 →* Perm Orb :=
      { toFun := fun u ↦
          { toFun := fun C ↦ ⟨u.1.1 '' C.1, by
              obtain ⟨h, hC⟩ := C.2
              have hC' : h.1 '' B = C.1 := hC
              rw [← hC']
              have h1 : u.1.1 '' (h.1 '' B) = (u.1.1 * h.1) '' B := by
                rw [← Set.image_comp]; rfl
              exact h1 ▸ hB_W_orb (u.1.1 * h.1) (W.mul_mem (hP2_W u) (hH_le_W h.2))⟩
            invFun := fun C ↦ ⟨(u.1.1⁻¹ : Perm (Fin 6)) '' C.1, by
              obtain ⟨h, hC⟩ := C.2
              have hC' : h.1 '' B = C.1 := hC
              rw [← hC']
              have h1 : (u.1.1⁻¹ : Perm (Fin 6)) '' (h.1 '' B) = (u.1.1⁻¹ * h.1) '' B := by
                rw [← Set.image_comp]; rfl
              exact h1 ▸ hB_W_orb (u.1.1⁻¹ * h.1)
                (W.mul_mem (W.inv_mem (hP2_W u)) (hH_le_W h.2))⟩
            left_inv := fun C ↦ Subtype.ext (by ext x; simp)
            right_inv := fun C ↦ Subtype.ext (by ext x; simp) }
        map_one' := Equiv.ext fun C ↦ Subtype.ext (by ext x; simp)
        map_mul' := fun u₁ u₂ ↦ Equiv.ext fun C ↦ Subtype.ext (by
          change (u₁.1.1 * u₂.1.1) '' C.1 = u₁.1.1 '' (u₂.1.1 '' C.1)
          rw [← Set.image_comp]; rfl) }
    have hOrb_ncard : Nat.card Orb = 3 := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card', hOrb3]
    have hrng_dvd4 : Nat.card ψ.range ∣ 4 := by
      have hmul := Subgroup.card_mul_index ψ.ker
      have hidx : ψ.ker.index = Nat.card ψ.range := by
        rw [Subgroup.index_eq_card]
        exact Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv
      rw [hidx, hP2_card] at hmul
      exact ⟨_, hmul.symm.trans (mul_comm _ _)⟩
    have hrng_dvd6 : Nat.card ψ.range ∣ 6 := by
      have hd := Subgroup.card_subgroup_dvd_card ψ.range
      rwa [Nat.card_perm, hOrb_ncard] at hd
    have hrng_cases : Nat.card ψ.range = 1 ∨ Nat.card ψ.range = 2 := by
      have hd2 : Nat.card ψ.range ∣ 2 := Nat.dvd_gcd hrng_dvd4 hrng_dvd6
      have hle := Nat.le_of_dvd (by decide) hd2
      have hpos : 0 < Nat.card ψ.range := Nat.card_pos
      omega
    have hC_ncard : ∀ C : Orb, C.1.ncard = 2 := fun C ↦ by
      obtain ⟨h, hC⟩ := C.2
      have himg : C.1 = h.1 '' B := hC.symm
      rw [himg, Set.ncard_image_of_injective B h.1.injective, hB2]
    have hP2_supp : ∀ u : P2, u ≠ 1 → u.1.1.support.card = 4 := fun u hu1 ↦ by
      have hu_ord : orderOf u.1.1 = 2 := by
        have hsq : u.1.1 ^ 2 = 1 := congrArg Subtype.val (hP2_sq u.1 u.2)
        have hne : u.1.1 ≠ 1 := fun h ↦ hu1 (Subtype.ext (Subtype.ext h))
        have hd := orderOf_dvd_of_pow_eq_one hsq
        have hne1 : orderOf u.1.1 ≠ 1 := fun h ↦ hne (orderOf_eq_one_iff.mp h)
        have hle := Nat.le_of_dvd (by decide) hd
        have hpos : 0 < orderOf u.1.1 := orderOf_pos _
        omega
      obtain ⟨m, hm1, hms, hct⟩ :=
        cycleType_eq_replicate_of_orderOf_eq_prime Nat.prime_two hu_ord
      have hle : u.1.1.support.card ≤ 6 := by simpa using Finset.card_le_univ u.1.1.support
      have hsign : Perm.sign u.1.1 = 1 := mem_alternatingGroup.mp u.1.2.2
      rcases (show m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl
      · exfalso; rw [Perm.sign_of_cycleType, hct] at hsign; exact absurd hsign (by decide)
      · omega
      · exfalso; rw [Perm.sign_of_cycleType, hct] at hsign; exact absurd hsign (by decide)
    rcases hrng_cases with hrng1 | hrng2
    · have hfix_blk : ∀ u : P2, ∀ C : Orb, u.1.1 '' C.1 = C.1 := fun u C ↦ by
        have h1 : ψ u = 1 := by
          have : Subsingleton ψ.range := (Nat.card_eq_one_iff_unique.mp hrng1).1
          exact congrArg Subtype.val (Subsingleton.elim (⟨ψ u, ⟨u, rfl⟩⟩ : ψ.range) 1)
        exact congrArg Subtype.val (Equiv.Perm.congr_fun h1 C)
      have hfix_eq_blk : ∀ u : P2, u ≠ 1 → ∃ C : Orb, {x : Fin 6 | u.1.1 x = x} = C.1 := by
        intro u hu1
        have hsupp4 := hP2_supp u hu1
        have hfc : u.1.1.supportᶜ.card = 2 := by
          rw [Finset.card_compl, Fintype.card_fin, hsupp4]
        obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < u.1.1.supportᶜ.card)
        have hx₀_fix : u.1.1 x₀ = x₀ := Perm.notMem_support.mp (Finset.mem_compl.mp hx₀)
        let C₀ : Orb := ⟨blockOf x₀, ⟨(hex_blk x₀).choose, rfl⟩⟩
        have hC₀_fix : ∀ x ∈ C₀.1, u.1.1 x = x := fun x hx ↦ by
          obtain ⟨a, b, hab, hpair⟩ := Set.ncard_eq_two.mp (hC_ncard C₀)
          have hmem_x₀ : x₀ ∈ ({a, b} : Set (Fin 6)) := hpair ▸ hmem_blockOf x₀
          have himg := hfix_blk u C₀
          rw [hpair] at hx himg
          rcases hmem_x₀ with hxa | hxb
          · subst hxa
            rcases hx with hx1 | hx2
            · rw [hx1]; exact hx₀_fix
            · rw [hx2]
              have hb_in : u.1.1 b ∈ ({x₀, b} : Set (Fin 6)) :=
                himg ▸ Set.mem_image_of_mem u.1.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))
              rcases hb_in with hba | hbb
              · exfalso; exact hab.symm (u.1.1.injective (hba.trans hx₀_fix.symm))
              · exact hbb
          · subst hxb
            rcases hx with hx1 | hx2
            · rw [hx1]
              have ha_in : u.1.1 a ∈ ({a, x₀} : Set (Fin 6)) :=
                himg ▸ Set.mem_image_of_mem u.1.1 (Set.mem_insert _ _)
              rcases ha_in with haa | hab'
              · exact haa
              · exfalso; exact hab (u.1.1.injective (hab'.trans hx₀_fix.symm))
            · rw [hx2]; exact hx₀_fix
        refine ⟨C₀, ?_⟩
        have hsub : C₀.1 ⊆ {x : Fin 6 | u.1.1 x = x} := fun x hx ↦ hC₀_fix x hx
        have hnc_fix : ({x : Fin 6 | u.1.1 x = x} : Set (Fin 6)).ncard = 2 := by
          have heq : ({x : Fin 6 | u.1.1 x = x} : Set (Fin 6)) =
              ((u.1.1.supportᶜ : Finset (Fin 6)) : Set (Fin 6)) := by
            ext x; simp
          rw [heq, Set.ncard_coe_finset, hfc]
        exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hnc_fix, hC_ncard C₀])).symm
      have huniq_fix : ∀ C : Orb, ∃ u : P2, u ≠ 1 ∧ {x : Fin 6 | u.1.1 x = x} = C.1 := by
        let P2_ne : Finset P2 := Finset.univ.erase 1
        have hP2_ne_card : P2_ne.card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ,
            ← Nat.card_eq_fintype_card, hP2_card]
        let g : P2_ne → Orb := fun u ↦ (hfix_eq_blk u.1 (Finset.mem_erase.mp u.2).1).choose
        have hg_spec : ∀ u : P2_ne, {x : Fin 6 | u.1.1.1 x = x} = (g u).1 := fun u ↦
          (hfix_eq_blk u.1 (Finset.mem_erase.mp u.2).1).choose_spec
        have hg_inj : Function.Injective g := by
          intro u₁ u₂ hEq
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x
          by_cases hx : x ∈ (g u₁).1
          · have h1 : u₁.1.1.1 x = x := by
              change x ∈ {y : Fin 6 | u₁.1.1.1 y = y}; rwa [hg_spec u₁]
            have h2 : u₂.1.1.1 x = x := by
              change x ∈ {y : Fin 6 | u₂.1.1.1 y = y}; rwa [hg_spec u₂, ← hEq]
            exact h1.trans h2.symm
          · let D : Orb := ⟨blockOf x, ⟨(hex_blk x).choose, rfl⟩⟩
            have h1ne : u₁.1.1.1 x ≠ x := fun h ↦ hx ((hg_spec u₁) ▸ h)
            have h2ne : u₂.1.1.1 x ≠ x := fun h ↦ hx (hEq ▸ (hg_spec u₂) ▸ h)
            have h1in : u₁.1.1.1 x ∈ D.1 :=
              (hfix_blk u₁.1 D) ▸ Set.mem_image_of_mem u₁.1.1.1 (hmem_blockOf x)
            have h2in : u₂.1.1.1 x ∈ D.1 :=
              (hfix_blk u₂.1 D) ▸ Set.mem_image_of_mem u₂.1.1.1 (hmem_blockOf x)
            obtain ⟨a, b, hab, hpair⟩ := Set.ncard_eq_two.mp (hC_ncard D)
            have hxD : x ∈ ({a, b} : Set (Fin 6)) := hpair ▸ hmem_blockOf x
            rw [hpair] at h1in h2in
            rcases hxD with rfl | rfl
            · rcases h1in with h1 | h1 <;> rcases h2in with h2 | h2 <;>
                first | contradiction | exact h1.trans h2.symm
            · rcases h1in with h1 | h1 <;> rcases h2in with h2 | h2 <;>
                first | contradiction | exact h1.trans h2.symm
        have hg_bij : Function.Bijective g :=
          (Fintype.bijective_iff_injective_and_card g).mpr
            ⟨hg_inj, by
              rw [Fintype.card_coe, hP2_ne_card, ← Nat.card_eq_fintype_card, hOrb_ncard]⟩
        intro C
        obtain ⟨u, hu⟩ := hg_bij.2 C
        exact ⟨u.1, (Finset.mem_erase.mp u.2).1, hu ▸ hg_spec u⟩
      have hN_le_P2 : Subgroup.normalizer (P2 : Set KA) ≤ P2 := by
        intro n hn
        have hnW : n.1 ∈ W := fun x ↦ by
          let C : Orb := ⟨blockOf x, ⟨(hex_blk x).choose, rfl⟩⟩
          obtain ⟨u, hu1, huC⟩ := huniq_fix C
          have hconj_mem : n * u.1 * n⁻¹ ∈ P2 :=
            (Subgroup.mem_normalizer_iff.mp hn u.1).mp u.2
          let u' : P2 := ⟨n * u.1 * n⁻¹, hconj_mem⟩
          have hu'1 : u' ≠ 1 := fun h ↦ by
            apply hu1; apply Subtype.ext
            have h1 : n * u.1 * n⁻¹ = 1 := congrArg Subtype.val h
            calc u.1 = n⁻¹ * (n * u.1 * n⁻¹) * n := by group
              _ = n⁻¹ * 1 * n := by rw [h1]
              _ = 1 := by group
          obtain ⟨C', hC'⟩ := hfix_eq_blk u' hu'1
          have himg : n.1 '' C.1 = C'.1 := by
            rw [← hC', ← huC]
            ext y; constructor
            · rintro ⟨z, hz, rfl⟩
              change n.1 (u.1.1 (n.1⁻¹ (n.1 z))) = n.1 z
              rw [Perm.inv_def, Equiv.symm_apply_apply, hz]
            · intro hy
              change n.1 (u.1.1 (n.1⁻¹ y)) = y at hy
              refine ⟨n.1⁻¹ y, ?_, by simp [Perm.inv_def]⟩
              apply n.1.injective
              simpa [Perm.inv_def] using hy
          have hnx : n.1 x ∈ C'.1 := himg ▸ Set.mem_image_of_mem n.1 (hmem_blockOf x)
          obtain ⟨m, hm⟩ := C'.2
          have hm' : m • B = C'.1 := hm
          have hC'_eq : C'.1 = blockOf (n.1 x) :=
            hm'.symm.trans (hblockOf_eq (n.1 x) m (hm'.symm ▸ hnx))
          exact hC'_eq.symm.trans himg.symm
        exact ⟨⟨hnW, n.2.2⟩, n.2⟩
      have hd4 : 12 ∣ 4 := hP2_card ▸ h12_norm.trans (Subgroup.card_dvd_of_le hN_le_P2)
      omega
    · have hker2 : Nat.card ψ.ker = 2 := by
        have hmul := Subgroup.card_mul_index ψ.ker
        have hidx : ψ.ker.index = Nat.card ψ.range := by
          rw [Subgroup.index_eq_card]
          exact Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv
        rw [hidx, hrng2, hP2_card] at hmul; omega
      obtain ⟨u0, hu0_ker, hu0_ne1⟩ : ∃ u0 ∈ ψ.ker, u0 ≠ 1 := by
        by_contra hall; push Not at hall
        have hbot : ψ.ker = ⊥ := eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (hall x hx)
        rw [hbot, Subgroup.card_bot] at hker2; omega
      obtain ⟨u1, hu1_nker⟩ : ∃ u1 : P2, u1 ∉ ψ.ker := by
        by_contra hall; push Not at hall
        have htop : ψ.ker = ⊤ := eq_top_iff.mpr fun x _ ↦ hall x
        rw [htop, Subgroup.card_top, hP2_card] at hker2; omega
      have hψu1_ord : orderOf (ψ u1) = 2 := by
        have hsq : ψ u1 ^ 2 = 1 := by
          rw [← map_pow]
          have : u1 ^ 2 = 1 := Subtype.ext (hP2_sq u1.1 u1.2)
          rw [this, map_one]
        have hne1 : ψ u1 ≠ 1 := fun h ↦ hu1_nker (MonoidHom.mem_ker.mpr h)
        have hd := orderOf_dvd_of_pow_eq_one hsq
        have hne : orderOf (ψ u1) ≠ 1 := fun h ↦ hne1 (orderOf_eq_one_iff.mp h)
        have hle := Nat.le_of_dvd (by decide) hd
        have hpos : 0 < orderOf (ψ u1) := orderOf_pos _
        omega
      obtain ⟨m, hm1, hms, _⟩ :=
        cycleType_eq_replicate_of_orderOf_eq_prime Nat.prime_two hψu1_ord
      have hψu1_supp : (ψ u1).support.card = 2 := by
        have hle : (ψ u1).support.card ≤ 3 := by
          have hs := Finset.card_le_univ (ψ u1).support
          rwa [← Nat.card_eq_fintype_card, hOrb_ncard] at hs
        omega
      have hψu1_fix_card : (ψ u1).supportᶜ.card = 1 := by
        rw [Finset.card_compl, ← Nat.card_eq_fintype_card, hOrb_ncard, hψu1_supp]
      obtain ⟨C0, hC0_mem⟩ := Finset.card_pos.mp (by omega : 0 < (ψ u1).supportᶜ.card)
      have hC0_fix : ψ u1 C0 = C0 := Perm.notMem_support.mp (Finset.mem_compl.mp hC0_mem)
      obtain ⟨C1, hC1_mem⟩ := Finset.card_pos.mp (by omega : 0 < (ψ u1).support.card)
      have hC1_ne : ψ u1 C1 ≠ C1 := Perm.mem_support.mp hC1_mem
      let C2 : Orb := ψ u1 C1
      have hC2_eq : ψ u1 C2 = C1 := by
        have hsq : (ψ u1) ^ 2 = 1 := hψu1_ord ▸ pow_orderOf_eq_one _
        simpa [C2, sq] using Equiv.Perm.congr_fun hsq C1
      have hC0_ne_C1 : C0 ≠ C1 := fun h ↦ hC1_ne (h ▸ hC0_fix)
      have hC0_ne_C2 : C0 ≠ C2 := fun h ↦
        hC0_ne_C1 (hC0_fix.symm.trans ((congrArg (ψ u1) h).trans hC2_eq))
      have hdisj12 : _root_.Disjoint C1.1 C2.1 := by
        obtain ⟨m1, hm1⟩ := C1.2; obtain ⟨m2, hm2⟩ := C2.2
        have h1 : m1 • B = C1.1 := hm1; have h2 : m2 • B = C2.1 := hm2
        rw [← h1, ← h2]
        exact hB fun heq ↦ hC1_ne (Subtype.ext (h2.symm.trans (heq.symm.trans h1)))
      have hdisj01 : _root_.Disjoint C0.1 C1.1 := by
        obtain ⟨m0, hm0⟩ := C0.2; obtain ⟨m1, hm1⟩ := C1.2
        have h0 : m0 • B = C0.1 := hm0; have h1 : m1 • B = C1.1 := hm1
        rw [← h0, ← h1]
        exact hB fun heq ↦ hC0_ne_C1 (Subtype.ext (h0.symm.trans (heq.trans h1)))
      have hdisj02 : _root_.Disjoint C0.1 C2.1 := by
        obtain ⟨m0, hm0⟩ := C0.2; obtain ⟨m2, hm2⟩ := C2.2
        have h0 : m0 • B = C0.1 := hm0; have h2 : m2 • B = C2.1 := hm2
        rw [← h0, ← h2]
        exact hB fun heq ↦ hC0_ne_C2 (Subtype.ext (h0.symm.trans (heq.trans h2)))
      let F12 : Finset (Fin 6) := C1.1.toFinset ∪ C2.1.toFinset
      have hF12_card : F12.card = 4 := by
        rw [Finset.card_union_of_disjoint (Set.disjoint_toFinset.mpr hdisj12),
          ← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card',
          hC_ncard C1, hC_ncard C2]
      have hu1_moves_C12 :
          ∀ x, x ∈ C1.1 ∨ x ∈ C2.1 → u1.1.1 x ≠ x := fun x hx hfix ↦ by
        rcases hx with h1 | h2
        · have h2 : u1.1.1 x ∈ C2.1 := Set.mem_image_of_mem u1.1.1 h1
          exact Set.disjoint_left.mp hdisj12 h1 (hfix ▸ h2)
        · have h1 : u1.1.1 x ∈ C1.1 := by
            have := congrArg Subtype.val hC2_eq
            exact this ▸ Set.mem_image_of_mem u1.1.1 h2
          exact Set.disjoint_right.mp hdisj12 h2 (hfix ▸ h1)
      have hu1_fix_C0 : ∀ x ∈ C0.1, u1.1.1 x = x := by
        have hu1_ne1 : u1 ≠ 1 := fun h ↦ hu1_nker (h ▸ ψ.ker.one_mem)
        have hsupp4 := hP2_supp u1 hu1_ne1
        have hF12_sub : F12 ⊆ u1.1.1.support := fun x hx ↦ by
          rw [Perm.mem_support]; apply hu1_moves_C12 x; simpa [F12] using hx
        have hF12_eq : F12 = u1.1.1.support := Finset.eq_of_subset_of_card_le hF12_sub (by omega)
        intro x hxC0
        have hx_nF12 : x ∉ F12 := by
          simp only [F12, Finset.mem_union, Set.mem_toFinset, not_or]
          exact ⟨Set.disjoint_left.mp hdisj01 hxC0, Set.disjoint_left.mp hdisj02 hxC0⟩
        rw [hF12_eq, Perm.notMem_support] at hx_nF12
        exact hx_nF12
      have hu0_fix_blk : ∀ C : Orb, u0.1.1 '' C.1 = C.1 := fun C ↦
        congrArg Subtype.val (Equiv.Perm.congr_fun (MonoidHom.mem_ker.mp hu0_ker) C)
      have hu0_fix_C0 : ∀ x ∈ C0.1, u0.1.1 x = x := by
        have hcomm : u0.1.1 * u1.1.1 = u1.1.1 * u0.1.1 :=
          congrArg Subtype.val (hP2_comm u0.1 u0.2 u1.1 u1.2)
        have hmoves_C1 : ∀ x ∈ C1.1, u0.1.1 x ≠ x := fun x hx hfix ↦ by
          have hfix_all_C1 : ∀ y ∈ C1.1, u0.1.1 y = y := fun y hy ↦ by
            obtain ⟨a, b, hab, hpair⟩ := Set.ncard_eq_two.mp (hC_ncard C1)
            have himg := hu0_fix_blk C1
            rw [hpair] at hx hy himg
            rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
            · rw [hy1, ← hx1]; exact hfix
            · rw [hy2]
              have hb : u0.1.1 b ∈ ({a, b} : Set (Fin 6)) :=
                himg ▸ Set.mem_image_of_mem u0.1.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))
              rcases hb with hba | hbb
              · exfalso; exact hab.symm (u0.1.1.injective (hba.trans (hx1 ▸ hfix).symm))
              · exact hbb
            · rw [hy1]
              have ha : u0.1.1 a ∈ ({a, b} : Set (Fin 6)) :=
                himg ▸ Set.mem_image_of_mem u0.1.1 (Set.mem_insert _ _)
              rcases ha with haa | hab'
              · exact haa
              · exfalso; exact hab (u0.1.1.injective (hab'.trans (hx2 ▸ hfix).symm))
            · rw [hy2, ← hx2]; exact hfix
          have hfix_all_C2 : ∀ z ∈ C2.1, u0.1.1 z = z := fun z hz ↦ by
            obtain ⟨y, hy, rfl⟩ := hz
            have hc := Equiv.Perm.congr_fun hcomm y
            simp only [Perm.mul_apply] at hc
            rw [hc, hfix_all_C1 y hy]
          have hF12_compl : F12 ⊆ u0.1.1.supportᶜ := fun z hz ↦ by
            rw [Finset.mem_compl, Perm.notMem_support]
            rcases Finset.mem_union.mp hz with h1 | h2
            · exact hfix_all_C1 z (Set.mem_toFinset.mp h1)
            · exact hfix_all_C2 z (Set.mem_toFinset.mp h2)
          have h4_le_2 : 4 ≤ u0.1.1.supportᶜ.card :=
            hF12_card ▸ Finset.card_le_card hF12_compl
          have hsupp4 := hP2_supp u0 hu0_ne1
          rw [Finset.card_compl, Fintype.card_fin, hsupp4] at h4_le_2
          omega
        have hmoves_C2 : ∀ z ∈ C2.1, u0.1.1 z ≠ z := fun z hz hfix ↦ by
          obtain ⟨y, hy, rfl⟩ := hz
          have hc := Equiv.Perm.congr_fun hcomm y
          simp only [Perm.mul_apply] at hc
          rw [hfix] at hc
          exact hmoves_C1 y hy (u1.1.1.injective hc.symm)
        have hF12_sub : F12 ⊆ u0.1.1.support := fun z hz ↦ by
          rw [Perm.mem_support]
          rcases Finset.mem_union.mp hz with h1 | h2
          · exact hmoves_C1 z (Set.mem_toFinset.mp h1)
          · exact hmoves_C2 z (Set.mem_toFinset.mp h2)
        have hF12_eq : F12 = u0.1.1.support :=
          Finset.eq_of_subset_of_card_le hF12_sub (by rw [hP2_supp u0 hu0_ne1, hF12_card])
        intro x hxC0
        have hx_nF12 : x ∉ F12 := by
          simp only [F12, Finset.mem_union, Set.mem_toFinset, not_or]
          exact ⟨Set.disjoint_left.mp hdisj01 hxC0, Set.disjoint_left.mp hdisj02 hxC0⟩
        rw [hF12_eq, Perm.notMem_support] at hx_nF12
        exact hx_nF12
      obtain ⟨x0, hx0⟩ : C0.1.Nonempty :=
        (Set.ncard_pos (s := C0.1)).mp (by rw [hC_ncard C0]; decide)
      have hP2_le_stab : P2 ≤ MulAction.stabilizer KA x0 := by
        have hgen : Subgroup.closure ({u0.1, u1.1} : Set KA) = P2 := by
          have hle : Subgroup.closure ({u0.1, u1.1} : Set KA) ≤ P2 :=
            (Subgroup.closure_le P2).mpr (by
              rintro x (rfl | rfl)
              · exact u0.2
              · exact u1.2)
          have h4_le : 4 ≤ Nat.card (Subgroup.closure ({u0.1, u1.1} : Set KA)) := by
            let S4 : Finset KA := {1, u0.1, u1.1, u0.1 * u1.1}
            have h1_u0 : (1 : KA) ≠ u0.1 := fun h ↦ hu0_ne1 (Subtype.ext h.symm)
            have h1_u1 : (1 : KA) ≠ u1.1 :=
              fun h ↦ hu1_nker ((show u1 = 1 from Subtype.ext h.symm) ▸ ψ.ker.one_mem)
            have h1_01 : (1 : KA) ≠ u0.1 * u1.1 := fun h ↦ by
              have hmem : u0 * u1 ∈ ψ.ker := by
                rw [show u0 * u1 = 1 from Subtype.ext h.symm]; exact ψ.ker.one_mem
              exact hu1_nker ((ψ.ker.mul_mem_cancel_left hu0_ker).mp hmem)
            have hu0_u1 : u0.1 ≠ u1.1 := fun h ↦ hu1_nker (Subtype.ext h ▸ hu0_ker)
            have hu0_01 : u0.1 ≠ u0.1 * u1.1 :=
              fun h ↦ h1_u1 (left_eq_mul.mp h).symm
            have hu1_01 : u1.1 ≠ u0.1 * u1.1 :=
              fun h ↦ h1_u0 (right_eq_mul.mp h).symm
            have hS4_card : S4.card = 4 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hu1_01]
              · simp [hu0_u1, hu0_01]
              · simp [h1_u0, h1_u1, h1_01]
            have hsub : ∀ x ∈ S4, x ∈ Subgroup.closure ({u0.1, u1.1} : Set KA) := by
              intro x hx
              simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl
              · exact Subgroup.one_mem _
              · exact Subgroup.subset_closure (Set.mem_insert _ _)
              · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
              · exact Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_insert _ _))
                  (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            have hinj : Function.Injective (fun x : S4 ↦
                (⟨x.1, hsub x.1 x.2⟩ : Subgroup.closure ({u0.1, u1.1} : Set KA))) :=
              fun a b h ↦ Subtype.ext (congrArg
                (fun z : Subgroup.closure ({u0.1, u1.1} : Set KA) ↦ z.1) h)
            calc 4 = Fintype.card S4 := by rw [Fintype.card_coe, hS4_card]
              _ ≤ Fintype.card (Subgroup.closure ({u0.1, u1.1} : Set KA)) :=
                Fintype.card_le_of_injective _ hinj
              _ = Nat.card (Subgroup.closure ({u0.1, u1.1} : Set KA)) :=
                (Nat.card_eq_fintype_card).symm
          exact Subgroup.eq_of_le_of_card_ge hle (by omega)
        rw [← hgen]
        refine (Subgroup.closure_le (MulAction.stabilizer KA x0)).mpr ?_
        rintro x (rfl | rfl)
        · exact hu0_fix_C0 x0 hx0
        · exact hu1_fix_C0 x0 hx0
      have hKA_tr : MulAction.IsPretransitive KA (Fin 6) := by
        have hKprim : MulAction.IsPreprimitive K (Fin 6) := by
          have : MulAction.IsPretransitive K (Fin 6) := hKtr
          have h5K : 5 ∣ Nat.card K := by
            rcases hK_cases with h | h <;> rw [h] <;> decide
          exact isPreprimitive_of_prime_dvd_card_gt_half (p := 5) Nat.prime_five (by decide) h5K
        have hnorm : (KA.subgroupOf K).Normal := by
          constructor; intro n hn g
          refine ⟨K.mul_mem (K.mul_mem g.2 hn.1) (K.inv_mem g.2), ?_⟩
          change g.1 * n.1 * g.1⁻¹ ∈ alternatingGroup (Fin 6)
          rw [mem_alternatingGroup]
          have hnA : Perm.sign n.1 = 1 := mem_alternatingGroup.mp hn.2
          simp [map_mul, hnA]
        have hnt : MulAction.fixedPoints (KA.subgroupOf K) (Fin 6) ≠ _root_.Set.univ := by
          intro hfix
          have h1 : u0.1.1 = 1 := by
            apply Equiv.ext; intro a
            exact (hfix ▸ Set.mem_univ a : a ∈ MulAction.fixedPoints (KA.subgroupOf K) (Fin 6))
              ⟨⟨u0.1.1, u0.1.2.1⟩, u0.1.2⟩
          exact hu0_ne1 (Subtype.ext (Subtype.ext h1))
        have htr := hKprim.isQuasiPreprimitive.isPretransitive_of_normal
          (N := KA.subgroupOf K) hnt
        constructor; intro x y
        obtain ⟨⟨⟨g, _⟩, hgKA⟩, hxy⟩ := htr.exists_smul_eq x y
        exact ⟨⟨g, hgKA⟩, hxy⟩
      have : MulAction.IsPretransitive KA (Fin 6) := hKA_tr
      have hstab10 : Nat.card (MulAction.stabilizer KA x0) = 10 := by
        have hmul := Subgroup.card_mul_index (MulAction.stabilizer KA x0)
        have hidx : (MulAction.stabilizer KA x0).index = 6 := by
          rw [Subgroup.index_eq_card,
            ← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer KA x0),
            MulAction.orbit_eq_univ, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]
        rw [hidx, hKA_60] at hmul; omega
      have h4_10 : 4 ∣ 10 := by
        have hd := Subgroup.card_dvd_of_le hP2_le_stab
        rwa [hP2_card, hstab10] at hd
      omega
  · obtain ⟨m, hm⟩ := h3HA
    have hm_dvd8 : m ∣ 8 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp (hm ▸ hHA_dvd24)
    have hm_le : m ≤ 8 := Nat.le_of_dvd (by decide) hm_dvd8
    have hm_pos : 0 < m := by have : 0 < Nat.card HA := Nat.card_pos; omega
    have hm_ne8 : m ≠ 8 := fun h ↦ hHA24 (by omega)
    have hne3 : m ≠ 3 := fun h ↦ by rw [h] at hm_dvd8; omega
    have hne5 : m ≠ 5 := fun h ↦ by rw [h] at hm_dvd8; omega
    have hne6 : m ≠ 6 := fun h ↦ by rw [h] at hm_dvd8; omega
    have hne7 : m ≠ 7 := fun h ↦ by rw [h] at hm_dvd8; omega
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 4 := by omega
    rcases hm_cases with rfl | rfl | rfl <;> rw [hm] <;> decide

/-- **Degree 6 case of Liebeck–Praeger–Saxl**: for `A_6 ≤ G ≤ S_6`, `G = H K`,
`A_6 ≰ K`, and `H` solvable, either `HasHomogeneousSubfactorPair 6 H K`, or both
`H, K` are transitive with `|H ⊓ G ⊓ A_6| ∣ 36` and `K ⊓ A_6 ≃* A_5`. -/
theorem lps_alternating_deg_six {G H K : Subgroup (Perm (Fin 6))}
    (hAG : alternatingGroup (Fin 6) ≤ G) (hHG : H ≤ G) (hKG : K ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    (hnoK : ¬ alternatingGroup (Fin 6) ≤ K) (hSolv : Group.IsSolvable H) :
    HasHomogeneousSubfactorPair 6 H K ∨
      (MulAction.IsPretransitive H (Fin 6) ∧ MulAction.IsPretransitive K (Fin 6) ∧
        Nat.card ↥(H ⊓ G ⊓ alternatingGroup (Fin 6)) ∣ 36 ∧
        Nonempty (↥(K ⊓ alternatingGroup (Fin 6)) ≃* alternatingGroup (Fin 5))) := by
  classical
  by_cases hKstab_ex : ∃ S : Finset (Fin 6),
      (S.card = 1 ∨ S.card = 2 ∨ S.card = 4 ∨ S.card = 5) ∧
      (∀ σ ∈ K, ∀ x : Fin 6, x ∈ S ↔ σ x ∈ S)
  · left
    obtain ⟨S, hScard, hKstab⟩ := hKstab_ex
    rcases hScard with h1 | h2 | h4 | h5
    · have hSc : Sᶜ.card = 5 := by rw [Finset.card_compl, Fintype.card_fin, h1]
      have hScc : (Sᶜ)ᶜ.card ≤ 2 := by simp only [compl_compl]; omega
      exact hasHomogeneousSubfactorPair_of_card_compl_le_two_right (by decide) hAG hFact
        (by omega) (by omega) hScc (fun σ hσ x ↦ by simp [hKstab σ hσ x])
    · have hSc : Sᶜ.card = 4 := by rw [Finset.card_compl, Fintype.card_fin, h2]
      have hScc : (Sᶜ)ᶜ.card ≤ 2 := by simp only [compl_compl]; omega
      exact hasHomogeneousSubfactorPair_of_card_compl_le_two_right (by decide) hAG hFact
        (by omega) (by omega) hScc (fun σ hσ x ↦ by simp [hKstab σ hσ x])
    · exact hasHomogeneousSubfactorPair_of_card_compl_le_two_right (by decide) hAG hFact
        (by omega) (by omega) (by rw [Finset.card_compl, Fintype.card_fin, h4]) hKstab
    · exact hasHomogeneousSubfactorPair_of_card_compl_le_two_right (by decide) hAG hFact
        (by omega) (by omega) (by rw [Finset.card_compl, Fintype.card_fin, h5]; decide) hKstab
  by_cases hHstab_ex : ∃ S : Finset (Fin 6),
      (S.card = 1 ∨ S.card = 2 ∨ S.card = 4 ∨ S.card = 5) ∧
      (∀ σ ∈ H, ∀ x : Fin 6, x ∈ S ↔ σ x ∈ S)
  · left
    obtain ⟨S, hScard, hHstab⟩ := hHstab_ex
    rcases hScard with h1 | h2 | h4 | h5
    · have hSc : Sᶜ.card = 5 := by rw [Finset.card_compl, Fintype.card_fin, h1]
      have hScc : (Sᶜ)ᶜ.card ≤ 2 := by simp only [compl_compl]; omega
      exact hasHomogeneousSubfactorPair_of_card_compl_le_two_left (by decide) hAG hFact
        (by omega) (by omega) hScc (fun σ hσ x ↦ by simp [hHstab σ hσ x])
    · have hSc : Sᶜ.card = 4 := by rw [Finset.card_compl, Fintype.card_fin, h2]
      have hScc : (Sᶜ)ᶜ.card ≤ 2 := by simp only [compl_compl]; omega
      exact hasHomogeneousSubfactorPair_of_card_compl_le_two_left (by decide) hAG hFact
        (by omega) (by omega) hScc (fun σ hσ x ↦ by simp [hHstab σ hσ x])
    · exact hasHomogeneousSubfactorPair_of_card_compl_le_two_left (by decide) hAG hFact
        (by omega) (by omega) (by rw [Finset.card_compl, Fintype.card_fin, h4]) hHstab
    · exact hasHomogeneousSubfactorPair_of_card_compl_le_two_left (by decide) hAG hFact
        (by omega) (by omega) (by rw [Finset.card_compl, Fintype.card_fin, h5]; decide) hHstab
  have hno_Kstab : ∀ S : Finset (Fin 6),
      (S.card = 1 ∨ S.card = 2 ∨ S.card = 4 ∨ S.card = 5) →
      ¬ ∀ σ ∈ K, ∀ x : Fin 6, x ∈ S ↔ σ x ∈ S :=
    fun S hS hst ↦ hKstab_ex ⟨S, hS, hst⟩
  have hno_Hstab : ∀ S : Finset (Fin 6),
      (S.card = 1 ∨ S.card = 2 ∨ S.card = 4 ∨ S.card = 5) →
      ¬ ∀ σ ∈ H, ∀ x : Fin 6, x ∈ S ↔ σ x ∈ S :=
    fun S hS hst ↦ hHstab_ex ⟨S, hS, hst⟩
  have h5_or : 5 ∣ Nat.card H ∨ 5 ∣ Nat.card K := by
    have h360 := half_factorial_dvd_mul_card_of_factorization (by decide) hAG hHG hKG hFact
    have h6 : (6 : ℕ).factorial / 2 = 360 := by decide
    rw [h6] at h360
    exact (Nat.Prime.dvd_mul Nat.prime_five).mp ((by decide : 5 ∣ 360).trans h360)
  have h5K : 5 ∣ Nat.card K := by
    rcases h5_or with h5H | h5K
    · exfalso
      obtain ⟨Δ, hΔstab, _, _, hcases⟩ :=
        solvable_orbit_of_prime_gt_half hSolv Nat.prime_five (by decide) (by decide) h5H
      rcases hcases with ⟨hΔ5, _⟩ | ⟨m, hm2, _, hm6, _⟩
      · exact hno_Hstab Δ (Or.inr (Or.inr (Or.inr hΔ5))) hΔstab
      · by_cases hm3 : 3 ≤ m
        · have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm3; omega
        · have : m = 2 := by omega
          subst this; omega
    · exact h5K
  obtain ⟨hKtr, hKA_60, hKA_iso⟩ := deg_six_K_structure hnoK h5K hno_Kstab
  by_cases hHtr : MulAction.IsPretransitive H (Fin 6)
  · right
    have : MulAction.IsPretransitive H (Fin 6) := hHtr
    have hH_imprim : ¬ MulAction.IsPreprimitive H (Fin 6) := fun hprim ↦ by
      obtain ⟨q, m, hq, hm1, _, _, h6eq, _⟩ :=
        exists_affine_action_of_isPreprimitive_of_isSolvable (by decide) hSolv
      rw [Fintype.card_fin] at h6eq
      have hq_dvd : q ∣ 6 := h6eq.symm ▸ dvd_pow_self q (by omega)
      have hq_le : q ≤ 6 := Nat.le_of_dvd (by decide) hq_dvd
      have h2le := hq.two_le
      rcases (show q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 by omega) with
        rfl | rfl | rfl | rfl | rfl
      · have hle2 : m ≤ 2 := by
          by_contra h; push Not at h
          have : (2 : ℕ) ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) h; omega
        rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl <;> omega
      · have hle1 : m ≤ 1 := by
          by_contra h; push Not at h
          have : (3 : ℕ) ^ 2 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) h; omega
        have : m = 1 := by omega
        subst this; omega
      · exact absurd hq (by decide)
      · omega
      · exact absurd hq (by decide)
    obtain ⟨B, hB, hnt⟩ :
        ∃ B : Set (Fin 6), MulAction.IsBlock H B ∧ ¬ MulAction.IsTrivialBlock B := by
      by_contra hall; push Not at hall
      exact hH_imprim ⟨fun hB ↦ hall _ hB⟩
    have hBne : B.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hnt (Or.inl (hempty ▸ Set.subsingleton_empty))
    have hmul6 : B.ncard * (MulAction.orbit H B).ncard = 6 := by
      have h := hB.ncard_block_mul_ncard_orbit_eq hBne
      rwa [Nat.card_fin] at h
    have hgt1 : 1 < B.ncard := by
      by_contra hle
      have h1 : B.ncard = 1 := by have := (Set.ncard_pos (s := B)).mpr hBne; omega
      obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp h1
      exact hnt (Or.inl Set.subsingleton_singleton)
    have hlt6 : B.ncard < 6 := by
      by_contra hge
      have h6 : B.ncard = 6 := by
        have hle := Set.ncard_le_ncard (Set.subset_univ B)
        rw [Set.ncard_univ, Nat.card_fin] at hle; omega
      have huniv : B = _root_.Set.univ :=
        Set.eq_of_subset_of_ncard_le (Set.subset_univ B)
          (by rw [Set.ncard_univ, Nat.card_fin]; omega)
      exact hnt (Or.inr huniv)
    have hB_cases : B.ncard = 2 ∨ B.ncard = 3 := by
      rcases (show B.ncard = 2 ∨ B.ncard = 3 ∨ B.ncard = 4 ∨ B.ncard = 5 by omega) with
        h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · rw [h] at hmul6; omega
      · rw [h] at hmul6; omega
    rcases hB_cases with hB2 | hB3
    · exact ⟨hHtr, hKtr,
        deg_six_transitive_H_block_two hAG hHG hKG hFact hHtr hKtr hKA_60 hKA_iso hB hB2, hKA_iso⟩
    · refine ⟨hHtr, hKtr, ?_, hKA_iso⟩
      have hOrb2 : (MulAction.orbit H B).ncard = 2 := by rw [hB3] at hmul6; omega
      have hex_blk : ∀ x : Fin 6, ∃ h : H, x ∈ h • B := fun x ↦ by
        obtain ⟨b₀, hb₀⟩ := hBne
        obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq H b₀ x
        exact ⟨h, Set.smul_mem_smul_set hb₀⟩
      let blockOf : Fin 6 → Set (Fin 6) := fun x ↦ (hex_blk x).choose • B
      have hmem_blockOf : ∀ x : Fin 6, x ∈ blockOf x := fun x ↦ (hex_blk x).choose_spec
      have hblockOf_eq : ∀ (x : Fin 6) (h : H), x ∈ h • B → h • B = blockOf x :=
        fun x h hx ↦ by
          by_contra hne; exact Set.disjoint_left.mp (hB hne) hx (hmem_blockOf x)
      have hblockOf_smul : ∀ (h : H) (x : Fin 6), blockOf (h • x) = h.1 '' blockOf x := by
        intro h x
        have hx : h • x ∈ (h * (hex_blk x).choose) • B := by
          rw [mul_smul]; exact Set.smul_mem_smul_set (hmem_blockOf x)
        rw [← hblockOf_eq (h • x) (h * (hex_blk x).choose) hx, mul_smul]; rfl
      let W : Subgroup (Perm (Fin 6)) :=
        { carrier := {g : Perm (Fin 6) | ∀ x : Fin 6, blockOf (g x) = g '' blockOf x}
          one_mem' := fun x ↦ by simp
          mul_mem' := fun {g₁ g₂} h₁ h₂ x ↦ by
            change blockOf (g₁ (g₂ x)) = (g₁ * g₂) '' blockOf x
            rw [h₁ (g₂ x), h₂ x, ← Set.image_comp]; rfl
          inv_mem' := fun {g} hg x ↦ by
            have h1 := hg (g⁻¹ x)
            rw [Perm.inv_def, Equiv.apply_symm_apply] at h1
            rw [h1, ← Set.image_comp]
            ext y; simp [Perm.inv_def] }
      have hH_le_W : H ≤ W := fun g hg x ↦ hblockOf_smul ⟨g, hg⟩ x
      have hB_W_orb : ∀ g ∈ W, g '' B ∈ MulAction.orbit H B := fun g hg ↦ by
        obtain ⟨b₀, hb₀⟩ := hBne
        have hB_eq : B = blockOf b₀ := by
          simpa using hblockOf_eq b₀ 1 (by simpa using hb₀)
        have h1 : g '' B = blockOf (g b₀) := by rw [hB_eq, ← hg b₀]
        rw [h1]; exact ⟨(hex_blk (g b₀)).choose, rfl⟩
      have hW_dvd72 : Nat.card W ∣ 72 := by
        have : MulAction.IsPretransitive W (Fin 6) := by
          constructor; intro x y
          obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq H x y
          exact ⟨⟨g.1, hH_le_W g.2⟩, rfl⟩
        have horb_eq : MulAction.orbit W B = MulAction.orbit H B := by
          ext C; constructor
          · rintro ⟨g, rfl⟩; exact hB_W_orb g.1 g.2
          · rintro ⟨m, rfl⟩; exact ⟨⟨m.1, hH_le_W m.2⟩, rfl⟩
        have hd := card_dvd_wreath_of_nonempty (H := W) hBne
        rw [hB3, horb_eq, hOrb2] at hd
        exact hd
      have hW_nle_A : ¬ W ≤ alternatingGroup (Fin 6) := by
        obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ B, ∃ b ∈ B, a ≠ b := by
          obtain ⟨a, ha⟩ := hBne
          have hne : (B \ {a}).Nonempty := (Set.ncard_pos).mp (by
            rw [Set.ncard_sdiff_singleton_of_mem ha]; omega)
          obtain ⟨b, hb, hba⟩ := hne
          exact ⟨a, ha, b, hb, Ne.symm hba⟩
        have hswapW : swap a b ∈ W := fun x ↦ by
          have hswap_B : (swap a b : Perm (Fin 6)) '' B = B := by
            ext y; constructor
            · rintro ⟨z, hz, rfl⟩
              by_cases hza : z = a
              · rwa [hza, swap_apply_left]
              · by_cases hzb : z = b
                · rwa [hzb, swap_apply_right]
                · rwa [swap_apply_of_ne_of_ne hza hzb]
            · intro hy
              refine ⟨swap a b y, ?_, swap_apply_self a b y⟩
              by_cases hya : y = a
              · rwa [hya, swap_apply_left]
              · by_cases hyb : y = b
                · rwa [hyb, swap_apply_right]
                · rwa [swap_apply_of_ne_of_ne hya hyb]
          by_cases hxB : x ∈ B
          · have hBx : blockOf x = B := by
              simpa using (hblockOf_eq x 1 (by simpa using hxB)).symm
            have hsxB : swap a b x ∈ B := hswap_B ▸ Set.mem_image_of_mem _ hxB
            have hBsx : blockOf (swap a b x) = B := by
              simpa using (hblockOf_eq (swap a b x) 1 (by simpa using hsxB)).symm
            rw [hBsx, hBx, hswap_B]
          · have hxa : x ≠ a := fun h ↦ hxB (h ▸ ha)
            have hxb : x ≠ b := fun h ↦ hxB (h ▸ hb)
            rw [swap_apply_of_ne_of_ne hxa hxb]
            have hdisj : _root_.Disjoint (blockOf x) B := by
              by_contra hnd; rw [Set.not_disjoint_iff] at hnd
              obtain ⟨z, hz1, hz2⟩ := hnd
              have h1 := hblockOf_eq z (hex_blk x).choose hz1
              have h2 : B = blockOf z := by
                simpa using hblockOf_eq z 1 (by simpa using hz2)
              exact hxB (h2.symm ▸ h1 ▸ hmem_blockOf x)
            ext y; constructor
            · intro hy
              have hyB : y ∉ B := fun h ↦ Set.disjoint_left.mp hdisj hy h
              refine ⟨y, hy, swap_apply_of_ne_of_ne ?_ ?_⟩
              · exact fun h ↦ hyB (h ▸ ha)
              · exact fun h ↦ hyB (h ▸ hb)
            · rintro ⟨z, hz, rfl⟩
              have hzB : z ∉ B := fun h ↦ Set.disjoint_left.mp hdisj hz h
              have hza : z ≠ a := fun h ↦ hzB (h ▸ ha)
              have hzb : z ≠ b := fun h ↦ hzB (h ▸ hb)
              rwa [swap_apply_of_ne_of_ne hza hzb]
        intro hle
        have hsign := mem_alternatingGroup.mp (hle hswapW)
        rw [Perm.sign_swap hab] at hsign
        exact absurd hsign (by decide)
      have hWA_dvd36 : Nat.card ↥(W ⊓ alternatingGroup (Fin 6)) ∣ 36 := by
        rcases card_inf_alternating_eq_or_two_mul W with ⟨hle, _⟩ | ⟨_, h2⟩
        · exact (hW_nle_A hle).elim
        · rw [← h2] at hW_dvd72
          exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hW_dvd72
      have hle : H ⊓ G ⊓ alternatingGroup (Fin 6) ≤ W ⊓ alternatingGroup (Fin 6) :=
        inf_le_inf_right _ (inf_le_left.trans hH_le_W)
      exact (Subgroup.card_dvd_of_le hle).trans hWA_dvd36
  · left
    exact deg_six_intransitive_H hAG hHG hKG hFact hKA_60 hHtr hno_Hstab

end DegreeSixCaseHelpers

end Equiv.Perm
