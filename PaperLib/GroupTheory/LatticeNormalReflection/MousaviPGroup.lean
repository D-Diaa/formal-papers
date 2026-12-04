module

public import PaperLib.GroupTheory.LatticeNormalReflection.MousaviTwoConverse

import PaperLib.GroupTheory.LatticeNormalReflection.BrandlPGroup
import PaperLib.GroupTheory.LatticeNormalReflection.MousaviCentralQuotient
import PaperLib.GroupTheory.LatticeNormalReflection.MousaviDedekind
import TauCeti.GroupTheory.PGroup

/-!
# Mousavi's Theorem for Finite $p$-Groups

This module completes Mousavi's classification (1999) of finite $p$-groups $G$ with
$\gamma(G) = \mathrm{nonNormalConjClassCount}(G) = 2$ (Theorem 2.2, types (6)–(9) of
`arXiv:1801.09133`), and re-exports the converse $\gamma = 2$ evaluations from
`PaperLib.GroupTheory.LatticeNormalReflection.MousaviTwoConverse`:

1. `DihedralGroup 4` ($D_8$, order $8$);
2. `QuaternionGroup 4` ($Q_{16}$, order $16$);
3. `SplitMetacyclicGroup (2 ^ n) 4 u hu` with $n \ge 2$ and
   $u = 1 + 2^{n-1} \in (\mathbb{Z}/2^n\mathbb{Z})^{\times}$ (giving
   $\mathbb{Z}_4 \rtimes_{-1} \mathbb{Z}_4$ at $n = 2$ and
   $\mathbb{Z}_{2^n} \rtimes_{1 + 2^{n-1}} \mathbb{Z}_4$ for $n \ge 3$).

## Proof outline

Let $G$ be a finite $p$-group with $\gamma(G) = 2$. We argue by strong induction on $|G|$,
picking a central element $z \in Z(G)$ of order $p$ and setting $Z := \langle z \rangle$:

1. **Case A ($Z \not\le H$ for some non-normal subgroup $H \le G$)**:
   Handled by `PaperLib.GroupTheory.LatticeNormalReflection.MousaviCentralQuotient`:
   $\gamma(G / Z) \le 1$, and both $Z \not\le G'$ (where $|G'| = p$) and $Z \le G'$ (where
   $\gamma(G / Z) = 0$ is impossible and $\gamma(G / Z) = 1$ yields a cyclic maximal subgroup)
   produce one of Mousavi's $2$-group families.
2. **Case B ($Z \le H$ for every non-normal subgroup $H \le G$)**:
   By `Group.nonNormalConjClassCount_eq_of_ker_le_nonNormal`, $\gamma(G / Z) = 2$. Applying the
   induction hypothesis to $G / Z$ forces $p = 2$:
   - $G / Z \simeq* D_8$ lifts to $G \simeq* Q_{16}$ (when $c^4 = z$) or
     $G \simeq* \mathbb{Z}_4 \rtimes_{-1} \mathbb{Z}_4$ (when $c^4 = 1$);
   - $G / Z \simeq* Q_{16}$ and $G / Z \simeq* M(2^k, 4, 1 + 2^{k-1})$ ($k \ge 2$) both yield
     contradictions.

## Main declarations

- `Group.mousavi_of_isPGroup`: complete classification of finite $p$-groups with $\gamma(G) = 2$.

## Source correspondence

- Mousavi (1999), *On finite groups with few non-normal subgroups*, Comm. Algebra 27 (1999),
  3143–3151, Theorem A.
- `arXiv:1801.09133`, Theorem 2.2, types (6)–(9).
-/

@[expose] public section

open scoped Pointwise commutatorElement

namespace Group

section CentralCovers

universe u

variable {G : Type u} [Group G]

private lemma commute_of_mem_center_aux {x : G} (hx : x ∈ Subgroup.center G) (g : G) :
    Commute g x :=
  Subgroup.mem_center_iff.mp hx g

/-- In `DihedralGroup 4`, no power of `r 1` equals `sr 0`. -/
private lemma dihedral_r_zpow_ne_sr_zero (k : ℤ) :
    (DihedralGroup.r (1 : ZMod 4)) ^ k ≠ DihedralGroup.sr 0 := by
  have hrk : ∃ i : ZMod 4, (DihedralGroup.r (1 : ZMod 4)) ^ k = DihedralGroup.r i := by
    let f : Multiplicative (ZMod 4) →* DihedralGroup 4 :=
      { toFun := fun x ↦ DihedralGroup.r (Multiplicative.toAdd x)
        map_one' := by rw [toAdd_one, DihedralGroup.one_def]
        map_mul' := fun x y ↦ by rw [toAdd_mul, DihedralGroup.r_mul_r] }
    have hf1 : f (Multiplicative.ofAdd 1) = DihedralGroup.r 1 := rfl
    exact ⟨Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ZMod 4)) ^ k),
      by rw [← hf1, ← map_zpow]; rfl⟩
  obtain ⟨i, hi⟩ := hrk
  rw [hi]
  intro h; nomatch h

/-- Extract a central involution generator from a central subgroup of cardinality $2$. -/
private lemma exists_generator_of_central_card_two [Finite G] {Z : Subgroup G}
    (hZc : Z ≤ Subgroup.center G) (hZ_card : Nat.card Z = 2) :
    ∃ z : G, z ∈ Z ∧ orderOf z = 2 ∧ z ^ 2 = 1 ∧ z ≠ 1 ∧
      z ∈ Subgroup.center G ∧ Z = Subgroup.zpowers z := by
  have hZ_cyc : IsCyclic Z := isCyclic_of_prime_card hZ_card
  obtain ⟨z_sub, hz_ord_sub⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Z)
  let z : G := z_sub
  have hz_mem_Z : z ∈ Z := z_sub.2
  have hz_ord : orderOf z = 2 := by rw [Subgroup.orderOf_coe, hz_ord_sub, hZ_card]
  exact ⟨z, hz_mem_Z, hz_ord, hz_ord ▸ pow_orderOf_eq_one z,
    fun h1 ↦ by rw [h1, orderOf_one] at hz_ord; omega, hZc hz_mem_Z,
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz_mem_Z)
      (by rw [Nat.card_zpowers, hz_ord, hZ_card])).symm⟩

/-- **Central cover of `DihedralGroup 4`**: if `Z ≤ center G` has cardinality $2$ and lies in every
non-normal subgroup of `G`, and `G ⧸ Z ≃* DihedralGroup 4`, then `G` is isomorphic to either
`QuaternionGroup 4` or `SplitMetacyclicGroup 4 4 (-1) _`. -/
private lemma mousavi_of_quotient_dihedralGroup_four [Finite G]
    {Z : Subgroup G} [Z.Normal] (hZc : Z ≤ Subgroup.center G) (hZ_card : Nat.card Z = 2)
    (hZ_mem_nn : ∀ H : Subgroup G, ¬ H.Normal → Z ≤ H)
    (e : G ⧸ Z ≃* DihedralGroup 4) :
    Nonempty (G ≃* QuaternionGroup 4) ∨
      Nonempty (G ≃* SplitMetacyclicGroup (2 ^ 2) 4 (-1 : (ZMod (2 ^ 2))ˣ) (by decide)) := by
  obtain ⟨z, hz_mem_Z, hz_ord, hz_sq, hz_ne1, hz_cent, hZ_eq⟩ :=
    exists_generator_of_central_card_two hZc hZ_card
  have hG_card : Nat.card G = 16 := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
    rw [Nat.card_congr e.toEquiv, DihedralGroup.nat_card, hZ_card] at h1
    exact h1
  let π : G →* DihedralGroup 4 := (e : G ⧸ Z →* DihedralGroup 4).comp (QuotientGroup.mk' Z)
  have hπ_surj : Function.Surjective π := e.surjective.comp (QuotientGroup.mk'_surjective Z)
  have hπ_ker : π.ker = Z := by
    ext g
    change e (QuotientGroup.mk g) = 1 ↔ g ∈ Z
    rw [map_eq_one_iff e e.injective, QuotientGroup.eq_one_iff]
  obtain ⟨c, hc_π⟩ := hπ_surj (DihedralGroup.r 1)
  obtain ⟨b, hb_π⟩ := hπ_surj (DihedralGroup.sr 0)
  have hsr_lift : ∀ (g : G) (j : ZMod 4), π g = DihedralGroup.sr j →
      ¬ (Subgroup.zpowers g).Normal ∧ g ^ 2 = z ∧ orderOf g = 4 := by
    intro g j hgj
    have hsr_nn : ¬ (Subgroup.zpowers (DihedralGroup.sr j)).Normal := by
      intro hN
      have hconj : DihedralGroup.r 1 * DihedralGroup.sr j * (DihedralGroup.r 1)⁻¹ ∈
          Subgroup.zpowers (DihedralGroup.sr j) :=
        hN.conj_mem _ (Subgroup.mem_zpowers _) (DihedralGroup.r 1)
      have hcalc : DihedralGroup.r (1 : ZMod 4) * DihedralGroup.sr j * (DihedralGroup.r 1)⁻¹ =
          DihedralGroup.sr (j - 2) := by
        rw [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]; congr 1; ring
      rw [hcalc, TauCeti.mem_zpowers_dihedralSr_iff] at hconj
      rcases hconj with h1 | h2
      · rw [DihedralGroup.one_def] at h1; nomatch h1
      · have h3 := DihedralGroup.sr.inj h2
        have h20 : (2 : ZMod 4) = 0 := by linear_combination -h3
        exact absurd h20 (by decide)
    have hg_nn : ¬ (Subgroup.zpowers g).Normal := fun hN ↦ hsr_nn <| by
      have h1 := hN.map π hπ_surj
      rwa [MonoidHom.map_zpowers, hgj] at h1
    have hzg : z ∈ Subgroup.zpowers g := hZ_mem_nn _ hg_nn hz_mem_Z
    have hg2_ker : g ^ 2 ∈ Z := by
      rw [← hπ_ker, MonoidHom.mem_ker, map_pow, hgj, sq, DihedralGroup.sr_mul_sr, sub_self,
        DihedralGroup.one_def]
    have hg2_ne1 : g ^ 2 ≠ 1 := fun hg2_1 ↦ by
      have hg_ne1 : g ≠ 1 := fun h1 ↦ by
        rw [h1, map_one, DihedralGroup.one_def] at hgj; nomatch hgj
      have hg_ord2 : orderOf g = 2 := orderOf_eq_prime hg2_1 hg_ne1
      have hg_eq_z : g = z :=
        (eq_of_mem_zpowers_ord_two hg_ord2 hzg hz_ne1).symm
      have hπz : π z = 1 := MonoidHom.mem_ker.mp (hπ_ker.symm ▸ hz_mem_Z)
      rw [hg_eq_z, hπz, DihedralGroup.one_def] at hgj; nomatch hgj
    have hg2_eq_z : g ^ 2 = z := eq_of_mem_zpowers_ord_two hz_ord (hZ_eq ▸ hg2_ker) hg2_ne1
    have hg_ord4 : orderOf g = 4 :=
      orderOf_eq_four_of_sq_orderOf_two (hg2_eq_z ▸ hz_ord)
    exact ⟨hg_nn, hg2_eq_z, hg_ord4⟩
  obtain ⟨_, hb_sq, hb_ord4⟩ := hsr_lift b 0 hb_π
  have hbc_π : π (b * c) = DihedralGroup.sr 1 := by
    rw [map_mul, hb_π, hc_π, DihedralGroup.sr_mul_r, zero_add]
  obtain ⟨_, hbc_sq, _⟩ := hsr_lift (b * c) 1 hbc_π
  have hb_conj_c : b * c * b⁻¹ = c⁻¹ := by
    have hb_eq_zb : b = z * b⁻¹ := by
      calc b = b ^ 2 * b⁻¹ := by rw [sq]; group
        _ = z * b⁻¹ := by rw [hb_sq]
    have h1 : z = z * (b * c * b⁻¹ * c) := by
      calc z = (b * c) ^ 2 := hbc_sq.symm
        _ = b * c * b * c := by rw [sq]; group
        _ = b * c * (z * b⁻¹) * c := by nth_rw 2 [hb_eq_zb]
        _ = (b * c * z) * b⁻¹ * c := by group
        _ = (z * (b * c)) * b⁻¹ * c := by rw [(commute_of_mem_center_aux hz_cent (b * c)).eq]
        _ = z * (b * c * b⁻¹ * c) := by group
    have h2 : b * c * b⁻¹ * c = 1 := mul_left_cancel (h1.symm.trans (mul_one z).symm)
    exact eq_inv_of_mul_eq_one_left h2
  have hr1_ord : orderOf (DihedralGroup.r (1 : ZMod 4)) = 4 := by
    rw [DihedralGroup.orderOf_r_one]
  have hc4_Z : c ^ 4 ∈ Z := by
    rw [← hπ_ker, MonoidHom.mem_ker, map_pow, hc_π]
    decide
  by_cases hc4_1 : c ^ 4 = 1
  · right
    have h4_dvd_c : 4 ∣ orderOf c := by
      have h1 := orderOf_map_dvd π c
      rwa [hc_π, hr1_ord] at h1
    have hc_ord4 : orderOf c = 4 := Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hc4_1) h4_dvd_c
    have hconj_u : b * c * b⁻¹ = c ^ (ZMod.cast ((-1 : (ZMod 4)ˣ) : ZMod 4) : ℤ) := by
      have hcast : (ZMod.cast ((-1 : (ZMod 4)ˣ) : ZMod 4) : ℤ) = 3 := by decide
      rw [hcast, hb_conj_c]
      exact (eq_inv_of_mul_eq_one_left (by
        calc c ^ (3 : ℤ) * c = c ^ (3 : ℕ) * c := by rw [zpow_ofNat]
          _ = c ^ 4 := by rw [← pow_succ]
          _ = 1 := hc4_1)).symm
    have hdisj : Subgroup.zpowers c ⊓ Subgroup.zpowers b = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hxc, hxb⟩
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hxb
      have hπ_in_r : π (b ^ j) ∈ Subgroup.zpowers (DihedralGroup.r 1) := by
        obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hxc
        exact Subgroup.mem_zpowers_iff.mpr ⟨i, by rw [← hc_π, ← map_zpow, hi]⟩
      rw [map_zpow, hb_π] at hπ_in_r
      have hsr0_sq : (DihedralGroup.sr (0 : ZMod 4)) ^ 2 = 1 := by
        rw [sq, DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.one_def]
      have hj_even : (2 : ℤ) ∣ j := by
        by_contra hodd
        have hj_eq : j = 2 * (j / 2) + 1 := by omega
        rw [hj_eq, zpow_add, zpow_mul, zpow_ofNat, hsr0_sq, one_zpow, one_mul, zpow_one] at hπ_in_r
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hπ_in_r
        exact dihedral_r_zpow_ne_sr_zero k hk
      obtain ⟨t, rfl⟩ := hj_even
      have hbj_Z : b ^ (2 * t) ∈ Z := by
        rw [zpow_mul, zpow_ofNat, hb_sq, hZ_eq]
        exact Subgroup.zpow_mem_zpowers z t
      have hmap_c_card : Nat.card ((Subgroup.zpowers c).map π) = 4 := by
        rw [MonoidHom.map_zpowers, hc_π, Nat.card_zpowers, hr1_ord]
      have hker_sub_bot : (π.comp (Subgroup.zpowers c).subtype).ker = ⊥ := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup
          (π.comp (Subgroup.zpowers c).subtype).ker
        have hrange : (π.comp (Subgroup.zpowers c).subtype).range = (Subgroup.zpowers c).map π := by
          ext y
          simp only [MonoidHom.mem_range, MonoidHom.coe_comp, Subgroup.coe_subtype,
            Function.comp_apply, Subtype.exists, Subgroup.mem_map]
          exact ⟨fun ⟨a, ha, hay⟩ ↦ ⟨a, ha, hay⟩, fun ⟨a, ha, hay⟩ ↦ ⟨a, ha, hay⟩⟩
        rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv, hrange, hmap_c_card,
          Nat.card_zpowers, hc_ord4] at h1
        exact (Subgroup.eq_bot_iff_card _).mpr (by omega)
      have hmem_ker : (⟨b ^ (2 * t), hxc⟩ : Subgroup.zpowers c) ∈
          (π.comp (Subgroup.zpowers c).subtype).ker := by
        rw [MonoidHom.mem_ker]
        change π (b ^ (2 * t)) = 1
        exact MonoidHom.mem_ker.mp (hπ_ker.symm ▸ hbj_Z)
      rw [hker_sub_bot, Subgroup.mem_bot] at hmem_ker
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val hmem_ker)
    exact ⟨(SplitMetacyclicGroup.mulEquivOfOrder (by decide : 2 ^ 2 ≠ 0) (by decide : 4 ≠ 0)
      (by decide) hc_ord4 hb_ord4 hconj_u hdisj hG_card).symm⟩
  · left
    have hc4_z : c ^ 4 = z := eq_of_mem_zpowers_ord_two hz_ord (hZ_eq ▸ hc4_Z) hc4_1
    have hc_ord8 : orderOf c = 2 * 4 := by
      have hc8 : c ^ 8 = 1 := by rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, hc4_z, hz_sq]
      have hdvd8 : orderOf c ∣ 8 := orderOf_dvd_of_pow_eq_one hc8
      have h4_dvd : 4 ∣ orderOf c := by
        have h1 := orderOf_map_dvd π c
        rwa [hc_π, hr1_ord] at h1
      obtain ⟨r, _, hr_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (show orderOf c ∣ 2 ^ 3 from hdvd8)
      have hr_ge2 : 2 ≤ r := (Nat.pow_dvd_pow_iff_le_right (by decide)).mp
        (hr_eq ▸ show 2 ^ 2 ∣ orderOf c from h4_dvd)
      by_cases hr2 : r = 2
      · exfalso
        have hc_ord4 : orderOf c = 4 := by rw [hr_eq, hr2]; decide
        exact hc4_1 (hc_ord4 ▸ pow_orderOf_eq_one c)
      · rw [hr_eq, show r = 3 by omega]; rfl
    have hb_not_c : b ∉ Subgroup.zpowers c := fun hbc ↦ by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hbc
      have h1 := hb_π
      rw [map_zpow, hc_π] at h1
      exact dihedral_r_zpow_ne_sr_zero k h1
    have hgen : Subgroup.closure ({c, b} : Set G) = ⊤ := by
      let K := Subgroup.closure ({c, b} : Set G)
      have hcK : Subgroup.zpowers c ≤ K :=
        Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
      have hlt : Subgroup.zpowers c < K := lt_of_le_of_ne hcK fun heq ↦
        hb_not_c (heq ▸ Subgroup.subset_closure (by simp))
      have hgt8 : 8 < Nat.card K := by
        simpa [Nat.card_zpowers, hc_ord8] using card_lt_of_lt hlt
      obtain ⟨r, _, hr_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (show Nat.card K ∣ 2 ^ 4 by simpa [hG_card] using Subgroup.card_subgroup_dvd_card K)
      have hr4 : r = 4 := by
        have : 2 ^ 3 < 2 ^ r := hr_eq ▸ hgt8
        have : 3 < r := (Nat.pow_lt_pow_iff_right (by decide)).mp this
        omega
      exact Subgroup.eq_top_of_card_eq K (by rw [hr_eq, hr4, hG_card]; decide)
    exact ⟨(QuaternionGroup.liftMulEquiv hc_ord8 (hb_sq.trans hc4_z.symm) hb_conj_c
      hb_not_c hgen).symm⟩

/-- **No central cover of `QuaternionGroup 4`**: if `Z ≤ center G` has cardinality $2$ and lies in
every non-normal subgroup of `G`, then `G ⧸ Z` cannot be isomorphic to `QuaternionGroup 4`. -/
private lemma not_quotient_quaternionGroup_four [Finite G]
    {Z : Subgroup G} [Z.Normal] (hZc : Z ≤ Subgroup.center G) (hZ_card : Nat.card Z = 2)
    (hZ_mem_nn : ∀ H : Subgroup G, ¬ H.Normal → Z ≤ H)
    (e : G ⧸ Z ≃* QuaternionGroup 4) : False := by
  obtain ⟨z, hz_mem_Z, hz_ord, hz_sq, hz_ne1, hz_cent, hZ_eq⟩ :=
    exists_generator_of_central_card_two hZc hZ_card
  let π : G →* QuaternionGroup 4 := (e : G ⧸ Z →* QuaternionGroup 4).comp (QuotientGroup.mk' Z)
  have hπ_surj : Function.Surjective π := e.surjective.comp (QuotientGroup.mk'_surjective Z)
  have hπ_ker : π.ker = Z := by
    ext g
    change e (QuotientGroup.mk g) = 1 ↔ g ∈ Z
    rw [map_eq_one_iff e e.injective, QuotientGroup.eq_one_iff]
  obtain ⟨u, hu_π⟩ := hπ_surj (QuaternionGroup.a 1)
  obtain ⟨v, hv_π⟩ := hπ_surj (QuaternionGroup.xa 0)
  have hxa0_nn : ¬ (Subgroup.zpowers (QuaternionGroup.xa (0 : ZMod (2 * 4)))).Normal := by
    intro hN
    have hconj := hN.conj_mem _ (Subgroup.mem_zpowers _) (QuaternionGroup.a 1)
    have hcalc : QuaternionGroup.a (1 : ZMod (2 * 4)) * QuaternionGroup.xa 0 *
        (QuaternionGroup.a 1)⁻¹ = QuaternionGroup.xa 6 := by decide
    rw [hcalc] at hconj
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hconj
    have hxa0_4 : (QuaternionGroup.xa (0 : ZMod (2 * 4))) ^ 4 = 1 := by decide
    have hmod : (Int.toNat (j % 4) : ℤ) = j % 4 :=
      Int.toNat_of_nonneg (Int.emod_nonneg j (by decide))
    have hj' : (QuaternionGroup.xa (0 : ZMod (2 * 4))) ^ (Int.toNat (j % 4)) =
        QuaternionGroup.xa 6 := by
      rw [← zpow_natCast, hmod]
      calc (QuaternionGroup.xa (0 : ZMod (2 * 4))) ^ (j % 4)
          = (QuaternionGroup.xa 0) ^ (((4 : ℕ) : ℤ) * (j / 4) + j % 4) := by
              rw [zpow_add, zpow_mul, zpow_natCast, hxa0_4, one_zpow, one_mul]
        _ = (QuaternionGroup.xa 0) ^ j := by norm_num; rw [Int.mul_ediv_add_emod]
        _ = QuaternionGroup.xa 6 := hj
    have hlt4 : Int.toNat (j % 4) < 4 := by omega
    interval_cases Int.toNat (j % 4) <;> revert hj' <;> decide
  have hv_nn : ¬ (Subgroup.zpowers v).Normal := fun hN ↦ hxa0_nn <| by
    have h1 := hN.map π hπ_surj
    rwa [MonoidHom.map_zpowers, hv_π] at h1
  have hzv : z ∈ Subgroup.zpowers v := hZ_mem_nn _ hv_nn hz_mem_Z
  have hxa0_sq : (QuaternionGroup.xa (0 : ZMod (2 * 4))) ^ 2 = QuaternionGroup.a 4 := by decide
  have hv4_Z : v ^ 4 ∈ Z := by
    rw [← hπ_ker, MonoidHom.mem_ker, map_pow, hv_π]
    decide
  have hv4_ne1 : v ^ 4 ≠ 1 := fun hv4_1 ↦ by
    have hv2_ne1 : v ^ 2 ≠ 1 := fun hv2_1 ↦ by
      have h1 := congrArg π hv2_1
      rw [map_pow, hv_π, hxa0_sq, map_one] at h1
      exact absurd h1 (by decide)
    have hv_ord4 : orderOf v = 4 := by
      have hdvd4 : orderOf v ∣ 4 := orderOf_dvd_of_pow_eq_one hv4_1
      obtain ⟨r, _, hr_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (show orderOf v ∣ 2 ^ 2 from hdvd4)
      by_cases hr2 : r = 2
      · rw [hr_eq, hr2]; decide
      · exfalso
        have hr_le1 : r ≤ 1 := by omega
        have hdvd2 : orderOf v ∣ 2 := hr_eq ▸ (pow_one 2 ▸ Nat.pow_dvd_pow 2 hr_le1)
        exact hv2_ne1 (orderOf_dvd_iff_pow_eq_one.mp hdvd2)
    have hv2_eq_z : v ^ 2 = z := sq_eq_of_mem_zpowers_ord_four hv_ord4 hz_ord hzv
    have hπz : π z = 1 := MonoidHom.mem_ker.mp (hπ_ker.symm ▸ hz_mem_Z)
    have h1 := congrArg π hv2_eq_z
    rw [map_pow, hv_π, hxa0_sq, hπz] at h1
    exact absurd h1 (by decide)
  have hv4_eq_z : v ^ 4 = z := eq_of_mem_zpowers_ord_two hz_ord (hZ_eq ▸ hv4_Z) hv4_ne1
  have hv2_u4_Z : (u ^ 4)⁻¹ * v ^ 2 ∈ Z := by
    rw [← hπ_ker, MonoidHom.mem_ker, map_mul, map_inv, map_pow, map_pow, hu_π, hv_π]
    decide
  obtain ⟨ez, hez⟩ : ∃ ez : ℕ, v ^ 2 = u ^ 4 * z ^ ez := by
    by_cases h1 : (u ^ 4)⁻¹ * v ^ 2 = 1
    · exact ⟨0, by rw [pow_zero, mul_one, eq_of_inv_mul_eq_one h1]⟩
    · refine ⟨1, ?_⟩
      have h2 := eq_of_mem_zpowers_ord_two hz_ord (hZ_eq ▸ hv2_u4_Z) h1
      rw [pow_one, ← h2]; group
  have hu8_eq_z : u ^ 8 = z := by
    have hcz : Commute (u ^ 4) (z ^ ez) :=
      ((commute_of_mem_center_aux hz_cent u).pow_left 4).pow_right ez
    calc u ^ 8 = (u ^ 4) ^ 2 * (z ^ 2) ^ ez := by
            rw [hz_sq, one_pow, mul_one, ← pow_mul]
      _ = (u ^ 4) ^ 2 * (z ^ ez) ^ 2 := by rw [← pow_mul z 2 ez, mul_comm 2 ez, pow_mul]
      _ = (u ^ 4 * z ^ ez) ^ 2 := (hcz.mul_pow 2).symm
      _ = (v ^ 2) ^ 2 := by rw [← hez]
      _ = z := by rw [← pow_mul, hv4_eq_z]
  have hconj_vu_Z : u * (v * u * v⁻¹) ∈ Z := by
    rw [← hπ_ker, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, hu_π, hv_π]
    decide
  obtain ⟨eu, heu⟩ : ∃ eu : ℕ, v * u * v⁻¹ = u⁻¹ * z ^ eu := by
    by_cases h1 : u * (v * u * v⁻¹) = 1
    · exact ⟨0, by rw [pow_zero, mul_one, eq_inv_of_mul_eq_one_right h1]⟩
    · refine ⟨1, ?_⟩
      have h2 := eq_of_mem_zpowers_ord_two hz_ord (hZ_eq ▸ hconj_vu_Z) h1
      rw [pow_one, ← h2]; group
  have hvu4 : v * u ^ 4 * v⁻¹ = u ^ 4 * z := by
    have h1 : v * u ^ 4 * v⁻¹ = (v * u * v⁻¹) ^ 4 := by
      simpa only [MulAut.conj_apply] using map_pow (MulAut.conj v) u 4
    have hcz : Commute u⁻¹ (z ^ eu) :=
      (commute_of_mem_center_aux hz_cent u).inv_left.pow_right eu
    have hz4 : (z ^ eu) ^ 4 = 1 := by
      rw [← pow_mul, show eu * 4 = 2 * (2 * eu) by omega, pow_mul, hz_sq, one_pow]
    have hu4_inv : (u⁻¹) ^ 4 = u ^ 4 * z := by
      rw [inv_pow]
      exact inv_eq_of_mul_eq_one_right (by
        calc u ^ 4 * (u ^ 4 * z) = u ^ 8 * z := by rw [← mul_assoc, ← pow_add]
          _ = z * z := by rw [hu8_eq_z]
          _ = 1 := by rw [← sq, hz_sq])
    rw [h1, heu, hcz.mul_pow, hz4, mul_one, hu4_inv]
  have hv_comm_u4 : v * u ^ 4 * v⁻¹ = u ^ 4 := by
    have hcomm : Commute v (u ^ 4) := by
      have hu4_eq : u ^ 4 = v ^ 2 * (z ^ ez)⁻¹ := eq_mul_inv_of_mul_eq hez.symm
      rw [hu4_eq]
      exact ((Commute.refl v).pow_right 2).mul_right
        ((commute_of_mem_center_aux hz_cent v).pow_right ez).inv_right
    rw [hcomm.eq, mul_inv_cancel_right]
  have hz_eq1 : z = 1 := mul_left_cancel
    ((hv_comm_u4.symm.trans hvu4).symm.trans (mul_one (u ^ 4)).symm)
  exact hz_ne1 hz_eq1

/-- If `x` has order $8$ and `c` has order $2$ with `c ∈ ⟨x⟩`, then `x ^ 4 = c`. -/
private lemma pow_four_eq_of_mem_zpowers_ord_eight [Finite G] {x c : G}
    (hx_ord : orderOf x = 8) (hc_ord : orderOf c = 2) (hc_mem : c ∈ Subgroup.zpowers x) :
    x ^ 4 = c := by
  have hx4_ord : orderOf (x ^ 4) = 2 := by rw [orderOf_pow' x (by decide), hx_ord]; decide
  have hle1 : Subgroup.zpowers (x ^ 4) ≤ Subgroup.zpowers x :=
    Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers x) 4)
  have hle2 : Subgroup.zpowers c ≤ Subgroup.zpowers x := Subgroup.zpowers_le.mpr hc_mem
  have heq_sub : (Subgroup.zpowers (x ^ 4)).subgroupOf (Subgroup.zpowers x) =
      (Subgroup.zpowers c).subgroupOf (Subgroup.zpowers x) := by
    rw [IsCyclic.subgroup_eq_iff_card_eq,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle1).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle2).toEquiv,
      Nat.card_zpowers, Nat.card_zpowers, hx4_ord, hc_ord]
  have hmap := congrArg (Subgroup.map (Subgroup.zpowers x).subtype) heq_sub
  rw [Subgroup.map_subgroupOf_eq_of_le hle1, Subgroup.map_subgroupOf_eq_of_le hle2] at hmap
  exact eq_of_mem_zpowers_ord_two hc_ord (hmap ▸ Subgroup.mem_zpowers _)
    (fun h1 ↦ by rw [h1, orderOf_one] at hx4_ord; omega)

/-- If `x ^ 4` has order $2$, then `orderOf x = 8`. -/
private lemma orderOf_eq_eight_of_pow_four_orderOf_two {x : G}
    (h : orderOf (x ^ 4) = 2) : orderOf x = 8 := by
  have hx8 : x ^ 2 ^ 3 = 1 := by
    rw [show (2 ^ 3 : ℕ) = 4 * 2 by decide, pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp (by rw [h])
  obtain ⟨r, hr3, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hx8)
  have hreq : r = 3 := by
    by_contra hne
    have h4 : x ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp
      (hr ▸ show 2 ^ r ∣ 2 ^ 2 from Nat.pow_dvd_pow 2 (by omega))
    rw [h4, orderOf_one] at h; omega
  rw [hr, hreq]; decide

/-- **No central cover of `SplitMetacyclicGroup (2 ^ k) 4 u hu` ($k \ge 2$)**: if `Z ≤ center G`
has cardinality $2$ and lies in every non-normal subgroup of `G`, then `G ⧸ Z` cannot be
isomorphic to `SplitMetacyclicGroup (2 ^ k) 4 u hu` with $k \ge 2$ and $u = 1 + 2^{k-1}$. -/
private lemma not_quotient_splitMetacyclic_two_pow_four [Finite G]
    {Z : Subgroup G} [Z.Normal] (hZc : Z ≤ Subgroup.center G) (hZ_card : Nat.card Z = 2)
    (hZ_mem_nn : ∀ H : Subgroup G, ¬ H.Normal → Z ≤ H)
    {k : ℕ} (hk : 2 ≤ k) {u : (ZMod (2 ^ k))ˣ}
    (hu_val : (u : ZMod (2 ^ k)) = 1 + (2 : ZMod (2 ^ k)) ^ (k - 1)) (hu : u ^ 4 = 1)
    (e : G ⧸ Z ≃* SplitMetacyclicGroup (2 ^ k) 4 u hu) : False := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  obtain ⟨z, hz_mem_Z, hz_ord, hz_sq, hz_ne1, hz_cent, hZ_eq⟩ :=
    exists_generator_of_central_card_two hZc hZ_card
  let M := SplitMetacyclicGroup (2 ^ k) 4 u hu
  let π : G →* M := (e : G ⧸ Z →* M).comp (QuotientGroup.mk' Z)
  have hπ_surj : Function.Surjective π := e.surjective.comp (QuotientGroup.mk'_surjective Z)
  have hπ_ker : π.ker = Z := by
    ext g
    change e (QuotientGroup.mk g) = 1 ↔ g ∈ Z
    rw [map_eq_one_iff e e.injective, QuotientGroup.eq_one_iff]
  have hπz : π z = 1 := MonoidHom.mem_ker.mp (hπ_ker.symm ▸ hz_mem_Z)
  let a₀ : M := SplitMetacyclicGroup.a (2 ^ k) 4 u hu
  let s₀ : M := SplitMetacyclicGroup.s (2 ^ k) 4 u hu
  obtain ⟨a, ha_π⟩ := hπ_surj a₀
  obtain ⟨b, hb_π⟩ := hπ_surj s₀
  have hlift_pow4_eq_z : ∀ g : G, ¬ (Subgroup.zpowers (π g)).Normal →
      (π g) ^ 2 ≠ 1 → (π g) ^ 4 = 1 → g ^ 4 = z := by
    intro g hπg_nn hπg_sq hπg_4
    have hg_nn : ¬ (Subgroup.zpowers g).Normal := fun hN ↦ hπg_nn <| by
      have h1 := hN.map π hπ_surj
      rwa [MonoidHom.map_zpowers] at h1
    have hzg : z ∈ Subgroup.zpowers g := hZ_mem_nn _ hg_nn hz_mem_Z
    have hg4_Z : g ^ 4 ∈ Z := by
      rw [← hπ_ker, MonoidHom.mem_ker, map_pow, hπg_4]
    have hg4_ne1 : g ^ 4 ≠ 1 := fun hg4_1 ↦ by
      have hg2_ne1 : g ^ 2 ≠ 1 := fun hg2_1 ↦ hπg_sq (by rw [← map_pow, hg2_1, map_one])
      have hg_ord4 : orderOf g = 4 := by
        have hdvd4 := orderOf_dvd_of_pow_eq_one hg4_1
        obtain ⟨r, _, hr_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
          (show orderOf g ∣ 2 ^ 2 from hdvd4)
        by_cases hr2 : r = 2
        · rw [hr_eq, hr2]; decide
        · exfalso
          have hr_le1 : r ≤ 1 := by omega
          exact hg2_ne1 (orderOf_dvd_iff_pow_eq_one.mp
            (hr_eq ▸ (pow_one 2 ▸ Nat.pow_dvd_pow 2 hr_le1)))
      have hg2_eq_z : g ^ 2 = z := sq_eq_of_mem_zpowers_ord_four hg_ord4 hz_ord hzg
      have h1 := congrArg π hg2_eq_z
      rw [map_pow, hπz] at h1
      exact hπg_sq h1
    exact eq_of_mem_zpowers_ord_two hz_ord (hZ_eq ▸ hg4_Z) hg4_ne1
  have h2km1_ne0 : ((2 : ZMod (2 ^ k)) ^ (k - 1)) ≠ 0 := by
    intro h0
    have hdvd : 2 ^ k ∣ 2 ^ (k - 1) :=
      (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact h0)
    have hle := (Nat.pow_dvd_pow_iff_le_right (by decide)).mp hdvd
    omega
  have hs₀_nn : ¬ (Subgroup.zpowers s₀).Normal := by
    intro hN
    have hmem : ⁅s₀, a₀⁆ ∈ Subgroup.zpowers s₀ := by
      have h1 : ⁅s₀, a₀⁆ = s₀ * (a₀ * s₀⁻¹ * a₀⁻¹) := by rw [commutatorElement_def]; group
      have h2 : a₀ * s₀⁻¹ * a₀⁻¹ ∈ Subgroup.zpowers s₀ :=
        hN.conj_mem s₀⁻¹ (inv_mem (Subgroup.mem_zpowers s₀)) a₀
      exact h1 ▸ mul_mem (Subgroup.mem_zpowers s₀) h2
    have hcomm_sa : ⁅s₀, a₀⁆ =
        SemidirectProduct.inl (Multiplicative.ofAdd ((2 : ZMod (2 ^ k)) ^ (k - 1))) := by
      dsimp only [s₀, a₀]
      rw [SplitMetacyclicGroup.a_def, SplitMetacyclicGroup.commutatorElement_s_inl, hu_val]
      congr 2; ring
    rw [hcomm_sa] at hmem
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hl := congrArg (fun x : M ↦ x.left) hj
    have hs_zpow_left : (s₀ ^ j).left = 1 := by
      dsimp only [s₀]; rw [SplitMetacyclicGroup.s_def, ← SemidirectProduct.inr.map_zpow,
        SemidirectProduct.left_inr]
    rw [hs_zpow_left, SemidirectProduct.left_inl] at hl
    exact h2km1_ne0 (congrArg Multiplicative.toAdd hl.symm)
  have hs₀_sq_ne1 : s₀ ^ 2 ≠ 1 := by
    intro h1
    have hr := congrArg (fun x : M ↦ Multiplicative.toAdd x.right) h1
    dsimp only [s₀] at hr
    rw [SplitMetacyclicGroup.s_def, ← SemidirectProduct.inr.map_pow,
      SemidirectProduct.right_inr, SemidirectProduct.one_right] at hr
    exact absurd hr (by decide)
  have hs₀_4 : s₀ ^ 4 = 1 := by
    dsimp only [s₀]
    rw [SplitMetacyclicGroup.s_def, ← SemidirectProduct.inr.map_pow]
    have h1 : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 4 = 1 := by decide
    rw [h1, map_one]
  have hb4_eq_z : b ^ 4 = z := hlift_pow4_eq_z b (hb_π ▸ hs₀_nn) (hb_π ▸ hs₀_sq_ne1) (hb_π ▸ hs₀_4)
  have hconj_sa₀ : s₀ * a₀ * s₀⁻¹ = a₀ ^ (1 + 2 ^ (k - 1)) := by
    dsimp only [s₀, a₀]
    rw [SplitMetacyclicGroup.a_def, SplitMetacyclicGroup.conj_s_inl, ← map_pow]
    congr 1
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, toAdd_pow, hu_val, mul_one, nsmul_eq_mul]
    push_cast; ring
  have hconj_ba_Z : (a ^ (1 + 2 ^ (k - 1)))⁻¹ * (b * a * b⁻¹) ∈ Z := by
    rw [← hπ_ker, MonoidHom.mem_ker, map_mul, map_inv, map_pow, map_mul, map_mul, map_inv,
      ha_π, hb_π, hconj_sa₀, inv_mul_cancel]
  obtain ⟨eb, heb⟩ : ∃ eb : ℕ, b * a * b⁻¹ = a ^ (1 + 2 ^ (k - 1)) * z ^ eb := by
    by_cases h1 : (a ^ (1 + 2 ^ (k - 1)))⁻¹ * (b * a * b⁻¹) = 1
    · exact ⟨0, by rw [pow_zero, mul_one, eq_of_inv_mul_eq_one h1]⟩
    · refine ⟨1, ?_⟩
      have h2 := eq_of_mem_zpowers_ord_two hz_ord (hZ_eq ▸ hconj_ba_Z) h1
      rw [pow_one, ← h2]; group
  have ha₀_ord : orderOf a₀ = 2 ^ k := by
    dsimp only [a₀]
    rw [SplitMetacyclicGroup.a_def, orderOf_injective SemidirectProduct.inl
      SemidirectProduct.inl_injective]
    change addOrderOf (1 : ZMod (2 ^ k)) = 2 ^ k
    exact ZMod.addOrderOf_one (2 ^ k)
  have ha₀_2k : a₀ ^ (2 ^ k) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (by rw [ha₀_ord])
  have ha_2k_Z : a ^ (2 ^ k) ∈ Z := by
    rw [← hπ_ker, MonoidHom.mem_ker, map_pow, ha_π, ha₀_2k]
  have ha₀_half_ne1 : a₀ ^ (2 ^ (k - 1)) ≠ 1 := fun h1 ↦ by
    have hdvd := ha₀_ord ▸ orderOf_dvd_of_pow_eq_one h1
    have hle := (Nat.pow_dvd_pow_iff_le_right (by decide)).mp hdvd
    omega
  by_cases ha_2k_1 : a ^ (2 ^ k) = 1
  · -- Branch 1: `a ^ (2 ^ k) = 1`.
    have ha_ord : orderOf a = 2 ^ k := Nat.dvd_antisymm
      (orderOf_dvd_of_pow_eq_one ha_2k_1)
      (by have h := orderOf_map_dvd π a; rwa [ha_π, ha₀_ord] at h)
    let w : G := a ^ (2 ^ (k - 1))
    have hw_sq : w ^ 2 = 1 := by
      dsimp only [w]
      rw [← pow_mul, ← pow_succ, show k - 1 + 1 = k by omega, ha_2k_1]
    have hw_π_ne1 : π w ≠ 1 := by
      dsimp only [w]; rw [map_pow, ha_π]; exact ha₀_half_ne1
    have hw_ne1 : w ≠ 1 := fun h1 ↦ hw_π_ne1 (by rw [h1, map_one])
    have hw_ord : orderOf w = 2 := orderOf_eq_prime hw_sq hw_ne1
    have hz_not_a : z ∉ Subgroup.zpowers a := fun hza ↦ by
      have hw_in_z : w ∈ Subgroup.zpowers z :=
        pow_pred_mem_zpowers_of_mem Nat.prime_two (by omega) ha_ord hz_ord hza
      have hw_eq_z : w = z := eq_of_mem_zpowers_ord_two hz_ord hw_in_z hw_ne1
      exact hw_π_ne1 (by rw [hw_eq_z, hπz])
    have ha_norm : (Subgroup.zpowers a).Normal := by
      by_contra hnn
      exact hz_not_a (hZ_mem_nn _ hnn hz_mem_Z)
    have hbab_eq : b * a * b⁻¹ = a ^ (1 + 2 ^ (k - 1)) := by
      have hbab_in : b * a * b⁻¹ ∈ Subgroup.zpowers a :=
        ha_norm.conj_mem a (Subgroup.mem_zpowers a) b
      have hzeb_in : z ^ eb ∈ Subgroup.zpowers a := by
        have h1 : z ^ eb = (a ^ (1 + 2 ^ (k - 1)))⁻¹ * (b * a * b⁻¹) := by rw [heb]; group
        exact h1 ▸ mul_mem (inv_mem (pow_mem (Subgroup.mem_zpowers a) _)) hbab_in
      by_cases hzeb_1 : z ^ eb = 1
      · rw [heb, hzeb_1, mul_one]
      · exfalso
        have hzeb_z : z ^ eb = z :=
          eq_of_mem_zpowers_ord_two hz_ord (Subgroup.pow_mem _ (Subgroup.mem_zpowers z) eb) hzeb_1
        exact hz_not_a (hzeb_z ▸ hzeb_in)
    have hb2_comm_a : Commute a (b ^ 2) := by
      have h1 : b ^ 2 * a * (b ^ 2)⁻¹ = a := by
        have hstep : ∀ m : ℕ, b * a ^ m * b⁻¹ = (a ^ (1 + 2 ^ (k - 1))) ^ m := fun m ↦ by
          rw [← hbab_eq]
          simpa only [MulAut.conj_apply] using map_pow (MulAut.conj b) a m
        have hexp : (1 + 2 ^ (k - 1)) * (1 + 2 ^ (k - 1)) =
            1 + 2 ^ k * (1 + 2 ^ (k - 2)) := by
          have hpow1 : 2 * 2 ^ (k - 1) = 2 ^ k := by
            rw [← pow_succ', show k - 1 + 1 = k by omega]
          have hpow2 : 2 ^ (k - 1) * 2 ^ (k - 1) = 2 ^ k * 2 ^ (k - 2) := by
            rw [← pow_add, ← pow_add, show (k - 1) + (k - 1) = k + (k - 2) by omega]
          calc (1 + 2 ^ (k - 1)) * (1 + 2 ^ (k - 1))
              = 1 + 2 * 2 ^ (k - 1) + 2 ^ (k - 1) * 2 ^ (k - 1) := by ring
            _ = 1 + 2 ^ k + 2 ^ k * 2 ^ (k - 2) := by rw [hpow1, hpow2]
            _ = 1 + 2 ^ k * (1 + 2 ^ (k - 2)) := by ring
        calc b ^ 2 * a * (b ^ 2)⁻¹
            = b * (b * a * b⁻¹) * b⁻¹ := by rw [sq]; group
          _ = b * a ^ (1 + 2 ^ (k - 1)) * b⁻¹ := by rw [hbab_eq]
          _ = a ^ ((1 + 2 ^ (k - 1)) * (1 + 2 ^ (k - 1))) := by
                rw [hstep, ← pow_mul, mul_comm]
          _ = a * (a ^ (2 ^ k)) ^ (1 + 2 ^ (k - 2)) := by
                rw [hexp, pow_add, pow_one, pow_mul]
          _ = a := by rw [ha_2k_1, one_pow, mul_one]
      exact (mul_inv_eq_iff_eq_mul.mp h1).symm
    rcases eq_or_lt_of_le hk with hk2 | hk3
    · -- Subbranch 1a: `k = 2`.
      subst hk2
      let h : G := a * b ^ 2
      have hh_sq : h ^ 2 = w * z := by
        dsimp only [h, w]
        rw [hb2_comm_a.mul_pow, ← pow_mul b 2 2, hb4_eq_z]; rfl
      have hwz_sq : (w * z) ^ 2 = 1 := by
        rw [(commute_of_mem_center_aux hz_cent w).mul_pow, hw_sq, hz_sq, one_mul]
      have hwz_ne1 : w * z ≠ 1 := fun h1 ↦ by
        have hp := congrArg π h1
        rw [map_mul, hπz, mul_one, map_one] at hp
        exact hw_π_ne1 hp
      have hh_ord4 : orderOf h = 4 :=
        orderOf_eq_four_of_sq_orderOf_two (hh_sq ▸ orderOf_eq_prime hwz_sq hwz_ne1)
      have hz_not_h : z ∉ Subgroup.zpowers h := fun hzh ↦ by
        have heq := hh_sq.symm.trans (sq_eq_of_mem_zpowers_ord_four hh_ord4 hz_ord hzh)
        exact hw_ne1 (mul_right_cancel (heq.trans (one_mul z).symm))
      have hh_norm : (Subgroup.zpowers h).Normal := by
        by_contra hnn
        exact hz_not_h (hZ_mem_nn _ hnn hz_mem_Z)
      have hconj_h : b * h * b⁻¹ = w * h := by
        dsimp only [h, w]
        calc b * (a * b ^ 2) * b⁻¹
            = (b * a * b⁻¹) * b ^ 2 := by rw [sq]; group
          _ = a ^ (1 + 2 ^ (2 - 1)) * b ^ 2 := by rw [hbab_eq]
          _ = a ^ (2 ^ (2 - 1)) * (a * b ^ 2) := by
                rw [add_comm 1 (2 ^ (2 - 1)), pow_add, pow_one a, mul_assoc]
      have hw_in_h : w ∈ Subgroup.zpowers h := by
        have h1 : (b * h * b⁻¹) * h⁻¹ = w := by rw [hconj_h]; group
        exact h1 ▸ mul_mem (hh_norm.conj_mem h (Subgroup.mem_zpowers h) b)
          (inv_mem (Subgroup.mem_zpowers h))
      have heq := hh_sq.symm.trans (sq_eq_of_mem_zpowers_ord_four hh_ord4 hw_ord hw_in_h)
      exact hz_ne1 (mul_left_cancel (heq.trans (mul_one w).symm))
    · -- Subbranch 1b: `3 ≤ k`.
      let r₀ : G := a ^ (2 ^ (k - 3))
      let h : G := r₀ * b
      have hr₀_pow4 : r₀ ^ 4 = w := by
        dsimp only [r₀, w]
        rw [← pow_mul, show 2 ^ (k - 3) * 4 = 2 ^ (k - 3 + 2) by rw [pow_add]; ring,
          show k - 3 + 2 = k - 1 by omega]
      have hh_pow4 : h ^ 4 = w * z := by
        rcases eq_or_lt_of_le (show 3 ≤ k by omega) with hk_eq3 | hk_ge4
        · subst hk_eq3
          have hr₀_a : r₀ = a := by dsimp only [r₀]; simp
          have hh_sq : h ^ 2 = a ^ 6 * b ^ 2 := by
            dsimp only [h]; rw [hr₀_a]
            calc (a * b) ^ 2 = a * (b * a * b⁻¹) * b ^ 2 := by rw [sq, sq]; group
              _ = a * a ^ (1 + 2 ^ (3 - 1)) * b ^ 2 := by rw [hbab_eq]
              _ = a ^ 6 * b ^ 2 := by
                    rw [show 1 + 2 ^ (3 - 1) = 5 by rfl, ← pow_succ', show 5 + 1 = 6 by rfl]
          have hcomm_a6 : Commute (a ^ 6) (b ^ 2) := hb2_comm_a.pow_left 6
          have ha12 : a ^ 12 = w := by
            dsimp only [w]
            calc a ^ 12 = a ^ 4 * a ^ (2 ^ 3) := by norm_num [← pow_add]
              _ = a ^ (2 ^ (3 - 1)) := by rw [ha_2k_1, mul_one]; rfl
          calc h ^ 4 = (h ^ 2) ^ 2 := by rw [← pow_mul]
            _ = (a ^ 6) ^ 2 * (b ^ 2) ^ 2 := by rw [hh_sq, hcomm_a6.mul_pow]
            _ = a ^ 12 * b ^ 4 := by rw [← pow_mul, ← pow_mul]
            _ = w * z := by rw [ha12, hb4_eq_z]
        · have hb_comm_r₀ : Commute r₀ b := by
            have hconj : b * r₀ * b⁻¹ = r₀ := by
              dsimp only [r₀]
              have h1 : b * a ^ (2 ^ (k - 3)) * b⁻¹ = (b * a * b⁻¹) ^ (2 ^ (k - 3)) := by
                simpa only [MulAut.conj_apply] using
                  map_pow (MulAut.conj b) a (2 ^ (k - 3))
              have hexp : (1 + 2 ^ (k - 1)) * 2 ^ (k - 3) =
                  2 ^ (k - 3) + 2 ^ k * 2 ^ (k - 4) := by
                rw [add_mul, one_mul, ← pow_add, ← pow_add,
                  show (k - 1) + (k - 3) = k + (k - 4) by omega]
              rw [h1, hbab_eq, ← pow_mul, hexp, pow_add, pow_mul, ha_2k_1, one_pow, mul_one]
            exact (mul_inv_eq_iff_eq_mul.mp hconj).symm
          dsimp only [h]
          rw [hb_comm_r₀.mul_pow, hr₀_pow4, hb4_eq_z]
      have hwz_sq : (w * z) ^ 2 = 1 := by
        rw [(commute_of_mem_center_aux hz_cent w).mul_pow, hw_sq, hz_sq, one_mul]
      have hwz_ne1 : w * z ≠ 1 := fun h1 ↦ by
        have hp := congrArg π h1
        rw [map_mul, hπz, mul_one, map_one] at hp
        exact hw_π_ne1 hp
      have hh_ord8 : orderOf h = 8 :=
        orderOf_eq_eight_of_pow_four_orderOf_two (hh_pow4 ▸ orderOf_eq_prime hwz_sq hwz_ne1)
      have hz_not_h : z ∉ Subgroup.zpowers h := fun hzh ↦ by
        have heq := hh_pow4.symm.trans (pow_four_eq_of_mem_zpowers_ord_eight hh_ord8 hz_ord hzh)
        exact hw_ne1 (mul_right_cancel (heq.trans (one_mul z).symm))
      have hh_norm : (Subgroup.zpowers h).Normal := by
        by_contra hnn
        exact hz_not_h (hZ_mem_nn _ hnn hz_mem_Z)
      have haba_eq : a * b * a⁻¹ = w * b := by
        have hba_comm : ⁅b, a⁆ = w := by
          rw [commutatorElement_def, hbab_eq, add_comm 1, pow_add, pow_one, mul_inv_cancel_right]
        have hw_inv : w⁻¹ = w := inv_eq_of_mul_eq_one_right (by simpa [sq] using hw_sq)
        calc a * b * a⁻¹ = ⁅a, b⁆ * b := by rw [commutatorElement_def]; group
          _ = ⁅b, a⁆⁻¹ * b := by rw [commutatorElement_inv]
          _ = w * b := by rw [hba_comm, hw_inv]
      have ha_comm_r₀ : Commute a r₀ := (Commute.refl a).pow_right _
      have ha_comm_w : Commute a w := (Commute.refl a).pow_right _
      have hconj_ah : a * h * a⁻¹ = w * h := by
        dsimp only [h]
        calc a * (r₀ * b) * a⁻¹
            = (a * r₀) * b * a⁻¹ := by group
          _ = (r₀ * a) * b * a⁻¹ := by rw [ha_comm_r₀.eq]
          _ = r₀ * (a * b * a⁻¹) := by group
          _ = r₀ * (w * b) := by rw [haba_eq]
          _ = (r₀ * w) * b := by group
          _ = (w * r₀) * b := by rw [(ha_comm_w.pow_left (2 ^ (k - 3))).eq]
          _ = w * (r₀ * b) := by group
      have hw_in_h : w ∈ Subgroup.zpowers h := by
        have h1 : (a * h * a⁻¹) * h⁻¹ = w := by rw [hconj_ah]; group
        exact h1 ▸ mul_mem (hh_norm.conj_mem h (Subgroup.mem_zpowers h) a)
          (inv_mem (Subgroup.mem_zpowers h))
      have heq := hh_pow4.symm.trans (pow_four_eq_of_mem_zpowers_ord_eight hh_ord8 hw_ord hw_in_h)
      exact hz_ne1 (mul_left_cancel (heq.trans (mul_one w).symm))
  · -- Branch 2: `a ^ (2 ^ k) = z`.
    have ha_2k_z : a ^ (2 ^ k) = z :=
      eq_of_mem_zpowers_ord_two hz_ord (hZ_eq ▸ ha_2k_Z) ha_2k_1
    rcases eq_or_lt_of_le hk with hk2 | hk3
    · -- Subbranch 2a: `k = 2`.
      subst hk2
      have hba2 : b * a ^ 2 * b⁻¹ = a ^ 2 * z := by
        have hcz : Commute (a ^ 3) (z ^ eb) :=
          ((commute_of_mem_center_aux hz_cent a).pow_left 3).pow_right eb
        calc b * a ^ 2 * b⁻¹ = (b * a * b⁻¹) ^ 2 := by rw [sq, sq]; group
          _ = (a ^ 3 * z ^ eb) ^ 2 := by rw [heb]; rfl
          _ = a ^ 6 * (z ^ 2) ^ eb := by
                rw [hcz.mul_pow, ← pow_mul, ← pow_mul z eb 2, mul_comm eb 2, pow_mul z 2 eb]
          _ = a ^ 2 * a ^ (2 ^ 2) := by
                rw [hz_sq, one_pow, mul_one, show (6 : ℕ) = 2 + 2 ^ 2 by rfl, pow_add]
          _ = a ^ 2 * z := by rw [ha_2k_z]
      have hb2_comm_a2 : Commute (a ^ 2) (b ^ 2) := by
        have h1 : b ^ 2 * a ^ 2 * (b ^ 2)⁻¹ = a ^ 2 := by
          calc b ^ 2 * a ^ 2 * (b ^ 2)⁻¹
              = b * (b * a ^ 2 * b⁻¹) * b⁻¹ := by rw [sq (b)]; group
            _ = b * (a ^ 2 * z) * b⁻¹ := by rw [hba2]
            _ = (b * a ^ 2 * b⁻¹) * z := by
                  calc b * (a ^ 2 * z) * b⁻¹ = b * a ^ 2 * (z * b⁻¹) := by group
                    _ = b * a ^ 2 * (b⁻¹ * z) := by
                          rw [(commute_of_mem_center_aux hz_cent b⁻¹).symm.eq]
                    _ = (b * a ^ 2 * b⁻¹) * z := by group
            _ = a ^ 2 * (z * z) := by rw [hba2, mul_assoc]
            _ = a ^ 2 := by rw [← sq, hz_sq, mul_one]
        exact (mul_inv_eq_iff_eq_mul.mp h1).symm
      let w₂ : G := a ^ 2 * b ^ 2
      have hw₂_sq : w₂ ^ 2 = 1 := by
        dsimp only [w₂]
        rw [hb2_comm_a2.mul_pow, ← pow_mul, ← pow_mul, show 2 * 2 = 2 ^ 2 by rfl,
          ha_2k_z, show b ^ (2 ^ 2) = b ^ 4 by rfl, hb4_eq_z, ← sq, hz_sq]
      have hw₂_π_ne1 : π w₂ ≠ 1 := fun h1 ↦ by
        have h2 : s₀ ^ 2 = 1 := by
          have hright : (SemidirectProduct.rightHom (φ := SplitMetacyclicGroup.action (2 ^ 2) 4 u
              hu)) (π w₂) = (SemidirectProduct.rightHom
              (φ := SplitMetacyclicGroup.action (2 ^ 2) 4 u hu)) (s₀ ^ 2) := by
            dsimp only [w₂, a₀, s₀] at ha_π hb_π ⊢
            rw [map_mul, map_pow, map_pow, ha_π, hb_π, map_mul, map_pow,
              SemidirectProduct.rightHom_eq_right, SplitMetacyclicGroup.right_a, one_pow, one_mul]
          have hr1 : (s₀ ^ 2).right = 1 := by
            rw [← SemidirectProduct.rightHom_eq_right, ← hright, h1, map_one]
          have hl1 : (s₀ ^ 2).left = 1 := by
            dsimp only [s₀]
            rw [SplitMetacyclicGroup.s_def, ← SemidirectProduct.inr.map_pow,
              SemidirectProduct.left_inr]
          exact SemidirectProduct.ext hl1 hr1
        exact hs₀_sq_ne1 h2
      have hw₂_ne1 : w₂ ≠ 1 := fun h1 ↦ hw₂_π_ne1 (by rw [h1, map_one])
      have hw₂_ord : orderOf w₂ = 2 := orderOf_eq_prime hw₂_sq hw₂_ne1
      have hz_not_w₂ : z ∉ Subgroup.zpowers w₂ := fun hzw ↦ by
        have hz_eq_w₂ : z = w₂ := eq_of_mem_zpowers_ord_two hw₂_ord hzw hz_ne1
        exact hw₂_π_ne1 (by rw [← hz_eq_w₂, hπz])
      have hw₂_norm : (Subgroup.zpowers w₂).Normal := by
        by_contra hnn
        exact hz_not_w₂ (hZ_mem_nn _ hnn hz_mem_Z)
      have hbw₂ : b * w₂ * b⁻¹ = w₂ * z := by
        dsimp only [w₂]
        calc b * (a ^ 2 * b ^ 2) * b⁻¹
            = (b * a ^ 2 * b⁻¹) * b ^ 2 := by rw [sq b]; group
          _ = (a ^ 2 * z) * b ^ 2 := by rw [hba2]
          _ = a ^ 2 * (z * b ^ 2) := by group
          _ = a ^ 2 * (b ^ 2 * z) := by rw [(commute_of_mem_center_aux hz_cent (b ^ 2)).symm.eq]
          _ = (a ^ 2 * b ^ 2) * z := by group
      have hz_in_w₂ : z ∈ Subgroup.zpowers w₂ := by
        have h1 : w₂⁻¹ * (b * w₂ * b⁻¹) = z := by rw [hbw₂]; group
        exact h1 ▸ mul_mem (inv_mem (Subgroup.mem_zpowers w₂))
          (hw₂_norm.conj_mem w₂ (Subgroup.mem_zpowers w₂) b)
      exact hz_not_w₂ hz_in_w₂
    · -- Subbranch 2b: `3 ≤ k`.
      let r : G := a ^ (2 ^ (k - 2))
      have hr4_eq_z : r ^ 4 = z := by
        dsimp only [r]
        rw [← pow_mul, show 2 ^ (k - 2) * 4 = 2 ^ (k - 2 + 2) by rw [pow_add]; ring,
          show k - 2 + 2 = k by omega, ha_2k_z]
      let g₁ : M := a₀ ^ (2 ^ (k - 2)) * s₀
      have hg₁_eq : g₁ = ⟨Multiplicative.ofAdd ((2 : ZMod (2 ^ k)) ^ (k - 2)),
          Multiplicative.ofAdd 1⟩ := by
        dsimp only [g₁, a₀, s₀]
        rw [SplitMetacyclicGroup.a_def, SplitMetacyclicGroup.s_def,
          ← SemidirectProduct.inl.map_pow, ← SemidirectProduct.mk_eq_inl_mul_inr]
        congr 1
        apply Multiplicative.toAdd.injective
        simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one]
        push_cast; rfl
      have h2m0 : (2 : ZMod (2 ^ k)) * (2 : ZMod (2 ^ k)) ^ (k - 1) = 0 := by
        rw [← pow_succ', show k - 1 + 1 = k by omega]
        exact_mod_cast ZMod.natCast_self (2 ^ k)
      have hu2 : u ^ 2 = 1 := by
        have hsq0 : ((2 : ZMod (2 ^ k)) ^ (k - 1)) ^ 2 = 0 := by
          rw [← pow_mul]
          exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow 2 (by omega))
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_one, hu_val]
        linear_combination h2m0 + hsq0
      have hsq_elem : ∀ i : ZMod (2 ^ k),
          (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd (1 : ZMod 4)⟩ :
            SplitMetacyclicGroup (2 ^ k) 4 u hu) ^ 2 =
            ⟨Multiplicative.ofAdd (i * (2 + (2 : ZMod (2 ^ k)) ^ (k - 1))),
              Multiplicative.ofAdd (2 : ZMod 4)⟩ := fun i ↦ by
        rw [sq]
        refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
          (Multiplicative.toAdd.injective ?_)
        · simp only [SemidirectProduct.mul_left, toAdd_mul, toAdd_ofAdd,
            SplitMetacyclicGroup.action_apply_toAdd,
            show (ZMod.cast (1 : ZMod 4) : ℤ) = 1 by decide, zpow_one, hu_val]
          ring
        · simp only [SemidirectProduct.mul_right, toAdd_mul, toAdd_ofAdd]; decide
      have hpow4_elem : ∀ i : ZMod (2 ^ k),
          (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd (1 : ZMod 4)⟩ :
            SplitMetacyclicGroup (2 ^ k) 4 u hu) ^ 4 =
            SemidirectProduct.inl (Multiplicative.ofAdd (4 * i)) := fun i ↦ by
        have h4sq : ∀ x : SplitMetacyclicGroup (2 ^ k) 4 u hu, x ^ 4 = (x ^ 2) ^ 2 := fun x ↦ by
          rw [← pow_mul]
        rw [h4sq, hsq_elem, sq]
        refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
          (Multiplicative.toAdd.injective ?_)
        · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, toAdd_mul,
            toAdd_ofAdd, SplitMetacyclicGroup.action_apply_toAdd,
            show (ZMod.cast (2 : ZMod 4) : ℤ) = 2 by decide, zpow_ofNat, hu2, Units.val_one,
            one_mul]
          linear_combination i * h2m0
        · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl, toAdd_mul,
            toAdd_ofAdd, toAdd_one]; decide
      have hg₁_sq_ne1 : g₁ ^ 2 ≠ 1 := fun h1 ↦ by
        have hr_g := congrArg (fun x : M ↦ Multiplicative.toAdd x.right) h1
        rw [hg₁_eq, hsq_elem] at hr_g
        simp only [SemidirectProduct.one_right, toAdd_ofAdd, toAdd_one] at hr_g
        exact absurd hr_g (by decide)
      have hg₁_4 : g₁ ^ 4 = 1 := by
        rw [hg₁_eq, hpow4_elem]
        have h40 : (4 : ZMod (2 ^ k)) * (2 : ZMod (2 ^ k)) ^ (k - 2) = 0 := by
          rw [show (4 : ZMod (2 ^ k)) * (2 : ZMod (2 ^ k)) ^ (k - 2) =
            (2 : ZMod (2 ^ k)) ^ (k - 2 + 2) by rw [pow_add]; ring,
            show k - 2 + 2 = k by omega]
          exact_mod_cast ZMod.natCast_self (2 ^ k)
        rw [h40, ofAdd_zero, map_one]
      have hg₁_nn : ¬ (Subgroup.zpowers g₁).Normal := fun hN ↦ by
        have hconj := hN.conj_mem g₁ (Subgroup.mem_zpowers g₁) a₀⁻¹
        have ha₀_inv : a₀⁻¹ = SemidirectProduct.inl (Multiplicative.ofAdd (-1 : ZMod (2 ^ k))) := by
          dsimp only [a₀]; rw [SplitMetacyclicGroup.a_def, ← map_inv, ← ofAdd_neg]
        have hconj_eq : a₀⁻¹ * g₁ * a₀⁻¹⁻¹ =
            ⟨Multiplicative.ofAdd ((2 : ZMod (2 ^ k)) ^ (k - 2) + (2 : ZMod (2 ^ k)) ^ (k - 1)),
              Multiplicative.ofAdd 1⟩ := by
          rw [inv_inv, ha₀_inv, hg₁_eq]
          dsimp only [a₀]; rw [SplitMetacyclicGroup.a_def]
          change (SemidirectProduct.inl (Multiplicative.ofAdd (-1)) : M) *
              ⟨Multiplicative.ofAdd ((2 : ZMod (2 ^ k)) ^ (k - 2)), Multiplicative.ofAdd 1⟩ *
              SemidirectProduct.inl (Multiplicative.ofAdd 1) =
            ⟨Multiplicative.ofAdd ((2 : ZMod (2 ^ k)) ^ (k - 2) + (2 : ZMod (2 ^ k)) ^ (k - 1)),
              Multiplicative.ofAdd 1⟩
          refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
            (Multiplicative.toAdd.injective ?_)
          · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
              SemidirectProduct.mul_right, SemidirectProduct.right_inl, one_mul, map_one,
              MulAut.one_apply, toAdd_mul, toAdd_ofAdd, SplitMetacyclicGroup.action_apply_toAdd,
              show (ZMod.cast (1 : ZMod 4) : ℤ) = 1 by decide, zpow_one, hu_val]
            ring
          · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl, one_mul, mul_one]
        rw [hconj_eq] at hconj
        obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hconj
        have hmod : (Int.toNat (j % 4) : ℤ) = j % 4 :=
          Int.toNat_of_nonneg (Int.emod_nonneg j (by decide))
        have hj' : g₁ ^ (Int.toNat (j % 4)) =
            ⟨Multiplicative.ofAdd ((2 : ZMod (2 ^ k)) ^ (k - 2) + (2 : ZMod (2 ^ k)) ^ (k - 1)),
              Multiplicative.ofAdd 1⟩ := by
          rw [← zpow_natCast, hmod]
          calc g₁ ^ (j % 4) = g₁ ^ (((4 : ℕ) : ℤ) * (j / 4) + j % 4) := by
                rw [zpow_add, zpow_mul, zpow_natCast, hg₁_4, one_zpow, one_mul]
            _ = g₁ ^ j := by norm_num; rw [Int.mul_ediv_add_emod]
            _ = _ := hj
        have hlt4 : Int.toNat (j % 4) < 4 := by omega
        interval_cases Int.toNat (j % 4)
        · have hr' := congrArg (fun x : M ↦ Multiplicative.toAdd x.right) hj'
          simp only [pow_zero, SemidirectProduct.one_right, toAdd_one, toAdd_ofAdd] at hr'
          exact absurd hr' (by decide)
        · have hl' := congrArg (fun x : M ↦ Multiplicative.toAdd x.left) hj'
          rw [pow_one, hg₁_eq] at hl'
          simp only [toAdd_ofAdd] at hl'
          exact h2km1_ne0 (by linear_combination hl'.symm)
        · have hr' := congrArg (fun x : M ↦ Multiplicative.toAdd x.right) hj'
          rw [hg₁_eq, hsq_elem] at hr'
          simp only [toAdd_ofAdd] at hr'
          exact absurd hr' (by decide)
        · have hr' := congrArg (fun x : M ↦ Multiplicative.toAdd
            (SemidirectProduct.rightHom x)) hj'
          rw [show g₁ ^ 3 = g₁ ^ 2 * g₁ from pow_succ g₁ 2, map_mul, hg₁_eq, hsq_elem] at hr'
          simp only [SemidirectProduct.rightHom_eq_right, toAdd_mul, toAdd_ofAdd] at hr'
          exact absurd hr' (by decide)
      let c₁ : G := r * b
      have hc₁_π : π c₁ = g₁ := by
        dsimp only [c₁, r, g₁]; rw [map_mul, map_pow, ha_π, hb_π]
      have hc₁_4_z : c₁ ^ 4 = z :=
        hlift_pow4_eq_z c₁ (hc₁_π ▸ hg₁_nn) (hc₁_π ▸ hg₁_sq_ne1) (hc₁_π ▸ hg₁_4)
      let z₁ : G := z ^ (2 ^ (k - 3))
      have hz₁_cent : z₁ ∈ Subgroup.center G := Subgroup.pow_mem _ hz_cent _
      have hz₁_sq : z₁ ^ 2 = 1 := by
        dsimp only [z₁]
        rw [← pow_mul, mul_comm _ 2, pow_mul, hz_sq, one_pow]
      have hbrb : b * r * b⁻¹ = r * z₁ := by
        dsimp only [r, z₁]
        have h1 : b * a ^ (2 ^ (k - 2)) * b⁻¹ = (b * a * b⁻¹) ^ (2 ^ (k - 2)) := by
          simpa only [MulAut.conj_apply] using map_pow (MulAut.conj b) a (2 ^ (k - 2))
        have hcz : Commute (a ^ (1 + 2 ^ (k - 1))) (z ^ eb) :=
          ((commute_of_mem_center_aux hz_cent a).pow_left _).pow_right eb
        have hzeb_even : (z ^ eb) ^ (2 ^ (k - 2)) = 1 := by
          have hk2_pos : eb * 2 ^ (k - 2) = 2 * (eb * 2 ^ (k - 3)) := by
            rw [show k - 2 = (k - 3) + 1 by omega, pow_succ']; ring
          rw [← pow_mul, hk2_pos, pow_mul, hz_sq, one_pow]
        have hexp : (1 + 2 ^ (k - 1)) * 2 ^ (k - 2) =
            2 ^ (k - 2) + 2 ^ k * 2 ^ (k - 3) := by
          rw [add_mul, one_mul, ← pow_add, ← pow_add,
            show (k - 1) + (k - 2) = k + (k - 3) by omega]
        rw [h1, heb, hcz.mul_pow, hzeb_even, mul_one, ← pow_mul, hexp, pow_add, pow_mul, ha_2k_z]
      have hc₁_sq : c₁ ^ 2 = r ^ 2 * b ^ 2 * z₁ := by
        dsimp only [c₁]
        calc (r * b) ^ 2 = r * (b * r * b⁻¹) * b ^ 2 := by rw [sq, sq]; group
          _ = r * (r * z₁) * b ^ 2 := by rw [hbrb]
          _ = r ^ 2 * (z₁ * b ^ 2) := by rw [sq r]; group
          _ = r ^ 2 * (b ^ 2 * z₁) := by rw [(commute_of_mem_center_aux hz₁_cent (b ^ 2)).symm.eq]
          _ = r ^ 2 * b ^ 2 * z₁ := by group
      have hb_comm_r2 : Commute b (r ^ 2) := by
        have h1 : b * r ^ 2 * b⁻¹ = r ^ 2 := by
          calc b * r ^ 2 * b⁻¹ = (b * r * b⁻¹) ^ 2 := by rw [sq, sq]; group
            _ = (r * z₁) ^ 2 := by rw [hbrb]
            _ = r ^ 2 * z₁ ^ 2 := (commute_of_mem_center_aux hz₁_cent r).mul_pow 2
            _ = r ^ 2 := by rw [hz₁_sq, mul_one]
        exact mul_inv_eq_iff_eq_mul.mp h1
      have hr2_comm_b2 : Commute (r ^ 2) (b ^ 2) := (hb_comm_r2.pow_left 2).symm
      have hc₁_4_1 : c₁ ^ 4 = 1 := by
        have hcz₁ : Commute (r ^ 2 * b ^ 2) z₁ := commute_of_mem_center_aux hz₁_cent _
        calc c₁ ^ 4 = (c₁ ^ 2) ^ 2 := by rw [← pow_mul]
          _ = (r ^ 2 * b ^ 2) ^ 2 * z₁ ^ 2 := by rw [hc₁_sq, hcz₁.mul_pow]
          _ = (r ^ 2) ^ 2 * (b ^ 2) ^ 2 * 1 := by rw [hr2_comm_b2.mul_pow, hz₁_sq]
          _ = r ^ 4 * b ^ 4 := by rw [mul_one, ← pow_mul r 2 2, ← pow_mul b 2 2]
          _ = 1 := by rw [hr4_eq_z, hb4_eq_z, ← sq, hz_sq]
      exact hz_ne1 (hc₁_4_z.symm.trans hc₁_4_1)

end CentralCovers

section MainTheorem

universe u

/-- **Mousavi's Theorem for finite $p$-groups (1999)**: if $G$ is a finite $p$-group ($p$ prime)
with $\gamma(G) = \mathrm{nonNormalConjClassCount}(G) = 2$, then $p = 2$ and $G$ is isomorphic to
one of the four Mousavi $2$-group families:

1. `DihedralGroup 4` ($D_8$, order $8$);
2. `QuaternionGroup 4` ($Q_{16}$, order $16$);
3. `SplitMetacyclicGroup (2 ^ n) 4 u hu` with $n \ge 2$ and
   $u = 1 + 2^{n-1} \in (\mathbb{Z}/2^n\mathbb{Z})^{\times}$ (giving
   $\mathbb{Z}_4 \rtimes_{-1} \mathbb{Z}_4$ at $n = 2$ and
   $\mathbb{Z}_{2^n} \rtimes_{1 + 2^{n-1}} \mathbb{Z}_4$ for $n \ge 3$). -/
theorem mousavi_of_isPGroup {G : Type u} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : IsPGroup p G) (hγ : nonNormalConjClassCount G = 2) :
    Nonempty (G ≃* DihedralGroup 4) ∨
      Nonempty (G ≃* QuaternionGroup 4) ∨
      (∃ (n : ℕ) (_ : 2 ≤ n) (u : (ZMod (2 ^ n))ˣ)
        (_ : (u : ZMod (2 ^ n)) = 1 + (2 : ZMod (2 ^ n)) ^ (n - 1)) (hu : u ^ 4 = 1),
        Nonempty (G ≃* SplitMetacyclicGroup (2 ^ n) 4 u hu)) := by
  have : Fact p.Prime := ⟨hp⟩
  suffices hmain : ∀ m : ℕ, ∀ (K : Type u) [Group K] [Finite K],
      Nat.card K = m → IsPGroup p K → nonNormalConjClassCount K = 2 →
      Nonempty (K ≃* DihedralGroup 4) ∨
        Nonempty (K ≃* QuaternionGroup 4) ∨
        (∃ (n : ℕ) (_ : 2 ≤ n) (u : (ZMod (2 ^ n))ˣ)
          (_ : (u : ZMod (2 ^ n)) = 1 + (2 : ZMod (2 ^ n)) ^ (n - 1)) (hu : u ^ 4 = 1),
          Nonempty (K ≃* SplitMetacyclicGroup (2 ^ n) 4 u hu)) from
    hmain (Nat.card G) G rfl hG hγ
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro K _ _ hm_card hK hKγ
    obtain ⟨H₁, _, hH₁_nn, _, _, _⟩ := nonNormalConjClassCount_eq_two_iff_exists_orbits.mp hKγ
    have hK_nt : Nontrivial K := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      refine hH₁_nn ⟨fun x _ g ↦ ?_⟩
      rw [@Subsingleton.elim K hsub (g * x * g⁻¹) 1]
      exact one_mem _
    obtain ⟨z, hz_cent, hz_ord⟩ := hK.exists_mem_center_orderOf_eq_prime
    let Z : Subgroup K := Subgroup.zpowers z
    have hZc : Z ≤ Subgroup.center K := Subgroup.zpowers_le.mpr hz_cent
    have hZ_norm : Z.Normal := Subgroup.normal_of_le_center hZc
    have hZ_card : Nat.card Z = p := by rw [Nat.card_zpowers, hz_ord]
    by_cases hex_omit : ∃ H : Subgroup K, ¬ H.Normal ∧ ¬ Z ≤ H
    · -- Case A: `Z` omits some non-normal subgroup `H ≤ K`.
      obtain ⟨H, hH_nn, hZH⟩ := hex_omit
      have hγq_le : nonNormalConjClassCount (K ⧸ Z) ≤ 2 :=
        hKγ ▸ nonNormalConjClassCount_quotient_le Z
      have hγq_ne2 : nonNormalConjClassCount (K ⧸ Z) ≠ 2 :=
        nonNormalConjClassCount_quotient_ne_two_of_le_center_of_not_le hZc hH_nn hZH hKγ
      have hγq_cases : nonNormalConjClassCount (K ⧸ Z) = 0 ∨
          nonNormalConjClassCount (K ⧸ Z) = 1 := by omega
      by_cases hZ_comm : Z ≤ commutator K
      · -- Subcase A1: `Z ≤ commutator K`.
        by_cases hq_ab : IsMulCommutative (K ⧸ Z)
        · have hq_comm1 : Nat.card (commutator (K ⧸ Z)) = 1 := by
            rw [commutator_eq_bot_iff_isMulCommutative.mpr hq_ab, Subgroup.card_bot]
          have hc_p : Nat.card (commutator K) = p := by
            rw [(natCard_commutator_of_normal_card_prime hp hZ_card).2 hZ_comm, hq_comm1, one_mul]
          exact mousavi_disjunct_of_commutator_card_prime hp hK hc_p hKγ
        · rcases hγq_cases with hγq0 | hγq1
          · exfalso
            have hDed : IsDedekind (K ⧸ Z) := nonNormalConjClassCount_eq_zero_iff.mp hγq0
            obtain ⟨hp2, _, _, _⟩ := dedekind_pgroup_commutator hp (hK.to_quotient Z) hq_ab
            subst hp2
            exact not_dedekind_quotient_of_le_commutator hK hZc hZ_comm hZ_card hq_ab hKγ
          · rcases mousavi_of_brandl_quotient_le_commutator hp hK hZc hZ_comm hZ_card hγq1 hKγ with
              hd8 | hq16
            · exact Or.inl hd8
            · exact Or.inr (Or.inl hq16)
      · -- Subcase A2: `¬ Z ≤ commutator K`.
        have hnc_K : ¬ IsMulCommutative K := fun hab ↦
          hH_nn ((isDedekind_of_isMulCommutative hab).normal H)
        have hq_nab : ¬ IsMulCommutative (K ⧸ Z) := fun hq_ab ↦ by
          have hq_comm1 : Nat.card (commutator (K ⧸ Z)) = 1 := by
            rw [commutator_eq_bot_iff_isMulCommutative.mpr hq_ab, Subgroup.card_bot]
          have hc1 : Nat.card (commutator K) = 1 := by
            rw [(natCard_commutator_of_normal_card_prime hp hZ_card).1 hZ_comm, hq_comm1]
          exact hnc_K (commutator_eq_bot_iff_isMulCommutative.mp
            ((Subgroup.eq_bot_iff_card _).mpr hc1))
        rcases hγq_cases with hγq0 | hγq1
        · have hDed : IsDedekind (K ⧸ Z) := nonNormalConjClassCount_eq_zero_iff.mp hγq0
          obtain ⟨hp2, hq_comm2, _⟩ := dedekind_pgroup_commutator hp (hK.to_quotient Z) hq_nab
          have hc_p : Nat.card (commutator K) = p := by
            rw [(natCard_commutator_of_normal_card_prime hp hZ_card).1 hZ_comm, hq_comm2, hp2]
          exact mousavi_disjunct_of_commutator_card_prime hp hK hc_p hKγ
        · obtain ⟨k, _, ⟨e⟩⟩ := brandl_of_isPGroup hp (hK.to_quotient Z) hγq1
          have hq_comm_p : Nat.card (commutator (K ⧸ Z)) = p := by
            have hmap : commutator (ModularMaximalCyclicGroup p k) =
                (commutator (K ⧸ Z)).map (e : K ⧸ Z →* ModularMaximalCyclicGroup p k) := by
              rw [commutator_eq_closure, commutator_eq_closure, MonoidHom.map_closure]
              congr 1; ext w; simp only [Set.mem_image, MonoidHom.coe_ofClass]
              constructor
              · rintro ⟨x, y, rfl⟩; exact ⟨⁅e.symm x, e.symm y⁆, ⟨_, _, rfl⟩, by simp⟩
              · rintro ⟨_, ⟨x, y, rfl⟩, rfl⟩; exact ⟨e x, e y, (map_commutatorElement e x y).symm⟩
            have hcard_eq : Nat.card (commutator (ModularMaximalCyclicGroup p k)) =
                Nat.card (commutator (K ⧸ Z)) := by
              rw [hmap]
              exact (Nat.card_congr (Subgroup.equivMapOfInjective (commutator (K ⧸ Z))
                (e : K ⧸ Z →* ModularMaximalCyclicGroup p k) e.injective).toEquiv).symm
            rw [← hcard_eq]; exact ModularMaximalCyclicGroup.natCard_commutator hp k
          have hc_p : Nat.card (commutator K) = p := by
            rw [(natCard_commutator_of_normal_card_prime hp hZ_card).1 hZ_comm, hq_comm_p]
          exact mousavi_disjunct_of_commutator_card_prime hp hK hc_p hKγ
    · -- Case B: `Z ≤ H` for every non-normal subgroup `H ≤ K`.
      push Not at hex_omit
      have hγq2 : nonNormalConjClassCount (K ⧸ Z) = 2 := by
        rw [← hKγ]
        exact (nonNormalConjClassCount_eq_of_ker_le_nonNormal (QuotientGroup.mk' Z)
          (QuotientGroup.mk'_surjective Z) fun H hH ↦ by
            rw [QuotientGroup.ker_mk']
            exact hex_omit H hH).symm
      have hlt_card : Nat.card (K ⧸ Z) < m := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
        rw [hm_card, hZ_card] at hmul
        have hq_pos : 0 < Nat.card (K ⧸ Z) := Nat.card_pos
        have hp2 := hp.two_le
        nlinarith
      have hIH := ih (Nat.card (K ⧸ Z)) hlt_card (K ⧸ Z) rfl (hK.to_quotient Z) hγq2
      have hp_eq2 : p = 2 := by
        have hq_nt : Nontrivial (K ⧸ Z) := by
          obtain ⟨Q₁, _, hQ₁_nn, _, _, _⟩ :=
            nonNormalConjClassCount_eq_two_iff_exists_orbits.mp hγq2
          by_contra hsub
          rw [not_nontrivial_iff_subsingleton] at hsub
          refine hQ₁_nn ⟨fun x _ g ↦ ?_⟩
          rw [@Subsingleton.elim (K ⧸ Z) hsub (g * x * g⁻¹) 1]
          exact one_mem _
        obtain ⟨q, _, hq_ord⟩ := (hK.to_quotient Z).exists_mem_center_orderOf_eq_prime
        have hdvd_card : p ∣ Nat.card (K ⧸ Z) := hq_ord ▸ orderOf_dvd_natCard q
        have hdvd_two_pow : ∃ t : ℕ, Nat.card (K ⧸ Z) = 2 ^ t := by
          rcases hIH with h1 | h2
          · rcases h1 with ⟨e⟩
            exact ⟨3, by rw [Nat.card_congr e.toEquiv, DihedralGroup.nat_card]; decide⟩
          · rcases h2 with h2a | ⟨n, _, u, _, hu, ⟨e⟩⟩
            · rcases h2a with ⟨e⟩
              exact ⟨4, by rw [Nat.card_congr e.toEquiv, QuaternionGroup.nat_card]; decide⟩
            · exact ⟨n + 2, by
                have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
                rw [Nat.card_congr e.toEquiv, SplitMetacyclicGroup.nat_card, pow_add]; ring⟩
        obtain ⟨t, ht⟩ := hdvd_two_pow
        have hdvd2 : p ∣ 2 := hp.dvd_of_dvd_pow (ht ▸ hdvd_card)
        exact (Nat.dvd_prime Nat.prime_two).mp hdvd2 |>.resolve_left hp.ne_one
      subst hp_eq2
      rcases hIH with h1 | h2
      · rcases h1 with ⟨e⟩
        rcases mousavi_of_quotient_dihedralGroup_four hZc hZ_card hex_omit e with hq16 | hz4
        · exact Or.inr (Or.inl hq16)
        · exact Or.inr (Or.inr ⟨2, le_rfl, (-1 : (ZMod (2 ^ 2))ˣ), by decide, by decide, hz4⟩)
      · rcases h2 with h2a | ⟨k, hk, u, hu_val, hu, ⟨e⟩⟩
        · rcases h2a with ⟨e⟩
          exact False.elim (not_quotient_quaternionGroup_four hZc hZ_card hex_omit e)
        · exact False.elim (not_quotient_splitMetacyclic_two_pow_four hZc hZ_card hex_omit hk
            hu_val hu e)

end MainTheorem

end Group
