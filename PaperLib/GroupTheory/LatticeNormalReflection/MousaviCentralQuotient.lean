module

public import PaperLib.GroupTheory.LatticeNormalReflection.MousaviTwoConverse

import PaperLib.GroupTheory.LatticeNormalReflection.BrandlPGroup
import PaperLib.GroupTheory.LatticeNormalReflection.MousaviDedekind
import Mathlib.GroupTheory.Sylow
import TauCeti.GroupTheory.PGroup

/-!
# Central-Quotient Reductions for Mousavi's $p$-Group Theorem

When a finite $p$-group $G$ satisfies $\gamma(G) = \mathrm{nonNormalConjClassCount}(G) = 2$ and
possesses a central subgroup $Z \le Z(G)$ of prime order $p$ omitting at least one non-normal
subgroup $H \le G$, the quotient $\bar{G} := G / Z$ has $\gamma(\bar{G}) \le 1$.

This module analyzes all resulting possibilities for $\bar{G}$:

- `Group.nonNormalConjClassCount_quotient_ne_two_of_le_center_of_not_le`: $\gamma(G / Z) \ne 2$
  whenever $Z \le Z(G)$ omits a non-normal subgroup $H \le G$.
- `Group.natCard_commutator_of_normal_card_prime`: relates $|G'|$ and $|(G / Z)'|$ depending on
  whether $Z \le G'$.
- `Group.not_dedekind_quotient_of_le_commutator`: eliminates the case where $Z \le G'$ has order
  $2$ and $G / Z$ is a non-abelian Dedekind $2$-group.
- `Group.mousavi_of_brandl_quotient_le_commutator`: classifies $G$ when $Z \le G'$ has order $p$
  and $\gamma(G / Z) = 1$ (yielding `DihedralGroup 4` or `QuaternionGroup 4`).

## Main declarations

- `Group.nonNormalConjClassCount_quotient_ne_two_of_le_center_of_not_le`
- `Group.not_dedekind_quotient_of_le_commutator`
- `Group.mousavi_of_brandl_quotient_le_commutator`

## Source correspondence

- Mousavi (1999), *On finite groups with few non-normal subgroups*, Comm. Algebra 27 (1999),
  3143–3151, Theorem A.
- `arXiv:1801.09133`, Theorem 2.2, types (6)–(9).
-/

@[expose] public section

open scoped Pointwise commutatorElement

namespace Group

section CentralQuotient

universe u

variable {G : Type u} [Group G]

private lemma commute_of_mem_center {x : G} (hx : x ∈ Subgroup.center G) (g : G) :
    Commute g x :=
  Subgroup.mem_center_iff.mp hx g

/-- Standardize the output of `Group.mousavi_of_commutator_card_prime` into the unified
three-disjunct statement of `Group.mousavi_of_isPGroup`. -/
lemma mousavi_disjunct_of_commutator_card_prime [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : IsPGroup p G) (hc : Nat.card (commutator G) = p)
    (hγ : nonNormalConjClassCount G = 2) :
    Nonempty (G ≃* DihedralGroup 4) ∨
      Nonempty (G ≃* QuaternionGroup 4) ∨
      (∃ (n : ℕ) (_ : 2 ≤ n) (u : (ZMod (2 ^ n))ˣ)
        (_ : (u : ZMod (2 ^ n)) = 1 + (2 : ZMod (2 ^ n)) ^ (n - 1)) (hu : u ^ 4 = 1),
        Nonempty (G ≃* SplitMetacyclicGroup (2 ^ n) 4 u hu)) := by
  obtain ⟨_, hcases⟩ := mousavi_of_commutator_card_prime hp hG hc hγ
  rcases hcases with hd8 | hz4 | ⟨n, hn3, u, hu_val, hu, he⟩
  · exact Or.inl hd8
  · right; right
    exact ⟨2, le_rfl, (-1 : (ZMod (2 ^ 2))ˣ), by decide, by decide, hz4⟩
  · right; right
    exact ⟨n, by omega, u, hu_val, hu, he⟩

/-- If `Z` is a normal subgroup of prime order `p` in a finite group `G`, then
`|commutator G| = |commutator (G ⧸ Z)|` when `¬ Z ≤ commutator G`, and
`|commutator G| = |commutator (G ⧸ Z)| * p` when `Z ≤ commutator G`. -/
lemma natCard_commutator_of_normal_card_prime [Finite G] {p : ℕ} (hp : p.Prime)
    {Z : Subgroup G} [Z.Normal] (hZ : Nat.card Z = p) :
    (¬ Z ≤ commutator G → Nat.card (commutator G) = Nat.card (commutator (G ⧸ Z))) ∧
    (Z ≤ commutator G → Nat.card (commutator G) = Nat.card (commutator (G ⧸ Z)) * p) := by
  let f : commutator G →* (commutator G).map (QuotientGroup.mk' Z) :=
    { toFun := fun x ↦ ⟨QuotientGroup.mk' Z x.1, Subgroup.mem_map_of_mem _ x.2⟩
      map_one' := Subtype.ext (map_one (QuotientGroup.mk' Z))
      map_mul' := fun x y ↦ Subtype.ext (map_mul (QuotientGroup.mk' Z) x.1 y.1) }
  have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
    rcases Subgroup.mem_map.mp hy with ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hf_ker : f.ker = Z.subgroupOf (commutator G) := by
    ext ⟨x, hx⟩
    simp only [f, MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff,
      OneMemClass.coe_one, MonoidHom.coe_mk, OneHom.coe_mk, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  have hquot : Nat.card (commutator G ⧸ f.ker) = Nat.card (commutator (G ⧸ Z)) := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv,
      ← commutator_quotient_eq_map]
  rw [hquot, hf_ker] at hmul
  constructor
  · intro hnot
    have hinf : commutator G ⊓ Z = ⊥ := by
      have hdvd : Nat.card (commutator G ⊓ Z : Subgroup G) ∣ p := by
        simpa [hZ] using Subgroup.card_dvd_of_le (inf_le_right : commutator G ⊓ Z ≤ Z)
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
      · exact (Subgroup.eq_bot_iff_card _).mpr h1
      · exfalso
        have heq := Subgroup.eq_of_le_of_card_ge (inf_le_right : commutator G ⊓ Z ≤ Z)
          (by rw [hp_eq, hZ])
        exact hnot (heq ▸ inf_le_left)
    have hsub1 : Nat.card (Z.subgroupOf (commutator G)) = 1 := by
      rw [Subgroup.card_eq_one]
      ext ⟨x, hx⟩
      simp only [Subgroup.mem_subgroupOf, Subgroup.mem_bot, Subtype.ext_iff, OneMemClass.coe_one]
      exact ⟨fun hxZ ↦ Subgroup.mem_bot.mp (hinf ▸ ⟨hx, hxZ⟩),
        fun h1 ↦ h1.symm ▸ Z.one_mem⟩
    rw [hsub1, mul_one] at hmul; exact hmul
  · intro hle
    have hsub_p : Nat.card (Z.subgroupOf (commutator G)) = p := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, hZ]
    rw [hsub_p] at hmul; exact hmul

/-- If `Z ≤ center G` and `¬ Z ≤ H` for some non-normal subgroup `H ≤ G`, then
`nonNormalConjClassCount (G ⧸ Z) ≠ 2` whenever `nonNormalConjClassCount G = 2`. -/
lemma nonNormalConjClassCount_quotient_ne_two_of_le_center_of_not_le
    {Z H : Subgroup G} [Z.Normal] (hZc : Z ≤ Subgroup.center G) (hH_nn : ¬ H.Normal)
    (hZH : ¬ Z ≤ H) (hγ : nonNormalConjClassCount G = 2) :
    nonNormalConjClassCount (G ⧸ Z) ≠ 2 := by
  intro hγq
  let π := QuotientGroup.mk' Z
  have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective Z
  obtain ⟨K₁', K₂', hK₁'_nn, hK₂'_nn, hnot_orb', _⟩ :=
    nonNormalConjClassCount_eq_two_iff_exists_orbits.mp hγq
  obtain ⟨H₁, H₂, _, _, _, hall⟩ := nonNormalConjClassCount_eq_two_iff_exists_orbits.mp hγ
  have hcom_nn : ∀ K' : Subgroup (G ⧸ Z), ¬ K'.Normal → ¬ (K'.comap π).Normal :=
    fun K' hK' hN ↦ hK' (Subgroup.map_comap_eq_self_of_surjective hπ_surj K' ▸ hN.map π hπ_surj)
  have hZ_le_com : ∀ K' : Subgroup (G ⧸ Z), Z ≤ K'.comap π := fun K' u hu ↦ by
    change QuotientGroup.mk u ∈ K'
    rw [(QuotientGroup.eq_one_iff u).mpr hu]; exact K'.one_mem
  have hZ_orb : ∀ A B : Subgroup G, B ∈ MulAction.orbit (ConjAct G) A → (Z ≤ A ↔ Z ≤ B) := by
    rintro A _ ⟨g, rfl⟩
    have hle_smul : ∀ (h : ConjAct G) (S : Subgroup G), Z ≤ S → Z ≤ h • S := by
      intro h S hZS u hu
      have hcomm : ConjAct.ofConjAct h * u * (ConjAct.ofConjAct h)⁻¹ = u := by
        rw [(commute_of_mem_center (hZc hu) (ConjAct.ofConjAct h)).eq, mul_inv_cancel_right]
      rw [Subgroup.mem_smul_pointwise_iff_exists]
      refine ⟨u, hZS hu, ?_⟩
      change h • u = u
      rw [ConjAct.smul_def, hcomm]
    exact ⟨hle_smul g A, fun hle ↦ by simpa using hle_smul g⁻¹ (g • A) hle⟩
  have hmap_smul : ∀ (g : ConjAct G) (A : Subgroup G),
      (g • A).map π = ConjAct.toConjAct (π (ConjAct.ofConjAct g)) • A.map π := by
    intro g A; ext w
    simp only [Subgroup.mem_map, Subgroup.mem_smul_pointwise_iff_exists, ConjAct.toConjAct_smul]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨π a, ⟨a, ha, rfl⟩, by rw [ConjAct.smul_def]; simp [map_mul, map_inv]⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨ConjAct.ofConjAct g * a * (ConjAct.ofConjAct g)⁻¹, ⟨a, ha, ?_⟩,
        by simp [map_mul, map_inv]⟩
      rw [ConjAct.smul_def]
  have h12_not_orb : K₂'.comap π ∉ MulAction.orbit (ConjAct G) (K₁'.comap π) := by
    rintro ⟨g, hg⟩
    apply hnot_orb'
    refine ⟨ConjAct.toConjAct (π (ConjAct.ofConjAct g)), ?_⟩
    change ConjAct.toConjAct (π (ConjAct.ofConjAct g)) • K₁' = K₂'
    have h1 := congrArg (Subgroup.map π) hg
    change (g • K₁'.comap π).map π = (K₂'.comap π).map π at h1
    rw [hmap_smul, Subgroup.map_comap_eq_self_of_surjective hπ_surj,
      Subgroup.map_comap_eq_self_of_surjective hπ_surj] at h1
    exact h1
  exact not_three_nonNormal_orbits hall hH_nn (hcom_nn K₁' hK₁'_nn) (hcom_nn K₂' hK₂'_nn)
    (fun hm ↦ hZH ((hZ_orb H _ hm).mpr (hZ_le_com K₁')))
    (fun hm ↦ hZH ((hZ_orb H _ hm).mpr (hZ_le_com K₂')))
    h12_not_orb

/-- Auxiliary for `not_dedekind_quotient_of_le_commutator`: when `commutator G` is central of
cardinality $4$ and exponent $2$, `c ∈ commutator G` has order $2$, and every square lies in
`commutator G`, any element `x` having a `c`-commutator and a non-`⟨c⟩`-commutator generates a
non-normal cyclic subgroup, and non-commuting cosets mod `commutator G` have distinct joins. -/
private lemma class_two_v4_nonNormal_and_join [Finite G]
    (hcomm_card4 : Nat.card (commutator G) = 4) (hcz_comm : commutator G ≤ Subgroup.center G)
    (hcomm_exp2 : ∀ w ∈ commutator G, w ^ 2 = 1) (hsq_comm : ∀ g : G, g ^ 2 ∈ commutator G)
    {c : G} (hc_mem : c ∈ commutator G) (hc_ord : orderOf c = 2) :
    (∀ x g₁ g₂ : G, ⁅g₁, x⁆ = c → ⁅g₂, x⁆ ∉ Subgroup.zpowers c →
      ¬ (Subgroup.zpowers x).Normal) ∧
    (∀ x y : G, y ∉ Subgroup.center G → x⁻¹ * y ∉ Subgroup.center G →
      Subgroup.zpowers x ⊔ commutator G ≠ Subgroup.zpowers y ⊔ commutator G) := by
  constructor
  · intro x g₁ g₂ hg₁ hg₂ hN
    have hmem_comm : ∀ g : G, ⁅g, x⁆ ∈ Subgroup.zpowers x := fun g ↦ by
      have h1 : ⁅g, x⁆ = (g * x * g⁻¹) * x⁻¹ := by rw [commutatorElement_def]
      exact h1 ▸ mul_mem (hN.conj_mem x (Subgroup.mem_zpowers x) g)
        (inv_mem (Subgroup.mem_zpowers x))
    have hc_in_x : c ∈ Subgroup.zpowers x := hg₁ ▸ hmem_comm g₁
    have hd_in_x : ⁅g₂, x⁆ ∈ Subgroup.zpowers x := hmem_comm g₂
    have hd_in_comm : ⁅g₂, x⁆ ∈ commutator G :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top g₂) (Subgroup.mem_top x)
    let J : Subgroup G := Subgroup.zpowers c ⊔ Subgroup.zpowers ⁅g₂, x⁆
    have hsub_comm : commutator G ≤ Subgroup.zpowers x := by
      have hlt : Subgroup.zpowers c < J :=
        lt_of_le_of_ne le_sup_left fun heq ↦
          hg₂ (heq ▸ le_sup_right (α := Subgroup G) (Subgroup.mem_zpowers _))
      have hle_c : J ≤ commutator G :=
        sup_le (Subgroup.zpowers_le.mpr hc_mem) (Subgroup.zpowers_le.mpr hd_in_comm)
      have hgt2 : 2 < Nat.card J := by
        simpa [Nat.card_zpowers, hc_ord] using card_lt_of_lt hlt
      have hdvd4 : Nat.card J ∣ 4 := hcomm_card4 ▸ Subgroup.card_dvd_of_le hle_c
      have hcard4 : Nat.card J = 4 := by
        have hle4 : Nat.card J ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
        have hne3 : Nat.card J ≠ 3 := fun h3 ↦ by rw [h3] at hdvd4; omega
        omega
      have heq_comm : J = commutator G :=
        Subgroup.eq_of_le_of_card_ge hle_c (by rw [hcard4, hcomm_card4])
      rw [← heq_comm]
      exact sup_le (Subgroup.zpowers_le.mpr hc_in_x) (Subgroup.zpowers_le.mpr hd_in_x)
    have hx4 : x ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
      exact hcomm_exp2 (x ^ 2) (hsq_comm x)
    have hx_le4 : Nat.card (Subgroup.zpowers x) ≤ 4 := by
      rw [Nat.card_zpowers]
      exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hx4)
    have heq_x : commutator G = Subgroup.zpowers x :=
      Subgroup.eq_of_le_of_card_ge hsub_comm (by rw [hcomm_card4]; exact hx_le4)
    have hx_in_comm : x ∈ commutator G := heq_x.symm ▸ Subgroup.mem_zpowers x
    have hx2_1 : x ^ 2 = 1 := hcomm_exp2 x hx_in_comm
    have hx_le2 : Nat.card (Subgroup.zpowers x) ≤ 2 := by
      rw [Nat.card_zpowers]
      exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hx2_1)
    have : 4 ≤ 2 := by rw [← hcomm_card4, heq_x]; exact hx_le2
    omega
  · intro x y hy_nc hxy_nc heq
    let q := QuotientGroup.mk' (commutator G)
    have hqx2 : (q x) ^ 2 = 1 := by
      rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hsq_comm x
    have hy_in : y ∈ Subgroup.zpowers x ⊔ commutator G :=
      heq.symm ▸ le_sup_left (α := Subgroup G) (Subgroup.mem_zpowers y)
    have hqy_in : q y ∈ (Subgroup.zpowers x ⊔ commutator G).map q :=
      Subgroup.mem_map_of_mem q hy_in
    have hmap_sup : (Subgroup.zpowers x ⊔ commutator G).map q = Subgroup.zpowers (q x) := by
      refine le_antisymm ?_ ?_
      · rw [Subgroup.map_le_iff_le_comap]
        refine sup_le (Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers (q x))) fun w hw ↦ ?_
        change QuotientGroup.mk w ∈ Subgroup.zpowers (q x)
        rw [(QuotientGroup.eq_one_iff w).mpr hw]
        exact one_mem _
      · rw [Subgroup.zpowers_le]
        exact Subgroup.mem_map_of_mem q (le_sup_left (α := Subgroup G) (Subgroup.mem_zpowers x))
    rw [hmap_sup] at hqy_in
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hqy_in
    by_cases hk_even : (2 : ℤ) ∣ k
    · obtain ⟨t, rfl⟩ := hk_even
      rw [zpow_mul, zpow_ofNat, hqx2, one_zpow] at hk
      have hy_comm : y ∈ commutator G := (QuotientGroup.eq_one_iff y).mp hk.symm
      exact hy_nc (hcz_comm hy_comm)
    · have hk_odd : k = 2 * (k / 2) + 1 := by omega
      rw [hk_odd, zpow_add, zpow_mul, zpow_ofNat, hqx2, one_zpow, one_mul, zpow_one] at hk
      have hxy_comm : x⁻¹ * y ∈ commutator G := QuotientGroup.eq.mp hk
      exact hxy_nc (hcz_comm hxy_comm)

/-- **Elimination of `Z ≤ G'` with Dedekind quotient**: if `G` is a finite $2$-group with
`nonNormalConjClassCount G = 2` and `Z ≤ center G ⊓ commutator G` has cardinality $2$ while
`G ⧸ Z` is a non-abelian Dedekind group, we derive `False`. -/
lemma not_dedekind_quotient_of_le_commutator [Finite G] (hG : IsPGroup 2 G)
    {Z : Subgroup G} [Z.Normal] (hZc : Z ≤ Subgroup.center G) (hZ_comm : Z ≤ commutator G)
    (hZ_card : Nat.card Z = 2) [IsDedekind (G ⧸ Z)] (hnc_q : ¬ IsMulCommutative (G ⧸ Z))
    (hγ : nonNormalConjClassCount G = 2) : False := by
  have hZ_cyc : IsCyclic Z := isCyclic_of_prime_card hZ_card
  obtain ⟨z_sub, hz_ord_sub⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Z)
  let z : G := z_sub
  have hz_mem_Z : z ∈ Z := z_sub.2
  have hz_ord : orderOf z = 2 := by rw [Subgroup.orderOf_coe, hz_ord_sub, hZ_card]
  have hz_sq : z ^ 2 = 1 := hz_ord ▸ pow_orderOf_eq_one z
  have hz_cent : z ∈ Subgroup.center G := hZc hz_mem_Z
  have hZ_eq : Z = Subgroup.zpowers z :=
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz_mem_Z)
      (by rw [Nat.card_zpowers, hz_ord, hZ_card])).symm
  obtain ⟨_, hq_comm_card, hq_sq, a₁, b₁, ha₁_ord, _, hab₁_sq, hq_comm_eq, ha₁_eq⟩ :=
    dedekind_pgroup_commutator Nat.prime_two (hG.to_quotient Z) hnc_q
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a₁
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b₁
  have hcomm_card4 : Nat.card (commutator G) = 4 := by
    rw [(natCard_commutator_of_normal_card_prime Nat.prime_two hZ_card).2 hZ_comm, hq_comm_card]
  let c : G := ⁅b, a⁆
  have hc_mem_comm : c ∈ commutator G :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top b) (Subgroup.mem_top a)
  have hc_not_Z : c ∉ Z := by
    intro hmem
    have hq1 : (⁅(b : G ⧸ Z), (a : G ⧸ Z)⁆ : G ⧸ Z) = 1 := by
      rw [← QuotientGroup.mk'_apply Z, ← QuotientGroup.mk'_apply Z,
        ← map_commutatorElement, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hmem
    rw [hq1, Subgroup.zpowers_one_eq_bot] at hq_comm_eq
    rw [hq_comm_eq, Subgroup.card_bot] at hq_comm_card; omega
  have hcomm_gen_Zc : Subgroup.zpowers c ⊔ Z = commutator G := by
    let J : Subgroup G := Subgroup.zpowers c ⊔ Z
    have hle : J ≤ commutator G := sup_le (Subgroup.zpowers_le.mpr hc_mem_comm) hZ_comm
    have hlt : Z < J := lt_of_le_of_ne le_sup_right fun heq ↦
      hc_not_Z (heq ▸ le_sup_left (α := Subgroup G) (Subgroup.mem_zpowers c))
    have hlt_card : 2 < Nat.card J := hZ_card ▸ card_lt_of_lt hlt
    have hdvd : Nat.card J ∣ 4 := hcomm_card4 ▸ Subgroup.card_dvd_of_le hle
    have hcard4 : Nat.card J = 4 := by
      have hle4 : Nat.card J ≤ 4 := Nat.le_of_dvd (by decide) hdvd
      have hne3 : Nat.card J ≠ 3 := fun h3 ↦ by rw [h3] at hdvd; omega
      omega
    exact Subgroup.eq_of_le_of_card_ge hle (by rw [hcard4, hcomm_card4])
  have ha2_mod : c⁻¹ * a ^ 2 ∈ Z := by
    apply QuotientGroup.eq.mp
    change (QuotientGroup.mk c : G ⧸ Z) = (QuotientGroup.mk a : G ⧸ Z) ^ 2
    exact ha₁_eq.symm
  have hb2_mod : c⁻¹ * b ^ 2 ∈ Z := by
    apply QuotientGroup.eq.mp
    change (QuotientGroup.mk c : G ⧸ Z) = (QuotientGroup.mk b : G ⧸ Z) ^ 2
    exact (hab₁_sq.symm.trans ha₁_eq).symm
  obtain ⟨ea, hea⟩ : ∃ ea : ℕ, ea < 2 ∧ a ^ 2 = c * z ^ ea := by
    by_cases h1 : c⁻¹ * a ^ 2 = 1
    · exact ⟨0, by decide, by rw [pow_zero, mul_one, eq_of_inv_mul_eq_one h1]⟩
    · refine ⟨1, by decide, ?_⟩
      have h2 := eq_of_mem_zpowers_ord_two hz_ord (hZ_eq ▸ ha2_mod) h1
      rw [pow_one, ← h2]; group
  obtain ⟨eb, heb⟩ : ∃ eb : ℕ, eb < 2 ∧ b ^ 2 = c * z ^ eb := by
    by_cases h1 : c⁻¹ * b ^ 2 = 1
    · exact ⟨0, by decide, by rw [pow_zero, mul_one, eq_of_inv_mul_eq_one h1]⟩
    · refine ⟨1, by decide, ?_⟩
      have h2 := eq_of_mem_zpowers_ord_two hz_ord (hZ_eq ▸ hb2_mod) h1
      rw [pow_one, ← h2]; group
  have hac_comm : Commute a c := by
    have hcz : Commute a (z ^ ea) := (commute_of_mem_center hz_cent a).pow_right ea
    have h1 : Commute a (c * z ^ ea) := hea.2 ▸ (Commute.refl a).pow_right 2
    have h2 : Commute a (c * z ^ ea * (z ^ ea)⁻¹) := h1.mul_right hcz.inv_right
    simpa [mul_assoc] using h2
  have hbc_comm : Commute b c := by
    have hcz : Commute b (z ^ eb) := (commute_of_mem_center hz_cent b).pow_right eb
    have h1 : Commute b (c * z ^ eb) := heb.2 ▸ (Commute.refl b).pow_right 2
    have h2 : Commute b (c * z ^ eb * (z ^ eb)⁻¹) := h1.mul_right hcz.inv_right
    simpa [mul_assoc] using h2
  have hc_sq : c ^ 2 = 1 := by
    have hba_conj : b * a * b⁻¹ = c * a := by
      dsimp only [c]; rw [commutatorElement_def]; group
    have hw1 : b * a ^ 2 * b⁻¹ = 1 * a ^ 2 := by
      have hcomm_ba2 : Commute b (a ^ 2) := by
        rw [hea.2]
        exact hbc_comm.mul_right ((commute_of_mem_center hz_cent b).pow_right ea)
      rw [one_mul, hcomm_ba2.eq, mul_inv_cancel_right]
    have hw2 : b * a ^ 2 * b⁻¹ = c ^ 2 * a ^ 2 := by
      calc b * a ^ 2 * b⁻¹ = (b * a * b⁻¹) ^ 2 := by rw [sq, sq]; group
        _ = (c * a) ^ 2 := by rw [hba_conj]
        _ = c ^ 2 * a ^ 2 := hac_comm.symm.mul_pow 2
    exact mul_right_cancel (hw2.symm.trans hw1)
  have hc_ord : orderOf c = 2 := orderOf_eq_prime hc_sq fun hc1 ↦ hc_not_Z (hc1 ▸ Z.one_mem)
  have hc_cent : c ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    have ha_bar_norm : (Subgroup.zpowers (QuotientGroup.mk a : G ⧸ Z)).Normal :=
      IsDedekind.normal _
    have hg_conj_bar : QuotientGroup.mk g * QuotientGroup.mk a * (QuotientGroup.mk g)⁻¹ ∈
        Subgroup.zpowers (QuotientGroup.mk a : G ⧸ Z) :=
      ha_bar_norm.conj_mem _ (Subgroup.mem_zpowers _) (QuotientGroup.mk g)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hg_conj_bar
    have hmod_z : (a ^ k)⁻¹ * (g * a * g⁻¹) ∈ Z := by
      apply QuotientGroup.eq.mp
      simpa [QuotientGroup.mk_zpow, QuotientGroup.mk_mul, QuotientGroup.mk_inv] using hk
    obtain ⟨ez, hez⟩ : ∃ ez : ℕ, g * a * g⁻¹ = a ^ k * z ^ ez := by
      by_cases h1 : (a ^ k)⁻¹ * (g * a * g⁻¹) = 1
      · exact ⟨0, by rw [pow_zero, mul_one, eq_of_inv_mul_eq_one h1]⟩
      · refine ⟨1, ?_⟩
        have h2 := eq_of_mem_zpowers_ord_two hz_ord (hZ_eq ▸ hmod_z) h1
        rw [pow_one, ← h2]; group
    have hsq_gag : g * a ^ 2 * g⁻¹ = (a ^ 2) ^ k := by
      have hcomm_az : Commute (a ^ k) (z ^ ez) :=
        ((commute_of_mem_center hz_cent a).zpow_left k).pow_right ez
      have hak2 : (a ^ k) ^ 2 = (a ^ 2) ^ k := by
        rw [← zpow_natCast (a ^ k) 2, ← zpow_mul, mul_comm k (2 : ℕ), zpow_mul, zpow_natCast]
      calc g * a ^ 2 * g⁻¹ = (g * a * g⁻¹) ^ 2 := by rw [sq, sq]; group
        _ = (a ^ k * z ^ ez) ^ 2 := by rw [hez]
        _ = (a ^ k) ^ 2 * (z ^ ez) ^ 2 := hcomm_az.mul_pow 2
        _ = (a ^ 2) ^ k * (z ^ 2) ^ ez := by rw [hak2, ← pow_mul, mul_comm ez 2, pow_mul]
        _ = (a ^ 2) ^ k := by rw [hz_sq, one_pow, mul_one]
    have ha2_sq : (a ^ 2) ^ 2 = 1 := by
      have hcz : Commute c (z ^ ea) := (commute_of_mem_center hz_cent c).pow_right ea
      rw [hea.2, hcz.mul_pow, hc_sq, one_mul, ← pow_mul, mul_comm ea 2, pow_mul, hz_sq, one_pow]
    have hk_odd : ¬ (2 : ℤ) ∣ k := fun ⟨t, ht⟩ ↦ by
      have hgag_ord : orderOf (QuotientGroup.mk g * QuotientGroup.mk a *
          (QuotientGroup.mk g)⁻¹ : G ⧸ Z) = 4 := by
        have h := orderOf_injective (MulAut.conj (QuotientGroup.mk g : G ⧸ Z)).toMonoidHom
          (MulAut.conj _).injective (QuotientGroup.mk a : G ⧸ Z)
        simpa [MulAut.conj_apply, ha₁_ord] using h
      have hpow2 : ((QuotientGroup.mk a : G ⧸ Z) ^ k) ^ 2 = 1 := by
        have ha4_bar : (QuotientGroup.mk a : G ⧸ Z) ^ 4 = 1 :=
          ha₁_ord ▸ pow_orderOf_eq_one (QuotientGroup.mk a : G ⧸ Z)
        have h4t : (((QuotientGroup.mk a : G ⧸ Z) ^ t) ^ 4) =
            ((QuotientGroup.mk a : G ⧸ Z) ^ 4) ^ t := by
          rw [← zpow_natCast _ 4, ← zpow_mul, mul_comm t (4 : ℕ), zpow_mul, zpow_natCast]
        calc ((QuotientGroup.mk a : G ⧸ Z) ^ k) ^ 2
            = ((QuotientGroup.mk a : G ⧸ Z) ^ (2 * t)) ^ 2 := by rw [ht]
          _ = ((QuotientGroup.mk a : G ⧸ Z) ^ t) ^ 4 := by
                rw [mul_comm (2 : ℤ) t, zpow_mul, zpow_ofNat, ← pow_mul]
          _ = ((QuotientGroup.mk a : G ⧸ Z) ^ 4) ^ t := h4t
          _ = 1 := by rw [ha4_bar, one_zpow]
      rw [hk] at hpow2
      have hdvd := orderOf_dvd_of_pow_eq_one hpow2
      rw [hgag_ord] at hdvd; omega
    have ha2_zpow_odd : (a ^ 2) ^ k = a ^ 2 := by
      have hk_decomp : k = 2 * (k / 2) + 1 := by omega
      rw [hk_decomp, zpow_add, zpow_mul, zpow_ofNat, ha2_sq, one_zpow, one_mul, zpow_one]
    rw [ha2_zpow_odd] at hsq_gag
    have h1 : g * c * z ^ ea = c * z ^ ea * g := by
      have h2 := mul_inv_eq_iff_eq_mul.mp (hea.2 ▸ hsq_gag)
      simpa [mul_assoc] using h2
    have h2 : g * c * z ^ ea = c * g * z ^ ea := by
      calc g * c * z ^ ea = c * (z ^ ea * g) := by simpa [mul_assoc] using h1
        _ = c * (g * z ^ ea) := by
              rw [((commute_of_mem_center hz_cent g).pow_right ea).symm.eq]
        _ = c * g * z ^ ea := by rw [mul_assoc]
    exact mul_right_cancel h2
  have hcz_comm : commutator G ≤ Subgroup.center G := by
    rw [← hcomm_gen_Zc]
    exact sup_le (Subgroup.zpowers_le.mpr hc_cent) hZc
  have hcomm_inv_r : ∀ x y : G, ⁅x, y⁻¹⁆ = ⁅x, y⁆⁻¹ := fun x y ↦ by
    simpa using comm_zpow_right hcz_comm x y (-1)
  have hsq_comm : ∀ g : G, g ^ 2 ∈ commutator G := fun g ↦ by
    have hq := hq_sq (QuotientGroup.mk g)
    rw [commutator_quotient_eq_map, Subgroup.mem_map] at hq
    obtain ⟨u, hu, hu_eq⟩ := hq
    have hdiff : u⁻¹ * g ^ 2 ∈ Z := QuotientGroup.eq.mp hu_eq
    have heq : g ^ 2 = u * (u⁻¹ * g ^ 2) := by group
    exact heq ▸ mul_mem hu (hZ_comm hdiff)
  have hex_uv : ∃ u₀ v₀ : G, ⁅v₀, u₀⁆ ∉ Subgroup.zpowers c := by
    by_contra hall_c; push Not at hall_c
    have hle_c : commutator G ≤ Subgroup.zpowers c := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨v₀, u₀, rfl⟩; exact hall_c u₀ v₀
    have hdvd := Subgroup.card_dvd_of_le hle_c
    rw [hcomm_card4, Nat.card_zpowers, hc_ord] at hdvd; omega
  obtain ⟨u₀, v₀, huv_not_c⟩ := hex_uv
  have hcomm_elems : ∀ w ∈ commutator G, w = 1 ∨ w = c ∨ w = z ∨ w = c * z := by
    intro w hw
    rw [← hcomm_gen_Zc, hZ_eq] at hw
    have hnorm_c : (Subgroup.zpowers c).Normal := Subgroup.normal_of_le_center
      (Subgroup.zpowers_le.mpr hc_cent)
    have hw' : w ∈ (Subgroup.zpowers c : Set G) * (Subgroup.zpowers z : Set G) := by
      rw [← Subgroup.normal_mul]; exact hw
    rcases Set.mem_mul.mp hw' with ⟨wc, hwc, wz, hwz, rfl⟩
    have hwc_cases : wc = 1 ∨ wc = c := by
      by_cases h1 : wc = 1
      · exact Or.inl h1
      · exact Or.inr (eq_of_mem_zpowers_ord_two hc_ord hwc h1)
    have hwz_cases : wz = 1 ∨ wz = z := by
      by_cases h1 : wz = 1
      · exact Or.inl h1
      · exact Or.inr (eq_of_mem_zpowers_ord_two hz_ord hwz h1)
    rcases hwc_cases with rfl | rfl <;> rcases hwz_cases with rfl | rfl <;> simp
  have hcomm_exp2 : ∀ w ∈ commutator G, w ^ 2 = 1 := by
    intro w hw
    rcases hcomm_elems w hw with rfl | rfl | rfl | rfl
    · exact one_pow 2
    · exact hc_sq
    · exact hz_sq
    · rw [(commute_of_mem_center hz_cent c).mul_pow, hc_sq, hz_sq, one_mul]
  have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right (by simpa [sq] using hc_sq)
  have hba_eq_c : ⁅b, a⁆ = c := rfl
  have hab_eq_c : ⁅a, b⁆ = c := by rw [← commutatorElement_inv, hba_eq_c, hc_inv]
  obtain ⟨hnn_of_two_comms, hjoin_ne_of_not_comm⟩ :=
    class_two_v4_nonNormal_and_join hcomm_card4 hcz_comm hcomm_exp2 hsq_comm hc_mem_comm hc_ord
  have hnc_of_comm_ne1 : ∀ x g : G, ⁅g, x⁆ ≠ 1 → x ∉ Subgroup.center G :=
    fun x g hne hx ↦ hne (commutatorElement_eq_one_iff_commute.mpr
      (Subgroup.mem_center_iff.mp hx g))
  obtain ⟨H₁, H₂, _, _, _, hall⟩ := nonNormalConjClassCount_eq_two_iff_exists_orbits.mp hγ
  have hkill3 : ∀ x₁ x₂ x₃ : G,
      ¬ (Subgroup.zpowers x₁).Normal → ¬ (Subgroup.zpowers x₂).Normal →
      ¬ (Subgroup.zpowers x₃).Normal →
      Subgroup.zpowers x₁ ⊔ commutator G ≠ Subgroup.zpowers x₂ ⊔ commutator G →
      Subgroup.zpowers x₁ ⊔ commutator G ≠ Subgroup.zpowers x₃ ⊔ commutator G →
      Subgroup.zpowers x₂ ⊔ commutator G ≠ Subgroup.zpowers x₃ ⊔ commutator G → False :=
    fun x₁ x₂ x₃ h1 h2 h3 d12 d13 d23 ↦
      not_three_nonNormal_orbits hall h1 h2 h3
        (fun hm ↦ d12 (sup_commutator_eq_of_mem_orbit hm).symm)
        (fun hm ↦ d13 (sup_commutator_eq_of_mem_orbit hm).symm)
        (fun hm ↦ d23 (sup_commutator_eq_of_mem_orbit hm).symm)
  have hc_ne1 : c ≠ 1 := fun h1 ↦ hc_not_Z (h1 ▸ Z.one_mem)
  have hmul_not_c : ∀ {w₁ w₂ : G}, w₁ ∈ Subgroup.zpowers c → w₂ ∉ Subgroup.zpowers c →
      w₁ * w₂ ∉ Subgroup.zpowers c :=
    fun hw₁ hw₂ hmul ↦ hw₂ (by simpa using mul_mem (inv_mem hw₁) hmul)
  have hmul_not_c' : ∀ {w₁ w₂ : G}, w₁ ∉ Subgroup.zpowers c → w₂ ∈ Subgroup.zpowers c →
      w₁ * w₂ ∉ Subgroup.zpowers c :=
    fun hw₁ hw₂ hmul ↦ hw₁ (by simpa using mul_mem hmul (inv_mem hw₂))
  by_cases hex_ab : ∃ g : G, ⁅g, a⁆ ∉ Subgroup.zpowers c ∨ ⁅g, b⁆ ∉ Subgroup.zpowers c
  · have hex_sym :
        ∃ p₁ p₂ g : G, ⁅p₂, p₁⁆ = c ∧ ⁅p₁, p₂⁆ = c ∧ ⁅g, p₁⁆ ∉ Subgroup.zpowers c := by
      obtain ⟨g, hga | hgb⟩ := hex_ab
      · exact ⟨a, b, g, hba_eq_c, hab_eq_c, hga⟩
      · exact ⟨b, a, g, hab_eq_c, hba_eq_c, hgb⟩
    obtain ⟨p₁, p₂, g, hp₂₁, hp₁₂, hgp₁⟩ := hex_sym
    have hp₁g : ⁅p₁, g⁆ ∉ Subgroup.zpowers c := fun hmem ↦
      hgp₁ (commutatorElement_inv p₁ g ▸ inv_mem hmem)
    have hmem_c_cases : ∀ w ∈ Subgroup.zpowers c, w = 1 ∨ w = c := fun w hw ↦ by
      by_cases h1 : w = 1
      · exact Or.inl h1
      · exact Or.inr (eq_of_mem_zpowers_ord_two hc_ord hw h1)
    by_cases hgp₂ : ⁅g, p₂⁆ ∈ Subgroup.zpowers c
    · have hx₁_nn : ¬ (Subgroup.zpowers p₁).Normal := hnn_of_two_comms p₁ p₂ g hp₂₁ hgp₁
      have hx₂_nn : ¬ (Subgroup.zpowers (p₁ * p₂)).Normal := by
        refine hnn_of_two_comms (p₁ * p₂) p₂ g ?_ ?_
        · rw [comm_mul_right hcz_comm, hp₂₁, commutatorElement_self, mul_one]
        · rw [comm_mul_right hcz_comm]; exact hmul_not_c' hgp₁ hgp₂
      have hd12 : Subgroup.zpowers p₁ ⊔ commutator G ≠
          Subgroup.zpowers (p₁ * p₂) ⊔ commutator G := by
        refine hjoin_ne_of_not_comm p₁ (p₁ * p₂) ?_ ?_
        · refine hnc_of_comm_ne1 (p₁ * p₂) p₂ ?_
          rw [comm_mul_right hcz_comm, hp₂₁, commutatorElement_self, mul_one]; exact hc_ne1
        · rw [inv_mul_cancel_left]
          exact hnc_of_comm_ne1 p₂ p₁ (hp₁₂ ▸ hc_ne1)
      rcases hmem_c_cases ⁅g, p₂⁆ hgp₂ with hgp₂_1 | hgp₂_c
      · have hp₂g : ⁅p₂, g⁆ = 1 := by rw [← commutatorElement_inv, hgp₂_1, inv_one]
        have hx₃_nn : ¬ (Subgroup.zpowers (g * p₁)).Normal := by
          refine hnn_of_two_comms (g * p₁) p₂ p₁ ?_ ?_
          · rw [comm_mul_right hcz_comm, hp₂g, one_mul, hp₂₁]
          · rw [comm_mul_right hcz_comm, commutatorElement_self, mul_one]; exact hp₁g
        refine hkill3 p₁ (p₁ * p₂) (g * p₁) hx₁_nn hx₂_nn hx₃_nn hd12 ?_ ?_
        · refine hjoin_ne_of_not_comm p₁ (g * p₁) ?_ ?_
          · refine hnc_of_comm_ne1 (g * p₁) p₂ ?_
            rw [comm_mul_right hcz_comm, hp₂g, one_mul, hp₂₁]; exact hc_ne1
          · refine hnc_of_comm_ne1 (p₁⁻¹ * (g * p₁)) p₁ ?_
            rw [← mul_assoc, comm_mul_right hcz_comm, comm_mul_right hcz_comm,
              hcomm_inv_r, commutatorElement_self, inv_one, one_mul, mul_one]
            exact fun h1 ↦ hp₁g (h1 ▸ one_mem _)
        · refine hjoin_ne_of_not_comm (p₁ * p₂) (g * p₁) ?_ ?_
          · refine hnc_of_comm_ne1 (g * p₁) p₂ ?_
            rw [comm_mul_right hcz_comm, hp₂g, one_mul, hp₂₁]; exact hc_ne1
          · refine hnc_of_comm_ne1 ((p₁ * p₂)⁻¹ * (g * p₁)) p₁ ?_
            rw [mul_inv_rev, comm_mul_right hcz_comm, comm_mul_right hcz_comm,
              comm_mul_right hcz_comm, hcomm_inv_r, hcomm_inv_r,
              commutatorElement_self, inv_one, mul_one, mul_one, hp₁₂, hc_inv]
            exact fun h1 ↦ (hmul_not_c (Subgroup.mem_zpowers c) hp₁g) (h1 ▸ one_mem _)
      · have hp₂g : ⁅p₂, g⁆ = c := by rw [← commutatorElement_inv, hgp₂_c, hc_inv]
        have hx₃_nn : ¬ (Subgroup.zpowers g).Normal := hnn_of_two_comms g p₂ p₁ hp₂g hp₁g
        refine hkill3 p₁ (p₁ * p₂) g hx₁_nn hx₂_nn hx₃_nn hd12 ?_ ?_
        · refine hjoin_ne_of_not_comm p₁ g (hnc_of_comm_ne1 g p₂ (hp₂g ▸ hc_ne1)) ?_
          refine hnc_of_comm_ne1 (p₁⁻¹ * g) p₁ ?_
          rw [comm_mul_right hcz_comm, hcomm_inv_r, commutatorElement_self, inv_one, one_mul]
          exact fun h1 ↦ hp₁g (h1 ▸ one_mem _)
        · refine hjoin_ne_of_not_comm (p₁ * p₂) g (hnc_of_comm_ne1 g p₂ (hp₂g ▸ hc_ne1)) ?_
          refine hnc_of_comm_ne1 ((p₁ * p₂)⁻¹ * g) p₁ ?_
          rw [mul_inv_rev, comm_mul_right hcz_comm, comm_mul_right hcz_comm,
            hcomm_inv_r, hcomm_inv_r, commutatorElement_self, inv_one, mul_one, hp₁₂, hc_inv]
          exact fun h1 ↦ (hmul_not_c (Subgroup.mem_zpowers c) hp₁g) (h1 ▸ one_mem _)
    · have hp₂g : ⁅p₂, g⁆ ∉ Subgroup.zpowers c := fun hmem ↦
        hgp₂ (commutatorElement_inv p₂ g ▸ inv_mem hmem)
      have hx₁_nn : ¬ (Subgroup.zpowers p₁).Normal := hnn_of_two_comms p₁ p₂ g hp₂₁ hgp₁
      have hx₂_nn : ¬ (Subgroup.zpowers p₂).Normal := hnn_of_two_comms p₂ p₁ g hp₁₂ hgp₂
      have hd12 : Subgroup.zpowers p₁ ⊔ commutator G ≠ Subgroup.zpowers p₂ ⊔ commutator G := by
        refine hjoin_ne_of_not_comm p₁ p₂ (hnc_of_comm_ne1 p₂ p₁ (hp₁₂ ▸ hc_ne1)) ?_
        refine hnc_of_comm_ne1 (p₁⁻¹ * p₂) p₁ ?_
        rw [comm_mul_right hcz_comm, hcomm_inv_r, commutatorElement_self, inv_one, one_mul, hp₁₂]
        exact hc_ne1
      have h_outside : ∀ w ∈ commutator G, w ∉ Subgroup.zpowers c → w = z ∨ w = c * z := by
        intro w hw hnot
        rcases hcomm_elems w hw with rfl | rfl | rfl | rfl
        · exact absurd (one_mem _) hnot
        · exact absurd (Subgroup.mem_zpowers c) hnot
        · exact Or.inl rfl
        · exact Or.inr rfl
      have h1_cases := h_outside ⁅p₁, g⁆
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top p₁) (Subgroup.mem_top g)) hp₁g
      have h2_cases := h_outside ⁅p₂, g⁆
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top p₂) (Subgroup.mem_top g)) hp₂g
      by_cases heq_comm_pg : ⁅p₁, g⁆ = ⁅p₂, g⁆
      · have hprod1 : ⁅p₁, g⁆ * ⁅p₂, g⁆ = 1 := by
          rw [← heq_comm_pg, ← sq]
          exact hcomm_exp2 _ (Subgroup.commutator_mem_commutator
            (Subgroup.mem_top p₁) (Subgroup.mem_top g))
        have hx₃_c : ⁅p₁ * p₂, g * p₁⁆ = c := by
          rw [comm_mul_right hcz_comm, comm_mul_left hcz_comm, hprod1, one_mul,
            comm_mul_left hcz_comm, commutatorElement_self, one_mul, hp₂₁]
        have hx₃_nc : ⁅p₁, g * p₁⁆ ∉ Subgroup.zpowers c := by
          rw [comm_mul_right hcz_comm, commutatorElement_self, mul_one]; exact hp₁g
        have hx₃_nn : ¬ (Subgroup.zpowers (g * p₁)).Normal :=
          hnn_of_two_comms (g * p₁) (p₁ * p₂) p₁ hx₃_c hx₃_nc
        refine hkill3 p₁ p₂ (g * p₁) hx₁_nn hx₂_nn hx₃_nn hd12 ?_ ?_
        · refine hjoin_ne_of_not_comm p₁ (g * p₁)
            (hnc_of_comm_ne1 (g * p₁) (p₁ * p₂) (hx₃_c ▸ hc_ne1)) ?_
          refine hnc_of_comm_ne1 (p₁⁻¹ * (g * p₁)) p₁ ?_
          rw [← mul_assoc, comm_mul_right hcz_comm, comm_mul_right hcz_comm,
            hcomm_inv_r, commutatorElement_self, inv_one, one_mul, mul_one]
          exact fun h1 ↦ hp₁g (h1 ▸ one_mem _)
        · refine hjoin_ne_of_not_comm p₂ (g * p₁)
            (hnc_of_comm_ne1 (g * p₁) (p₁ * p₂) (hx₃_c ▸ hc_ne1)) ?_
          refine hnc_of_comm_ne1 (p₂⁻¹ * (g * p₁)) p₁ ?_
          rw [← mul_assoc, comm_mul_right hcz_comm, comm_mul_right hcz_comm,
            hcomm_inv_r, hp₁₂, hc_inv, commutatorElement_self, mul_one]
          exact fun h1 ↦ (hmul_not_c (Subgroup.mem_zpowers c) hp₁g) (h1 ▸ one_mem _)
      · have hprod_c : ⁅p₁ * p₂, g⁆ = c := by
          rw [comm_mul_left hcz_comm]
          rcases h1_cases with h1 | h1 <;> rcases h2_cases with h2 | h2
          · exact absurd (h1.trans h2.symm) heq_comm_pg
          · rw [h1, h2, (commute_of_mem_center hz_cent c).eq, ← mul_assoc, ← sq, hz_sq, one_mul]
          · rw [h1, h2, mul_assoc, ← sq, hz_sq, mul_one]
          · exact absurd (h1.trans h2.symm) heq_comm_pg
        have hx₃_nn : ¬ (Subgroup.zpowers g).Normal :=
          hnn_of_two_comms g (p₁ * p₂) p₁ hprod_c hp₁g
        refine hkill3 p₁ p₂ g hx₁_nn hx₂_nn hx₃_nn hd12 ?_ ?_
        · refine hjoin_ne_of_not_comm p₁ g (hnc_of_comm_ne1 g (p₁ * p₂) (hprod_c ▸ hc_ne1)) ?_
          refine hnc_of_comm_ne1 (p₁⁻¹ * g) p₁ ?_
          rw [comm_mul_right hcz_comm, hcomm_inv_r, commutatorElement_self, inv_one, one_mul]
          exact fun h1 ↦ hp₁g (h1 ▸ one_mem _)
        · refine hjoin_ne_of_not_comm p₂ g (hnc_of_comm_ne1 g (p₁ * p₂) (hprod_c ▸ hc_ne1)) ?_
          refine hnc_of_comm_ne1 (p₂⁻¹ * g) p₁ ?_
          rw [comm_mul_right hcz_comm, hcomm_inv_r, hp₁₂, hc_inv]
          exact fun h1 ↦ (hmul_not_c (Subgroup.mem_zpowers c) hp₁g) (h1 ▸ one_mem _)
  · push Not at hex_ab
    have hmem_c_cases : ∀ w ∈ Subgroup.zpowers c, w = 1 ∨ w = c := fun w hw ↦ by
      by_cases h1 : w = 1
      · exact Or.inl h1
      · exact Or.inr (eq_of_mem_zpowers_ord_two hc_ord hw h1)
    obtain ⟨fa, hfa_b, hv₀_fa⟩ :
        ∃ fa : G, ⁅fa, a⁆ = 1 ∧ ⁅fa, b⁆ * ⁅u₀, b⁆ = 1 ∧ ⁅v₀, fa⁆ ∈ Subgroup.zpowers c := by
      rcases hmem_c_cases ⁅u₀, b⁆ (hex_ab u₀).2 with h0 | hc0
      · exact ⟨1, commutatorElement_one_left a,
          by rw [commutatorElement_one_left, one_mul, h0],
          by rw [commutatorElement_one_right]; exact one_mem _⟩
      · exact ⟨a, commutatorElement_self a,
          by rw [hab_eq_c, hc0, ← sq, hc_sq], (hex_ab v₀).1⟩
    obtain ⟨fb, hfb_a, hv₀_fb⟩ :
        ∃ fb : G, ⁅fb, b⁆ = 1 ∧ ⁅fb, a⁆ * ⁅u₀, a⁆ = 1 ∧ ⁅v₀, fb⁆ ∈ Subgroup.zpowers c := by
      rcases hmem_c_cases ⁅u₀, a⁆ (hex_ab u₀).1 with h0 | hc0
      · exact ⟨1, commutatorElement_one_left b,
          by rw [commutatorElement_one_left, one_mul, h0],
          by rw [commutatorElement_one_right]; exact one_mem _⟩
      · exact ⟨b, commutatorElement_self b,
          by rw [hba_eq_c, hc0, ← sq, hc_sq], (hex_ab v₀).2⟩
    let u : G := fa * fb * u₀
    have hu_a : ⁅a, u⁆ = 1 := by
      have h1 : ⁅u, a⁆ = 1 := by
        rw [comm_mul_left hcz_comm, comm_mul_left hcz_comm, hfa_b, one_mul, hv₀_fb.1]
      rw [← commutatorElement_inv, h1, inv_one]
    have hu_b : ⁅b, u⁆ = 1 := by
      have h1 : ⁅u, b⁆ = 1 := by
        rw [comm_mul_left hcz_comm, comm_mul_left hcz_comm, hfb_a, mul_one, hv₀_fa.1]
      rw [← commutatorElement_inv, h1, inv_one]
    have hv₀_u : ⁅v₀, u⁆ ∉ Subgroup.zpowers c := by
      dsimp only [u]
      rw [comm_mul_right hcz_comm, comm_mul_right hcz_comm]
      exact hmul_not_c (mul_mem hv₀_fa.2 hv₀_fb.2) huv_not_c
    have hx₁_c : ⁅b, a * u⁆ = c := by rw [comm_mul_right hcz_comm, hba_eq_c, hu_b, mul_one]
    have hx₂_c : ⁅a, b * u⁆ = c := by rw [comm_mul_right hcz_comm, hab_eq_c, hu_a, mul_one]
    have hx₃_c : ⁅b, a * b * u⁆ = c := by
      rw [comm_mul_right hcz_comm, comm_mul_right hcz_comm, hba_eq_c,
        commutatorElement_self, mul_one, hu_b, mul_one]
    have hx₁_nc : ⁅v₀, a * u⁆ ∉ Subgroup.zpowers c := by
      rw [comm_mul_right hcz_comm]; exact hmul_not_c (hex_ab v₀).1 hv₀_u
    have hx₂_nc : ⁅v₀, b * u⁆ ∉ Subgroup.zpowers c := by
      rw [comm_mul_right hcz_comm]; exact hmul_not_c (hex_ab v₀).2 hv₀_u
    have hx₃_nc : ⁅v₀, a * b * u⁆ ∉ Subgroup.zpowers c := by
      rw [comm_mul_right hcz_comm, comm_mul_right hcz_comm]
      exact hmul_not_c (mul_mem (hex_ab v₀).1 (hex_ab v₀).2) hv₀_u
    refine hkill3 (a * u) (b * u) (a * b * u)
      (hnn_of_two_comms (a * u) b v₀ hx₁_c hx₁_nc)
      (hnn_of_two_comms (b * u) a v₀ hx₂_c hx₂_nc)
      (hnn_of_two_comms (a * b * u) b v₀ hx₃_c hx₃_nc) ?_ ?_ ?_
    · refine hjoin_ne_of_not_comm (a * u) (b * u)
        (hnc_of_comm_ne1 (b * u) a (hx₂_c ▸ hc_ne1)) ?_
      refine hnc_of_comm_ne1 ((a * u)⁻¹ * (b * u)) a ?_
      simp only [mul_inv_rev, comm_mul_right hcz_comm, hcomm_inv_r, hu_a,
        commutatorElement_self, inv_one, one_mul, mul_one, hab_eq_c]
      exact hc_ne1
    · refine hjoin_ne_of_not_comm (a * u) (a * b * u)
        (hnc_of_comm_ne1 (a * b * u) b (hx₃_c ▸ hc_ne1)) ?_
      refine hnc_of_comm_ne1 ((a * u)⁻¹ * (a * b * u)) a ?_
      simp only [mul_inv_rev, comm_mul_right hcz_comm, hcomm_inv_r, hu_a,
        commutatorElement_self, inv_one, one_mul, mul_one, hab_eq_c]
      exact hc_ne1
    · refine hjoin_ne_of_not_comm (b * u) (a * b * u)
        (hnc_of_comm_ne1 (a * b * u) b (hx₃_c ▸ hc_ne1)) ?_
      refine hnc_of_comm_ne1 ((b * u)⁻¹ * (a * b * u)) b ?_
      simp only [mul_inv_rev, comm_mul_right hcz_comm, hcomm_inv_r, hu_b,
        commutatorElement_self, inv_one, one_mul, mul_one, hba_eq_c]
      exact hc_ne1

/-- **Classification when `Z ≤ G'` and `G ⧸ Z` has `γ = 1`**: if `Z ≤ center G ⊓ commutator G`
has prime order `p` and `nonNormalConjClassCount (G ⧸ Z) = 1`, then `G` is isomorphic to
`DihedralGroup 4` or `QuaternionGroup 4`. -/
lemma mousavi_of_brandl_quotient_le_commutator [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : IsPGroup p G) {Z : Subgroup G} [Z.Normal] (hZc : Z ≤ Subgroup.center G)
    (hZ_comm : Z ≤ commutator G) (hZ_card : Nat.card Z = p)
    (hγq : nonNormalConjClassCount (G ⧸ Z) = 1) (hγ : nonNormalConjClassCount G = 2) :
    Nonempty (G ≃* DihedralGroup 4) ∨ Nonempty (G ≃* QuaternionGroup 4) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, _, ⟨e⟩⟩ := brandl_of_isPGroup hp (hG.to_quotient Z) hγq
  let M := ModularMaximalCyclicGroup p k
  have hM_comm : Nat.card (commutator (G ⧸ Z)) = p := by
    have hmap : commutator M = (commutator (G ⧸ Z)).map (e : G ⧸ Z →* M) := by
      rw [commutator_eq_closure, commutator_eq_closure, MonoidHom.map_closure]
      congr 1; ext w; simp only [Set.mem_image, MonoidHom.coe_ofClass]
      constructor
      · rintro ⟨x, y, rfl⟩
        exact ⟨⁅e.symm x, e.symm y⁆, ⟨_, _, rfl⟩, by simp⟩
      · rintro ⟨_, ⟨x, y, rfl⟩, rfl⟩
        exact ⟨e x, e y, (map_commutatorElement e x y).symm⟩
    have hcard_eq : Nat.card (commutator M) = Nat.card (commutator (G ⧸ Z)) := by
      rw [hmap]
      exact (Nat.card_congr (Subgroup.equivMapOfInjective (commutator (G ⧸ Z))
        (e : G ⧸ Z →* M) e.injective).toEquiv).symm
    rw [← hcard_eq]; exact ModularMaximalCyclicGroup.natCard_commutator hp k
  have hcomm_card_sq : Nat.card (commutator G) = p ^ 2 := by
    rw [(natCard_commutator_of_normal_card_prime hp hZ_card).2 hZ_comm, hM_comm, sq]
  let B' : Subgroup (G ⧸ Z) :=
    (SplitMetacyclicGroup.baseSubgroup (p ^ (k + 2)) p
      (ModularMaximalCyclicGroup.scaleUnit p k)
      (ModularMaximalCyclicGroup.scaleUnit_pow p k)).comap (e : G ⧸ Z →* M)
  have hB'_idx : B'.index = p := by
    rw [Subgroup.index_comap_of_surjective _ e.surjective, SplitMetacyclicGroup.index_baseSubgroup]
  have hB'_cyc : IsCyclic B' := by
    let B₀ := SplitMetacyclicGroup.baseSubgroup (p ^ (k + 2)) p
      (ModularMaximalCyclicGroup.scaleUnit p k) (ModularMaximalCyclicGroup.scaleUnit_pow p k)
    let φ : B' ≃* B₀ :=
      { toFun := fun x ↦ ⟨e x.1, x.2⟩
        invFun := fun y ↦ ⟨e.symm y.1, by change e (e.symm y.1) ∈ B₀; simp [y.2]⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
        map_mul' := fun x y ↦ Subtype.ext (map_mul e x.1 y.1) }
    exact isCyclic_of_surjective φ.symm φ.symm.surjective
  let A : Subgroup G := B'.comap (QuotientGroup.mk' Z)
  have hA_idx : A.index = p := by
    rw [Subgroup.index_comap_of_surjective B' (QuotientGroup.mk'_surjective Z), hB'_idx]
  by_cases hA_cyc : IsCyclic A
  · exact (mousavi_of_cyclic_maximal hp hG hγ hA_cyc hA_idx).2
  · exfalso
    have hZ_le_A : Z ≤ A := fun u hu ↦ by
      change QuotientGroup.mk' Z u ∈ B'
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff u).mpr hu]
      exact B'.one_mem
    obtain ⟨b'_sub, hb'_top⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hB'_cyc
    obtain ⟨a, ha_mk⟩ := QuotientGroup.mk_surjective (b'_sub.1)
    have ha_mem_A : a ∈ A := by
      change QuotientGroup.mk a ∈ B'
      rw [ha_mk]; exact b'_sub.2
    have hA_sup : Subgroup.zpowers a ⊔ Z = A := by
      refine le_antisymm (sup_le (Subgroup.zpowers_le.mpr ha_mem_A) hZ_le_A) fun g hg ↦ ?_
      have hg_B' : (⟨QuotientGroup.mk g, hg⟩ : B') ∈ Subgroup.zpowers b'_sub := by
        rw [hb'_top]; trivial
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hg_B'
      have hj' : (QuotientGroup.mk (a ^ j) : G ⧸ Z) = QuotientGroup.mk g := by
        have h1 := congrArg Subtype.val hj
        simpa [QuotientGroup.mk_zpow, ha_mk] using h1
      have hdiff : (a ^ j)⁻¹ * g ∈ Z := QuotientGroup.eq.mp hj'
      have heq : g = a ^ j * ((a ^ j)⁻¹ * g) := by group
      exact heq ▸ mul_mem (le_sup_left (α := Subgroup G) (Subgroup.zpow_mem_zpowers a j))
        (le_sup_right (α := Subgroup G) hdiff)
    have hB'_card : Nat.card B' = p ^ (k + 2) := by
      have h1 := B'.card_mul_index
      have hq_card : Nat.card (G ⧸ Z) = p ^ (k + 2) * p := by
        rw [Nat.card_congr e.toEquiv, ModularMaximalCyclicGroup.nat_card, pow_succ]
      rw [hB'_idx, hq_card] at h1
      exact Nat.eq_of_mul_eq_mul_right hp.pos h1
    have hA_card : Nat.card A = p ^ (k + 3) := by
      have hsub_Z : Nat.card (Z.subgroupOf A) = p := by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ_le_A).toEquiv, hZ_card]
      let fA : A →* B' :=
        { toFun := fun x ↦ ⟨QuotientGroup.mk x.1, x.2⟩
          map_one' := Subtype.ext rfl
          map_mul' := fun x y ↦ Subtype.ext rfl }
      have hfA_surj : Function.Surjective fA := fun ⟨y, hy⟩ ↦ by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
        exact ⟨⟨x, hy⟩, rfl⟩
      have hfA_ker : fA.ker = Z.subgroupOf A := by
        ext ⟨x, hx⟩
        simp only [fA, MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff,
          OneMemClass.coe_one, MonoidHom.coe_mk, OneHom.coe_mk, QuotientGroup.eq_one_iff]
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup fA.ker
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective fA hfA_surj).toEquiv,
        hB'_card, hfA_ker, hsub_Z, ← pow_succ] at h1
      exact h1
    have ha_ord_bar : orderOf (QuotientGroup.mk a : G ⧸ Z) = p ^ (k + 2) := by
      rw [ha_mk, Subgroup.orderOf_coe, ← Nat.card_zpowers, hb'_top,
        Nat.card_congr Subgroup.topEquiv.toEquiv, hB'_card]
    have ha_ord : orderOf a = p ^ (k + 2) := by
      have hdvd_low : p ^ (k + 2) ∣ orderOf a :=
        ha_ord_bar ▸ orderOf_map_dvd (QuotientGroup.mk' Z) a
      have hdvd_high : orderOf a ∣ p ^ (k + 3) := by
        have h1 : orderOf (⟨a, ha_mem_A⟩ : A) ∣ Nat.card A := orderOf_dvd_natCard _
        rw [Subgroup.orderOf_mk, hA_card] at h1; exact h1
      obtain ⟨j, _, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd_high
      have hj_ge : k + 2 ≤ j :=
        (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (hj_eq ▸ hdvd_low)
      by_cases hjeq : j = k + 3
      · exfalso; apply hA_cyc
        have htop_a : Subgroup.zpowers a = A := Subgroup.eq_of_le_of_card_ge
          (Subgroup.zpowers_le.mpr ha_mem_A)
          (by rw [Nat.card_zpowers, hj_eq, hjeq, hA_card])
        rw [← htop_a]; infer_instance
      · rw [hj_eq, show j = k + 2 by omega]
    obtain ⟨b, hb_mk⟩ := QuotientGroup.mk_surjective (e.symm (SplitMetacyclicGroup.s
      (p ^ (k + 2)) p (ModularMaximalCyclicGroup.scaleUnit p k)
      (ModularMaximalCyclicGroup.scaleUnit_pow p k)))
    have hconj_bar : QuotientGroup.mk (b * a * b⁻¹) =
        (QuotientGroup.mk a : G ⧸ Z) ^ (1 + p ^ (k + 1)) := by
      apply e.injective
      let xM := e (QuotientGroup.mk a)
      have hxM_right : xM.right = 1 := by
        rw [← SplitMetacyclicGroup.mem_baseSubgroup_iff]
        exact ha_mem_A
      have hxM_eq : xM = SemidirectProduct.inl xM.left :=
        SemidirectProduct.ext rfl hxM_right
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_mul,
        map_inv, map_pow, hb_mk, e.apply_symm_apply]
      change SplitMetacyclicGroup.s _ _ _ _ * xM * (SplitMetacyclicGroup.s _ _ _ _)⁻¹ =
        xM ^ (1 + p ^ (k + 1))
      rw [hxM_eq, ← ofAdd_toAdd xM.left, SplitMetacyclicGroup.conj_s_inl, ← map_pow]
      congr 1
      apply Multiplicative.toAdd.injective
      simp only [toAdd_ofAdd, toAdd_pow, ModularMaximalCyclicGroup.val_scaleUnit, nsmul_eq_mul]
      push_cast; ring
    let z₀ : G := (a ^ (1 + p ^ (k + 1)))⁻¹ * (b * a * b⁻¹)
    have hz₀_Z : z₀ ∈ Z := QuotientGroup.eq.mp hconj_bar.symm
    have hconj_G : b * a * b⁻¹ = a ^ (1 + p ^ (k + 1)) * z₀ := by
      dsimp only [z₀]; group
    have hz₀_pow_p : z₀ ^ p = 1 := by
      have h1 : (⟨z₀, hz₀_Z⟩ : Z) ^ Nat.card Z = 1 := by
        let _ := Fintype.ofFinite Z
        rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
      rw [hZ_card] at h1; exact congrArg Subtype.val h1
    have ha_pow_1 : a ^ (p ^ (k + 2)) = 1 := ha_ord ▸ pow_orderOf_eq_one a
    let w : G := a ^ (p ^ (k + 1)) * z₀
    have hba_eq_w : ⁅b, a⁆ = w := by
      have h1 : a ^ (1 + p ^ (k + 1)) = a ^ (p ^ (k + 1)) * a := by
        rw [add_comm, pow_add, pow_one]
      have hz₀_comm_a : Commute a z₀ := commute_of_mem_center (hZc hz₀_Z) a
      calc ⁅b, a⁆ = (b * a * b⁻¹) * a⁻¹ := by rw [commutatorElement_def]
        _ = a ^ (p ^ (k + 1)) * (a * z₀) * a⁻¹ := by rw [hconj_G, h1]; group
        _ = a ^ (p ^ (k + 1)) * (z₀ * a) * a⁻¹ := by rw [hz₀_comm_a.eq]
        _ = w := by dsimp only [w]; group
    have hw_pow_p : w ^ p = 1 := by
      have hcomm_wz : Commute (a ^ (p ^ (k + 1))) z₀ :=
        (commute_of_mem_center (hZc hz₀_Z) a).pow_left _
      rw [hcomm_wz.mul_pow, ← pow_mul, ← pow_succ, ha_pow_1, hz₀_pow_p, one_mul]
    have hw_comm_a : Commute a w :=
      ((Commute.refl a).pow_right (p ^ (k + 1))).mul_right
        (commute_of_mem_center (hZc hz₀_Z) a)
    have hw_comm_b : Commute b w := by
      have hconj_apk : b * a ^ (p ^ (k + 1)) * b⁻¹ = a ^ (p ^ (k + 1)) := by
        have h1 : (b * a * b⁻¹) ^ (p ^ (k + 1)) = b * a ^ (p ^ (k + 1)) * b⁻¹ := by
          simpa only [MulAut.conj_apply] using
            (map_pow (MulAut.conj b) a (p ^ (k + 1))).symm
        rw [← h1, hconj_G]
        have hcomm1 : Commute (a ^ (1 + p ^ (k + 1))) z₀ :=
          (commute_of_mem_center (hZc hz₀_Z) a).pow_left _
        rw [hcomm1.mul_pow, ← pow_mul]
        have hz₀_pk : z₀ ^ (p ^ (k + 1)) = 1 := by
          rw [pow_succ', pow_mul, hz₀_pow_p, one_pow]
        have hexp : (1 + p ^ (k + 1)) * p ^ (k + 1) = p ^ (k + 1) + p ^ (k + 2) * p ^ k := by
          calc (1 + p ^ (k + 1)) * p ^ (k + 1)
              = p ^ (k + 1) + p ^ ((k + 1) + (k + 1)) := by rw [add_mul, one_mul, ← pow_add]
            _ = p ^ (k + 1) + p ^ ((k + 2) + k) := by
                  rw [show (k + 1) + (k + 1) = (k + 2) + k by omega]
            _ = p ^ (k + 1) + p ^ (k + 2) * p ^ k := by rw [pow_add p (k + 2) k]
        rw [hz₀_pk, mul_one, hexp, pow_add, pow_mul, ha_pow_1, one_pow, mul_one]
      have hb_apk : Commute b (a ^ (p ^ (k + 1))) := mul_inv_eq_iff_eq_mul.mp hconj_apk
      exact hb_apk.mul_right (commute_of_mem_center (hZc hz₀_Z) b)
    have hb_not_A : b ∉ A := by
      intro hbA
      have hs_in_B : SplitMetacyclicGroup.s (p ^ (k + 2)) p
          (ModularMaximalCyclicGroup.scaleUnit p k)
          (ModularMaximalCyclicGroup.scaleUnit_pow p k) ∈
          SplitMetacyclicGroup.baseSubgroup (p ^ (k + 2)) p
            (ModularMaximalCyclicGroup.scaleUnit p k)
            (ModularMaximalCyclicGroup.scaleUnit_pow p k) := by
        have h1 : e (QuotientGroup.mk' Z b) ∈ SplitMetacyclicGroup.baseSubgroup (p ^ (k + 2)) p
            (ModularMaximalCyclicGroup.scaleUnit p k)
            (ModularMaximalCyclicGroup.scaleUnit_pow p k) := hbA
        rw [QuotientGroup.mk'_apply, hb_mk, e.apply_symm_apply] at h1
        exact h1
      rw [SplitMetacyclicGroup.mem_baseSubgroup_iff, SplitMetacyclicGroup.right_s] at hs_in_B
      have h10 : (1 : ZMod p) = 0 := congrArg Multiplicative.toAdd hs_in_B
      exact one_ne_zero h10
    have hA_sup_b : A ⊔ Subgroup.zpowers b = ⊤ := by
      have hlt : A < A ⊔ Subgroup.zpowers b := lt_of_le_of_ne le_sup_left fun heq ↦
        hb_not_A (heq.symm ▸ le_sup_right (α := Subgroup G) (Subgroup.mem_zpowers b))
      have hG_card : Nat.card G = p ^ (k + 4) := by
        have hmul := A.card_mul_index
        rw [hA_card, hA_idx, ← pow_succ] at hmul; exact hmul.symm
      obtain ⟨r, _, hr_eq⟩ := (Nat.dvd_prime_pow hp).mp
        (hG_card ▸ Subgroup.card_subgroup_dvd_card (A ⊔ Subgroup.zpowers b))
      have hr_gt : k + 3 < r :=
        (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hr_eq ▸ hA_card ▸ card_lt_of_lt hlt)
      exact Subgroup.eq_top_of_card_eq _ (by rw [hr_eq, show r = k + 4 by omega, hG_card])
    let W : Subgroup G := Subgroup.zpowers w
    have hconj_fix_W : ∀ x : G, Commute x w → x ∈ Subgroup.normalizer (W : Set G) := by
      intro x hxw
      rw [Subgroup.mem_normalizer_iff]
      intro g
      simp only [W, Subgroup.mem_zpowers_iff]
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨j, by rw [(hxw.zpow_right j).eq, mul_inv_cancel_right]⟩
      · rintro ⟨j, hj⟩
        refine ⟨j, ?_⟩
        have h1 : x⁻¹ * (x * g * x⁻¹) * x = g := by group
        rw [← hj, (hxw.inv_left.zpow_right j).eq, inv_mul_cancel_right] at h1
        exact h1
    have hW_norm : W.Normal := by
      have hle_norm : (A ⊔ Subgroup.zpowers b) ≤ Subgroup.normalizer (W : Set G) := by
        rw [← hA_sup]
        refine sup_le (sup_le (Subgroup.zpowers_le.mpr (hconj_fix_W a hw_comm_a)) ?_)
          (Subgroup.zpowers_le.mpr (hconj_fix_W b hw_comm_b))
        intro z' hz'
        exact hconj_fix_W z' (commute_of_mem_center (hZc hz') w).symm
      exact Subgroup.normalizer_eq_top_iff.mp (top_unique (hA_sup_b ▸ hle_norm))
    have hGW_comm : IsMulCommutative (G ⧸ W) := by
      let qW := QuotientGroup.mk' W
      have hcomm_ab : Commute (qW a) (qW b) := by
        rw [← commutatorElement_eq_one_iff_commute, ← commutatorElement_inv, inv_eq_one,
          ← map_commutatorElement, hba_eq_w, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact Subgroup.mem_zpowers w
      have hZ_q_cent : Z.map qW ≤ Subgroup.center (G ⧸ W) := by
        rintro _ ⟨z', hz', rfl⟩
        rw [Subgroup.mem_center_iff]
        intro y
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective W y
        rw [← map_mul, ← map_mul, (commute_of_mem_center (hZc hz') g).eq]
      have hgen_top : Subgroup.zpowers (qW a) ⊔ Subgroup.zpowers (qW b) ⊔ Z.map qW = ⊤ := by
        rw [eq_top_iff]
        intro x _
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective W x
        have hg_top : g ∈ Subgroup.zpowers a ⊔ Z ⊔ Subgroup.zpowers b := by
          rw [hA_sup, hA_sup_b]; trivial
        have hmap_le : (Subgroup.zpowers a ⊔ Z ⊔ Subgroup.zpowers b).map qW ≤
            Subgroup.zpowers (qW a) ⊔ Subgroup.zpowers (qW b) ⊔ Z.map qW := by
          rw [Subgroup.map_sup, Subgroup.map_sup, MonoidHom.map_zpowers, MonoidHom.map_zpowers]
          exact sup_le (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
            (le_sup_right.trans le_sup_left)
        exact hmap_le (Subgroup.mem_map_of_mem qW hg_top)
      let H_ab : Subgroup (G ⧸ W) := Subgroup.zpowers (qW a) ⊔ Subgroup.zpowers (qW b)
      have hH_ab_comm : IsMulCommutative H_ab := isMulCommutative_sup_zpowers hcomm_ab
      have hZ_norm : (Z.map qW).Normal := Subgroup.normal_of_le_center hZ_q_cent
      refine ⟨⟨fun x y ↦ ?_⟩⟩
      have hx : x ∈ (H_ab : Set (G ⧸ W)) * (Z.map qW : Set (G ⧸ W)) := by
        rw [← Subgroup.mul_normal H_ab (Z.map qW), show H_ab ⊔ Z.map qW = ⊤ from hgen_top]
        trivial
      have hy : y ∈ (H_ab : Set (G ⧸ W)) * (Z.map qW : Set (G ⧸ W)) := by
        rw [← Subgroup.mul_normal H_ab (Z.map qW), show H_ab ⊔ Z.map qW = ⊤ from hgen_top]
        trivial
      rcases Set.mem_mul.mp hx with ⟨hx₁, hhx₁, zx₁, hzx₁, rfl⟩
      rcases Set.mem_mul.mp hy with ⟨hy₁, hhy₁, zy₁, hzy₁, rfl⟩
      have hcomm12 : hx₁ * hy₁ = hy₁ * hx₁ :=
        congrArg Subtype.val (hH_ab_comm.is_comm.comm ⟨hx₁, hhx₁⟩ ⟨hy₁, hhy₁⟩)
      have hzx_c : ∀ t : G ⧸ W, t * zx₁ = zx₁ * t := Subgroup.mem_center_iff.mp (hZ_q_cent hzx₁)
      have hzy_c : ∀ t : G ⧸ W, t * zy₁ = zy₁ * t := Subgroup.mem_center_iff.mp (hZ_q_cent hzy₁)
      calc (hx₁ * zx₁) * (hy₁ * zy₁)
          = hx₁ * (zx₁ * hy₁) * zy₁ := by group
        _ = hx₁ * (hy₁ * zx₁) * zy₁ := by rw [(hzx_c hy₁).symm]
        _ = (hx₁ * hy₁) * (zx₁ * zy₁) := by group
        _ = (hy₁ * hx₁) * (zy₁ * zx₁) := by rw [hcomm12, hzy_c zx₁]
        _ = hy₁ * (hx₁ * zy₁) * zx₁ := by group
        _ = hy₁ * (zy₁ * hx₁) * zx₁ := by rw [hzy_c hx₁]
        _ = (hy₁ * zy₁) * (hx₁ * zx₁) := by group
    have hcomm_le_W : commutator G ≤ W :=
      (quotient_isMulCommutative_iff_commutator_le W).mp hGW_comm
    have hW_dvd : Nat.card W ∣ p := by
      rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one hw_pow_p
    have hsq_dvd : p ^ 2 ∣ p :=
      (hcomm_card_sq ▸ Subgroup.card_dvd_of_le hcomm_le_W).trans hW_dvd
    have hle := Nat.le_of_dvd hp.pos hsq_dvd
    have hp2 := hp.two_le
    nlinarith

end CentralQuotient

end Group
