module

public import PaperLib.GroupTheory.Subgroup.Cover.QuaternionRigidity
public import Mathlib.GroupTheory.Solvable

import PaperLib.GroupTheory.SpecificGroups.DihedralSubgroup
import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
import PaperLib.GroupTheory.Subgroup.Cover.Splitting

/-!
# Brodie's Subgroup-Cover Bounds and Classification of $p$-Groups with $\beta(P) \le 1$

Following Brodie's structural theory of irredundant proper subgroup covers, we establish general
cover-count lower bounds and solvability criteria, determine exact irredundant cover counts for
`Multiplicative (ZMod (p ^ n)) × Multiplicative (ZMod p)` and odd `ModularMaximalCyclicGroup p 0`,
prove $\beta(G) > 2$ for higher modular $p$-groups, dihedral $2$-groups ($D_{2 \cdot 2^k}$ with
$k \ge 2$), generalized quaternion $2$-groups ($Q_{2^{k+2}}$ with $k \ge 2$), and semidihedral
$2$-groups, and completely classify all finite $p$-groups satisfying $\beta(P) \le 1$ and
$\beta(P) = 1$.

## Main declarations

- `PaperLib.Group.two_le_irredundantSubgroupCoverCount_of_exists_abelian_not_le_center`:
  non-central noncyclic abelian subgroups force $\beta(G) \ge 2$.
- `PaperLib.Group.irredundantSubgroupCoverCount_eq_one_of_card_mul_prime`:
  every noncyclic group of order $p q$ ($p, q$ prime) has $\beta(G) = 1$.
- `PaperLib.Group.isSolvable_of_irredundantSubgroupCoverCount_le_three`:
  every finite group with $\beta(G) \le 3$ is solvable.
- `PaperLib.Group.irredundantSubgroupCoverCount_zmod_prime_pow_prod`:
  $\beta(\mathbb{Z}/p^n\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}) = n$ for prime $p$ and $n \ge 1$.
- `PaperLib.Group.irredundantSubgroupCoverCount_modularMaximalCyclicGroup_zero`:
  $\beta(\mathrm{Mod}_{p, 0}) = 2$ for every odd prime $p$.
- `PaperLib.Group.two_lt_irredundantSubgroupCoverCount_modularMaximalCyclicGroup_succ`,
  `PaperLib.Group.two_lt_irredundantSubgroupCoverCount_dihedralGroup_two_pow`,
  `PaperLib.Group.two_lt_irredundantSubgroupCoverCount_quaternionGroup_pow`,
  `PaperLib.Group.two_lt_irredundantSubgroupCoverCount_semidihedralGroup`:
  strict lower bounds $2 < \beta(G)$ for $\mathrm{Mod}_{p, k+1}$, $D_{2 \cdot 2^k}$
  (order $2^{k+1}$, $k \ge 2$), $Q_{2^{k+2}}$ (order $2^{k+2}$, $k \ge 2$), and $SD_k$.
- `PaperLib.IsPGroup.irredundantSubgroupCoverCount_le_one_iff`,
  `PaperLib.IsPGroup.irredundantSubgroupCoverCount_eq_one_iff`:
  complete classification of finite $p$-groups with $\beta(P) \le 1$ and $\beta(P) = 1$.
-/

public section

open Subgroup

/-! ### 1. General Cover-Count Lower Bounds and Solvability -/

namespace PaperLib.Group

open _root_.Group (IsMaximalCyclicSubgroup isMaximalCyclicSubgroup_iff)

section GeneralBounds

private lemma finite_subgroup_of_finite {G : Type*} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective _ SetLike.coe_injective

private lemma card_lt_of_lt_subgroup {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (h : H < K) : Nat.card H < Nat.card K := by
  classical
  have : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  convert Set.card_lt_card (SetLike.coe_ssubset_coe.mpr h)

private lemma isCoatom_of_isMaximalCyclic_not_mem_noncyclic {G : Type*} [Group G]
    (hG : ¬ IsCyclic G) {C : Subgroup G} (hC : IsMaximalCyclicSubgroup C)
    (hnot : ∀ K ∈ noncyclicCoverCandidates G, ¬ C ≤ K) : IsCoatom C := by
  refine ⟨fun htop ↦ hG (Subgroup.topEquiv.isCyclic.mp (htop ▸ hC.isCyclic)), fun K hCK ↦ ?_⟩
  by_contra hKtop
  have hKlt : K < ⊤ := lt_top_iff_ne_top.mpr hKtop
  by_cases hKcyc : IsCyclic K
  · exact hCK.ne (hC.eq_of_le hKcyc hCK.le)
  · exact hnot K ⟨hKlt, hKcyc, C, hC, hCK.le⟩ hCK.le

/-- If a finite group `G` contains a noncyclic abelian subgroup `V` that is not central
(`¬ V ≤ Subgroup.center G`), then $\beta(G) \ge 2$. -/
theorem two_le_irredundantSubgroupCoverCount_of_exists_abelian_not_le_center
    {G : Type*} [Group G] [Finite G] {V : Subgroup G} [IsMulCommutative V]
    (hnc : ¬ IsCyclic V) (hV : ¬ V ≤ Subgroup.center G) :
    2 ≤ irredundantSubgroupCoverCount G := by
  have hG : ¬ IsCyclic G := fun hc ↦ hnc (@Subgroup.isCyclic G _ hc V)
  obtain ⟨v, hvV, hvZ⟩ := Set.not_subset.mp hV
  let K : Subgroup G := Subgroup.centralizer ({v} : Set G)
  have hKlt : K < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hvZ <| Subgroup.mem_center_iff.mpr
    fun g ↦ Subgroup.mem_centralizer_singleton_iff.mp (show g ∈ K from htop ▸ Subgroup.mem_top g)
  have hVK : V ≤ K := fun x hx ↦ Subgroup.mem_centralizer_singleton_iff.mpr <|
    congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : V) ⟨v, hvV⟩)
  have hKnc : ¬ IsCyclic K := fun _ ↦ hnc (Subgroup.isCyclic_of_le hVK)
  obtain ⟨C, hC, hvC⟩ := exists_isMaximalCyclicSubgroup_zpowers_le v
  have hCK : C ≤ K := fun c hc ↦ by
    have : IsMulCommutative C := hC.isCyclic.isMulCommutative
    exact Subgroup.mem_centralizer_singleton_iff.mpr <|
      congrArg Subtype.val (mul_comm' (⟨c, hc⟩ : C) ⟨v, hvC (Subgroup.mem_zpowers v)⟩)
  have : Finite (Subgroup G) := finite_subgroup_of_finite
  have : Finite (noncyclicCoverCandidates G) := Set.Finite.to_subtype (Set.toFinite _)
  have hne : Nonempty (noncyclicCoverCandidates G) := ⟨⟨K, hKlt, hKnc, C, hC, hCK⟩⟩
  have hpos : 1 ≤ Nat.card (noncyclicCoverCandidates G) := Nat.card_pos
  have hlo := card_noncyclicCoverCandidates_add_one_le hG
  omega

/-- Every noncyclic finite group `G` whose order is a product of two (not necessarily distinct)
primes $p q$ satisfies $\beta(G) = 1$. -/
theorem irredundantSubgroupCoverCount_eq_one_of_card_mul_prime
    {G : Type*} [Group G] [Finite G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hcard : Nat.card G = p * q) (hnc : ¬ IsCyclic G) :
    irredundantSubgroupCoverCount G = 1 := by
  have hall : ∀ H : Subgroup G, H < ⊤ → IsCyclic H := fun H hHlt ↦ by
    have hdvd : Nat.card H ∣ p * q := hcard ▸ H.card_subgroup_dvd_card
    have hlt : Nat.card H < p * q := lt_of_le_of_ne
      (Nat.le_of_dvd (mul_pos hp.pos hq.pos) hdvd)
      fun heq ↦ hHlt.ne (Subgroup.eq_top_of_card_eq H (heq.trans hcard.symm))
    obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp hdvd
    rcases (Nat.dvd_prime hp).mp ha with ha1 | hap <;>
      rcases (Nat.dvd_prime hq).mp hb with hb1 | hbq
    · rw [ha1, hb1, one_mul] at hab
      have : Subsingleton H := Finite.card_le_one_iff_subsingleton.mp (by omega)
      exact isCyclic_of_subsingleton
    · rw [ha1, hbq, one_mul] at hab
      have : Fact q.Prime := ⟨hq⟩
      exact isCyclic_of_prime_card hab.symm
    · rw [hap, hb1, mul_one] at hab
      have : Fact p.Prime := ⟨hp⟩
      exact isCyclic_of_prime_card hab.symm
    · rw [hap, hbq] at hab
      exact absurd hab.symm hlt.ne
  have hemp : noncyclicCoverCandidates G = ∅ := by
    ext H; simp only [mem_noncyclicCoverCandidates_iff, Set.mem_empty_iff_false, iff_false]
    exact fun ⟨hHlt, hHnc, _⟩ ↦ hHnc (hall H hHlt)
  have hlo := card_noncyclicCoverCandidates_add_one_le hnc
  have hhi := irredundantSubgroupCoverCount_le_two_pow hnc
  have h0 : Nat.card (noncyclicCoverCandidates G) = 0 := by simp [hemp]
  rw [h0] at hlo hhi; omega

/-- Every finite group `G` with at most `3` irredundant proper subgroup covers ($\beta(G) \le 3$) is
solvable. -/
theorem isSolvable_of_irredundantSubgroupCoverCount_le_three
    {G : Type*} [Group G] [Finite G] (hβ : irredundantSubgroupCoverCount G ≤ 3) :
    _root_.Group.IsSolvable G := by
  by_cases hG : IsCyclic G
  · have : IsMulCommutative G := hG.isMulCommutative
    exact _root_.Group.isSolvable_of_comm fun a b ↦ mul_comm' a b
  · have : Finite (Subgroup G) := finite_subgroup_of_finite
    have hfin : (noncyclicCoverCandidates G).Finite := Set.toFinite _
    have hle2 : (noncyclicCoverCandidates G).ncard ≤ 2 := by
      rw [← Nat.card_coe_set_eq]
      have hlo := card_noncyclicCoverCandidates_add_one_le hG
      omega
    have hnocov : ¬ IsSubgroupCover (noncyclicCoverCandidates G) := fun hcov ↦
      absurd (three_le_ncard_of_isSubgroupCover hcov hfin) (by omega)
    have hex : ∃ g : G, ∀ H ∈ noncyclicCoverCandidates G, g ∉ H := by
      by_contra! hall
      exact hnocov ⟨fun _ hH ↦ hH.1, hall⟩
    obtain ⟨g, hg⟩ := hex
    obtain ⟨C, hC, hgC⟩ := exists_isMaximalCyclicSubgroup_zpowers_le g
    have hcoat : IsCoatom C := isCoatom_of_isMaximalCyclic_not_mem_noncyclic hG hC
      fun K hK hCK ↦ hg K hK (hCK (hgC (Subgroup.mem_zpowers g)))
    have : IsMulCommutative C := hC.isCyclic.isMulCommutative
    exact PaperLib.Group.isSolvable_of_isCoatom_isMulCommutative hcoat

end GeneralBounds

/-! ### 2. Exact Cover Count of $\mathbb{Z}/p^n\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$ -/

section ZModPrimePowProd

private lemma isCyclic_multiplicative_zmod (m : ℕ) : IsCyclic (Multiplicative (ZMod m)) :=
  ⟨⟨Multiplicative.ofAdd 1, fun x ↦ ⟨ZMod.cast (Multiplicative.toAdd x), by
    change Multiplicative.ofAdd 1 ^ (ZMod.cast (Multiplicative.toAdd x) : ℤ) = x
    apply Multiplicative.toAdd.injective
    simp [zsmul_eq_mul]⟩⟩⟩

private def zmodChainSubgroup (p n k : ℕ) :
    Subgroup (Multiplicative (ZMod (p ^ n)) × Multiplicative (ZMod p)) :=
  (Subgroup.zpowers (Multiplicative.ofAdd ((p : ZMod (p ^ n)) ^ k))).prod ⊤

private lemma mem_zpowers_ofAdd_p_pow_iff {p n k : ℕ} (hp : p.Prime) (hk : k ≤ n)
    (x : Multiplicative (ZMod (p ^ n))) :
    x ∈ Subgroup.zpowers (Multiplicative.ofAdd ((p : ZMod (p ^ n)) ^ k)) ↔
      p ^ k ∣ (Multiplicative.toAdd x).val := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ⟨(q : ℤ), ?_⟩⟩
  · have hadd : (z : ZMod (p ^ n)) * (p ^ k : ℕ) = Multiplicative.toAdd x := by
      have h1 := congrArg Multiplicative.toAdd hz
      simpa [zsmul_eq_mul] using h1
    have hcast := congrArg (ZMod.castHom (Nat.pow_dvd_pow p hk) (ZMod (p ^ k))) hadd
    rw [map_mul, map_natCast, ZMod.natCast_self, mul_zero,
      ← ZMod.natCast_zmod_val (Multiplicative.toAdd x), map_natCast] at hcast
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast.symm
  · apply Multiplicative.toAdd.injective
    simp only [zpow_natCast, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
    rw [← Nat.cast_pow, ← Nat.cast_mul, mul_comm q, ← hq, ZMod.natCast_zmod_val]

private lemma natCard_zpowers_ofAdd_p_pow {p n k : ℕ} (hp : p.Prime) (hk : k ≤ n) :
    Nat.card (Subgroup.zpowers (Multiplicative.ofAdd ((p : ZMod (p ^ n)) ^ k))) = p ^ (n - k) := by
  have hne : p ^ n ≠ 0 := pow_ne_zero n hp.ne_zero
  have : NeZero (p ^ n) := ⟨hne⟩
  rw [Nat.card_zpowers]
  change addOrderOf ((p : ZMod (p ^ n)) ^ k) = p ^ (n - k)
  rw [← Nat.cast_pow, ZMod.addOrderOf_coe (p ^ k) hne,
    Nat.gcd_eq_right (Nat.pow_dvd_pow p hk), Nat.pow_div hk hp.pos]

private lemma natCard_zmodChainSubgroup {p n k : ℕ} (hp : p.Prime) (hk : k ≤ n) :
    Nat.card (zmodChainSubgroup p n k) = p ^ (n - k + 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [zmodChainSubgroup, Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod,
    natCard_zpowers_ofAdd_p_pow hp hk, show Nat.card (⊤ : Subgroup (Multiplicative (ZMod p))) =
      Nat.card (Multiplicative (ZMod p)) from Subgroup.card_top,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, pow_succ]

private lemma subgroup_zmod_prime_pow_eq {p n : ℕ} (hp : p.Prime)
    (A : Subgroup (Multiplicative (ZMod (p ^ n)))) :
    ∃ k ≤ n, A = Subgroup.zpowers (Multiplicative.ofAdd ((p : ZMod (p ^ n)) ^ k)) := by
  have hne : p ^ n ≠ 0 := pow_ne_zero n hp.ne_zero
  have : NeZero (p ^ n) := ⟨hne⟩
  have hcardG : Nat.card (Multiplicative (ZMod (p ^ n))) = p ^ n := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  obtain ⟨m, hm, hmcard⟩ := (Nat.dvd_prime_pow hp).mp (hcardG ▸ A.card_subgroup_dvd_card)
  refine ⟨n - m, Nat.sub_le n m, Subgroup.eq_of_le_of_card_ge (fun a ha ↦ ?_) ?_⟩
  · rw [mem_zpowers_ofAdd_p_pow_iff hp (Nat.sub_le n m)]
    have hpow : a ^ (p ^ m) = 1 := by
      have hdvd := orderOf_dvd_natCard (⟨a, ha⟩ : A)
      rw [Subgroup.orderOf_mk, hmcard] at hdvd
      exact orderOf_dvd_iff_pow_eq_one.mp hdvd
    have hadd : ((p ^ m * (Multiplicative.toAdd a).val : ℕ) : ZMod (p ^ n)) = 0 := by
      have h1 := congrArg Multiplicative.toAdd hpow
      simpa [nsmul_eq_mul] using h1
    have hdvd_mul := (ZMod.natCast_eq_zero_iff _ _).mp hadd
    have hpow_eq : p ^ n = p ^ m * p ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' hm]
    exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos m)).mp
      (Nat.dvd_trans (dvd_of_eq hpow_eq.symm) hdvd_mul)
  · rw [natCard_zpowers_ofAdd_p_pow hp (Nat.sub_le n m), hmcard, show n - (n - m) = m by omega]

private lemma isMaximalCyclic_zpowers_zero_one {p n : ℕ} (hp : p.Prime) :
    IsMaximalCyclicSubgroup (Subgroup.zpowers
      ((1 : Multiplicative (ZMod (p ^ n))),
        Multiplicative.ofAdd (1 : ZMod p))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : Finite (Multiplicative (ZMod (p ^ n))) := Finite.of_equiv _ Multiplicative.ofAdd
  refine isMaximalCyclicSubgroup_iff.mpr ⟨Subgroup.isCyclic_zpowers _, fun K hK hCK ↦ ?_⟩
  refine le_antisymm hCK ?_
  obtain ⟨⟨⟨a₁, a₂⟩, haK⟩, hgen⟩ := IsCyclic.exists_generator (α := K)
  have hmem : (⟨(1, Multiplicative.ofAdd (1 : ZMod p)),
      hCK (Subgroup.mem_zpowers _)⟩ : K) ∈ Subgroup.zpowers (⟨(a₁, a₂), haK⟩ : K) :=
    hgen _
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hz1 : a₁ ^ z = 1 := congrArg (fun u : K ↦ u.1.1) hz
  have hz2 : a₂ ^ z = Multiplicative.ofAdd (1 : ZMod p) := congrArg (fun u : K ↦ u.1.2) hz
  have hz_not_dvd : ¬ ((p : ℤ) ∣ z) := fun ⟨q, hq⟩ ↦ by
    have h2 := congrArg Multiplicative.toAdd hz2
    simp only [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, hq, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul] at h2
    exact hp.not_dvd_one ((ZMod.natCast_eq_zero_iff 1 p).mp (by simpa using h2.symm))
  have hcard1 : Nat.card (Multiplicative (ZMod (p ^ n))) = p ^ n := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hp).mp (hcard1 ▸ orderOf_dvd_natCard a₁)
  have hr0 : r = 0 := by
    by_contra hrne
    have hpdvd : p ∣ orderOf a₁ := hr ▸ dvd_pow_self p hrne
    exact hz_not_dvd (dvd_trans (Int.natCast_dvd_natCast.mpr hpdvd)
      (orderOf_dvd_iff_zpow_eq_one.mpr hz1))
  have ha1 : a₁ = 1 := orderOf_eq_one_iff.mp (by rw [hr, hr0, pow_zero])
  intro x hxK
  obtain ⟨w, hw⟩ := Subgroup.mem_zpowers_iff.mp (hgen ⟨x, hxK⟩)
  have hx1 : x.1 = 1 := by
    have hfst : a₁ ^ w = x.1 := by
      simpa [Subgroup.coe_zpow] using congrArg (fun u : K ↦ u.1.1) hw
    rwa [ha1, one_zpow, eq_comm] at hfst
  refine Subgroup.mem_zpowers_iff.mpr ⟨((Multiplicative.toAdd x.2).val : ℤ),
    Prod.ext (by simp [hx1]) ?_⟩
  apply Multiplicative.toAdd.injective
  simp [zsmul_eq_mul]

/-- **Brodie's formula for $\mathbb{Z}/p^n\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$**: for any
prime $p$ and $n \ge 1$, the irredundant subgroup cover count of
`Multiplicative (ZMod (p ^ n)) × Multiplicative (ZMod p)` equals `n`. -/
theorem irredundantSubgroupCoverCount_zmod_prime_pow_prod {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    irredundantSubgroupCoverCount
      (Multiplicative (ZMod (p ^ n)) × Multiplicative (ZMod p)) = n := by
  let G := Multiplicative (ZMod (p ^ n)) × Multiplicative (ZMod p)
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : Finite (Multiplicative (ZMod (p ^ n))) := Finite.of_equiv _ Multiplicative.ofAdd
  have : Finite (Multiplicative (ZMod p)) := Finite.of_equiv _ Multiplicative.ofAdd
  have : Finite (Subgroup G) := finite_subgroup_of_finite
  have hcardG : Nat.card G = p ^ (n + 1) := by
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, Nat.card_zmod, pow_succ]
  have hGnc : ¬ IsCyclic G := fun hcyc ↦ by
    have hcop := (_root_.Group.isCyclic_prod_iff.mp hcyc).2.2
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, Nat.card_zmod] at hcop
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow_self p (by omega)) dvd_rfl)
  have hcand_eq : noncyclicCoverCandidates G = zmodChainSubgroup p n '' Set.Ico 1 n := by
    ext H
    rw [mem_noncyclicCoverCandidates_iff, Set.mem_image]
    constructor
    · rintro ⟨hHlt, hHnc, _⟩
      let B : Subgroup (Multiplicative (ZMod p)) :=
        (H ⊓ (⊥ : Subgroup (Multiplicative (ZMod (p ^ n)))).prod ⊤).map (MonoidHom.snd _ _)
      have hBdvd : Nat.card B ∣ p := by
        simpa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] using
          B.card_subgroup_dvd_card
      have hBtop : B = ⊤ := by
        rcases (Nat.dvd_prime hp).mp hBdvd with hB1 | hBp
        · exfalso
          have hBbot : B = ⊥ := Subgroup.eq_bot_of_card_eq B hB1
          let f : H →* Multiplicative (ZMod (p ^ n)) := (MonoidHom.fst _ _).domRestrict H
          have hfinj : Function.Injective f := (injective_iff_map_eq_one f).mpr fun ⟨x, hxH⟩ hx ↦ by
            have hx1 : x.1 = 1 := hx
            have hx2B : x.2 ∈ B := ⟨x, ⟨hxH, hx1, trivial⟩, rfl⟩
            have hx2 : x.2 = 1 := Subgroup.mem_bot.mp (hBbot ▸ hx2B)
            exact Subtype.ext (Prod.ext hx1 hx2)
          have : IsCyclic (Multiplicative (ZMod (p ^ n))) := isCyclic_multiplicative_zmod (p ^ n)
          exact hHnc (isCyclic_of_surjective (MonoidHom.ofInjective hfinj).symm
            (MulEquiv.surjective _))
        · exact Subgroup.eq_top_of_card_eq B
            (by rw [hBp, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
      have hsnd_mem : ∀ y : Multiplicative (ZMod p), (1, y) ∈ H := fun y ↦ by
        obtain ⟨u, ⟨huH, hu1, _⟩, huy⟩ := hBtop.symm ▸ Subgroup.mem_top y
        have hu1' : u.1 = 1 := hu1
        rwa [show (1, y) = u from Prod.ext hu1'.symm huy.symm]
      let A : Subgroup (Multiplicative (ZMod (p ^ n))) := H.map (MonoidHom.fst _ _)
      have hH_prod : H = A.prod ⊤ := le_antisymm
        (fun x hx ↦ ⟨⟨x, hx, rfl⟩, trivial⟩)
        (fun ⟨x, y⟩ ⟨⟨⟨x', y'⟩, hxyH, hxx'⟩, _⟩ ↦ by
          change x' = x at hxx'
          subst hxx'
          have hmul : (x', y') * (1, y'⁻¹ * y) = (x', y) := Prod.ext (mul_one x')
            (mul_inv_cancel_left y' y)
          exact hmul ▸ mul_mem hxyH (hsnd_mem (y'⁻¹ * y)))
      obtain ⟨k, hkn, hAk⟩ := subgroup_zmod_prime_pow_eq hp A
      have hHk : zmodChainSubgroup p n k = H := by rw [zmodChainSubgroup, ← hAk, ← hH_prod]
      refine ⟨k, ⟨?_, ?_⟩, hHk⟩
      · by_contra hk0
        have hk_eq0 : k = 0 := by omega
        rw [hk_eq0] at hAk
        have hAtop : A = ⊤ := top_unique fun u _ ↦ by
          rw [hAk, mem_zpowers_ofAdd_p_pow_iff hp (Nat.zero_le n)]
          simp
        rw [hAtop, Subgroup.top_prod_top] at hH_prod
        exact hHlt.ne hH_prod
      · by_contra hkn'
        have hk_eqn : k = n := by omega
        have hAcard : Nat.card A = 1 := by
          rw [hAk, natCard_zpowers_ofAdd_p_pow hp hkn, hk_eqn, Nat.sub_self, pow_zero]
        have hAbot : A = ⊥ := Subgroup.eq_bot_of_card_eq A hAcard
        have : IsCyclic (Multiplicative (ZMod p)) := isCyclic_multiplicative_zmod p
        let e : (⊤ : Subgroup (Multiplicative (ZMod p))) ≃* H :=
          { toFun := fun y ↦ ⟨(1, y.1), hH_prod ▸ ⟨hAbot ▸ Subgroup.mem_bot.mpr rfl, trivial⟩⟩
            invFun := fun z ↦ ⟨z.1.2, trivial⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun ⟨⟨_, _⟩, hz⟩ ↦ by
              have hz1 : _ = (1 : Multiplicative (ZMod (p ^ n))) :=
                Subgroup.mem_bot.mp (hAbot ▸ (hH_prod ▸ hz).1)
              exact Subtype.ext (Prod.ext hz1.symm rfl)
            map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext (mul_one 1).symm rfl) }
        exact hHnc (isCyclic_of_surjective e e.surjective)
    · rintro ⟨k, ⟨hk1, hkn⟩, rfl⟩
      have hHlt : zmodChainSubgroup p n k < ⊤ := by
        refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
        have hc := congrArg (fun K : Subgroup G ↦ Nat.card K) htop
        rw [natCard_zmodChainSubgroup hp (by omega), Subgroup.card_top, hcardG] at hc
        have := Nat.pow_right_injective hp.two_le hc
        omega
      have hHnc : ¬ IsCyclic (zmodChainSubgroup p n k) := fun hcyc ↦ by
        have : IsCyclic ↥(zmodChainSubgroup p n k) := hcyc
        have hcyc_prod : IsCyclic (↥(Subgroup.zpowers (Multiplicative.ofAdd
            ((p : ZMod (p ^ n)) ^ k))) × ↥(⊤ : Subgroup (Multiplicative (ZMod p)))) :=
          (Subgroup.prodEquiv (Subgroup.zpowers (Multiplicative.ofAdd ((p : ZMod (p ^ n)) ^ k)))
            (⊤ : Subgroup (Multiplicative (ZMod p)))).isCyclic.mp this
        have hcop := (_root_.Group.isCyclic_prod_iff.mp hcyc_prod).2.2
        rw [natCard_zpowers_ofAdd_p_pow hp (by omega), Subgroup.card_top,
          Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hcop
        exact hp.not_dvd_one (hcop.gcd_eq_one ▸
          Nat.dvd_gcd (dvd_pow_self p (by omega)) dvd_rfl)
      exact ⟨hHlt, hHnc, _, isMaximalCyclic_zpowers_zero_one hp,
        Subgroup.zpowers_le.mpr ⟨one_mem _, trivial⟩⟩
  have hinj : Set.InjOn (zmodChainSubgroup p n) (Set.Ico 1 n) := by
    rintro k₁ ⟨_hk1_lo, hk1_hi⟩ k₂ ⟨_hk2_lo, hk2_hi⟩ heq
    have hc := congrArg (fun K : Subgroup G ↦ Nat.card K) heq
    rw [natCard_zmodChainSubgroup hp hk1_hi.le, natCard_zmodChainSubgroup hp hk2_hi.le] at hc
    have hexp := Nat.pow_right_injective hp.two_le hc
    omega
  have hcard_cand : Nat.card (noncyclicCoverCandidates G) = n - 1 := by
    have hico : Set.Ico 1 n = (Finset.Ico 1 n : Set ℕ) := by ext; simp
    rw [Nat.card_coe_set_eq, hcand_eq, hinj.ncard_image, hico,
      Set.ncard_coe_finset, Nat.card_Ico]
  have hβ_eq := (irredundantSubgroupCoverCount_eq_add_one_iff hGnc).mpr fun H₁ hH₁ H₂ hH₂ hne ↦ by
    rw [hcand_eq] at hH₁ hH₂
    obtain ⟨k₁, hk₁, rfl⟩ := hH₁
    obtain ⟨k₂, hk₂, rfl⟩ := hH₂
    have hle : ∀ {a b : ℕ}, a ≤ n → b ≤ n → a ≤ b →
        zmodChainSubgroup p n b ≤ zmodChainSubgroup p n a := fun ha hb hab ⟨x, y⟩ ⟨hx, hy⟩ ↦ by
      dsimp only [zmodChainSubgroup] at hx ⊢
      exact ⟨(mem_zpowers_ofAdd_p_pow_iff hp ha x).mpr
        (dvd_trans (Nat.pow_dvd_pow p hab) ((mem_zpowers_ofAdd_p_pow_iff hp hb x).mp hx)), hy⟩
    intro hirr
    obtain ⟨_, hsep⟩ := isIrredundantSubgroupCover_iff_exists_mem_notMem.mp hirr
    rcases le_total k₁ k₂ with hk12 | hk21
    · obtain ⟨g, hg2, hgnot⟩ := hsep (zmodChainSubgroup p n k₂) (Or.inl (by simp))
      exact hgnot (zmodChainSubgroup p n k₁) (Or.inl (by simp)) hne
        (hle hk₁.2.le hk₂.2.le hk12 hg2)
    · obtain ⟨g, hg1, hgnot⟩ := hsep (zmodChainSubgroup p n k₁) (Or.inl (by simp))
      exact hgnot (zmodChainSubgroup p n k₂) (Or.inl (by simp)) hne.symm
        (hle hk₂.2.le hk₁.2.le hk21 hg1)
  rw [hβ_eq, hcard_cand]
  omega

end ZModPrimePowProd

/-! ### 3. Cover Counts of Modular, Dihedral, Quaternion, and Semidihedral Groups -/

section SpecificFamilies

private def orderDivPSubgroup {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Subgroup (ModularMaximalCyclicGroup p 0) where
  carrier := {g | g ^ p = 1}
  one_mem' := one_pow p
  mul_mem' {x y} hx hy := by
    have : NeZero p := ⟨hp.ne_zero⟩
    have hodd : Odd p := hp.odd_of_ne_two hp2
    change x ^ p = 1 at hx; change y ^ p = 1 at hy; change (x * y) ^ p = 1
    have h_iff : ∀ g : ModularMaximalCyclicGroup p 0,
        g ^ p = 1 ↔ (p : ZMod (p ^ 2)) * Multiplicative.toAdd g.left = 0 := fun g ↦ by
      rw [ModularMaximalCyclicGroup.pow_of_odd hodd g, ← map_one SemidirectProduct.inl,
        SemidirectProduct.inl_injective.eq_iff, ← ofAdd_zero,
        Multiplicative.ofAdd.injective.eq_iff]
    rw [h_iff] at hx hy ⊢
    rw [SemidirectProduct.mul_left, toAdd_mul, SplitMetacyclicGroup.action_apply_toAdd,
      ZMod.cast_eq_val, zpow_natCast, ModularMaximalCyclicGroup.val_scaleUnit_pow, pow_one]
    have hp2_zero : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) ^ 1 = 0 := by
      rw [pow_one, ← sq, ← Nat.cast_pow, ZMod.natCast_self]
    linear_combination hx + hy + ((Multiplicative.toAdd x.right).val : ZMod (p ^ 2)) *
      Multiplicative.toAdd y.left * hp2_zero
  inv_mem' {x} hx := by
    change x ^ p = 1 at hx; change x⁻¹ ^ p = 1; rw [inv_pow, hx, inv_one]

/-- For every odd prime $p$, the modular maximal-cyclic group `ModularMaximalCyclicGroup p 0` (of
order $p^3$) has irredundant subgroup cover count $\beta(\mathrm{Mod}_{p, 0}) = 2$. -/
theorem irredundantSubgroupCoverCount_modularMaximalCyclicGroup_zero
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    irredundantSubgroupCoverCount (ModularMaximalCyclicGroup p 0) = 2 := by
  let G := ModularMaximalCyclicGroup p 0
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Finite G := ModularMaximalCyclicGroup.finite hp 0
  have hcardG : Nat.card G = p ^ 3 := ModularMaximalCyclicGroup.nat_card p 0
  have hGnc : ¬ IsCyclic G :=
    fun h ↦ ModularMaximalCyclicGroup.not_isMulCommutative hp 0 h.isMulCommutative
  let Ω : Subgroup G := orderDivPSubgroup hp hp2
  have hΩ_lt : Ω < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
    ModularMaximalCyclicGroup.genU_pow_prime_ne_one (p := p)
      (show ModularMaximalCyclicGroup.genU p ∈ Ω from htop ▸ Subgroup.mem_top _)
  have hcomm_le : commutator G ≤ Ω := by
    rw [ModularMaximalCyclicGroup.commutator_eq_zpowers, Subgroup.zpowers_le]
    change (SemidirectProduct.inl (Multiplicative.ofAdd ((p : ZMod (p ^ 2)) ^ 1)) : G) ^ p = 1
    rw [pow_one, ← map_pow, ← map_one SemidirectProduct.inl]
    congr 1; apply Multiplicative.toAdd.injective
    simp only [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul]
    rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
  have hv_mem : ModularMaximalCyclicGroup.genV p ∈ Ω := ModularMaximalCyclicGroup.genV_pow p
  have hv_not_comm : ModularMaximalCyclicGroup.genV p ∉ commutator G := fun hmem ↦ by
    rw [ModularMaximalCyclicGroup.commutator_eq_zpowers,
      SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff] at hmem
    obtain ⟨i, hi⟩ := hmem
    have hr := congrArg SemidirectProduct.right hi
    simp only [ModularMaximalCyclicGroup.right_genV, SemidirectProduct.right_inl] at hr
    exact one_ne_zero (Multiplicative.ofAdd.injective hr)
  have hcomm_lt : commutator G < Ω := lt_of_le_of_ne hcomm_le fun heq ↦
    hv_not_comm (heq ▸ hv_mem)
  have hcardΩ : Nat.card Ω = p ^ 2 := by
    have hcard_comm : Nat.card (commutator G) = p :=
      ModularMaximalCyclicGroup.natCard_commutator hp 0
    have hlo : p < Nat.card Ω := by
      have hlt := card_lt_of_lt_subgroup hcomm_lt
      omega
    have hhi : Nat.card Ω < p ^ 3 := by
      have h := card_lt_of_lt_subgroup hΩ_lt
      rwa [Subgroup.card_top, hcardG] at h
    obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hp).mp (hcardG ▸ Ω.card_subgroup_dvd_card)
    have h1r : 1 < r := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by simpa [hr] using hlo)
    have hr3 : r < 3 := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by simpa [hr] using hhi)
    rw [hr, show r = 2 by omega]
  have hΩ_nc : ¬ IsCyclic Ω := fun hcyc ↦ by
    obtain ⟨⟨z, hz⟩, hzgen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
    have hz_pow : z ^ p = 1 := hz
    have hle : Nat.card Ω ≤ p := by
      rw [← Subgroup.card_top, ← hzgen, Nat.card_zpowers]
      exact orderOf_le_of_pow_eq_one hp.pos (Subtype.ext hz_pow)
    rw [hcardΩ] at hle
    nlinarith [hp.one_lt]
  have hv_ord : orderOf (ModularMaximalCyclicGroup.genV p) = p :=
    orderOf_eq_prime (ModularMaximalCyclicGroup.genV_pow p) fun h1 ↦ by
      have hr := congrArg SemidirectProduct.right h1
      simp only [ModularMaximalCyclicGroup.right_genV, SemidirectProduct.one_right] at hr
      exact one_ne_zero (Multiplicative.ofAdd.injective hr)
  have hcand_eq : noncyclicCoverCandidates G = {Ω} := by
    ext H; rw [mem_noncyclicCoverCandidates_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hHlt, hHnc, _⟩ ↦ ?_, fun heq ↦ ?_⟩
    · have h1 : Nat.card H ≠ 1 := fun h1' ↦ by
        have : Subsingleton H := Finite.card_le_one_iff_subsingleton.mp h1'.le
        exact hHnc isCyclic_of_subsingleton
      have hp' : Nat.card H ≠ p := fun hp'' ↦ hHnc (isCyclic_of_prime_card hp'')
      have hhi : Nat.card H < p ^ 3 := by
        have h := card_lt_of_lt_subgroup hHlt
        rwa [Subgroup.card_top, hcardG] at h
      obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hp).mp (hcardG ▸ H.card_subgroup_dvd_card)
      have hr2 : r = 2 := by
        have hr3 : r < 3 := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by simpa [hr] using hhi)
        rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
        · exact absurd (by simpa using hr) h1
        · exact absurd (by simpa using hr) hp'
        · rfl
      have hcardH : Nat.card H = p ^ 2 := by rw [hr, hr2]
      refine Subgroup.eq_of_le_of_card_ge (fun g hg ↦ ?_) (by rw [hcardH, hcardΩ])
      change g ^ p = 1; by_contra hgp
      have hdvd : orderOf g ∣ p ^ 2 := by
        have h := orderOf_dvd_natCard (⟨g, hg⟩ : H)
        rwa [Subgroup.orderOf_mk, hcardH] at h
      obtain ⟨s, hs2, hs⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      have hs2' : s = 2 := by
        by_contra hsne
        have hs1 : s ≤ 1 := by omega
        exact hgp (orderOf_dvd_iff_pow_eq_one.mp
          (dvd_trans (dvd_of_eq hs) (by simpa using Nat.pow_dvd_pow p hs1)))
      have hord_g : orderOf g = p ^ 2 := by rw [hs, hs2']
      exact hHnc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨⟨g, hg⟩, Subgroup.eq_top_of_card_eq _
        (by rw [Nat.card_zpowers, Subgroup.orderOf_mk, hord_g, hcardH])⟩)
    · rw [heq]
      obtain ⟨C, hC, hvC⟩ :=
        exists_isMaximalCyclicSubgroup_zpowers_le (ModularMaximalCyclicGroup.genV p)
      have hClt : C < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
        hGnc (Subgroup.topEquiv.isCyclic.mp (htop ▸ hC.isCyclic))
      have hChi : Nat.card C < p ^ 3 := by
        have h := card_lt_of_lt_subgroup hClt
        rwa [Subgroup.card_top, hcardG] at h
      have hp_dvd : p ∣ Nat.card C := by
        have h := Subgroup.card_dvd_of_le hvC
        rwa [Nat.card_zpowers, hv_ord] at h
      obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hp).mp (hcardG ▸ C.card_subgroup_dvd_card)
      have hr1 : r = 1 := by
        have hr3 : r < 3 := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by simpa [hr] using hChi)
        have hr_pos : 1 ≤ r := by
          by_contra hr0
          have hr_eq0 : r = 0 := by omega
          rw [hr, hr_eq0, pow_zero] at hp_dvd
          exact hp.not_dvd_one hp_dvd
        rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl
        · rfl
        · exfalso
          have hcardC : Nat.card C = p ^ 2 := hr
          obtain ⟨⟨z, hz⟩, hzgen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hC.isCyclic
          have hz_ord : orderOf z = p ^ 2 := by
            rw [← Subgroup.orderOf_mk z hz, ← Nat.card_zpowers, hzgen, Subgroup.card_top, hcardC]
          obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp
            (hzgen.symm ▸ Subgroup.mem_top (⟨ModularMaximalCyclicGroup.genV p,
              hvC (Subgroup.mem_zpowers _)⟩ : C))
          have hv_z : z ^ t = ModularMaximalCyclicGroup.genV p := congrArg Subtype.val ht
          have hzp_eq1 : z ^ (t * (p : ℤ)) = 1 := by
            rw [zpow_mul, hv_z, zpow_natCast, ModularMaximalCyclicGroup.genV_pow]
          have hdvd_tp : ((p ^ 2 : ℕ) : ℤ) ∣ t * (p : ℤ) :=
            hz_ord ▸ orderOf_dvd_iff_zpow_eq_one.mpr hzp_eq1
          have hpdvd_t : (p : ℤ) ∣ t := by
            rw [sq, Nat.cast_mul, mul_comm (p : ℤ) (p : ℤ)] at hdvd_tp
            exact (Int.mul_dvd_mul_iff_right (Int.natCast_ne_zero.mpr hp.ne_zero)).mp hdvd_tp
          obtain ⟨q, hq⟩ := hpdvd_t
          have hzp : (z ^ p).right = 1 := by
            rw [ModularMaximalCyclicGroup.pow_of_odd (hp.odd_of_ne_two hp2),
              SemidirectProduct.right_inl]
          have hvr : (ModularMaximalCyclicGroup.genV p).right = 1 := by
            rw [← hv_z, hq, zpow_mul, zpow_natCast,
              show ((z ^ p) ^ q).right = (z ^ p).right ^ q from
                map_zpow SemidirectProduct.rightHom (z ^ p) q,
              hzp, one_zpow]
          simp only [ModularMaximalCyclicGroup.right_genV] at hvr
          exact one_ne_zero (Multiplicative.ofAdd.injective hvr)
      have hC_eq : Subgroup.zpowers (ModularMaximalCyclicGroup.genV p) = C :=
        Subgroup.eq_of_le_of_card_ge hvC (by rw [Nat.card_zpowers, hv_ord, hr, hr1, pow_one])
      exact ⟨hΩ_lt, hΩ_nc, C, hC, hC_eq ▸ Subgroup.zpowers_le.mpr hv_mem⟩
  refine irredundantSubgroupCoverCount_eq_two_iff.mpr ⟨hGnc, ?_⟩
  rw [hcand_eq]; exact Nat.card_unique

/-- For every prime $p$ and $k \in \mathbb{N}$, `ModularMaximalCyclicGroup p (k + 1)` has
irredundant subgroup cover count strictly greater than `2`. -/
theorem two_lt_irredundantSubgroupCoverCount_modularMaximalCyclicGroup_succ
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    2 < irredundantSubgroupCoverCount (ModularMaximalCyclicGroup p (k + 1)) := by
  let G := ModularMaximalCyclicGroup p (k + 1)
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (k + 3)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : Finite G := ModularMaximalCyclicGroup.finite hp (k + 1)
  have hGnc : ¬ IsCyclic G :=
    fun h ↦ ModularMaximalCyclicGroup.not_isMulCommutative hp (k + 1) h.isMulCommutative
  let N : Subgroup G := commutator G
  have hQ_eq : irredundantSubgroupCoverCount (G ⧸ N) = k + 2 := by
    let e : G ⧸ N ≃* Multiplicative (ZMod (p ^ (k + 2))) × Multiplicative (ZMod p) :=
      (QuotientGroup.quotientMulEquivOfEq (rfl : N = commutator G)).trans
        (ModularMaximalCyclicGroup.abelianizationMulEquiv p (k + 1))
    rw [PaperLib.MulEquiv.irredundantSubgroupCoverCount_eq e,
      irredundantSubgroupCoverCount_zmod_prime_pow_prod hp (by omega : 1 ≤ k + 2)]
  have hne : irredundantSubgroupCoverCount G ≠ irredundantSubgroupCoverCount (G ⧸ N) := by
    rw [ne_eq, irredundantSubgroupCoverCount_eq_quotient_iff hGnc N,
      PaperLib.Subgroup.isCyclicallyEmbedded_iff]
    intro hce
    let s : G := SplitMetacyclicGroup.s (p ^ (k + 3)) p
      (ModularMaximalCyclicGroup.scaleUnit p (k + 1))
      (ModularMaximalCyclicGroup.scaleUnit_pow p (k + 1))
    have hs_pow : s ^ p = 1 := by
      dsimp only [s]
      rw [SplitMetacyclicGroup.s_def, ← map_pow, ← map_one SemidirectProduct.inr]
      congr 1; apply Multiplicative.toAdd.injective; simp [nsmul_eq_mul]
    have hs_notN : s ∉ N := fun hsN ↦ by
      rw [show N = commutator G from rfl, ModularMaximalCyclicGroup.commutator_eq_zpowers,
        SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff] at hsN
      obtain ⟨i, hi⟩ := hsN
      have hr := congrArg SemidirectProduct.right hi
      simp only [s, SplitMetacyclicGroup.right_s, SemidirectProduct.right_inl] at hr
      exact hp.not_dvd_one ((ZMod.natCast_eq_zero_iff 1 p).mp
        (by simpa using Multiplicative.ofAdd.injective hr))
    let L : Subgroup G := N ⊔ Subgroup.zpowers s
    have hLcyc : IsCyclic L := hce s
    have : IsMulCommutative L := hLcyc.isMulCommutative
    have hcardN : Nat.card N = p := ModularMaximalCyclicGroup.natCard_commutator hp (k + 1)
    have hN_lt_L : N < L := lt_of_le_of_ne le_sup_left fun heq ↦
      hs_notN (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers s))
    have hp_lt_L : p < Nat.card L := by
      have hlt := card_lt_of_lt_subgroup hN_lt_L
      omega
    have hpow_p : ∀ x ∈ L, x ^ p = 1 := by
      intro x hx
      have hx' : x ∈ Subgroup.closure ((N : Set G) ∪ (Subgroup.zpowers s : Set G)) := by
        simpa only [L, Subgroup.sup_eq_closure] using hx
      clear hx
      induction hx' using Subgroup.closure_induction with
      | mem z hz =>
        rcases hz with hzN | hzs
        · have hord : orderOf z ∣ Nat.card N := by
            simpa only [Subgroup.orderOf_mk] using orderOf_dvd_natCard (⟨z, hzN⟩ : N)
          exact orderOf_dvd_iff_pow_eq_one.mp (dvd_trans hord (dvd_of_eq hcardN))
        · obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hzs
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hs_pow, one_zpow]
      | one => exact one_pow p
      | mul a b ha hb hpa hpb =>
        have haL : a ∈ L := by dsimp only [L]; rw [Subgroup.sup_eq_closure]; exact ha
        have hbL : b ∈ L := by dsimp only [L]; rw [Subgroup.sup_eq_closure]; exact hb
        have hcomm : Commute a b := congrArg Subtype.val (mul_comm' (⟨a, haL⟩ : L) ⟨b, hbL⟩)
        rw [hcomm.mul_pow, hpa, hpb, one_mul]
      | inv a _ hpa => rw [inv_pow, hpa, inv_one]
    obtain ⟨⟨g, hgL⟩, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hLcyc
    have hg_pow : (⟨g, hgL⟩ : L) ^ p = 1 := Subtype.ext (hpow_p g hgL)
    have hLle : Nat.card L ≤ p := by
      rw [← Subgroup.card_top, ← hg, Nat.card_zpowers]
      exact orderOf_le_of_pow_eq_one hp.pos hg_pow
    omega
  have hlt : irredundantSubgroupCoverCount (G ⧸ N) < irredundantSubgroupCoverCount G :=
    lt_of_le_of_ne (irredundantSubgroupCoverCount_quotient_le N) hne.symm
  exact lt_of_le_of_lt (by omega : 2 ≤ k + 2) (hQ_eq ▸ hlt)

private lemma mem_zpowers_dihedralSr_iff {n : ℕ} {j : ZMod n} {x : DihedralGroup n} :
    x ∈ Subgroup.zpowers (DihedralGroup.sr j) ↔ x = 1 ∨ x = DihedralGroup.sr j := by
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨z, rfl⟩
    have hsq : DihedralGroup.sr j ^ (2 : ℤ) = 1 := by
      change DihedralGroup.sr j ^ ((2 : ℕ) : ℤ) = 1
      rw [zpow_natCast, ← DihedralGroup.orderOf_sr, pow_orderOf_eq_one]
    rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left
      rw [← two_mul, zpow_mul, hsq, one_zpow]
    · right
      rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩

private lemma isMaximalCyclic_dihedralGroup_zpowers_sr {n : ℕ} (hn : 0 < n) (j : ZMod n) :
    IsMaximalCyclicSubgroup (Subgroup.zpowers (DihedralGroup.sr j)) := by
  have : NeZero n := ⟨hn.ne'⟩
  refine isMaximalCyclicSubgroup_iff.mpr ⟨Subgroup.isCyclic_zpowers _, fun K hK hCK ↦ ?_⟩
  have hnot_rot : ¬ K ≤ TauCeti.dihedralRotations n := fun hle ↦
    TauCeti.sr_notMem_dihedralRotations j (hle (hCK (Subgroup.mem_zpowers _)))
  obtain ⟨hd, j', hj', hKeq⟩ := DihedralGroup.subgroup_closure_r_sr hn hnot_rot
  set d := Nat.card ↥(K ⊓ TauCeti.dihedralRotations n)
  have hd_dvd_two : d ∣ 2 := by
    have hr_mem : DihedralGroup.r ((n / d : ℕ) : ZMod n) ∈ K :=
      hKeq ▸ Subgroup.subset_closure (by simp)
    have : IsMulCommutative K := hK.isMulCommutative
    have hcomm := congrArg Subtype.val
      (mul_comm' (⟨DihedralGroup.sr j', hj'⟩ : K)
        (⟨DihedralGroup.r ((n / d : ℕ) : ZMod n), hr_mem⟩ : K))
    simp only [Subgroup.coe_mul] at hcomm
    rw [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr.injEq] at hcomm
    have h2 : (2 * (n / d : ℕ) : ZMod n) = 0 := by
      have : ((n / d : ℕ) : ZMod n) + ((n / d : ℕ) : ZMod n) = 0 := by
        linear_combination hcomm
      simpa [two_mul] using this
    have hdvd : n ∣ 2 * (n / d) := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact h2)
    have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
    have hpos_div : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
    have hdvd' : d * (n / d) ∣ 2 * (n / d) := Nat.dvd_trans (dvd_of_eq hnd.symm) hdvd
    exact (Nat.mul_dvd_mul_iff_right hpos_div).mp hdvd'
  rcases (Nat.dvd_prime Nat.prime_two).mp hd_dvd_two with hd1 | hd2
  · have hr1 : DihedralGroup.r ((n / d : ℕ) : ZMod n) = 1 := by
      rw [hd1, Nat.div_one, ZMod.natCast_self]; rfl
    have hK_zpowers : K = Subgroup.zpowers (DihedralGroup.sr j') := by
      rw [hKeq, hr1]
      refine le_antisymm ?_
        (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)))
      rw [Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
    have hcardC : Nat.card (Subgroup.zpowers (DihedralGroup.sr j)) = 2 := by
      rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]
    have hcardK : Nat.card K = 2 := by
      rw [hK_zpowers, Nat.card_zpowers, DihedralGroup.orderOf_sr]
    exact Subgroup.eq_of_le_of_card_ge hCK (by rw [hcardC, hcardK])
  · exfalso
    have h2dvd : 2 ∣ n := hd2 ▸ hd
    have hu_mem : DihedralGroup.r ((n / 2 : ℕ) : ZMod n) ∈ K := by
      rw [← hd2]; exact hKeq ▸ Subgroup.subset_closure (by simp)
    let u : K := ⟨DihedralGroup.r ((n / 2 : ℕ) : ZMod n), hu_mem⟩
    let v : K := ⟨DihedralGroup.sr j', hj'⟩
    have hu_ne1 : u ≠ 1 := fun h1 ↦ by
      have hr0 := DihedralGroup.r.inj (congrArg Subtype.val h1)
      have hndvd := (ZMod.natCast_eq_zero_iff (n / 2) n).mp hr0
      have hpos_div : 0 < n / 2 := Nat.div_pos (Nat.le_of_dvd hn h2dvd) (by decide)
      have := Nat.le_of_dvd hpos_div hndvd
      omega
    have hu_sq : u ^ 2 = 1 := Subtype.ext <| by
      change (DihedralGroup.r ((n / 2 : ℕ) : ZMod n)) ^ 2 = 1
      rw [sq, DihedralGroup.r_mul_r, ← Nat.cast_add, ← two_mul, Nat.mul_div_cancel' h2dvd,
        ZMod.natCast_self]; rfl
    have hu_ord : orderOf u = 2 := have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      orderOf_eq_prime hu_sq hu_ne1
    have hv_ord : orderOf v = 2 := by
      change orderOf (⟨DihedralGroup.sr j', hj'⟩ : K) = 2
      rw [Subgroup.orderOf_mk, DihedralGroup.orderOf_sr]
    have hzeq : Subgroup.zpowers u = Subgroup.zpowers v :=
      IsCyclic.subgroup_eq_iff_card_eq.mpr
        (by rw [Nat.card_zpowers, Nat.card_zpowers, hu_ord, hv_ord])
    have hu_in : u ∈ Subgroup.zpowers v := hzeq ▸ Subgroup.mem_zpowers u
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hu_in
    rcases mem_zpowers_dihedralSr_iff.mp
        (Subgroup.mem_zpowers_iff.mpr ⟨z, congrArg Subtype.val hz⟩) with h1 | hsr
    · exact hu_ne1 (Subtype.ext h1)
    · nomatch hsr

/-- For every $k \ge 2$, `DihedralGroup (2 ^ k)` has irredundant subgroup cover count strictly
greater than `2`. -/
theorem two_lt_irredundantSubgroupCoverCount_dihedralGroup_two_pow {k : ℕ} (hk : 2 ≤ k) :
    2 < irredundantSubgroupCoverCount (DihedralGroup (2 ^ k)) := by
  let n : ℕ := 2 ^ k
  have hn4 : 4 ≤ n := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk)
  have hn_pos : 0 < n := by omega
  have hd : 2 ∣ n := dvd_pow_self 2 (by omega)
  have _hn2_ge : 2 ≤ n / 2 := by omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  have : NeZero (n / 2) := ⟨by omega⟩
  have h1_ne0 : (1 : ZMod (n / 2)) ≠ 0 := fun h0 ↦ by
    have hdvd := (ZMod.natCast_eq_zero_iff 1 (n / 2)).mp (by simpa using h0)
    have := Nat.le_of_dvd Nat.one_pos hdvd
    omega
  have hGnc : ¬ IsCyclic (DihedralGroup n) := fun hcyc ↦
    (isMaximalClassPGroup_two_dihedralGroup_two_pow hk).not_isMulCommutative hcyc.isMulCommutative
  have hcand : ∀ j : ZMod n,
      DihedralGroup.dihedralSubgroup n 2 j ∈
        noncyclicCoverCandidates (DihedralGroup n) := fun j ↦ by
    let H := DihedralGroup.dihedralSubgroup n 2 j
    have hHlt : H < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ h1_ne0 <| by
      have hmem : DihedralGroup.r (1 : ZMod n) ∈ H := htop ▸ Subgroup.mem_top _
      rw [DihedralGroup.mem_dihedralSubgroup_r_iff hn_pos hd] at hmem
      rwa [map_one] at hmem
    have hHnc : ¬ IsCyclic H := fun hcyc ↦ by
      let u : H := ⟨DihedralGroup.r ((n / 2 : ℕ) : ZMod n),
        DihedralGroup.r_div_mem_dihedralSubgroup n 2 j⟩
      let v : H := ⟨DihedralGroup.sr j, DihedralGroup.sr_mem_dihedralSubgroup n 2 j⟩
      have hu_ne1 : u ≠ 1 := fun h1 ↦ by
        have hr0 := DihedralGroup.r.inj (congrArg Subtype.val h1)
        have hdvd := (ZMod.natCast_eq_zero_iff (n / 2) n).mp hr0
        have := Nat.le_of_dvd (by omega : 0 < n / 2) hdvd
        omega
      have hu_sq : u ^ 2 = 1 := Subtype.ext <| by
        change (DihedralGroup.r ((n / 2 : ℕ) : ZMod n)) ^ 2 = 1
        rw [sq, DihedralGroup.r_mul_r, ← Nat.cast_add, ← two_mul, Nat.mul_div_cancel' hd,
          ZMod.natCast_self]; rfl
      have hu_ord : orderOf u = 2 := have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        orderOf_eq_prime hu_sq hu_ne1
      have hv_ord : orderOf v = 2 := by
        change orderOf (⟨DihedralGroup.sr j, _⟩ : H) = 2
        rw [Subgroup.orderOf_mk, DihedralGroup.orderOf_sr]
      have hzeq : Subgroup.zpowers u = Subgroup.zpowers v :=
        IsCyclic.subgroup_eq_iff_card_eq.mpr
          (by rw [Nat.card_zpowers, Nat.card_zpowers, hu_ord, hv_ord])
      obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hzeq ▸ Subgroup.mem_zpowers u)
      rcases mem_zpowers_dihedralSr_iff.mp
          (Subgroup.mem_zpowers_iff.mpr ⟨z, congrArg Subtype.val hz⟩) with h1 | hsr
      · exact hu_ne1 (Subtype.ext h1)
      · nomatch hsr
    exact ⟨hHlt, hHnc, Subgroup.zpowers (DihedralGroup.sr j),
      isMaximalCyclic_dihedralGroup_zpowers_sr hn_pos j,
      Subgroup.zpowers_le.mpr (DihedralGroup.sr_mem_dihedralSubgroup n 2 j)⟩
  have hne : DihedralGroup.dihedralSubgroup n 2 0 ≠ DihedralGroup.dihedralSubgroup n 2 1 :=
    fun heq ↦ h1_ne0 <| by
      have hmem : DihedralGroup.sr (0 : ZMod n) ∈ DihedralGroup.dihedralSubgroup n 2 1 :=
        heq ▸ DihedralGroup.sr_mem_dihedralSubgroup n 2 0
      rw [DihedralGroup.mem_dihedralSubgroup_sr_iff hn_pos hd] at hmem
      rw [map_zero, map_one] at hmem
      exact hmem.symm
  have : Finite (Subgroup (DihedralGroup n)) := finite_subgroup_of_finite
  have : Finite (noncyclicCoverCandidates (DihedralGroup n)) :=
    Set.Finite.to_subtype (Set.toFinite _)
  have h2le : 2 ≤ Nat.card (noncyclicCoverCandidates (DihedralGroup n)) := by
    have hf : Function.Injective (fun b : Bool ↦
        if b then (⟨DihedralGroup.dihedralSubgroup n 2 0, hcand 0⟩ :
          noncyclicCoverCandidates (DihedralGroup n))
        else ⟨DihedralGroup.dihedralSubgroup n 2 1, hcand 1⟩) := fun b₁ b₂ h ↦ by
      cases b₁ <;> cases b₂
      · rfl
      · exact absurd (congrArg Subtype.val h).symm hne
      · exact absurd (congrArg Subtype.val h) hne
      · rfl
    have hle := Nat.card_le_card_of_injective _ hf
    rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hle
    exact hle
  exact lt_of_lt_of_le (by omega : 2 < Nat.card (noncyclicCoverCandidates (DihedralGroup n)) + 1)
    (card_noncyclicCoverCandidates_add_one_le hGnc)

/-- For every $k \ge 2$, the generalized quaternion group `QuaternionGroup (2 ^ k)` has irredundant
subgroup cover count strictly greater than `2`. -/
theorem two_lt_irredundantSubgroupCoverCount_quaternionGroup_pow {k : ℕ} (hk : 2 ≤ k) :
    2 < irredundantSubgroupCoverCount (QuaternionGroup (2 ^ k)) := by
  have hk2 : 2 ≤ 2 ^ k :=
    Nat.le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk)
  have : Finite (QuaternionGroup (2 ^ k)) :=
    Nat.finite_of_card_ne_zero (by
      rw [QuaternionGroup.nat_card]; exact mul_ne_zero (by decide) (pow_ne_zero _ (by decide)))
  have hq := irredundantSubgroupCoverCount_quotient_le
    (Subgroup.center (QuaternionGroup (2 ^ k)))
  rw [PaperLib.MulEquiv.irredundantSubgroupCoverCount_eq
    (QuaternionGroup.quotientCenterMulEquiv hk2)] at hq
  exact lt_of_lt_of_le (two_lt_irredundantSubgroupCoverCount_dihedralGroup_two_pow hk) hq

/-- For every $k \in \mathbb{N}$, the semidihedral group `SemidihedralGroup k` has irredundant
subgroup cover count strictly greater than `2`. -/
theorem two_lt_irredundantSubgroupCoverCount_semidihedralGroup (k : ℕ) :
    2 < irredundantSubgroupCoverCount (SemidihedralGroup k) := by
  have : Finite (SemidihedralGroup k) :=
    Nat.finite_of_card_ne_zero (by
      rw [SemidihedralGroup.nat_card]; exact pow_ne_zero _ (by decide))
  have hq := irredundantSubgroupCoverCount_quotient_le (Subgroup.center (SemidihedralGroup k))
  rw [PaperLib.MulEquiv.irredundantSubgroupCoverCount_eq
    (SemidihedralGroup.quotientCenterMulEquiv k)] at hq
  exact lt_of_lt_of_le
    (two_lt_irredundantSubgroupCoverCount_dihedralGroup_two_pow (by omega : 2 ≤ k + 2)) hq

end SpecificFamilies

end PaperLib.Group

/-! ### 4. Classification of Finite $p$-Groups with $\beta(P) \le 1$ and $\beta(P) = 1$ -/

namespace PaperLib.IsPGroup

private def zmodMulEquivOfEq {m k : ℕ} (h : m = k) :
    Multiplicative (ZMod m) ≃* Multiplicative (ZMod k) := by
  subst h; exact MulEquiv.refl _

private def quaternionGroupMulEquivOfEq {m k : ℕ} (h : m = k) :
    QuaternionGroup m ≃* QuaternionGroup k := by
  subst h; exact MulEquiv.refl _

/-- **Brodie's classification of finite $p$-groups with $\beta(G) \le 1$**: for a prime $p$ and a
finite $p$-group $G$, $\beta(G) \le 1$ holds if and only if $G$ is cyclic,
$G \cong \mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$, or $p = 2$ and $G \cong Q_8$. -/
theorem irredundantSubgroupCoverCount_le_one_iff {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) [Finite G] :
    Group.irredundantSubgroupCoverCount G ≤ 1 ↔
      IsCyclic G ∨
        Nonempty (G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) ∨
        (p = 2 ∧ Nonempty (G ≃* QuaternionGroup 2)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : _root_.Group.IsNilpotent G := hG.isNilpotent
  constructor
  · intro hβ
    by_cases hcyc : IsCyclic G
    · exact Or.inl hcyc
    · right
      have hcard0 : Nat.card (Group.noncyclicCoverCandidates G) = 0 := by
        have hlo := Group.card_noncyclicCoverCandidates_add_one_le hcyc
        omega
      have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
      have : Finite (Group.noncyclicCoverCandidates G) := Set.Finite.to_subtype (Set.toFinite _)
      have hemp : Group.noncyclicCoverCandidates G = ∅ := by
        ext H; simp only [Set.mem_empty_iff_false, iff_false]
        intro hH
        have hpos : 0 < Nat.card (Group.noncyclicCoverCandidates G) :=
          @Nat.card_pos _ ⟨⟨H, hH⟩⟩ _
        omega
      obtain ⟨C, hC, _⟩ := Group.exists_isMaximalCyclicSubgroup_zpowers_le (1 : G)
      have hCcoat : IsCoatom C := by
        refine ⟨fun htop ↦ hcyc (Subgroup.topEquiv.isCyclic.mp (htop ▸ hC.isCyclic)),
          fun K hCK ↦ ?_⟩
        by_contra hKtop
        by_cases hKcyc : IsCyclic K
        · exact hCK.ne (hC.eq_of_le hKcyc hCK.le)
        · have hmem : K ∈ Group.noncyclicCoverCandidates G :=
            ⟨lt_top_iff_ne_top.mpr hKtop, hKcyc, C, hC, hCK.le⟩
          rw [hemp] at hmem
          exact hmem
      have hCidx : C.index = p := (hG.normal_and_index_eq_prime_of_isCoatom hCcoat).2
      have : IsCyclic C := hC.isCyclic
      obtain ⟨n, hcard⟩ := _root_.IsPGroup.iff_card.mp hG
      have hprod_case :
          Nonempty (G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))) →
            Nonempty (G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := fun ⟨e⟩ ↦ by
        have : NeZero p := ⟨hp.ne_zero⟩
        have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
        have : Finite (Multiplicative (ZMod p)) := Finite.of_equiv _ Multiplicative.ofAdd
        have : Finite (Multiplicative (ZMod (p ^ (n - 1)))) :=
          Finite.of_equiv _ Multiplicative.ofAdd
        have hn2 : 2 ≤ n := by
          by_contra hnlt
          rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
          · rw [pow_zero] at hcard
            have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp hcard.le
            exact hcyc isCyclic_of_subsingleton
          · rw [pow_one] at hcard
            exact hcyc (isCyclic_of_prime_card hcard)
        have heq_β : Group.irredundantSubgroupCoverCount G = n - 1 := by
          rw [PaperLib.MulEquiv.irredundantSubgroupCoverCount_eq e,
            PaperLib.MulEquiv.irredundantSubgroupCoverCount_eq
              (@MulEquiv.prodComm (Multiplicative (ZMod p))
                (Multiplicative (ZMod (p ^ (n - 1)))) _ _),
            Group.irredundantSubgroupCoverCount_zmod_prime_pow_prod hp (by omega : 1 ≤ n - 1)]
        have hn_eq : n = 2 := by omega
        exact ⟨e.trans (MulEquiv.prodCongr (MulEquiv.refl _)
          (zmodMulEquivOfEq (by rw [hn_eq, show 2 - 1 = 1 by rfl, pow_one])))⟩
      by_cases hp2 : p = 2
      · subst hp2
        rcases _root_.IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two
            hcard hcyc hCidx with
          hprod | ⟨_hn4, ⟨e⟩⟩ | ⟨hn3, ⟨e⟩⟩ | ⟨hn3, ⟨e⟩⟩ | ⟨_hn4', ⟨e⟩⟩
        · exact Or.inl (hprod_case hprod)
        · exfalso
          obtain ⟨m, hm⟩ : ∃ m, n - 3 = m + 1 := ⟨n - 4, by omega⟩
          have hgt := Group.two_lt_irredundantSubgroupCoverCount_modularMaximalCyclicGroup_succ
            Nat.prime_two m
          rw [← hm, ← PaperLib.MulEquiv.irredundantSubgroupCoverCount_eq e] at hgt
          omega
        · exfalso
          have hgt := Group.two_lt_irredundantSubgroupCoverCount_dihedralGroup_two_pow
            (by omega : 2 ≤ n - 1)
          rw [← PaperLib.MulEquiv.irredundantSubgroupCoverCount_eq e] at hgt
          omega
        · by_cases hn3' : n = 3
          · exact Or.inr ⟨rfl, ⟨e.trans (quaternionGroupMulEquivOfEq (by rw [hn3']; norm_num))⟩⟩
          · exfalso
            have hgt := Group.two_lt_irredundantSubgroupCoverCount_quaternionGroup_pow
              (by omega : 2 ≤ n - 2)
            rw [← PaperLib.MulEquiv.irredundantSubgroupCoverCount_eq e] at hgt
            omega
        · exfalso
          have hgt := Group.two_lt_irredundantSubgroupCoverCount_semidihedralGroup (n - 4)
          rw [← PaperLib.MulEquiv.irredundantSubgroupCoverCount_eq e] at hgt
          omega
      · rcases PaperLib.IsPGroup.nonempty_mulEquiv_of_card_prime_pow_of_index_eq_prime_of_odd
            hp hp2 hcard hcyc hCidx with hprod | ⟨hn3, ⟨e⟩⟩
        · exact Or.inl (hprod_case hprod)
        · exfalso
          by_cases hn3' : n = 3
          · have heq2 := Group.irredundantSubgroupCoverCount_modularMaximalCyclicGroup_zero hp hp2
            rw [show n - 3 = 0 by omega] at e
            rw [← PaperLib.MulEquiv.irredundantSubgroupCoverCount_eq e] at heq2
            omega
          · obtain ⟨m, hm⟩ : ∃ m, n - 3 = m + 1 := ⟨n - 4, by omega⟩
            have hgt := Group.two_lt_irredundantSubgroupCoverCount_modularMaximalCyclicGroup_succ
              hp m
            rw [← hm, ← PaperLib.MulEquiv.irredundantSubgroupCoverCount_eq e] at hgt
            omega
  · rintro (hcyc | h | ⟨_, ⟨e⟩⟩)
    · rw [Group.irredundantSubgroupCoverCount_eq_zero_iff.mpr hcyc]
      exact Nat.zero_le 1
    · obtain ⟨e⟩ := h
      have : NeZero p := ⟨hp.ne_zero⟩
      have : Finite (Multiplicative (ZMod p)) := Finite.of_equiv _ Multiplicative.ofAdd
      have he1 : Multiplicative (ZMod p) × Multiplicative (ZMod p) ≃*
          Multiplicative (ZMod (p ^ 1)) × Multiplicative (ZMod p) :=
        MulEquiv.prodCongr (zmodMulEquivOfEq (pow_one p).symm) (MulEquiv.refl _)
      rw [PaperLib.MulEquiv.irredundantSubgroupCoverCount_eq e,
        PaperLib.MulEquiv.irredundantSubgroupCoverCount_eq he1,
        Group.irredundantSubgroupCoverCount_zmod_prime_pow_prod hp le_rfl]
    · rw [PaperLib.MulEquiv.irredundantSubgroupCoverCount_eq e,
        PaperLib.QuaternionGroup.irredundantSubgroupCoverCount_two]

/-- **Brodie's classification of finite $p$-groups with $\beta(G) = 1$**: for a prime $p$ and a
finite $p$-group $G$, $\beta(G) = 1$ holds if and only if
$G \cong \mathbb{Z}/p\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$ or $p = 2$ and $G \cong Q_8$. -/
theorem irredundantSubgroupCoverCount_eq_one_iff {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) [Finite G] :
    Group.irredundantSubgroupCoverCount G = 1 ↔
      Nonempty (G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) ∨
        (p = 2 ∧ Nonempty (G ≃* QuaternionGroup 2)) := by
  constructor
  · intro h1
    rcases (irredundantSubgroupCoverCount_le_one_iff hp hG).mp h1.le with hcyc | h | h
    · exact absurd (Group.irredundantSubgroupCoverCount_eq_zero_iff.mpr hcyc) (by omega)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | ⟨_, ⟨e⟩⟩)
    · obtain ⟨e⟩ := h
      have : NeZero p := ⟨hp.ne_zero⟩
      have : Finite (Multiplicative (ZMod p)) := Finite.of_equiv _ Multiplicative.ofAdd
      have he1 : Multiplicative (ZMod p) × Multiplicative (ZMod p) ≃*
          Multiplicative (ZMod (p ^ 1)) × Multiplicative (ZMod p) :=
        MulEquiv.prodCongr (zmodMulEquivOfEq (pow_one p).symm) (MulEquiv.refl _)
      rw [PaperLib.MulEquiv.irredundantSubgroupCoverCount_eq e,
        PaperLib.MulEquiv.irredundantSubgroupCoverCount_eq he1,
        Group.irredundantSubgroupCoverCount_zmod_prime_pow_prod hp le_rfl]
    · rw [PaperLib.MulEquiv.irredundantSubgroupCoverCount_eq e,
        PaperLib.QuaternionGroup.irredundantSubgroupCoverCount_two]

end PaperLib.IsPGroup
