module

public import PaperLib.GroupTheory.LatticeNormalReflection.DedekindPGroup
public import PaperLib.GroupTheory.LatticeNormalReflection.NonnormalConjClasses

import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
import Mathlib.GroupTheory.Sylow
import TauCeti.GroupTheory.PGroup
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups

/-!
# Normalizer Reduction for Finite $p$-Groups with $\gamma(G) = 1$

This module isolates the first major structural reduction in Brandl's classification of finite
$p$-groups with a unique conjugacy class of non-normal subgroups ($\gamma(G) = 1$).

Given a finite $p$-group $G$ with $\gamma(G) = 1$ and representative non-normal subgroup $H$,
assuming the inductive classification for quotients $G / Z_0$ by normal subgroups of order $p$,
we prove in `Group.brandl_isPGroup_normalizer_reduction` that:
- $|H| = p$;
- $M := N_G(H) \triangleleft G$ is a proper Dedekind subgroup of index $p$ in $G$;
- $N := \langle H^G \rangle \le M$ has order $p^2$.

## Main declarations

- `Group.brandl_isPGroup_normalizer_reduction`: under the inductive classification for quotients by
  order-$p$ normal subgroups, any finite $p$-group with $\gamma(G) = 1$ has $|H| = p$,
  $[G : N_G(H)] = p$ with $N_G(H) \triangleleft G$ Dedekind, and $|\langle H^G \rangle| = p^2$.
-/

@[expose] public section

open scoped Pointwise commutatorElement

namespace Group

section BrandlReduction

variable {G : Type*} [Group G]

/-- Exclusion of the abelian-$N$ subcase when $|H| = q^2$ in Brandl's $p$-group reduction. -/
private lemma brandl_isPGroup_not_card_sq_of_comm [Finite G] {q : ℕ} (hq : q.Prime)
    {H N : Subgroup G}
    (hall : ∀ L : Subgroup G, ¬ L.Normal → L ∈ MulAction.orbit (ConjAct G) H)
    {x y z : G} (hy_mem : y ∈ H) (hy_ord : orderOf y = q ^ 2)
    (hH_eq_zy : H = Subgroup.zpowers y)
    (hN_norm : N.Normal) (hH_le_N : H ≤ N)
    (hN_le_of_gt : ∀ S : Subgroup G, H < S → N ≤ S)
    (horb_le_N : ∀ K : Subgroup G, K ∈ MulAction.orbit (ConjAct G) H → K ≤ N)
    (hH₀_le : Subgroup.zpowers (y ^ q) ≤ H) (hH₀_norm : (Subgroup.zpowers (y ^ q)).Normal)
    (hz_def : z = ⁅x, y⁆) (hz_N : z ∈ N) (hz_zx : z ∈ Subgroup.zpowers x)
    (hz_not_H : z ∉ H)
    {kx kt : ℕ} (hkx : orderOf x = q ^ kx)
    (hkt : Nat.card (Subgroup.zpowers x ⊓ N : Subgroup G) = q ^ kt) (hkt_lt_kx : kt < kx)
    (hyz : Commute y z) : False := by
  have : Fact q.Prime := ⟨hq⟩
  let H₀ : Subgroup G := Subgroup.zpowers (y ^ q)
  have hN_eq : N = H ⊔ Subgroup.zpowers z :=
    le_antisymm (hN_le_of_gt _ (lt_of_le_of_ne le_sup_left fun heq ↦ hz_not_H
      (heq ▸ le_sup_right (α := Subgroup G) (Subgroup.mem_zpowers z))))
      (sup_le hH_le_N (Subgroup.zpowers_le.mpr hz_N))
  have hN_comm : IsMulCommutative N := by
    have h1 := isMulCommutative_sup_zpowers hyz
    have h2 : H ⊔ Subgroup.zpowers z = Subgroup.zpowers y ⊔ Subgroup.zpowers z := by
      rw [hH_eq_zy]
    rw [hN_eq, h2]; exact h1
  have hzp_H₀ : z ^ q ∈ H₀ := by
    have hz_def : z = (x * y * x⁻¹) * y⁻¹ := by rw [hz_def, commutatorElement_def]
    have hcomm_xy : Commute (x * y * x⁻¹) y⁻¹ :=
      congrArg Subtype.val (@mul_comm' N _ hN_comm
        ⟨_, hN_norm.conj_mem y (hH_le_N hy_mem) x⟩ ⟨_, inv_mem (hH_le_N hy_mem)⟩)
    have hpow : z ^ q = (x * y ^ q * x⁻¹) * (y ^ q)⁻¹ := by
      rw [hz_def, hcomm_xy.mul_pow, inv_pow]
      congr 1; simpa only [MulAut.conj_apply] using (map_pow (MulAut.conj x) y q).symm
    exact hpow ▸ mul_mem (hH₀_norm.conj_mem (y ^ q) (Subgroup.mem_zpowers _) x)
      (inv_mem (Subgroup.mem_zpowers _))
  have hN_pow_q_H₀ : ∀ u ∈ N, u ^ q ∈ H₀ := fun u hu ↦ by
    let S_q : Subgroup G :=
      { carrier := {v : G | v ∈ N ∧ v ^ q ∈ H₀}
        one_mem' := ⟨one_mem N, by rw [one_pow]; exact one_mem H₀⟩
        mul_mem' := fun {v₁ v₂} hv₁ hv₂ ↦ ⟨mul_mem hv₁.1 hv₂.1, by
          have hc : Commute v₁ v₂ := congrArg Subtype.val
            (@mul_comm' N _ hN_comm ⟨v₁, hv₁.1⟩ ⟨v₂, hv₂.1⟩)
          rw [hc.mul_pow]; exact mul_mem hv₁.2 hv₂.2⟩
        inv_mem' := fun {v} hv ↦ ⟨inv_mem hv.1, by rw [inv_pow]; exact inv_mem hv.2⟩ }
    have hsub_le : N ≤ S_q := by
      rw [hN_eq, hH_eq_zy]
      exact sup_le (Subgroup.zpowers_le.mpr ⟨hH_le_N hy_mem, Subgroup.mem_zpowers _⟩)
        (Subgroup.zpowers_le.mpr ⟨hz_N, hzp_H₀⟩)
    exact (hsub_le hu).2
  have hzx_comm : Commute x z := by
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hz_zx
    rw [← hj]; exact Commute.zpow_right (Commute.refl x) j
  have hxy_pow_conj : ∀ j : ℕ, x ^ j * y * (x ^ j)⁻¹ = z ^ j * y := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      have hxy1 : x * y * x⁻¹ = z * y := by rw [hz_def, commutatorElement_def]; group
      calc x ^ (j + 1) * y * (x ^ (j + 1))⁻¹
          = x * (x ^ j * y * (x ^ j)⁻¹) * x⁻¹ := by rw [pow_succ']; group
        _ = (x * z ^ j) * (y * x⁻¹) := by rw [ih]; group
        _ = (z ^ j * x) * (y * x⁻¹) := by rw [(hzx_comm.pow_right j).eq]
        _ = z ^ j * (x * y * x⁻¹) := by group
        _ = z ^ (j + 1) * y := by rw [hxy1, ← mul_assoc, ← pow_succ]
  have hzq_eq_one : z ^ q = 1 := by
    by_contra hzq_ne
    obtain ⟨c, hc⟩ := Subgroup.mem_zpowers_iff.mp hzp_H₀
    have hyq_q : (y ^ q) ^ q = 1 := by
      rw [← pow_mul, ← sq, ← hy_ord, pow_orderOf_eq_one]
    have hc_ne0 : (c : ZMod q) ≠ 0 := fun h0 ↦ hzq_ne <| by
      obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c q).mp h0
      rw [← hc, ht, zpow_mul, zpow_natCast, hyq_q, one_zpow]
    let j : ℕ := ((-(c : ZMod q)⁻¹ : ZMod q)).val
    have hcj : ((c * (j : ℤ) + 1 : ℤ) : ZMod q) = 0 := by
      push_cast
      simp only [j, ZMod.natCast_zmod_val, mul_neg, mul_inv_cancel₀ hc_ne0, neg_add_cancel]
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hcj
    have hpow_q : (z ^ j * y) ^ q = 1 := by
      calc (z ^ j * y) ^ q = (z ^ q) ^ j * y ^ q := by
            rw [(hyz.symm.pow_left j).mul_pow, ← pow_mul, mul_comm j q, pow_mul]
        _ = (y ^ q) ^ (c * (j : ℤ)) * (y ^ q) ^ (1 : ℤ) := by
            rw [← hc, ← zpow_natCast, ← zpow_mul, zpow_one]
        _ = (y ^ q) ^ (c * (j : ℤ) + 1) := by rw [← zpow_add]
        _ = 1 := by rw [ht, zpow_mul, zpow_natCast, hyq_q, one_zpow]
    have hord_eq : orderOf (z ^ j * y) = q ^ 2 := by
      rw [← hxy_pow_conj j]
      simpa only [MulAut.conj_apply] using
        ((MulAut.conj (x ^ j)).orderOf_eq y).trans hy_ord
    have hdvd := orderOf_dvd_of_pow_eq_one hpow_q
    rw [hord_eq] at hdvd
    have := Nat.le_of_dvd hq.pos hdvd; nlinarith [hq.two_le]
  have hz_ord : orderOf z = q :=
    ((Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hzq_eq_one)).resolve_left
      fun h0 ↦ hz_not_H ((orderOf_eq_one_iff.mp h0) ▸ H.one_mem)
  have hinf_eq_zz : Subgroup.zpowers x ⊓ N = Subgroup.zpowers z := by
    refine le_antisymm ?_
      (le_inf (Subgroup.zpowers_le.mpr hz_zx) (Subgroup.zpowers_le.mpr hz_N))
    intro u ⟨hux, huN⟩
    have huq_one : u ^ q = 1 := by
      by_contra huq_ne
      have huq_H₀ : u ^ q ∈ H₀ := hN_pow_q_H₀ u huN
      have huq_ord : orderOf (u ^ q) = q := by
        have h1 : (u ^ q) ^ q = 1 := by
          obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp huq_H₀
          rw [← hi, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← pow_mul,
            ← sq, ← hy_ord, pow_orderOf_eq_one, one_zpow]
        exact ((Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one h1)).resolve_left
          fun h0 ↦ huq_ne (orderOf_eq_one_iff.mp h0)
      have heq := zpowers_eq_of_mem_zpowers_of_orderOf_eq hz_zx (pow_mem hux q)
        (hz_ord.trans huq_ord.symm)
      exact hz_not_H
        (hH₀_le (Subgroup.zpowers_le.mpr huq_H₀ (heq ▸ Subgroup.mem_zpowers z)))
    rcases (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one huq_one) with h1 | hu_ord
    · rw [orderOf_eq_one_iff.mp h1]; exact one_mem _
    · exact (zpowers_eq_of_mem_zpowers_of_orderOf_eq hux hz_zx (hu_ord.trans hz_ord.symm)) ▸
        Subgroup.mem_zpowers u
  have hkt_eq1 : kt = 1 := by
    rw [hinf_eq_zz, Nat.card_zpowers, hz_ord] at hkt
    exact Nat.pow_right_injective hq.two_le (by simpa using hkt.symm)
  have hkx_ge2 : 2 ≤ kx := by omega
  let v : G := x ^ (q ^ (kx - 2))
  have hv_ord : orderOf v = q ^ 2 := by
    rw [orderOf_pow' x (pow_pos hq.pos _).ne', hkx,
      Nat.gcd_eq_right (Nat.pow_dvd_pow q (by omega))]
    calc q ^ kx / q ^ (kx - 2) = (q ^ (kx - 2) * q ^ 2) / q ^ (kx - 2) := by
          rw [← pow_add]; congr 2; omega
      _ = q ^ 2 := Nat.mul_div_cancel_left _ (pow_pos hq.pos _)
  have hv_not_N : v ∉ N := fun hvN ↦ by
    have hv_inf : v ∈ Subgroup.zpowers z :=
      hinf_eq_zz ▸ ⟨pow_mem (Subgroup.mem_zpowers x) _, hvN⟩
    have hv_q : v ^ q = 1 := by
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hv_inf
      rw [← hj, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        hzq_eq_one, one_zpow]
    have hdvd := orderOf_dvd_of_pow_eq_one hv_q
    rw [hv_ord] at hdvd; have := Nat.le_of_dvd hq.pos hdvd; nlinarith [hq.two_le]
  let w : G := v * y
  have hw_not_N : w ∉ N := fun hwN ↦ hv_not_N <| by
    have hv_eq : v = w * y⁻¹ := by dsimp only [w]; group
    exact hv_eq ▸ mul_mem hwN (inv_mem (hH_le_N hy_mem))
  have hzw_norm : (Subgroup.zpowers w).Normal := by
    by_contra hnn
    exact hw_not_N (horb_le_N _ (hall _ hnn) (Subgroup.mem_zpowers w))
  have hxw : x * w * x⁻¹ = z * w := by
    have hxv : Commute x v := (Commute.refl x).pow_right _
    have hxy1 : x * y * x⁻¹ = z * y := by rw [hz_def, commutatorElement_def]; group
    have hzv : Commute z v := hzx_comm.symm.pow_right _
    calc x * (v * y) * x⁻¹ = (x * v) * (y * x⁻¹) := by group
      _ = (v * x) * (y * x⁻¹) := by rw [hxv.eq]
      _ = v * (x * y * x⁻¹) := by group
      _ = (v * z) * y := by rw [hxy1]; group
      _ = (z * v) * y := by rw [hzv.symm.eq]
      _ = z * (v * y) := by group
  have hz_zw : z ∈ Subgroup.zpowers w := by
    have h1 : z = (x * w * x⁻¹) * w⁻¹ := by rw [hxw]; group
    exact h1 ▸ mul_mem (hzw_norm.conj_mem w (Subgroup.mem_zpowers w) x)
      (inv_mem (Subgroup.mem_zpowers w))
  have hvq_zz : v ^ q ∈ Subgroup.zpowers z := by
    have hvq_ord : orderOf (v ^ q) = q := by
      rw [orderOf_pow' v hq.ne_zero, hv_ord, Nat.gcd_eq_right (dvd_pow_self q (by decide)),
        sq, Nat.mul_div_cancel _ hq.pos]
    exact (zpowers_eq_of_mem_zpowers_of_orderOf_eq
      (pow_mem (pow_mem (Subgroup.mem_zpowers x) _) q) hz_zx (hvq_ord.trans hz_ord.symm)) ▸
      Subgroup.mem_zpowers (v ^ q)
  have hyv : y * v * y⁻¹ = z⁻¹ ^ (q ^ (kx - 2)) * v := by
    have hyx : y * x * y⁻¹ = z⁻¹ * x := by
      have : z⁻¹ = ⁅y, x⁆ := by rw [hz_def, commutatorElement_inv]
      rw [this, commutatorElement_def]; group
    calc y * x ^ (q ^ (kx - 2)) * y⁻¹ = (y * x * y⁻¹) ^ (q ^ (kx - 2)) := by
          simpa only [MulAut.conj_apply] using map_pow (MulAut.conj y) x (q ^ (kx - 2))
      _ = (z⁻¹ * x) ^ (q ^ (kx - 2)) := by rw [hyx]
      _ = z⁻¹ ^ (q ^ (kx - 2)) * x ^ (q ^ (kx - 2)) := hzx_comm.symm.inv_left.mul_pow _
  have hwq_form : ∃ d : ℤ, w ^ q = z ^ d * y ^ q := by
    let c_v : G := z⁻¹ ^ (q ^ (kx - 2))
    have hcv_zz : c_v ∈ Subgroup.zpowers z := pow_mem (inv_mem (Subgroup.mem_zpowers z)) _
    have hcv_v : Commute c_v v := (hzx_comm.symm.inv_left.pow_left _).pow_right _
    have hcv_y : Commute c_v y := hyz.symm.inv_left.pow_left _
    have hyv' : y * v = c_v * (v * y) := by
      have := mul_inv_eq_iff_eq_mul.mp hyv; rw [this, mul_assoc]
    have hloop := mul_pow_of_commutator_central hyv' hcv_v hcv_y q
    obtain ⟨d₁, hd₁⟩ := Subgroup.mem_zpowers_iff.mp (pow_mem hcv_zz (q * (q - 1) / 2))
    obtain ⟨d₂, hd₂⟩ := Subgroup.mem_zpowers_iff.mp hvq_zz
    exact ⟨d₁ + d₂, by dsimp only [w]; rw [hloop, ← hd₁, ← hd₂, zpow_add]⟩
  obtain ⟨d, hwq_eq⟩ := hwq_form
  have hzd_zero_of_H : ∀ k : ℤ, z ^ k ∈ H → z ^ k = 1 := fun k hkH ↦ by
    by_contra hne1
    have hord' : orderOf (z ^ k) = q := by
      have hzq' : (z ^ k) ^ q = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hzq_eq_one,
          one_zpow]
      exact ((Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hzq')).resolve_left
        fun h0 ↦ hne1 (orderOf_eq_one_iff.mp h0)
    have heq : Subgroup.zpowers (z ^ k) = Subgroup.zpowers z :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (Subgroup.zpow_mem_zpowers z k))
        (by rw [Nat.card_zpowers, Nat.card_zpowers, hord', hz_ord])
    exact hz_not_H ((Subgroup.zpowers_le.mpr hkH) (heq.symm ▸ Subgroup.mem_zpowers z))
  have hwq_ord : orderOf (w ^ q) = q := by
    have hwq_q : (w ^ q) ^ q = 1 := by
      rw [hwq_eq, (hyz.symm.zpow_left d |>.pow_right q).mul_pow, ← zpow_natCast (z ^ d),
        ← zpow_mul, mul_comm d (q : ℤ), zpow_mul, zpow_natCast, hzq_eq_one, one_zpow,
        one_mul, ← pow_mul, ← sq, ← hy_ord, pow_orderOf_eq_one]
    refine ((Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hwq_q)).resolve_left fun h1 ↦ ?_
    have hwq1 : w ^ q = 1 := orderOf_eq_one_iff.mp h1
    rw [hwq_eq] at hwq1
    have hzd_1 : z ^ d = 1 := hzd_zero_of_H d <| by
      rw [eq_inv_of_mul_eq_one_left hwq1]; exact inv_mem (pow_mem hy_mem q)
    rw [hzd_1, one_mul] at hwq1
    have hdvd := orderOf_dvd_of_pow_eq_one hwq1
    rw [hy_ord] at hdvd; have := Nat.le_of_dvd hq.pos hdvd; nlinarith [hq.two_le]
  have hz_in_wq : z ∈ Subgroup.zpowers (w ^ q) :=
    (zpowers_eq_of_mem_zpowers_of_orderOf_eq hz_zw (pow_mem (Subgroup.mem_zpowers w) q)
      (hz_ord.trans hwq_ord.symm)) ▸ Subgroup.mem_zpowers z
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hz_in_wq
  rw [hwq_eq, (hyz.symm.zpow_left d |>.pow_right q).mul_zpow, ← zpow_mul] at hj
  have h1 : z ^ (1 - d * j) = (y ^ q) ^ j := by
    calc z ^ (1 - d * j) = z * (z ^ (d * j))⁻¹ := by rw [zpow_sub, zpow_one]
      _ = (z ^ (d * j) * (y ^ q) ^ j) * (z ^ (d * j))⁻¹ := by rw [hj]
      _ = (y ^ q) ^ j := by
          have hc : Commute (z ^ (d * j)) ((y ^ q) ^ j) :=
            (hyz.symm.zpow_left (d * j)).pow_right q |>.zpow_right j
          rw [hc.eq]; group
  have h3 : z ^ (1 - d * j) = 1 := hzd_zero_of_H _ (h1 ▸ zpow_mem (pow_mem hy_mem q) j)
  have hyq_ord : orderOf (y ^ q) = q := by
    rw [orderOf_pow' y hq.ne_zero, hy_ord,
      Nat.gcd_eq_right (dvd_pow_self q (by decide)), sq, Nat.mul_div_cancel _ hq.pos]
  have hq_dvd_j : (q : ℤ) ∣ j := by
    simpa [hyq_ord] using orderOf_dvd_iff_zpow_eq_one.mpr (h1.symm.trans h3)
  have hq_dvd_sub : (q : ℤ) ∣ 1 - d * j := by
    simpa [hz_ord] using orderOf_dvd_iff_zpow_eq_one.mpr h3
  have hq_dvd_1 : (q : ℤ) ∣ 1 := by
    simpa using dvd_add hq_dvd_sub (dvd_mul_of_dvd_right hq_dvd_j d)
  exact hq.not_dvd_one (Int.natCast_dvd_natCast.mp hq_dvd_1)

/-- Exclusion of the quaternion-$N$ subcase when $|H| = q^2$ in Brandl's $p$-group reduction. -/
private lemma brandl_isPGroup_not_card_sq_of_not_comm [Finite G] {q : ℕ} (hq : q.Prime)
    (hG : IsPGroup q G) {H M N : Subgroup G}
    (hall : ∀ L : Subgroup G, ¬ L.Normal → L ∈ MulAction.orbit (ConjAct G) H)
    (hH_card : Nat.card H = q ^ 2) {x y z : G} (hy_mem : y ∈ H) (hy_ord : orderOf y = q ^ 2)
    (hH_eq_zy : H = Subgroup.zpowers y)
    (hH_le_N : H ≤ N) (hN_le_of_gt : ∀ S : Subgroup G, H < S → N ≤ S) (hN_le_M : N ≤ M)
    (horb_le_N : ∀ K : Subgroup G, K ∈ MulAction.orbit (ConjAct G) H → K ≤ N)
    (hN_card : Nat.card N = q ^ 3) (hN_ded : IsDedekind N)
    (hH₀_le : Subgroup.zpowers (y ^ q) ≤ H)
    (hH₀_card : Nat.card (Subgroup.zpowers (y ^ q)) = q)
    (hxM : x ∉ M) (hzx_norm : (Subgroup.zpowers x).Normal)
    (hz_def : z = ⁅x, y⁆) (hz_N : z ∈ N) (hz_zx : z ∈ Subgroup.zpowers x)
    (hz_not_H : z ∉ H)
    {kx : ℕ} (hkx : orderOf x = q ^ kx) (hyz : ¬ Commute y z) : False := by
  have : Fact q.Prime := ⟨hq⟩
  let H₀ : Subgroup G := Subgroup.zpowers (y ^ q)
  have hN_uniq : ∀ a b : N, orderOf a = q → orderOf b = q →
      Subgroup.zpowers a = Subgroup.zpowers b := fun a b ha hb ↦ by
    have hmem_H₀ : ∀ u : N, orderOf u = q → (u : G) ∈ H₀ := fun u hu ↦ by
      by_contra huH₀
      have hu_not_H : (u : G) ∉ H := fun huH ↦ huH₀ <| by
        have hu_ord : orderOf (u : G) = q := by rwa [Subgroup.orderOf_coe]
        have hyq_ord : orderOf (y ^ q) = q := by
          rw [orderOf_pow' y hq.ne_zero, hy_ord,
            Nat.gcd_eq_right (dvd_pow_self q (by decide)), sq, Nat.mul_div_cancel _ hq.pos]
        have heq := zpowers_eq_of_mem_zpowers_of_orderOf_eq
          (hH_eq_zy ▸ huH) (pow_mem (Subgroup.mem_zpowers y) q) (hu_ord.trans hyq_ord.symm)
        exact show (u : G) ∈ Subgroup.zpowers (y ^ q) from heq ▸ Subgroup.mem_zpowers (u : G)
      have hN_eq : N = H ⊔ Subgroup.zpowers (u : G) :=
        le_antisymm (hN_le_of_gt _ (lt_of_le_of_ne le_sup_left fun heq ↦ hu_not_H
          (heq ▸ le_sup_right (α := Subgroup G) (Subgroup.mem_zpowers _))))
          (sup_le hH_le_N (Subgroup.zpowers_le.mpr u.2))
      have hinf_bot : H ⊓ Subgroup.zpowers (u : G) = ⊥ := by
        have hu_ord : orderOf (u : G) = q := by rwa [Subgroup.orderOf_coe]
        have hdvd : Nat.card (H ⊓ Subgroup.zpowers (u : G) : Subgroup G) ∣ q := by
          simpa [Nat.card_zpowers, hu_ord] using Subgroup.card_dvd_of_le
            (inf_le_right : H ⊓ Subgroup.zpowers (u : G) ≤ Subgroup.zpowers (u : G))
        rcases (Nat.dvd_prime hq).mp hdvd with h1 | hq_eq
        · exact (Subgroup.eq_bot_iff_card _).mpr h1
        · exfalso
          have heq : H ⊓ Subgroup.zpowers (u : G) = Subgroup.zpowers (u : G) :=
            Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hq_eq, Nat.card_zpowers, hu_ord])
          exact hu_not_H ((heq ▸ Subgroup.mem_zpowers (u : G)).1)
      have hcomm_yu : Commute y (u : G) := by
        have hHN : (H.subgroupOf N).Normal := IsDedekind.normal _
        have huN : (Subgroup.zpowers u).Normal := IsDedekind.normal _
        have hcomm_mem : ⁅y, (u : G)⁆ ∈ H ⊓ Subgroup.zpowers (u : G) := by
          refine ⟨?_, ?_⟩
          · have h1 : (⟨y, hH_le_N hy_mem⟩ : N) *
                (u * (⟨y, hH_le_N hy_mem⟩ : N)⁻¹ * u⁻¹) ∈ H.subgroupOf N :=
              mul_mem hy_mem (hHN.conj_mem _ (inv_mem hy_mem) u)
            have h2 : ⁅y, (u : G)⁆ = y * ((u : G) * y⁻¹ * (u : G)⁻¹) := by
              rw [commutatorElement_def]; group
            exact h2 ▸ h1
          · have h1 : ((⟨y, hH_le_N hy_mem⟩ : N) * u *
                (⟨y, hH_le_N hy_mem⟩ : N)⁻¹) * u⁻¹ ∈
                Subgroup.zpowers u :=
              mul_mem (huN.conj_mem u (Subgroup.mem_zpowers u) ⟨y, hH_le_N hy_mem⟩)
                (inv_mem (Subgroup.mem_zpowers u))
            obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp h1
            have h2 : ⁅y, (u : G)⁆ = (y * (u : G) * y⁻¹) * (u : G)⁻¹ := by
              rw [commutatorElement_def]
            exact h2 ▸ ⟨j, congrArg Subtype.val hj⟩
        rwa [hinf_bot, Subgroup.mem_bot, commutatorElement_eq_one_iff_commute] at hcomm_mem
      have hN_ab : N ≤ Subgroup.centralizer {y} := by
        rw [hN_eq, hH_eq_zy]
        exact sup_le (Subgroup.zpowers_le.mpr fun t ht ↦ by rcases ht with rfl; rfl)
          (Subgroup.zpowers_le.mpr fun t ht ↦ by rcases ht with rfl; exact hcomm_yu.eq)
      exact hyz (hN_ab hz_N y rfl)
    have ha_eq : Subgroup.zpowers (a : G) = H₀ :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (hmem_H₀ a ha))
        (by rw [show Nat.card H₀ = q from hH₀_card, Nat.card_zpowers, Subgroup.orderOf_coe, ha])
    have hb_eq : Subgroup.zpowers (b : G) = H₀ :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (hmem_H₀ b hb))
        (by rw [show Nat.card H₀ = q from hH₀_card, Nat.card_zpowers, Subgroup.orderOf_coe, hb])
    ext w; constructor
    · intro hw; obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hw
      have hw_a : (w : G) ∈ Subgroup.zpowers (a : G) := ⟨j, congrArg Subtype.val hj⟩
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hb_eq.symm ▸ ha_eq ▸ hw_a)
      exact ⟨i, Subtype.ext hi⟩
    · intro hw; obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hw
      have hw_b : (w : G) ∈ Subgroup.zpowers (b : G) := ⟨j, congrArg Subtype.val hj⟩
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (ha_eq.symm ▸ hb_eq ▸ hw_b)
      exact ⟨i, Subtype.ext hi⟩
  have hN_nc : ¬ IsMulCommutative N := fun hcomm ↦ hyz <|
    congrArg Subtype.val (@mul_comm' N _ hcomm ⟨y, hH_le_N hy_mem⟩ ⟨z, hz_N⟩)
  have hq2 := ((isMulCommutative_or_quaternion_two_of_isDedekind_unique_order_prime
    hq (hG.to_subgroup N) hN_uniq).resolve_left hN_nc).1
  subst hq2
  have hz_ord4 : orderOf z = 4 := by
    obtain ⟨kz, hkz_sub⟩ := (IsPGroup.iff_orderOf.mp (hG.to_subgroup N)) ⟨z, hz_N⟩
    have hkz : orderOf z = 2 ^ kz := (Subgroup.orderOf_coe (⟨z, hz_N⟩ : N)).trans hkz_sub
    have hkz_le : kz ≤ 2 := by
      by_contra hgt
      have hle : 2 ^ 3 ≤ orderOf z := by
        rw [hkz]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hleN : orderOf z ≤ Nat.card N := Nat.le_of_dvd Nat.card_pos <| by
        rw [Subgroup.orderOf_coe (⟨z, hz_N⟩ : N)]; exact orderOf_dvd_natCard _
      rw [hN_card] at hleN
      have hN_cyc : IsCyclic N := ⟨⟨⟨z, hz_N⟩, fun w ↦ by
        have htop : Subgroup.zpowers (⟨z, hz_N⟩ : N) = ⊤ :=
          Subgroup.eq_top_of_card_eq _ <| by
            have hord_eq : orderOf (⟨z, hz_N⟩ : N) = orderOf z :=
              (Subgroup.orderOf_coe (⟨z, hz_N⟩ : N)).symm
            rw [Nat.card_zpowers, hord_eq, hN_card]; omega
        exact Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top w)⟩⟩
      exact hN_nc hN_cyc.isMulCommutative
    have hkz_ge2 : 2 ≤ kz := by
      by_contra hlt; interval_cases kz
      · rw [pow_zero] at hkz; exact hz_not_H ((orderOf_eq_one_iff.mp hkz) ▸ H.one_mem)
      · rw [pow_one] at hkz
        have hyp_ord : orderOf (⟨y ^ 2, hH_le_N (pow_mem hy_mem 2)⟩ : N) = 2 := by
          rw [← Subgroup.orderOf_coe (⟨y ^ 2, hH_le_N (pow_mem hy_mem 2)⟩ : N),
            orderOf_pow' y (by decide), hy_ord]; decide
        have hz_ord' : orderOf (⟨z, hz_N⟩ : N) = 2 := by
          rwa [← Subgroup.orderOf_coe (⟨z, hz_N⟩ : N)]
        have heq :=
          hN_uniq ⟨z, hz_N⟩ ⟨y ^ 2, hH_le_N (pow_mem hy_mem 2)⟩ hz_ord' hyp_ord
        obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp
          (heq ▸ Subgroup.mem_zpowers (⟨z, hz_N⟩ : N))
        exact hz_not_H (hH₀_le ⟨j, congrArg Subtype.val hj⟩)
    rw [hkz, show kz = 2 by omega]; decide
  have hyz_inv : y * z * y⁻¹ = z⁻¹ := by
    have hz_norm_N : (Subgroup.zpowers (⟨z, hz_N⟩ : N)).Normal := IsDedekind.normal _
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp
      (hz_norm_N.conj_mem ⟨z, hz_N⟩ (Subgroup.mem_zpowers _) ⟨y, hH_le_N hy_mem⟩)
    have hmem : y * z * y⁻¹ ∈ Subgroup.zpowers z := ⟨j, congrArg Subtype.val hj⟩
    exact (conj_eq_self_or_inv_of_orderOf_four hz_ord4 hmem).resolve_left
      fun h ↦ hyz (mul_inv_eq_iff_eq_mul.mp h)
  have hy2_eq_z2 : y ^ 2 = z ^ 2 := by
    have hy2_ord_G : orderOf (y ^ 2) = 2 := by
      rw [orderOf_pow' y (by decide), hy_ord]; decide
    have hz2_ord_G : orderOf (z ^ 2) = 2 := by
      rw [orderOf_pow' z (by decide), hz_ord4]; decide
    have hy2_ord : orderOf (⟨y ^ 2, hH_le_N (pow_mem hy_mem 2)⟩ : N) = 2 :=
      (Subgroup.orderOf_coe (⟨y ^ 2, hH_le_N (pow_mem hy_mem 2)⟩ : N)).symm.trans hy2_ord_G
    have hz2_ord : orderOf (⟨z ^ 2, pow_mem hz_N 2⟩ : N) = 2 :=
      (Subgroup.orderOf_coe (⟨z ^ 2, pow_mem hz_N 2⟩ : N)).symm.trans hz2_ord_G
    have heq := hN_uniq ⟨y ^ 2, hH_le_N (pow_mem hy_mem 2)⟩ ⟨z ^ 2, pow_mem hz_N 2⟩
      hy2_ord hz2_ord
    obtain ⟨j, hj⟩ :=
      Subgroup.mem_zpowers_iff.mp (heq ▸ Subgroup.mem_zpowers (⟨y ^ 2, _⟩ : N))
    exact eq_of_mem_zpowers_orderOf_two hz2_ord_G
      ⟨j, congrArg Subtype.val hj⟩
      (fun h1 ↦ by
        have : (⟨y ^ 2, hH_le_N (pow_mem hy_mem 2)⟩ : N) = 1 := Subtype.ext h1
        rw [this, orderOf_one] at hy2_ord; omega)
  have hkx_ge3 : 3 ≤ kx := by
    have hz_dvd : 4 ∣ 2 ^ kx := by
      rw [← hz_ord4, ← hkx, ← Nat.card_zpowers, ← Nat.card_zpowers]
      exact Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hz_zx)
    have hkx_ge2 : 2 ≤ kx := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.le_of_dvd (pow_pos (by decide) kx) hz_dvd)
    by_contra hlt; have hkx2 : kx = 2 := by omega
    have heq : Subgroup.zpowers z = Subgroup.zpowers x :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz_zx)
        (by rw [Nat.card_zpowers, Nat.card_zpowers, hz_ord4, hkx, hkx2]; decide)
    exact hxM (hN_le_M (Subgroup.zpowers_le.mpr hz_N (heq.symm ▸ Subgroup.mem_zpowers x)))
  obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp
    (hzx_norm.conj_mem x (Subgroup.mem_zpowers x) y)
  have hs_eq : y * x * y⁻¹ = x ^ s := hs.symm
  have hy2_comm_x : Commute (y ^ 2) x := by
    rw [hy2_eq_z2]
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (pow_mem hz_zx 2)
    rw [← hj]; exact Commute.zpow_left (Commute.refl x) j
  have hs_sq : ((s : ZMod (2 ^ kx)) ^ 2) = 1 := by
    have h1 : x ^ (s ^ 2) = x := by
      calc x ^ (s ^ 2) = (x ^ s) ^ s := by rw [sq, zpow_mul]
        _ = (y * x * y⁻¹) ^ s := by rw [hs_eq]
        _ = y * x ^ s * y⁻¹ := by
              simpa only [MulAut.conj_apply] using (map_zpow (MulAut.conj y) x s).symm
        _ = y ^ 2 * x * (y ^ 2)⁻¹ := by rw [← hs_eq, sq]; group
        _ = x := mul_inv_eq_iff_eq_mul.mpr hy2_comm_x.eq
    have h2 : x ^ (s ^ 2 - 1) = 1 := by rw [zpow_sub, zpow_one, h1, mul_inv_cancel]
    have hdvd : ((2 ^ kx : ℕ) : ℤ) ∣ s ^ 2 - 1 := by
      simpa [hkx] using orderOf_dvd_iff_zpow_eq_one.mpr h2
    have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ kx)).mpr hdvd
    push_cast at h3; exact sub_eq_zero.mp h3
  have hzpow_x : ∀ a₁ a₂ : ℤ, (a₁ : ZMod (2 ^ kx)) = (a₂ : ZMod (2 ^ kx)) →
      x ^ a₁ = x ^ a₂ := fun a₁ a₂ h ↦ by
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a₁ - a₂) (2 ^ kx)).mp
      (by push_cast; rw [h, sub_self])
    rw [show a₁ = a₂ + ((2 ^ kx : ℕ) : ℤ) * c by linarith,
      zpow_add, zpow_mul, zpow_natCast,
      ← hkx, pow_orderOf_eq_one, one_zpow, mul_one]
  have hzs : z ^ s = z⁻¹ := by
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hz_zx
    rw [← hj]
    calc (x ^ j) ^ s = (x ^ s) ^ j := by rw [← zpow_mul, mul_comm, zpow_mul]
      _ = (y * x * y⁻¹) ^ j := by rw [hs_eq]
      _ = y * x ^ j * y⁻¹ := by
            simpa only [MulAut.conj_apply] using (map_zpow (MulAut.conj y) x j).symm
      _ = (x ^ j)⁻¹ := by rw [hj, hyz_inv]
  have hz_ne_inv : z ≠ z⁻¹ := fun h ↦ by
    have hz2 : z ^ 2 = 1 := by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr h
    have hdvd := orderOf_dvd_of_pow_eq_one hz2; rw [hz_ord4] at hdvd; omega
  have hs_inv_cases : (s : ZMod (2 ^ kx)) = -1 ∨
      (s : ZMod (2 ^ kx)) = (2 : ZMod (2 ^ kx)) ^ (kx - 1) - 1 := by
    rcases (ZMod.sq_eq_one_two_pow_iff hkx_ge3 (s : ZMod (2 ^ kx))).mp hs_sq with
      h1 | h2 | h3 | h4
    · exfalso
      have hzs1 : z ^ s = z := by
        obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hz_zx
        rw [← hj, ← zpow_mul, mul_comm, zpow_mul, hzpow_x s 1 (by simpa using h1), zpow_one]
      exact hz_ne_inv (hzs1.symm.trans hzs)
    · exact Or.inl h2
    · exfalso
      have h4dvd : (4 : ℤ) ∣ s - 1 := by
        have hdvd : ((2 ^ kx : ℕ) : ℤ) ∣ s - (2 ^ (kx - 1) + 1) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [h3]; ring
        have h4_1 : (4 : ℤ) ∣ ((2 ^ kx : ℕ) : ℤ) := by
          exact_mod_cast (show 2 ^ 2 ∣ 2 ^ kx from Nat.pow_dvd_pow 2 (by omega))
        have h4_2 : (4 : ℤ) ∣ (2 : ℤ) ^ (kx - 1) := by
          exact_mod_cast (show 2 ^ 2 ∣ 2 ^ (kx - 1) from Nat.pow_dvd_pow 2 (by omega))
        simpa [sub_eq_add_neg, add_assoc] using dvd_add (dvd_trans h4_1 hdvd) h4_2
      obtain ⟨t, ht⟩ := h4dvd
      have hzs1 : z ^ s = z := by
        rw [show s = 1 + ((4 : ℕ) : ℤ) * t by norm_num; linarith, zpow_add, zpow_one, zpow_mul,
          zpow_natCast, ← hz_ord4, pow_orderOf_eq_one, one_zpow, mul_one]
      exact hz_ne_inv (hzs1.symm.trans hzs)
    · exact Or.inr h4
  let w : G := x * y
  have hw_not_N : w ∉ N := fun hwN ↦ hxM (hN_le_M <| by
    have : x = w * y⁻¹ := by dsimp only [w]; group
    exact this ▸ mul_mem hwN (inv_mem (hH_le_N hy_mem)))
  have hzw_norm : (Subgroup.zpowers w).Normal := by
    by_contra hnn
    exact hw_not_N (horb_le_N _ (hall _ hnn) (Subgroup.mem_zpowers w))
  have hxw : x * w * x⁻¹ = z * w := by
    have hxy1 : x * y * x⁻¹ = z * y := by rw [hz_def, commutatorElement_def]; group
    have hzx_comm : Commute x z := by
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hz_zx
      rw [← hj]; exact Commute.zpow_right (Commute.refl x) j
    calc x * (x * y) * x⁻¹ = x * (x * y * x⁻¹) := by group
      _ = (x * z) * y := by rw [hxy1]; group
      _ = (z * x) * y := by rw [hzx_comm.eq]
      _ = z * (x * y) := by group
  have hz_zw : z ∈ Subgroup.zpowers w := by
    have h1 : z = (x * w * x⁻¹) * w⁻¹ := by rw [hxw]; group
    exact h1 ▸ mul_mem (hzw_norm.conj_mem w (Subgroup.mem_zpowers w) x)
      (inv_mem (Subgroup.mem_zpowers w))
  have hw2_eq : w ^ 2 = x * x ^ s * z ^ 2 := by
    dsimp only [w]
    calc (x * y) ^ 2 = x * (y * x * y⁻¹) * y ^ 2 := by rw [sq, sq]; group
      _ = x * x ^ s * z ^ 2 := by rw [hs_eq, hy2_eq_z2]
  rcases hs_inv_cases with h_neg1 | h_semi
  · have hxs : x ^ s = x⁻¹ := by simpa using hzpow_x s (-1) (by simpa using h_neg1)
    have hw2 : w ^ 2 = z ^ 2 := by rw [hw2_eq, hxs, mul_inv_cancel, one_mul]
    have hw4 : w ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hw2, ← pow_mul,
        show 2 * 2 = 4 by rfl, ← hz_ord4, pow_orderOf_eq_one]
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hz_zw
    have hmod : (Int.toNat (j % 4) : ℤ) = j % 4 :=
      Int.toNat_of_nonneg (Int.emod_nonneg j (by decide))
    have hj_nat : w ^ (Int.toNat (j % 4)) = z := by
      rw [← zpow_natCast, hmod]
      calc w ^ (j % 4) = w ^ (((4 : ℕ) : ℤ) * (j / 4) + j % 4) := by
            rw [zpow_add, zpow_mul, zpow_natCast, hw4, one_zpow, one_mul]
        _ = w ^ j := by norm_num; rw [Int.mul_ediv_add_emod]
        _ = z := hj
    have hlt4 : Int.toNat (j % 4) < 4 := by omega
    interval_cases Int.toNat (j % 4)
    · rw [pow_zero] at hj_nat; exact hz_not_H (hj_nat ▸ H.one_mem)
    · rw [pow_one] at hj_nat; exact hw_not_N (hj_nat ▸ hz_N)
    · rw [hw2] at hj_nat
      have hz1 : z = 1 := by simpa [sq] using hj_nat
      exact hz_not_H (hz1 ▸ H.one_mem)
    · rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, hw2] at hj_nat
      exact hw_not_N ((eq_inv_mul_of_mul_eq hj_nat) ▸
        mul_mem (inv_mem (pow_mem hz_N 2)) hz_N)
  · have hx1s : x * x ^ s = x ^ (2 ^ (kx - 1)) := by
      rw [← zpow_one_add, ← zpow_natCast]
      exact hzpow_x (1 + s) ((2 ^ (kx - 1) : ℕ) : ℤ) (by push_cast; rw [h_semi]; ring)
    have h1_ord : orderOf (x ^ (2 ^ (kx - 1))) = 2 := by
      rw [orderOf_pow' x (pow_pos (by decide) _).ne', hkx,
        Nat.gcd_eq_right (Nat.pow_dvd_pow 2 (by omega))]
      calc 2 ^ kx / 2 ^ (kx - 1) = (2 ^ (kx - 1) * 2) / 2 ^ (kx - 1) := by
            rw [← pow_succ]; congr 2; omega
        _ = 2 := Nat.mul_div_cancel_left 2 (pow_pos (by decide) _)
    have h2_ord : orderOf (z ^ 2) = 2 := by rw [orderOf_pow' z (by decide), hz_ord4]; decide
    have heq := zpowers_eq_of_mem_zpowers_of_orderOf_eq
      (pow_mem (Subgroup.mem_zpowers x) _) (pow_mem hz_zx 2) (h1_ord.trans h2_ord.symm)
    have hx_half_eq : x ^ (2 ^ (kx - 1)) = z ^ 2 :=
      eq_of_mem_zpowers_orderOf_two h2_ord (heq ▸ Subgroup.mem_zpowers _)
        (fun h1 ↦ by rw [h1, orderOf_one] at h1_ord; omega)
    have hw2 : w ^ 2 = 1 := by
      rw [hw2_eq, hx1s, hx_half_eq, ← pow_add, show 2 + 2 = 4 by rfl,
        ← hz_ord4, pow_orderOf_eq_one]
    have hz2 : z ^ 2 = 1 := by
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hz_zw
      rw [← hj, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hw2, one_zpow]
    have hdvd := orderOf_dvd_of_pow_eq_one hz2; rw [hz_ord4] at hdvd; omega

/-- Inductive normalizer reduction for finite $p$-groups with $\gamma(G) = 1$: if $H$ is a
non-normal subgroup representing the unique non-normal conjugacy class of a finite $p$-group $G$,
and every quotient $G / Z_0$ (with $Z_0 \triangleleft G$ of order $p$) having $\gamma(G / Z_0) = 1$
is isomorphic to a modular maximal-cyclic $p$-group `ModularMaximalCyclicGroup p k'`
($p \neq 2 \lor 0 < k'$), then $|H| = p$, $N_G(H) \triangleleft G$ is a proper Dedekind subgroup
of index $p$, and $|\langle H^G \rangle| = p^2$. -/
theorem brandl_isPGroup_normalizer_reduction [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : IsPGroup p G) (hγ : nonNormalConjClassCount G = 1)
    {H : Subgroup G} (hH_not_norm : ¬ H.Normal)
    (hall : ∀ L : Subgroup G, ¬ L.Normal → L ∈ MulAction.orbit (ConjAct G) H)
    (hih : ∀ (Z₀ : Subgroup G) [Z₀.Normal], Nat.card Z₀ = p →
      nonNormalConjClassCount (G ⧸ Z₀) = 1 →
      ∃ k', (p ≠ 2 ∨ 0 < k') ∧
        Nonempty ((G ⧸ Z₀) ≃* ModularMaximalCyclicGroup p k')) :
    Nat.card H = p ∧
    (Subgroup.normalizer (H : Set G)).Normal ∧
    Subgroup.normalizer (H : Set G) < ⊤ ∧
    Subgroup.normalClosure (H : Set G) ≤ Subgroup.normalizer (H : Set G) ∧
    IsDedekind (Subgroup.normalizer (H : Set G)) ∧
    Nat.card (Subgroup.normalClosure (H : Set G)) = p ^ 2 ∧
    (Subgroup.normalizer (H : Set G)).index = p := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsNilpotent G := hG.isNilpotent
  obtain ⟨hH_cyc, q, n, hq, hn, hH_card⟩ :=
    isCyclic_and_card_prime_pow_of_orbit_all hH_not_norm hall
  have hqp : q = p := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hG.to_subgroup H)
    have hqdvd : q ∣ p ^ k := (hk.symm.trans hH_card) ▸ dvd_pow_self q (by omega)
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqdvd)
  subst hqp
  obtain ⟨y_sub, hy_ord_sub⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  let y : G := y_sub
  have hy_mem : y ∈ H := y_sub.2
  have hy_ord : orderOf y = q ^ n := by rw [Subgroup.orderOf_coe, hy_ord_sub, hH_card]
  have hH_eq_zy : H = Subgroup.zpowers y :=
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hy_mem)
      (by rw [Nat.card_zpowers, hy_ord, hH_card])).symm
  have hH_lt_top : H < ⊤ :=
    lt_top_iff_ne_top.mpr fun htop ↦ hH_not_norm (htop ▸ Subgroup.normal_top)
  let M : Subgroup G := Subgroup.normalizer (H : Set G)
  have hH_lt_norm : H < M := Group.normalizerCondition_of_isNilpotent H hH_lt_top
  have hM_norm : M.Normal := (normal_of_lt_or_gt hall).2 M hH_lt_norm
  have hM_lt_top : M < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
    hH_not_norm (Subgroup.normalizer_eq_top_iff.mp htop)
  let N : Subgroup G := Subgroup.normalClosure (H : Set G)
  have hN_norm : N.Normal := Subgroup.normalClosure_normal
  have hH_le_N : H ≤ N := Subgroup.subset_normalClosure
  have hH_lt_N : H < N := lt_of_le_of_ne hH_le_N fun heq ↦ hH_not_norm (heq ▸ hN_norm)
  have hN_le_of_gt : ∀ S : Subgroup G, H < S → N ≤ S := fun S hHS ↦ by
    have hSn : S.Normal := (normal_of_lt_or_gt hall).2 S hHS
    exact Subgroup.normalClosure_le_normal hHS.le
  have hN_le_M : N ≤ M := hN_le_of_gt M hH_lt_norm
  have horb_le_N : ∀ K : Subgroup G, K ∈ MulAction.orbit (ConjAct G) H → K ≤ N := by
    rintro K ⟨g, rfl⟩ x hx
    change x ∈ g • H at hx
    rw [conjAct_smul_eq] at hx
    obtain ⟨h, hh, rfl⟩ := hx
    exact hN_norm.conj_mem h (hH_le_N hh) (ConjAct.ofConjAct g)
  have hM_ded : IsDedekind M := by
    rw [isDedekind_iff]; intro L
    let L' : Subgroup G := L.map M.subtype
    have hL'_norm_in_M : ∀ x ∈ L', ∀ m ∈ M, m * x * m⁻¹ ∈ L' := by
      by_cases hLn : L'.Normal
      · intro x hx m _; exact hLn.conj_mem x hx m
      · obtain ⟨g, hg⟩ := hall L' hLn
        change g • H = L' at hg
        intro x hx m hm
        have h1 : (ConjAct.ofConjAct g)⁻¹ * m * ConjAct.ofConjAct g ∈ M :=
          hM_norm.conj_mem' m hm (ConjAct.ofConjAct g)
        have h2 : (ConjAct.ofConjAct g)⁻¹ * x * ConjAct.ofConjAct g ∈ H := by
          rw [← hg, conjAct_smul_eq] at hx
          obtain ⟨h, hh, hxh⟩ := hx
          have : (ConjAct.ofConjAct g)⁻¹ * x * ConjAct.ofConjAct g = h := by
            rw [← hxh]; simp [MulAut.conj_apply, mul_assoc]
          exact this ▸ hh
        have h3 : ((ConjAct.ofConjAct g)⁻¹ * m * ConjAct.ofConjAct g) *
            ((ConjAct.ofConjAct g)⁻¹ * x * ConjAct.ofConjAct g) *
            ((ConjAct.ofConjAct g)⁻¹ * m * ConjAct.ofConjAct g)⁻¹ ∈ H :=
          (Subgroup.mem_normalizer_iff.mp h1 _).mp h2
        rw [← hg, conjAct_smul_eq]
        refine ⟨_, h3, ?_⟩
        simp [MulAut.conj_apply]; group
    refine ⟨fun ⟨x, hxM⟩ hxL ⟨m, hmM⟩ ↦ ?_⟩
    obtain ⟨⟨z, hzM⟩, hzL, hzx⟩ := hL'_norm_in_M x ⟨⟨x, hxM⟩, hxL, rfl⟩ m hmM
    have heq : (⟨m, hmM⟩ : M) * ⟨x, hxM⟩ * (⟨m, hmM⟩ : M)⁻¹ = ⟨z, hzM⟩ :=
      Subtype.ext hzx.symm
    exact heq ▸ hzL
  have hHM_norm : (H.subgroupOf M).Normal := IsDedekind.normal _
  let Q := M ⧸ H.subgroupOf M
  have hQ_p : IsPGroup q Q := (hG.to_subgroup M).to_quotient _
  have hQ_ded : IsDedekind Q := IsDedekind.quotient _
  have hQ_nontriv : Nontrivial Q := by
    have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup (H.subgroupOf M)
    have hcH : Nat.card (H.subgroupOf M) = Nat.card H :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH_lt_norm.le).toEquiv
    have hltM : Nat.card H < Nat.card M := card_lt_of_lt hH_lt_norm
    have hQ_gt1 : 1 < Nat.card Q := by
      rw [hcH] at hcard; nlinarith [Nat.card_pos (α := H)]
    exact Finite.one_lt_card_iff_nontrivial.mp hQ_gt1
  have hNH_le_all : ∀ K : Subgroup Q, K ≠ ⊥ →
      (N.subgroupOf M).map (QuotientGroup.mk' (H.subgroupOf M)) ≤ K := by
    intro K hK_ne
    let S_M : Subgroup M := K.comap (QuotientGroup.mk' (H.subgroupOf M))
    let S : Subgroup G := S_M.map M.subtype
    have hHS : H < S := by
      have hH_le_SM : H.subgroupOf M ≤ S_M := fun x hx ↦ by
        change QuotientGroup.mk' (H.subgroupOf M) x ∈ K
        have h1 : QuotientGroup.mk' (H.subgroupOf M) x = 1 :=
          (QuotientGroup.eq_one_iff (N := H.subgroupOf M) x).mpr hx
        rw [h1]; exact K.one_mem
      have hH_le_S : H ≤ S := by
        have := Subgroup.map_mono (f := M.subtype) hH_le_SM
        rwa [Subgroup.map_subgroupOf_eq_of_le hH_lt_norm.le] at this
      refine lt_of_le_of_ne hH_le_S fun heq ↦ hK_ne ?_
      have hSM_eq : S_M = H.subgroupOf M :=
        Subgroup.map_injective M.subtype_injective
          (by rw [Subgroup.map_subgroupOf_eq_of_le hH_lt_norm.le]; exact heq.symm)
      have hK_eq := congrArg (Subgroup.map (QuotientGroup.mk' (H.subgroupOf M))) hSM_eq
      rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _)] at hK_eq
      rw [hK_eq, eq_bot_iff]
      rintro _ ⟨x, hx, rfl⟩
      exact (QuotientGroup.eq_one_iff (N := H.subgroupOf M) x).mpr hx
    have hNS : N ≤ S := hN_le_of_gt S hHS
    have hNM_le_SM : N.subgroupOf M ≤ S_M := fun x hx ↦ by
      obtain ⟨y, hy, hyx⟩ := hNS hx
      exact (M.subtype_injective hyx) ▸ hy
    have hmap := Subgroup.map_mono (f := QuotientGroup.mk' (H.subgroupOf M)) hNM_le_SM
    rwa [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _)] at hmap
  obtain ⟨q₀, _, hq₀_ord⟩ := hQ_p.exists_mem_center_orderOf_eq_prime
  have hNH_eq_zq₀ : (N.subgroupOf M).map (QuotientGroup.mk' (H.subgroupOf M)) =
      Subgroup.zpowers q₀ := by
    have hle := hNH_le_all (Subgroup.zpowers q₀) (by
      rw [ne_eq, Subgroup.zpowers_eq_bot]; intro h1; rw [h1, orderOf_one] at hq₀_ord
      exact hq.ne_one hq₀_ord.symm)
    have hne_bot : (N.subgroupOf M).map (QuotientGroup.mk' (H.subgroupOf M)) ≠ ⊥ := by
      intro hbot
      have hN_le_H : N ≤ H := fun x hx ↦ by
        have hxM : x ∈ M := hN_le_M hx
        have h1 : QuotientGroup.mk' (H.subgroupOf M) ⟨x, hxM⟩ ∈ (⊥ : Subgroup Q) :=
          hbot ▸ ⟨⟨x, hxM⟩, hx, rfl⟩
        exact (QuotientGroup.eq_one_iff (N := H.subgroupOf M) ⟨x, hxM⟩).mp h1
      exact hH_lt_N.not_ge hN_le_H
    have hdvd : Nat.card ((N.subgroupOf M).map (QuotientGroup.mk' (H.subgroupOf M)) :
        Subgroup Q) ∣ q := by
      have h1 := Subgroup.card_dvd_of_le hle
      rwa [Nat.card_zpowers, hq₀_ord] at h1
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | hq_eq
    · exact absurd ((Subgroup.eq_bot_iff_card _).mpr h1) hne_bot
    · exact Subgroup.eq_of_le_of_card_ge hle (by rw [hq_eq, Nat.card_zpowers, hq₀_ord])
  have hQ_uniq : ∀ a b : Q, orderOf a = q → orderOf b = q →
      Subgroup.zpowers a = Subgroup.zpowers b := fun a b ha hb ↦ by
    have hle_a : Subgroup.zpowers q₀ ≤ Subgroup.zpowers a :=
      hNH_eq_zq₀ ▸ hNH_le_all (Subgroup.zpowers a) (by
        rw [ne_eq, Subgroup.zpowers_eq_bot]; intro h1; rw [h1, orderOf_one] at ha
        exact hq.ne_one ha.symm)
    have hle_b : Subgroup.zpowers q₀ ≤ Subgroup.zpowers b :=
      hNH_eq_zq₀ ▸ hNH_le_all (Subgroup.zpowers b) (by
        rw [ne_eq, Subgroup.zpowers_eq_bot]; intro h1; rw [h1, orderOf_one] at hb
        exact hq.ne_one hb.symm)
    have ha_eq : Subgroup.zpowers q₀ = Subgroup.zpowers a :=
      Subgroup.eq_of_le_of_card_ge hle_a (by rw [Nat.card_zpowers, Nat.card_zpowers, hq₀_ord, ha])
    have hb_eq : Subgroup.zpowers q₀ = Subgroup.zpowers b :=
      Subgroup.eq_of_le_of_card_ge hle_b (by rw [Nat.card_zpowers, Nat.card_zpowers, hq₀_ord, hb])
    exact ha_eq.symm.trans hb_eq
  have hN_card : Nat.card N = q ^ (n + 1) := by
    have hker : (H.subgroupOf M) ≤ N.subgroupOf M := fun x hx ↦ hH_le_N hx
    have hmap_card : Nat.card ((N.subgroupOf M).map (QuotientGroup.mk' (H.subgroupOf M)) :
        Subgroup Q) = q := by
      rw [hNH_eq_zq₀, Nat.card_zpowers, hq₀_ord]
    let φ := (QuotientGroup.mk' (H.subgroupOf M)).comp (N.subgroupOf M).subtype
    have hker_φ : φ.ker = (H.subgroupOf M).subgroupOf (N.subgroupOf M) := by
      ext ⟨x, hx⟩; simp [φ, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    have hrange_φ : φ.range = (N.subgroupOf M).map (QuotientGroup.mk' (H.subgroupOf M)) := by
      ext t; simp [φ, Subgroup.mem_map]
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    have h2 : Nat.card ((N.subgroupOf M) ⧸ φ.ker) = Nat.card φ.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    have h3 : Nat.card (N.subgroupOf M) = Nat.card N :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hN_le_M).toEquiv
    have h4 : Nat.card φ.ker = Nat.card H := by
      rw [hker_φ, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hker).toEquiv,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH_lt_norm.le).toEquiv]
    rw [h3, h2, hrange_φ, hmap_card, h4, hH_card] at h1
    rw [h1, pow_succ']
  let H₀ : Subgroup G := Subgroup.zpowers (y ^ q)
  have hH₀_le : H₀ ≤ H := Subgroup.zpowers_le.mpr (pow_mem hy_mem q)
  have hH₀_card : Nat.card H₀ = q ^ (n - 1) := by
    rw [Nat.card_zpowers, orderOf_pow' y hq.ne_zero, hy_ord,
      Nat.gcd_eq_right (dvd_pow_self q (by omega))]
    calc q ^ n / q = q ^ (n - 1 + 1) / q := by congr 2; omega
      _ = q ^ (n - 1) := by rw [pow_succ, Nat.mul_div_cancel _ hq.pos]
  have hH₀_lt : H₀ < H := lt_of_le_of_ne hH₀_le fun heq ↦ by
    have h1 : Nat.card H₀ = Nat.card H := by rw [heq]
    rw [hH₀_card, hH_card] at h1
    have := Nat.pow_right_injective hq.two_le h1; omega
  have hH₀_norm : H₀.Normal := (normal_of_lt_or_gt hall).1 H₀ hH₀_lt
  have hM_index : M.index = q := by
    have hstab : MulAction.stabilizer (ConjAct G) H =
        M.comap (ConjAct.ofConjAct : ConjAct G ≃* G).toMonoidHom := by
      ext g
      simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
      constructor
      · intro hsmul
        rw [Subgroup.mem_normalizer_iff]; intro h
        have h1 : ConjAct.ofConjAct g * h * (ConjAct.ofConjAct g)⁻¹ ∈ g • H ↔ h ∈ H := by
          rw [conjAct_smul_eq]
          constructor
          · rintro ⟨u, hu, hu_eq⟩
            have : u = h := by
              have := congrArg
                (fun z ↦ (ConjAct.ofConjAct g)⁻¹ * z * ConjAct.ofConjAct g) hu_eq
              simpa [MulAut.conj_apply, mul_assoc] using this
            exact this ▸ hu
          · intro hh; exact ⟨h, hh, rfl⟩
        rw [hsmul] at h1; exact h1.symm
      · intro hgM
        ext x; rw [conjAct_smul_eq]
        constructor
        · rintro ⟨h, hh, rfl⟩
          exact (Subgroup.mem_normalizer_iff.mp hgM h).mp hh
        · intro hx
          refine ⟨(ConjAct.ofConjAct g)⁻¹ * x * ConjAct.ofConjAct g, ?_,
            by simp [MulAut.conj_apply, mul_assoc]⟩
          have hconj :
              ConjAct.ofConjAct g * ((ConjAct.ofConjAct g)⁻¹ * x * ConjAct.ofConjAct g) *
              (ConjAct.ofConjAct g)⁻¹ = x := by group
          exact (Subgroup.mem_normalizer_iff.mp hgM _).mpr (hconj.symm ▸ hx)
    have horb_card : Nat.card (MulAction.orbit (ConjAct G) H) = M.index := by
      let _ := Fintype.ofFinite G
      let _ := Fintype.ofFinite (ConjAct G)
      let _ := Fintype.ofFinite (MulAction.orbit (ConjAct G) H)
      let _ := Fintype.ofFinite (MulAction.stabilizer (ConjAct G) H)
      have h1 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) H
      have h2 : Nat.card (MulAction.stabilizer (ConjAct G) H) = Nat.card M := by
        rw [hstab]
        exact Nat.card_congr
          { toFun := fun ⟨g, hg⟩ ↦ ⟨ConjAct.ofConjAct g, hg⟩
            invFun := fun ⟨g, hg⟩ ↦ ⟨ConjAct.toConjAct g, by simpa using hg⟩
            left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (ConjAct.toConjAct_ofConjAct g)
            right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (ConjAct.ofConjAct_toConjAct g) }
      have h3 : Nat.card (ConjAct G) = Nat.card G := Nat.card_congr ConjAct.ofConjAct.toEquiv
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        h2, h3, ← M.index_mul_card] at h1
      exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
    obtain ⟨km, hkm⟩ := hG.index M
    have hkm_pos : 1 ≤ km := by
      by_contra h0; have : km = 0 := by omega
      rw [this, pow_zero] at hkm
      exact hM_lt_top.ne (Subgroup.index_eq_one.mp hkm)
    have horb_le : Nat.card (MulAction.orbit (ConjAct G) H) ≤ q + 1 := by
      classical
      let _ := Fintype.ofFinite G
      let _ := Fintype.ofFinite (MulAction.orbit (ConjAct G) H)
      have hH₀_le_K : ∀ K ∈ MulAction.orbit (ConjAct G) H, H₀ ≤ K := by
        rintro K ⟨g, rfl⟩ x hx
        change x ∈ g • H; rw [conjAct_smul_eq]
        refine ⟨(ConjAct.ofConjAct g)⁻¹ * x * ConjAct.ofConjAct g,
          hH₀_le (hH₀_norm.conj_mem' x hx (ConjAct.ofConjAct g)),
          by simp [MulAut.conj_apply, mul_assoc]⟩
      have hdisj_diff : ∀ K₁ K₂ : MulAction.orbit (ConjAct G) H, K₁ ≠ K₂ →
          Disjoint ((K₁.1 : Set G) \ (H₀ : Set G)) ((K₂.1 : Set G) \ (H₀ : Set G)) := by
        intro K₁ K₂ hne; rw [Set.disjoint_left]; intro x hx₁ hx₂
        have hH₀_lt_inf : H₀ < K₁.1 ⊓ K₂.1 :=
          lt_of_le_of_ne (le_inf (hH₀_le_K K₁.1 K₁.2) (hH₀_le_K K₂.1 K₂.2))
            fun heq ↦ hx₁.2 (heq ▸ ⟨hx₁.1, hx₂.1⟩)
        have hinf_lt : K₁.1 ⊓ K₂.1 < K₁.1 :=
          lt_of_le_of_ne inf_le_left fun heq ↦ hne <| Subtype.ext <|
            Subgroup.eq_of_le_of_card_ge (heq ▸ inf_le_right)
              (by rw [natCard_eq_of_mem_orbit K₁.2, natCard_eq_of_mem_orbit K₂.2])
        have hdvd1 := Subgroup.card_dvd_of_le hH₀_lt_inf.le
        have hdvd2 := Subgroup.card_dvd_of_le hinf_lt.le
        rw [hH₀_card] at hdvd1
        rw [natCard_eq_of_mem_orbit K₁.2, hH_card] at hdvd2
        have hlt1 := card_lt_of_lt hH₀_lt_inf
        have hlt2 := card_lt_of_lt hinf_lt
        rw [hH₀_card] at hlt1
        rw [natCard_eq_of_mem_orbit K₁.2, hH_card] at hlt2
        obtain ⟨m, hm⟩ := hdvd1
        have hm_gt1 : 1 < m := by nlinarith [pow_pos hq.pos (n - 1)]
        have hm_dvd : m ∣ q := by
          rw [hm, show q ^ n = q ^ (n - 1) * q by rw [← pow_succ]; congr 1; omega] at hdvd2
          exact (Nat.mul_dvd_mul_iff_left (pow_pos hq.pos (n - 1))).mp hdvd2
        rcases (Nat.dvd_prime hq).mp hm_dvd with h1 | hq_eq
        · omega
        · rw [hm, hq_eq, ← pow_succ, show n - 1 + 1 = n by omega] at hlt2
          exact lt_irrefl _ hlt2
      let f_diff : MulAction.orbit (ConjAct G) H → Finset G := fun K ↦
        Finset.univ.filter fun x ↦ x ∈ K.1 ∧ x ∉ H₀
      have hf_disj : Set.PairwiseDisjoint
          (Finset.univ : Finset (MulAction.orbit (ConjAct G) H)) f_diff := by
        intro K₁ _ K₂ _ hne; change Disjoint (f_diff K₁) (f_diff K₂)
        rw [Finset.disjoint_left]; intro x hx₁ hx₂
        exact Set.disjoint_left.mp (hdisj_diff K₁ K₂ hne)
          ⟨(Finset.mem_filter.mp hx₁).2.1, (Finset.mem_filter.mp hx₁).2.2⟩
          ⟨(Finset.mem_filter.mp hx₂).2.1, (Finset.mem_filter.mp hx₂).2.2⟩
      have hf_sub : Finset.univ.biUnion f_diff ⊆
          Finset.univ.filter (fun x : G ↦ x ∈ N ∧ x ∉ H₀) := by
        intro x hx; obtain ⟨K, _, hxK⟩ := Finset.mem_biUnion.mp hx
        have h1 := (Finset.mem_filter.mp hxK).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, horb_le_N K.1 K.2 h1.1, h1.2⟩
      have hf_card : ∀ K : MulAction.orbit (ConjAct G) H,
          (f_diff K).card = q ^ n - q ^ (n - 1) := fun K ↦ by
        have h1 : (Finset.univ.filter (· ∈ K.1)).card = q ^ n := by
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
          exact (natCard_eq_of_mem_orbit K.2).trans hH_card
        have h2 : (Finset.univ.filter (· ∈ H₀)).card = q ^ (n - 1) := by
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
          exact hH₀_card
        have hsub : Finset.univ.filter (· ∈ H₀) ⊆ Finset.univ.filter (· ∈ K.1) :=
          fun x hx ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ x, hH₀_le_K K.1 K.2 (Finset.mem_filter.mp hx).2⟩
        have hdiff : f_diff K =
            Finset.univ.filter (· ∈ K.1) \ Finset.univ.filter (· ∈ H₀) := by
          ext x; simp [f_diff]
        rw [hdiff, Finset.card_sdiff_of_subset hsub, h1, h2]
      have hN_diff : (Finset.univ.filter (fun x : G ↦ x ∈ N ∧ x ∉ H₀)).card =
          q ^ (n + 1) - q ^ (n - 1) := by
        have h1 : (Finset.univ.filter (· ∈ N)).card = q ^ (n + 1) := by
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
          exact hN_card
        have h2 : (Finset.univ.filter (· ∈ H₀)).card = q ^ (n - 1) := by
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
          exact hH₀_card
        have hsub : Finset.univ.filter (· ∈ H₀) ⊆ Finset.univ.filter (· ∈ N) :=
          fun x hx ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ x, hH_le_N (hH₀_le (Finset.mem_filter.mp hx).2)⟩
        have hdiff : Finset.univ.filter (fun x : G ↦ x ∈ N ∧ x ∉ H₀) =
            Finset.univ.filter (· ∈ N) \ Finset.univ.filter (· ∈ H₀) := by ext x; simp
        rw [hdiff, Finset.card_sdiff_of_subset hsub, h1, h2]
      have hineq := Finset.card_le_card hf_sub
      rw [Finset.card_biUnion hf_disj, Finset.sum_congr rfl (fun K _ ↦ hf_card K),
        Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
        hN_diff] at hineq
      have hfactor1 : q ^ n - q ^ (n - 1) = q ^ (n - 1) * (q - 1) := by
        rw [Nat.mul_sub, mul_one, ← pow_succ, show n - 1 + 1 = n by omega]
      have hfactor2 : q ^ (n + 1) - q ^ (n - 1) = q ^ (n - 1) * ((q + 1) * (q - 1)) := by
        have hq2 : q ^ (n + 1) = q ^ (n - 1) * (q * q) := by
          rw [← pow_two, ← pow_add]; congr 1; omega
        have hsq : q * q - 1 = (q + 1) * (q - 1) := by
          have hq1 : 1 ≤ q := hq.one_le
          have hqq1 : 1 ≤ q * q := Nat.mul_pos hq.pos hq.pos
          zify [hq1, hqq1]; ring
        rw [hq2, ← hsq, Nat.mul_sub, mul_one]
      rw [hfactor1, hfactor2] at hineq
      have hpos : 0 < q ^ (n - 1) * (q - 1) :=
        mul_pos (pow_pos hq.pos _) (Nat.sub_pos_of_lt hq.one_lt)
      rw [show q ^ (n - 1) * ((q + 1) * (q - 1)) =
        (q + 1) * (q ^ (n - 1) * (q - 1)) by ring] at hineq
      exact Nat.le_of_mul_le_mul_right hineq hpos
    rw [horb_card, hkm] at horb_le
    have hkm_eq1 : km = 1 := by
      by_contra hne1
      have h1 : q ^ 2 ≤ q ^ km := Nat.pow_le_pow_right hq.pos (by omega)
      have h2 : q + 1 < q ^ 2 := by nlinarith [hq.two_le]
      omega
    rw [hkm, hkm_eq1, pow_one]
  have hn_eq_one : n = 1 := by
    by_contra hn_ne
    have hn_ge2 : 2 ≤ n := by omega
    let Z₀ : Subgroup G := Subgroup.zpowers (y ^ (q ^ (n - 1)))
    have hZ₀_le : Z₀ ≤ H := Subgroup.zpowers_le.mpr (pow_mem hy_mem _)
    have hZ₀_card : Nat.card Z₀ = q := by
      rw [Nat.card_zpowers, orderOf_pow' y (pow_pos hq.pos _).ne', hy_ord,
        Nat.gcd_eq_right (Nat.pow_dvd_pow q (by omega))]
      calc q ^ n / q ^ (n - 1) = (q ^ (n - 1) * q) / q ^ (n - 1) := by
            rw [← pow_succ]; congr 2; omega
        _ = q := Nat.mul_div_cancel_left q (pow_pos hq.pos _)
    have hZ₀_lt : Z₀ < H := lt_of_le_of_ne hZ₀_le fun heq ↦ by
      have h1 : Nat.card Z₀ = Nat.card H := by rw [heq]
      rw [hZ₀_card, hH_card] at h1
      have h2 : q ^ 1 = q ^ n := by simpa using h1
      have := Nat.pow_right_injective hq.two_le h2; omega
    have hZ₀_norm : Z₀.Normal := (normal_of_lt_or_gt hall).1 Z₀ hZ₀_lt
    have hHZ₀_not_norm : ¬ (H.map (QuotientGroup.mk' Z₀)).Normal :=
      fun hN ↦ hH_not_norm <| by
      have hcom := hN.comap (QuotientGroup.mk' Z₀)
      have heq : (H.map (QuotientGroup.mk' Z₀)).comap (QuotientGroup.mk' Z₀) = H := by
        rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hZ₀_le]
      exact heq ▸ hcom
    have hγ_quot : nonNormalConjClassCount (G ⧸ Z₀) = 1 := by
      have hle1 : nonNormalConjClassCount (G ⧸ Z₀) ≤ 1 :=
        hγ ▸ nonNormalConjClassCount_quotient_le Z₀
      have hne0 : nonNormalConjClassCount (G ⧸ Z₀) ≠ 0 := by
        rw [ne_eq, nonNormalConjClassCount_eq_zero_iff, isDedekind_iff]
        push Not; exact ⟨H.map (QuotientGroup.mk' Z₀), hHZ₀_not_norm⟩
      omega
    obtain ⟨k', hk'_cond, ⟨e'⟩⟩ := hih Z₀ hZ₀_card hγ_quot
    have hHZ₀_card : Nat.card (H.map (QuotientGroup.mk' Z₀) : Subgroup (G ⧸ Z₀)) = q := by
      let K' := (H.map (QuotientGroup.mk' Z₀)).map
        (e' : G ⧸ Z₀ →* ModularMaximalCyclicGroup q k')
      have hK'_not_norm : ¬ K'.Normal := fun hN ↦ hHZ₀_not_norm <| by
        have h1 := hN.map (e'.symm : _ →* G ⧸ Z₀) e'.symm.surjective
        have h2 : K'.map (e'.symm : _ →* G ⧸ Z₀) = H.map (QuotientGroup.mk' Z₀) := by
          rw [Subgroup.map_map]; convert Subgroup.map_id _
          ext t; exact e'.symm_apply_apply t
        exact h2 ▸ h1
      have hγM := ModularMaximalCyclicGroup.nonNormalConjClassCount_eq_one hq hk'_cond
      obtain ⟨S₀, _, hS₀_all⟩ := nonNormalConjClassCount_eq_one_iff_exists_orbit.mp hγM
      let s : ModularMaximalCyclicGroup q k' :=
        SplitMetacyclicGroup.s (q ^ (k' + 2)) q (ModularMaximalCyclicGroup.scaleUnit q k')
          (ModularMaximalCyclicGroup.scaleUnit_pow q k')
      have hs_nn : ¬ (Subgroup.zpowers s).Normal :=
        ModularMaximalCyclicGroup.not_normal_zpowers_s hq
      have hs_card : Nat.card (Subgroup.zpowers s) = q := by
        rw [Nat.card_zpowers]; dsimp only [s]
        rw [SplitMetacyclicGroup.s_def,
          orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
        change addOrderOf (1 : ZMod q) = q
        have : NeZero q := ⟨hq.ne_zero⟩; exact ZMod.addOrderOf_one q
      have hK'_card : Nat.card K' = q := by
        have h1 := natCard_eq_of_mem_orbit (hS₀_all K' hK'_not_norm)
        have h2 := natCard_eq_of_mem_orbit (hS₀_all (Subgroup.zpowers s) hs_nn)
        rw [h1, ← h2, hs_card]
      have h3 : Nat.card K' = Nat.card (H.map (QuotientGroup.mk' Z₀) : Subgroup (G ⧸ Z₀)) :=
        Nat.card_congr (Subgroup.equivMapOfInjective _ _ e'.injective).symm.toEquiv
      exact h3.symm.trans hK'_card
    have hn_eq_two : n = 2 := by
      let φ := (QuotientGroup.mk' Z₀).comp H.subtype
      have hker : φ.ker = Z₀.subgroupOf H := by
        ext ⟨x, hx⟩; simp [φ, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      have hrange : φ.range = H.map (QuotientGroup.mk' Z₀) := by
        ext t; simp [φ, Subgroup.mem_map]
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv, hrange, hHZ₀_card,
        hker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ₀_le).toEquiv, hZ₀_card, hH_card,
        ← pow_two] at h1
      exact Nat.pow_right_injective hq.two_le h1
    obtain ⟨x, hxM⟩ : ∃ x : G, x ∉ M := by
      by_contra h; push Not at h
      exact hM_lt_top.ne (eq_top_iff.mpr fun x _ ↦ h x)
    have hzx_norm : (Subgroup.zpowers x).Normal := by
      by_contra hnn
      exact hxM (hN_le_M (horb_le_N _ (hall _ hnn) (Subgroup.mem_zpowers x)))
    let z : G := ⁅x, y⁆
    have hz_N : z ∈ N := by
      have h1 : z = (x * y * x⁻¹) * y⁻¹ := by dsimp only [z]; rw [commutatorElement_def]
      exact h1 ▸ mul_mem (hN_norm.conj_mem y (hH_le_N hy_mem) x) (inv_mem (hH_le_N hy_mem))
    have hz_zx : z ∈ Subgroup.zpowers x := by
      have h1 : z = x * (y * x⁻¹ * y⁻¹) := by
        dsimp only [z]; rw [commutatorElement_def]; group
      exact h1 ▸ mul_mem (Subgroup.mem_zpowers x)
        (hzx_norm.conj_mem x⁻¹ (inv_mem (Subgroup.mem_zpowers x)) y)
    have hz_not_H : z ∉ H := fun hzH ↦ hxM <| by
      rw [Subgroup.mem_normalizer_iff]; intro h; rw [hH_eq_zy] at hzH ⊢
      have hxy_mem : x * y * x⁻¹ ∈ Subgroup.zpowers y := by
        have heq : x * y * x⁻¹ = z * y := by dsimp only [z]; rw [commutatorElement_def]; group
        exact heq ▸ mul_mem hzH (Subgroup.mem_zpowers y)
      constructor
      · intro hh; obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
        have hpow : x * y ^ j * x⁻¹ = (x * y * x⁻¹) ^ j := by
          simpa only [MulAut.conj_apply] using map_zpow (MulAut.conj x) y j
        exact hpow ▸ zpow_mem hxy_mem j
      · intro hconj
        have hmap_eq : (Subgroup.zpowers y).map (MulAut.conj x).toMonoidHom =
            Subgroup.zpowers y :=
          Subgroup.eq_of_le_of_card_ge
            (Subgroup.map_le_iff_le_comap.mpr (Subgroup.zpowers_le.mpr hxy_mem))
            (by rw [Nat.card_congr
              (Subgroup.equivMapOfInjective _ _ (MulAut.conj x).injective).symm.toEquiv])
        obtain ⟨u, hu, hu_eq⟩ := hmap_eq ▸ hconj
        have : u = h := by
          have := congrArg (fun g ↦ x⁻¹ * g * x) hu_eq
          simpa [MulAut.conj_apply, mul_assoc] using this
        exact this ▸ hu
    obtain ⟨kx, hkx⟩ := (IsPGroup.iff_orderOf.mp hG) x
    have hinf_lt_zx : Subgroup.zpowers x ⊓ N < Subgroup.zpowers x :=
      lt_of_le_of_ne inf_le_left fun heq ↦ hxM (hN_le_M ((heq ▸ Subgroup.mem_zpowers x).2))
    obtain ⟨kt, hkt⟩ := IsPGroup.iff_card.mp (hG.to_subgroup (Subgroup.zpowers x ⊓ N))
    have hkt_lt_kx : kt < kx := by
      have hlt := card_lt_of_lt hinf_lt_zx
      rw [hkt, Nat.card_zpowers, hkx] at hlt
      exact (Nat.pow_lt_pow_iff_right hq.one_lt).mp hlt
    have hN_ded : IsDedekind N := IsDedekind.of_injective
      (f := Subgroup.inclusion hN_le_M) (Subgroup.inclusion_injective hN_le_M)
    by_cases hyz : Commute y z
    · exact brandl_isPGroup_not_card_sq_of_comm hq hall hy_mem (hn_eq_two ▸ hy_ord) hH_eq_zy
        hN_norm hH_le_N hN_le_of_gt horb_le_N hH₀_le hH₀_norm rfl hz_N hz_zx hz_not_H
        hkx hkt hkt_lt_kx hyz
    · exact brandl_isPGroup_not_card_sq_of_not_comm hq hG hall (hn_eq_two ▸ hH_card) hy_mem
        (hn_eq_two ▸ hy_ord) hH_eq_zy hH_le_N hN_le_of_gt hN_le_M horb_le_N
        (by rw [hN_card, hn_eq_two]) hN_ded hH₀_le (by rw [hH₀_card, hn_eq_two]; simp)
        hxM hzx_norm rfl hz_N hz_zx hz_not_H hkx hyz
  subst hn_eq_one
  rw [pow_one] at hH_card
  exact ⟨hH_card, hM_norm, hM_lt_top, hN_le_M, hM_ded, hN_card, hM_index⟩

end BrandlReduction

end Group
