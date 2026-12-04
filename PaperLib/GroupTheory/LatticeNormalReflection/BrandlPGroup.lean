module

public import PaperLib.GroupTheory.LatticeNormalReflection.NonnormalConjClasses

import PaperLib.GroupTheory.LatticeNormalReflection.BrandlReduction
import PaperLib.GroupTheory.LatticeNormalReflection.DedekindPGroup
import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.SpecificGroups.Dihedral
import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import PaperLib.GroupTheory.SpecificGroups.Semidihedral
import Mathlib.GroupTheory.Sylow
import TauCeti.GroupTheory.PGroup
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups

/-!
# Brandl's Theorem for Finite $p$-Groups

This module proves the $p$-group case of Brandl's classification theorem (1995): every finite
$p$-group $G$ with $\gamma(G) = \mathrm{nonNormalConjClassCount}(G) = 1$ is isomorphic to
`ModularMaximalCyclicGroup p k` for some $k \in \mathbb{N}$ with $p \neq 2 \lor 0 < k$.

## Proof outline

Let $G$ be a finite $p$-group with $\gamma(G) = 1$ and representative non-normal subgroup $H$.

1. By `Group.isCyclic_and_card_prime_pow_of_orbit_all`, $H = \langle y \rangle$ is cyclic of
   order $p^n$ ($n \ge 1$). Setting $M := N_G(H)$ and $N := \langle H^G \rangle \le M$, every
   subgroup of $M$ is normal in $M$ (so $M$ and $Q := M / H$ are Dedekind), $|N| = p^{n+1}$,
   and $[G : M] = p$.
2. By strong induction on $|G|$ (passing to $G / Z_0$ where $Z_0 \le H$ has order $p$ when
   $n \ge 2$), we reduce to $n \le 2$, and then exclude $n = 2$ by separating the abelian
   and quaternion ($N \cong Q_8$) cases for $N$. Thus $|H| = p$ and $|N| = p^2$.
3. Applying `Group.isMulCommutative_or_quaternion_two_of_isDedekind_unique_order_prime` to
   $Q = M / H$ rules out $Q \cong Q_8$, so $Q$ is cyclic of order $p^m$ ($m \ge 1$) and
   $M = \langle u \rangle \times H$ is abelian of type $(p^m, p)$ with $|G| = p^{m+2}$.
4. Picking $x \in G \setminus M$ and writing $x^p = u^r y^e$, we prove $p \nmid r$, so
   $\mathrm{ord}(x) = p^{m+1}$ and $\langle x \rangle$ is a cyclic maximal subgroup of $G$.
   For $p$ odd this gives $G \simeq* \mathrm{ModularMaximalCyclicGroup}\ p\ (m - 1)$ directly;
   for $p = 2$ Suzuki's classification `IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two`
   plus the exclusions of $C_2 \times C_{2^{m+1}}$, $D_{2^{m+1}}$, $Q_{2^m}$, and $SD_{m-2}$
   forces $G \simeq* \mathrm{ModularMaximalCyclicGroup}\ 2\ (m - 1)$ with $m \ge 2$.

## Main declarations

- `Group.brandl_of_isPGroup`: every finite $p$-group with $\gamma(G) = 1$ is isomorphic to
  `ModularMaximalCyclicGroup p k` with $p \neq 2 \lor 0 < k$.
-/

@[expose] public section

open scoped Pointwise commutatorElement

namespace Group

section BrandlPGroup

variable {G : Type*} [Group G]

/-- Power identity for a semidirect-like product: if `x * u * x⁻¹ = u ^ lam`, then for every
$k \in \mathbb{N}$ and $t \in \mathbb{Z}$,
`(u ^ t * x) ^ k = u ^ (t * ∑ i ∈ Finset.range k, lam ^ i) * x ^ k`. -/
private lemma zpow_mul_pow_of_conj {x u : G} {lam : ℤ} (hconj : x * u * x⁻¹ = u ^ lam)
    (t : ℤ) (k : ℕ) :
    (u ^ t * x) ^ k = u ^ (t * ∑ i ∈ Finset.range k, lam ^ i) * x ^ k := by
  have hconj_zpow : ∀ s : ℤ, x * u ^ s = u ^ (lam * s) * x := fun s ↦ by
    apply mul_inv_eq_iff_eq_mul.mp
    calc x * u ^ s * x⁻¹ = (x * u * x⁻¹) ^ s := by
          simpa only [MulAut.conj_apply] using map_zpow (MulAut.conj x) u s
      _ = (u ^ lam) ^ s := by rw [hconj]
      _ = u ^ (lam * s) := by rw [← zpow_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, ← mul_assoc, mul_assoc (u ^ t), hconj_zpow, ← mul_assoc, ← zpow_add,
      mul_assoc, ← pow_succ']
    congr 2
    rw [Finset.sum_range_succ', pow_zero, mul_add, mul_one, mul_left_comm, Finset.mul_sum]
    have hsum : ∑ i ∈ Finset.range k, lam * lam ^ i = ∑ i ∈ Finset.range k, lam ^ (i + 1) :=
      Finset.sum_congr rfl fun i _ ↦ (pow_succ' lam i).symm
    rw [hsum, add_comm]

/-- For an odd prime $q$ and $m \ge 2$, if $\lambda \equiv 1 + c q^{m-1} \pmod{q^m}$, then
$\sum_{i=0}^{q-1} \lambda^i \equiv q \pmod{q^m}$. -/
private lemma zmod_geom_sum_eq_prime_odd {q m : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hm : 2 ≤ m)
    {lam : ℤ} {c : ℕ}
    (hlam : (lam : ZMod (q ^ m)) = 1 + (c : ZMod (q ^ m)) * (q : ZMod (q ^ m)) ^ (m - 1)) :
    ((∑ i ∈ Finset.range q, lam ^ i : ℤ) : ZMod (q ^ m)) = (q : ZMod (q ^ m)) := by
  let e : ZMod (q ^ m) := (c : ZMod (q ^ m)) * (q : ZMod (q ^ m)) ^ (m - 1)
  have he2 : e ^ 2 = 0 := by
    have hpow : (q : ZMod (q ^ m)) ^ (2 * (m - 1)) = 0 := by
      have hdvd : q ^ m ∣ q ^ (2 * (m - 1)) := Nat.pow_dvd_pow q (by omega)
      have hcast : ((q ^ (2 * (m - 1)) : ℕ) : ZMod (q ^ m)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      simpa using hcast
    calc e ^ 2 = (c : ZMod (q ^ m)) ^ 2 * (q : ZMod (q ^ m)) ^ (2 * (m - 1)) := by
          dsimp only [e]; rw [mul_pow, ← pow_mul, mul_comm (m - 1) 2]
      _ = 0 := by rw [hpow, mul_zero]
  have hpow_e : ∀ i : ℕ, (1 + e) ^ i = 1 + (i : ZMod (q ^ m)) * e := fun i ↦ by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, ih, mul_add, mul_one, add_mul, one_mul, mul_assoc, ← sq, he2, mul_zero,
        add_zero, Nat.cast_succ, add_mul, one_mul, add_assoc]
  rw [Int.cast_sum]
  have hsum : ∑ i ∈ Finset.range q, ((lam ^ i : ℤ) : ZMod (q ^ m)) =
      ∑ i ∈ Finset.range q, (1 + (i : ZMod (q ^ m)) * e) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Int.cast_pow, hlam, hpow_e i]
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    ← Finset.sum_mul]
  have hsum_i : (∑ i ∈ Finset.range q, (i : ZMod (q ^ m))) =
      (((q * (q - 1) / 2 : ℕ) : ZMod (q ^ m))) := by
    have hnat := Finset.sum_range_id q
    have h1 := congrArg (Nat.cast : ℕ → ZMod (q ^ m)) hnat
    simpa [Nat.cast_sum] using h1
  rw [hsum_i]
  obtain ⟨u, hu⟩ := hq.odd_of_ne_two hq2
  have htri : q * (q - 1) / 2 = q * u := by
    rw [show q - 1 = 2 * u by omega, show q * (2 * u) = 2 * (q * u) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  rw [htri, Nat.cast_mul]
  have hqe : (q : ZMod (q ^ m)) * e = 0 := by
    have h1 : (q : ZMod (q ^ m)) * (q : ZMod (q ^ m)) ^ (m - 1) = 0 := by
      rw [← pow_succ', show m - 1 + 1 = m by omega]
      exact_mod_cast ZMod.natCast_self (q ^ m)
    calc (q : ZMod (q ^ m)) * e = (c : ZMod (q ^ m)) *
            ((q : ZMod (q ^ m)) * (q : ZMod (q ^ m)) ^ (m - 1)) := by dsimp only [e]; ring
      _ = 0 := by rw [h1, mul_zero]
  rw [mul_assoc, mul_comm (u : ZMod (q ^ m)), ← mul_assoc, hqe, zero_mul, add_zero]

/-- For an odd prime `q`, if a finite group `G` of order `q ^ (k₀ + 3)` has a normal cyclic
subgroup `⟨x⟩` of order `q ^ (k₀ + 2)` and an element `y` of order `q` not commuting with `x`,
then `G ≃* ModularMaximalCyclicGroup q k₀`. -/
private lemma brandl_odd_prime_modular_equiv [Finite G] {q k₀ : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) {x y : G}
    (hG_card : Nat.card G = q ^ (k₀ + 3))
    (hx_ord : orderOf x = q ^ (k₀ + 2)) (hy_ord : orderOf y = q)
    (hzx_norm : (Subgroup.zpowers x).Normal) (hnc : ¬ Commute x y) :
    Nonempty (G ≃* ModularMaximalCyclicGroup q k₀) := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨lam, hlam⟩ := Subgroup.mem_zpowers_iff.mp
    (hzx_norm.conj_mem x (Subgroup.mem_zpowers x) y)
  have hlam_eq : y * x * y⁻¹ = x ^ lam := hlam.symm
  have hconj_pow : ∀ k : ℕ, y ^ k * x * (y ^ k)⁻¹ = x ^ (lam ^ k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ihk =>
      calc y ^ (k + 1) * x * (y ^ (k + 1))⁻¹
          = y * (y ^ k * x * (y ^ k)⁻¹) * y⁻¹ := by rw [pow_succ']; group
        _ = (y * x * y⁻¹) ^ (lam ^ k) := by
              rw [ihk, ← MulAut.conj_apply y, map_zpow, MulAut.conj_apply]
        _ = x ^ (lam ^ (k + 1)) := by rw [hlam_eq, ← zpow_mul, pow_succ']
  have hlam_q : ((lam : ZMod (q ^ (k₀ + 2))) ^ q) = 1 := by
    have h1 := hconj_pow q
    rw [← hy_ord, pow_orderOf_eq_one, one_mul, inv_one, mul_one] at h1
    have h2 : x ^ (lam ^ q - 1) = 1 := by
      rw [zpow_sub, zpow_one, ← hy_ord, ← h1, mul_inv_cancel]
    have hdvd : ((q ^ (k₀ + 2) : ℕ) : ℤ) ∣ lam ^ q - 1 := by
      simpa [hx_ord] using orderOf_dvd_iff_zpow_eq_one.mpr h2
    have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q ^ (k₀ + 2))).mpr hdvd
    push_cast at h3; exact sub_eq_zero.mp h3
  obtain ⟨c, hc⟩ := zmod_pow_prime_eq_one_odd hq hq2 (by omega : 2 ≤ k₀ + 2) hlam_q
  have hzpow_x : ∀ a₁ a₂ : ℤ,
      (a₁ : ZMod (q ^ (k₀ + 2))) = (a₂ : ZMod (q ^ (k₀ + 2))) → x ^ a₁ = x ^ a₂ :=
    fun a₁ a₂ h ↦ by
      obtain ⟨t, ht⟩ :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (a₁ - a₂) (q ^ (k₀ + 2))).mp
          (by push_cast; rw [h, sub_self])
      rw [show a₁ = a₂ + ((q ^ (k₀ + 2) : ℕ) : ℤ) * t by linarith, zpow_add, zpow_mul,
        zpow_natCast, ← hx_ord, pow_orderOf_eq_one, one_zpow, mul_one]
  have hc_ne0 : (c : ZMod q) ≠ 0 := fun h0 ↦ hnc <| by
    obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff c q).mp h0
    have hlam1 : (lam : ZMod (q ^ (k₀ + 2))) = 1 := by
      rw [hc, ht, Nat.cast_mul, mul_assoc, mul_comm (t : ZMod (q ^ (k₀ + 2))), ← mul_assoc,
        show k₀ + 2 - 1 = k₀ + 1 by rfl, ← pow_succ',
        show ((q : ZMod (q ^ (k₀ + 2))) ^ (k₀ + 2)) = 0 by
          exact_mod_cast ZMod.natCast_self (q ^ (k₀ + 2)), zero_mul, add_zero]
    have hyx : y * x * y⁻¹ = x :=
      hlam_eq.trans (by simpa using hzpow_x lam 1 (by simpa using hlam1))
    exact (mul_inv_eq_iff_eq_mul.mp hyx).symm
  let j : ℕ := ((c : ZMod q)⁻¹).val
  have hj_pos : 0 < j := Nat.pos_of_ne_zero fun h0 ↦
    inv_ne_zero hc_ne0 ((ZMod.val_eq_zero _).mp h0)
  have hj_lt : j < q := ZMod.val_lt _
  let y' : G := y ^ j
  have hy'_ord : orderOf y' = q := by
    rw [orderOf_pow' y hj_pos.ne', hy_ord,
      Nat.Coprime.gcd_eq_one (hq.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt hj_pos hj_lt)), Nat.div_one]
  have hconj_y' : y' * x * (y')⁻¹ =
      x ^ (ZMod.cast ((ModularMaximalCyclicGroup.scaleUnit q k₀ :
        (ZMod (q ^ (k₀ + 2)))ˣ) : ZMod (q ^ (k₀ + 2))) : ℤ) := by
    have hpow_lam : ((lam ^ j : ℤ) : ZMod (q ^ (k₀ + 2))) =
        1 + (q : ZMod (q ^ (k₀ + 2))) ^ (k₀ + 1) := by
      let e : ZMod (q ^ (k₀ + 2)) :=
        (c : ZMod (q ^ (k₀ + 2))) * (q : ZMod (q ^ (k₀ + 2))) ^ (k₀ + 1)
      have he2 : e ^ 2 = 0 := by
        have hpow : (q : ZMod (q ^ (k₀ + 2))) ^ (2 * (k₀ + 1)) = 0 := by
          exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr
            (Nat.pow_dvd_pow q (by omega : k₀ + 2 ≤ 2 * (k₀ + 1)))
        calc e ^ 2
            = (c : ZMod (q ^ (k₀ + 2))) ^ 2 *
                (q : ZMod (q ^ (k₀ + 2))) ^ (2 * (k₀ + 1)) := by
              dsimp only [e]; rw [mul_pow, ← pow_mul, mul_comm (k₀ + 1) 2]
          _ = 0 := by rw [hpow, mul_zero]
      have hpow_e :
          ∀ k : ℕ, (1 + e) ^ k = 1 + (k : ZMod (q ^ (k₀ + 2))) * e := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ihk =>
          calc (1 + e) ^ (k + 1) = (1 + e) ^ k * (1 + e) := pow_succ _ k
            _ = (1 + (k : ZMod (q ^ (k₀ + 2))) * e) * (1 + e) := by rw [ihk]
            _ = 1 + ((k : ZMod (q ^ (k₀ + 2))) + 1) * e +
                (k : ZMod (q ^ (k₀ + 2))) * e ^ 2 := by ring
            _ = 1 + ((k + 1 : ℕ) : ZMod (q ^ (k₀ + 2))) * e := by
                rw [he2, mul_zero, add_zero, Nat.cast_succ]
      have hcj_mod : ((j * c : ℕ) : ZMod q) = 1 := by
        push_cast; simp only [j, ZMod.natCast_zmod_val, inv_mul_cancel₀ hc_ne0]
      obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (((j * c : ℕ) : ℤ) - 1) q).mp
        (by rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, hcj_mod, sub_self])
      have hje :
          (j : ZMod (q ^ (k₀ + 2))) * e = (q : ZMod (q ^ (k₀ + 2))) ^ (k₀ + 1) := by
        have h1 : (((j * c : ℕ) : ZMod (q ^ (k₀ + 2))) - 1) *
            (q : ZMod (q ^ (k₀ + 2))) ^ (k₀ + 1) = 0 := by
          have hcast : ((j * c : ℕ) : ZMod (q ^ (k₀ + 2))) - 1 =
              (q : ZMod (q ^ (k₀ + 2))) * (t : ZMod (q ^ (k₀ + 2))) := by
            have := congrArg (Int.cast : ℤ → ZMod (q ^ (k₀ + 2))) ht
            simpa using this
          rw [hcast, mul_assoc, mul_comm (t : ZMod (q ^ (k₀ + 2))), ← mul_assoc,
            ← pow_succ',
            show ((q : ZMod (q ^ (k₀ + 2))) ^ (k₀ + 2)) = 0 by
              exact_mod_cast ZMod.natCast_self (q ^ (k₀ + 2)), zero_mul]
        have h2 : ((j * c : ℕ) : ZMod (q ^ (k₀ + 2))) *
            (q : ZMod (q ^ (k₀ + 2))) ^ (k₀ + 1) =
            (q : ZMod (q ^ (k₀ + 2))) ^ (k₀ + 1) := by
          rw [sub_mul, one_mul] at h1; exact sub_eq_zero.mp h1
        simpa only [e, Nat.cast_mul, mul_assoc] using h2
      rw [Int.cast_pow, hc, show k₀ + 2 - 1 = k₀ + 1 by rfl, hpow_e j, hje]
    have hscale_cast :
        ((ZMod.cast ((ModularMaximalCyclicGroup.scaleUnit q k₀ :
          (ZMod (q ^ (k₀ + 2)))ˣ) : ZMod (q ^ (k₀ + 2))) : ℤ) : ZMod (q ^ (k₀ + 2))) =
          1 + (q : ZMod (q ^ (k₀ + 2))) ^ (k₀ + 1) := by
      rw [ZMod.intCast_zmod_cast]
      exact ModularMaximalCyclicGroup.val_scaleUnit q k₀
    exact (hconj_pow j).trans (hzpow_x _ _ (hpow_lam.trans hscale_cast.symm))
  have hdisj : Subgroup.zpowers x ⊓ Subgroup.zpowers y' = ⊥ := by
    have hdvd : Nat.card (Subgroup.zpowers x ⊓ Subgroup.zpowers y' : Subgroup G) ∣ q := by
      simpa [Nat.card_zpowers, hy'_ord] using Subgroup.card_dvd_of_le
        (inf_le_right : Subgroup.zpowers x ⊓ Subgroup.zpowers y' ≤ Subgroup.zpowers y')
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | hq_eq
    · exact (Subgroup.eq_bot_iff_card _).mpr h1
    · exfalso
      have hinf_eq : Subgroup.zpowers x ⊓ Subgroup.zpowers y' = Subgroup.zpowers y' :=
        Subgroup.eq_of_le_of_card_ge
          (inf_le_right : Subgroup.zpowers x ⊓ Subgroup.zpowers y' ≤ Subgroup.zpowers y')
          (by rw [hq_eq, Nat.card_zpowers, hy'_ord])
      have hy'_in_zx : y' ∈ Subgroup.zpowers x :=
        (hinf_eq ▸ Subgroup.mem_zpowers y').1
      have hxy'_comm : Commute x y' := by
        obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hy'_in_zx
        rw [← hi]; exact Commute.zpow_right (Commute.refl x) i
      have hy_in_zy' : y ∈ Subgroup.zpowers y' := by
        have heq : Subgroup.zpowers y' = Subgroup.zpowers y :=
          Subgroup.eq_of_le_of_card_ge
            (Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers y) j))
            (by rw [Nat.card_zpowers, Nat.card_zpowers, hy'_ord, hy_ord])
        exact heq.symm ▸ Subgroup.mem_zpowers y
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hy_in_zy'
      exact hnc (hi ▸ hxy'_comm.zpow_right i)
  have hcard_eq : Nat.card G = q ^ (k₀ + 2) * q := by
    rw [hG_card, pow_succ]
  exact ⟨(SplitMetacyclicGroup.mulEquivOfOrder
    (pow_ne_zero _ hq.ne_zero) hq.ne_zero
    (ModularMaximalCyclicGroup.scaleUnit_pow q k₀)
    hx_ord hy'_ord hconj_y' hdisj hcard_eq).symm⟩

/-- Strong-induction worker for Brandl's theorem on finite $p$-groups. -/
private lemma brandl_of_isPGroup_aux :
    ∀ N_bound : ℕ, ∀ {G : Type*} [Group G] [Finite G] {q : ℕ}, q.Prime →
      IsPGroup q G → Nat.card G ≤ N_bound → nonNormalConjClassCount G = 1 →
      ∃ (k : ℕ), (q ≠ 2 ∨ 0 < k) ∧ Nonempty (G ≃* ModularMaximalCyclicGroup q k) := by
  intro N_bound
  induction N_bound with
  | zero =>
    intro G _ _ q _ _ hle _
    exact absurd (Nat.le_zero.mp hle) Nat.card_pos.ne'
  | succ N_bound ih =>
    intro G _ _ q hq hG hle hγ
    have : Fact q.Prime := ⟨hq⟩
    have : IsNilpotent G := hG.isNilpotent
    obtain ⟨H, hH_not_norm, hall⟩ := nonNormalConjClassCount_eq_one_iff_exists_orbit.mp hγ
    obtain ⟨hH_card, hM_norm, hM_lt_top, hN_le_M, hM_ded, hN_card, hM_index⟩ :=
      brandl_isPGroup_normalizer_reduction hq hG hγ hH_not_norm hall
        fun Z₀ _ hZ₀_card hγ_quot ↦ by
        have hcard_quot_lt : Nat.card (G ⧸ Z₀) ≤ N_bound := by
          have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup Z₀
          rw [hZ₀_card] at h1
          have := hq.two_le; have : 0 < Nat.card (G ⧸ Z₀) := Nat.card_pos; nlinarith
        exact ih hq (hG.to_quotient Z₀) hcard_quot_lt hγ_quot
    have hH_cyc : IsCyclic H := isCyclic_of_prime_card hH_card
    obtain ⟨y_sub, hy_ord_sub⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
    let y : G := y_sub
    have hy_mem : y ∈ H := y_sub.2
    have hy_ord : orderOf y = q := by rw [Subgroup.orderOf_coe, hy_ord_sub, hH_card]
    have hH_eq_zy : H = Subgroup.zpowers y :=
      (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hy_mem)
        (by rw [Nat.card_zpowers, hy_ord, hH_card])).symm
    have hH_lt_top : H < ⊤ :=
      lt_top_iff_ne_top.mpr fun htop ↦ hH_not_norm (htop ▸ Subgroup.normal_top)
    let M : Subgroup G := Subgroup.normalizer (H : Set G)
    have hH_lt_norm : H < M := Group.normalizerCondition_of_isNilpotent H hH_lt_top
    let N : Subgroup G := Subgroup.normalClosure (H : Set G)
    have hN_norm : N.Normal := Subgroup.normalClosure_normal
    have hH_le_N : H ≤ N := Subgroup.subset_normalClosure
    have hH_lt_N : H < N := lt_of_le_of_ne hH_le_N fun heq ↦ hH_not_norm (heq ▸ hN_norm)
    have hN_le_of_gt : ∀ S : Subgroup G, H < S → N ≤ S := fun S hHS ↦ by
      have hSn : S.Normal := (normal_of_lt_or_gt hall).2 S hHS
      exact Subgroup.normalClosure_le_normal hHS.le
    have horb_le_N : ∀ K : Subgroup G, K ∈ MulAction.orbit (ConjAct G) H → K ≤ N := by
      rintro K ⟨g, rfl⟩ x hx
      change x ∈ g • H at hx
      rw [conjAct_smul_eq] at hx
      obtain ⟨h, hh, rfl⟩ := hx
      exact hN_norm.conj_mem h (hH_le_N hh) (ConjAct.ofConjAct g)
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
        Subgroup.eq_of_le_of_card_ge hle_a
          (by rw [Nat.card_zpowers, Nat.card_zpowers, hq₀_ord, ha])
      have hb_eq : Subgroup.zpowers q₀ = Subgroup.zpowers b :=
        Subgroup.eq_of_le_of_card_ge hle_b
          (by rw [Nat.card_zpowers, Nat.card_zpowers, hq₀_ord, hb])
      exact ha_eq.symm.trans hb_eq
    have hy_comm_M : ∀ m ∈ M, Commute m y := fun m hm ↦
      commute_of_conj_mem_zpowers_prime hq hG hy_ord
        (hH_eq_zy ▸ (Subgroup.mem_normalizer_iff.mp hm y).mp hy_mem)
    have hnot_comm_y_of_not_M : ∀ g : G, g ∉ M → ¬ Commute g y := fun g hgM hcy ↦ hgM <| by
      rw [Subgroup.mem_normalizer_iff]; intro h; rw [hH_eq_zy]
      have hconj_y : g * y * g⁻¹ = y := mul_inv_eq_iff_eq_mul.mpr hcy.eq
      constructor
      · intro hh; obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
        have : g * y ^ j * g⁻¹ = (g * y * g⁻¹) ^ j := by
          simpa only [MulAut.conj_apply] using map_zpow (MulAut.conj g) y j
        rw [this, hconj_y]; exact Subgroup.zpow_mem_zpowers y j
      · intro hh; obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hh
        have : g * y ^ j * g⁻¹ = y ^ j := by
          simpa only [MulAut.conj_apply, hconj_y] using map_zpow (MulAut.conj g) y j
        have h2 : h = y ^ j := by
          have := congrArg (fun t ↦ g⁻¹ * t * g) (hj.symm.trans this.symm)
          simpa [mul_assoc] using this
        exact h2 ▸ Subgroup.zpow_mem_zpowers y j
    have hnot_pow_q_of_not_M : ∀ g : G, g ∉ M → g ^ q ≠ 1 := fun g hgM hgq ↦ by
      have hg_ne : g ≠ 1 := fun h1 ↦ hgM (h1 ▸ M.one_mem)
      have hg_ord : orderOf g = q :=
        ((Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hgq)).resolve_left
          fun h1 ↦ hg_ne (orderOf_eq_one_iff.mp h1)
      have hzg_norm : (Subgroup.zpowers g).Normal := by
        by_contra hnn
        exact hgM (hN_le_M (horb_le_N _ (hall _ hnn) (Subgroup.mem_zpowers g)))
      have hinf_bot : Subgroup.zpowers g ⊓ N = ⊥ := by
        have hdvd : Nat.card (Subgroup.zpowers g ⊓ N : Subgroup G) ∣ q := by
          simpa [Nat.card_zpowers, hg_ord] using Subgroup.card_dvd_of_le
            (inf_le_left : Subgroup.zpowers g ⊓ N ≤ Subgroup.zpowers g)
        rcases (Nat.dvd_prime hq).mp hdvd with h1 | hq_eq
        · exact (Subgroup.eq_bot_iff_card _).mpr h1
        · exfalso
          have heq : Subgroup.zpowers g ⊓ N = Subgroup.zpowers g :=
            Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hq_eq, Nat.card_zpowers, hg_ord])
          exact hgM (hN_le_M ((heq ▸ Subgroup.mem_zpowers g).2))
      have hcomm_gy : Commute g y := by
        have hmem : ⁅g, y⁆ ∈ Subgroup.zpowers g ⊓ N := by
          refine ⟨?_, ?_⟩
          · have h1 : ⁅g, y⁆ = g * (y * g⁻¹ * y⁻¹) := by
              rw [commutatorElement_def]; group
            exact h1 ▸ mul_mem (Subgroup.mem_zpowers g)
              (hzg_norm.conj_mem g⁻¹ (inv_mem (Subgroup.mem_zpowers g)) y)
          · have h1 : ⁅g, y⁆ = (g * y * g⁻¹) * y⁻¹ := by rw [commutatorElement_def]
            exact h1 ▸ mul_mem (hN_norm.conj_mem y (hH_le_N hy_mem) g)
              (N.inv_mem (hH_le_N hy_mem))
        rwa [hinf_bot, Subgroup.mem_bot, commutatorElement_eq_one_iff_commute] at hmem
      exact hnot_comm_y_of_not_M g hgM hcomm_gy
    have hpow_q_mem_M : ∀ g : G, g ^ q ∈ M := fun g ↦ by
      have h1 : (QuotientGroup.mk' M g) ^ q = 1 := by
        have h2 : (QuotientGroup.mk' M g) ^ Nat.card (G ⧸ M) = 1 := by
          let _ := Fintype.ofFinite (G ⧸ M)
          rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
        rwa [← Subgroup.index_eq_card, hM_index] at h2
      rw [← map_pow] at h1
      exact (QuotientGroup.eq_one_iff (N := M) (g ^ q)).mp h1
    have hQ_cyc : IsCyclic Q := by
      by_cases hQ_comm : IsMulCommutative Q
      · exact isCyclic_of_isPGroup_of_isMulCommutative_of_unique_order_prime hq hQ_p hQ_uniq
      · exfalso
        obtain ⟨hq2, hQ_card8, a_bar, b_bar, ha_bar4, hb_bar4, _, hba_bar_inv,
            _, hab_bar_top⟩ :=
          (isMulCommutative_or_quaternion_two_of_isDedekind_unique_order_prime
            hq hQ_p hQ_uniq).resolve_left hQ_comm
        subst hq2
        have hN_exp2 : ∀ u ∈ N, u ^ 2 = 1 := by
          have hN_ab : IsMulCommutative N :=
            IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by rw [hN_card])
          obtain ⟨x₀, hx₀M⟩ : ∃ x₀ : G, x₀ ∉ M := by
            by_contra h; push Not at h; exact hM_lt_top.ne (eq_top_iff.mpr fun g _ ↦ h g)
          let y' : G := x₀ * y * x₀⁻¹
          have hy'_N : y' ∈ N := hN_norm.conj_mem y (hH_le_N hy_mem) x₀
          have hy'_not_H : y' ∉ H := fun hy'H ↦ hnot_comm_y_of_not_M x₀ hx₀M <| by
            have hy'_ord : orderOf y' = 2 := by
              simpa only [MulAut.conj_apply] using ((MulAut.conj x₀).orderOf_eq y).trans hy_ord
            have h1 : y' = y := eq_of_mem_zpowers_orderOf_two hy_ord (hH_eq_zy ▸ hy'H)
              (fun h0 ↦ by rw [h0, orderOf_one] at hy'_ord; omega)
            exact mul_inv_eq_iff_eq_mul.mp h1
          have hN_eq : N = H ⊔ Subgroup.zpowers y' :=
            le_antisymm (hN_le_of_gt _ (lt_of_le_of_ne le_sup_left fun heq ↦ hy'_not_H
              (heq ▸ le_sup_right (α := Subgroup G) (Subgroup.mem_zpowers y'))))
              (sup_le hH_le_N (Subgroup.zpowers_le.mpr hy'_N))
          intro u hu
          let S₂ : Subgroup G :=
            { carrier := {v : G | v ∈ N ∧ v ^ 2 = 1}
              one_mem' := ⟨one_mem N, one_pow 2⟩
              mul_mem' := fun {v₁ v₂} hv₁ hv₂ ↦ ⟨mul_mem hv₁.1 hv₂.1, by
                have hc : Commute v₁ v₂ := congrArg Subtype.val
                  (@mul_comm' N _ hN_ab ⟨v₁, hv₁.1⟩ ⟨v₂, hv₂.1⟩)
                rw [hc.mul_pow, hv₁.2, hv₂.2, mul_one]⟩
              inv_mem' := fun {v} hv ↦ ⟨inv_mem hv.1, by rw [inv_pow, hv.2, inv_one]⟩ }
          have hsub_le : N ≤ S₂ := by
            rw [hN_eq, hH_eq_zy]
            refine sup_le
              (Subgroup.zpowers_le.mpr ⟨hH_le_N hy_mem, hy_ord ▸ pow_orderOf_eq_one y⟩)
              (Subgroup.zpowers_le.mpr ⟨hy'_N, ?_⟩)
            have : y' ^ 2 = x₀ * y ^ 2 * x₀⁻¹ := by
              simpa only [MulAut.conj_apply] using (map_pow (MulAut.conj x₀) y 2).symm
            rw [this, ← hy_ord, pow_orderOf_eq_one]; group
          exact (hsub_le hu).2
        obtain ⟨a_M, ha_M⟩ := QuotientGroup.mk'_surjective (H.subgroupOf M) a_bar
        obtain ⟨b_M, hb_M⟩ := QuotientGroup.mk'_surjective (H.subgroupOf M) b_bar
        let a : G := a_M.1
        let b : G := b_M.1
        have ha_M_mem : a ∈ M := a_M.2
        have hb_M_mem : b ∈ M := b_M.2
        have hsq_mem_N : ∀ (u_M : M) (u_bar : Q),
            QuotientGroup.mk' (H.subgroupOf M) u_M = u_bar → orderOf u_bar = 4 →
              (u_M : G) ^ 2 ∈ N ∧ (u_M : G) ^ 2 ∉ H ∧ orderOf (u_M : G) = 4 := by
          intro u_M u_bar hu_eq hu_ord4
          have hu2_ord : orderOf (u_bar ^ 2) = 2 := by
            rw [orderOf_pow' u_bar (by decide), hu_ord4]; decide
          have hu2_mem_NH :
              u_bar ^ 2 ∈ (N.subgroupOf M).map (QuotientGroup.mk' (H.subgroupOf M)) := by
            rw [hNH_eq_zq₀, ← hQ_uniq (u_bar ^ 2) q₀ hu2_ord hq₀_ord]
            exact Subgroup.mem_zpowers _
          obtain ⟨v_M, hv_N, hv_eq⟩ := hu2_mem_NH
          have hmul_eq : QuotientGroup.mk' (H.subgroupOf M) (u_M ^ 2 * v_M⁻¹) = 1 := by
            rw [map_mul, map_pow, map_inv, hu_eq, hv_eq, mul_inv_cancel]
          have hmem_H : (u_M : G) ^ 2 * (v_M : G)⁻¹ ∈ H :=
            (QuotientGroup.eq_one_iff (N := H.subgroupOf M) _).mp hmul_eq
          have hu2_N : (u_M : G) ^ 2 ∈ N := by
            have : (u_M : G) ^ 2 = ((u_M : G) ^ 2 * (v_M : G)⁻¹) * (v_M : G) := by group
            exact this ▸ mul_mem (hH_le_N hmem_H) hv_N
          have hu2_not_H : (u_M : G) ^ 2 ∉ H := fun hu2H ↦ by
            have h1 : u_bar ^ 2 = 1 := by
              rw [← hu_eq, ← map_pow]
              exact (QuotientGroup.eq_one_iff (N := H.subgroupOf M) _).mpr hu2H
            rw [h1, orderOf_one] at hu2_ord; omega
          have hu4 : (u_M : G) ^ 4 = 1 := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact hN_exp2 _ hu2_N
          have hu_ord : orderOf (u_M : G) = 4 := by
            obtain ⟨r, hr, hord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
              (show orderOf (u_M : G) ∣ 2 ^ 2 from orderOf_dvd_of_pow_eq_one hu4)
            have hr2 : r = 2 := by
              by_contra hne
              have hu2_1 : (u_M : G) ^ 2 = 1 :=
                orderOf_dvd_iff_pow_eq_one.mp (hord ▸ Nat.pow_dvd_pow 2 (by omega : r ≤ 1))
              exact hu2_not_H (hu2_1 ▸ H.one_mem)
            rw [hord, hr2]; decide
          exact ⟨hu2_N, hu2_not_H, hu_ord⟩
        obtain ⟨_, _, ha4⟩ := hsq_mem_N a_M a_bar ha_M ha_bar4
        obtain ⟨_, _, hb4⟩ := hsq_mem_N b_M b_bar hb_M hb_bar4
        have hza_norm : (Subgroup.zpowers a).Normal :=
          normal_of_card_ne hall (by rw [Nat.card_zpowers, ha4, hH_card]; decide)
        have hzb_norm : (Subgroup.zpowers b).Normal :=
          normal_of_card_ne hall (by rw [Nat.card_zpowers, hb4, hH_card]; decide)
        have hab_nc : ¬ Commute a b := fun hcab ↦ by
          have h1 : b_bar * a_bar * b_bar⁻¹ = a_bar := by
            rw [← ha_M, ← hb_M, ← map_mul, ← map_inv, ← map_mul]
            exact congrArg (QuotientGroup.mk' (H.subgroupOf M)) (Subtype.ext (by
              change b * a * b⁻¹ = a; exact mul_inv_eq_iff_eq_mul.mpr hcab.symm.eq))
          have h2 : a_bar ^ 2 = 1 := by
            have := hba_bar_inv.symm.trans h1
            rw [sq]; exact mul_eq_one_iff_eq_inv.mpr this.symm
          have hdvd := orderOf_dvd_of_pow_eq_one h2; rw [ha_bar4] at hdvd; omega
        have hba_inv : b * a * b⁻¹ = a⁻¹ :=
          (conj_eq_self_or_inv_of_orderOf_four ha4
            (hza_norm.conj_mem a (Subgroup.mem_zpowers a) b)).resolve_left
            fun h ↦ hab_nc (mul_inv_eq_iff_eq_mul.mp h).symm
        have hab_inv : a * b * a⁻¹ = b⁻¹ :=
          (conj_eq_self_or_inv_of_orderOf_four hb4
            (hzb_norm.conj_mem b (Subgroup.mem_zpowers b) a)).resolve_left
            fun h ↦ hab_nc (mul_inv_eq_iff_eq_mul.mp h)
        have ha2_eq_b2 : a ^ 2 = b ^ 2 := by
          have ha2_comm : a ^ 2 = ⁅b, a⁆ := by
            rw [commutatorElement_def, hba_inv, ← mul_inv_rev, ← sq]
            have ha4_1 : a ^ 4 = 1 := ha4 ▸ pow_orderOf_eq_one a
            exact eq_inv_of_mul_eq_one_left
              (by rw [← pow_add a 2 2, show 2 + 2 = 4 by rfl, ha4_1])
          have hb2_comm : b ^ 2 = ⁅a, b⁆ := by
            rw [commutatorElement_def, hab_inv, ← mul_inv_rev, ← sq]
            have hb4_1 : b ^ 4 = 1 := hb4 ▸ pow_orderOf_eq_one b
            exact eq_inv_of_mul_eq_one_left
              (by rw [← pow_add b 2 2, show 2 + 2 = 4 by rfl, hb4_1])
          have hinv_c : ⁅b, a⁆ = ⁅a, b⁆⁻¹ := (commutatorElement_inv a b).symm
          have hb2_inv : (b ^ 2)⁻¹ = b ^ 2 := by
            have hb4_1 : b ^ 4 = 1 := hb4 ▸ pow_orderOf_eq_one b
            exact (eq_inv_of_mul_eq_one_left
              (by rw [← pow_add b 2 2, show 2 + 2 = 4 by rfl, hb4_1])).symm
          rw [ha2_comm, hinv_c, ← hb2_comm, hb2_inv]
        let K : Subgroup G := Subgroup.zpowers a ⊔ Subgroup.zpowers b
        have hK_le_M : K ≤ M :=
          sup_le (Subgroup.zpowers_le.mpr ha_M_mem) (Subgroup.zpowers_le.mpr hb_M_mem)
        have hK_card : Nat.card K = 8 := by
          have hinf : Subgroup.zpowers a ⊓ Subgroup.zpowers b = Subgroup.zpowers (a ^ 2) := by
            refine le_antisymm ?_
              (le_inf (Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers a) 2))
                (Subgroup.zpowers_le.mpr (ha2_eq_b2 ▸ pow_mem (Subgroup.mem_zpowers b) 2)))
            intro t ⟨hta, htb⟩
            have hne : Subgroup.zpowers a ⊓ Subgroup.zpowers b ≠ Subgroup.zpowers a :=
              fun heq ↦ by
              obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (heq ▸ Subgroup.mem_zpowers a).2
              exact hab_nc (hj ▸ Commute.zpow_left (Commute.refl b) j)
            have hlt_c : Nat.card (Subgroup.zpowers a ⊓ Subgroup.zpowers b : Subgroup G) < 4 := by
              have h1 := card_lt_of_lt (lt_of_le_of_ne inf_le_left hne)
              rwa [Nat.card_zpowers, ha4] at h1
            have hdvd :
                Nat.card (Subgroup.zpowers a ⊓ Subgroup.zpowers b : Subgroup G) ∣ 4 := by
              have h1 := Subgroup.card_dvd_of_le
                (inf_le_left : Subgroup.zpowers a ⊓ Subgroup.zpowers b ≤ Subgroup.zpowers a)
              rwa [Nat.card_zpowers, ha4] at h1
            have ha2_ord : orderOf (a ^ 2) = 2 := by rw [orderOf_pow' a (by decide), ha4]; decide
            have hge2 :
                2 ≤ Nat.card (Subgroup.zpowers a ⊓ Subgroup.zpowers b : Subgroup G) := by
              have h1 := Subgroup.card_dvd_of_le (le_inf
                (Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers a) 2))
                (Subgroup.zpowers_le.mpr (ha2_eq_b2 ▸ pow_mem (Subgroup.mem_zpowers b) 2)))
              rw [Nat.card_zpowers, ha2_ord] at h1; exact Nat.le_of_dvd Nat.card_pos h1
            have hinf2 : Nat.card (Subgroup.zpowers a ⊓ Subgroup.zpowers b : Subgroup G) = 2 := by
              obtain ⟨d, hd⟩ := hdvd
              have hd2 : 2 ≤ d := by nlinarith
              nlinarith
            have heq := Subgroup.eq_of_le_of_card_ge (le_inf
              (Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers a) 2))
              (Subgroup.zpowers_le.mpr (ha2_eq_b2 ▸ pow_mem (Subgroup.mem_zpowers b) 2)))
              (by rw [hinf2, Nat.card_zpowers, ha2_ord])
            exact heq.symm ▸ ⟨hta, htb⟩
          have h1 := card_sup_mul_card_inf_of_normal (Subgroup.zpowers a) (Subgroup.zpowers b)
          have ha2_ord : orderOf (a ^ 2) = 2 := by rw [orderOf_pow' a (by decide), ha4]; decide
          rw [hinf, Nat.card_zpowers, Nat.card_zpowers, Nat.card_zpowers, ha4, hb4, ha2_ord] at h1
          change Nat.card K * 2 = 4 * 4 at h1; omega
        have hK_map_top : (K.subgroupOf M).map (QuotientGroup.mk' (H.subgroupOf M)) = ⊤ := by
          rw [eq_top_iff, ← hab_bar_top]
          exact sup_le
            (Subgroup.zpowers_le.mpr ⟨a_M, le_sup_left (α := Subgroup G)
              (Subgroup.mem_zpowers a), ha_M⟩)
            (Subgroup.zpowers_le.mpr ⟨b_M, le_sup_right (α := Subgroup G)
              (Subgroup.mem_zpowers b), hb_M⟩)
        have hK_inf_H : K ⊓ H = ⊥ := by
          let φ := (QuotientGroup.mk' (H.subgroupOf M)).comp (K.subgroupOf M).subtype
          have hrange : φ.range = ⊤ := by
            rw [← hK_map_top]; ext t; simp [φ, Subgroup.mem_map]
          have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
          have h2 : Nat.card ((K.subgroupOf M) ⧸ φ.ker) = 8 := by
            rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv, hrange,
              Subgroup.card_top, hQ_card8]
          have h3 : Nat.card (K.subgroupOf M) = 8 := by
            rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK_le_M).toEquiv, hK_card]
          rw [h3, h2] at h1
          have hker1 : Nat.card φ.ker = 1 := by omega
          have hker_eq : Nat.card φ.ker = Nat.card (K ⊓ H : Subgroup G) :=
            Nat.card_congr
              { toFun := fun ⟨⟨x, hxK⟩, hxH⟩ ↦
                  ⟨x.1, hxK, (QuotientGroup.eq_one_iff (N := H.subgroupOf M) x).mp
                    (show QuotientGroup.mk' (H.subgroupOf M) x = 1 from hxH)⟩
                invFun := fun ⟨x, hxK, hxH⟩ ↦ ⟨⟨⟨x, hK_le_M hxK⟩, hxK⟩,
                  (QuotientGroup.eq_one_iff (N := H.subgroupOf M) ⟨x, hK_le_M hxK⟩).mpr hxH⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
          exact (Subgroup.eq_bot_iff_card _).mpr (hker_eq.symm.trans hker1)
        have hM_card16 : Nat.card M = 16 := by
          have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (H.subgroupOf M)
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH_lt_norm.le).toEquiv, hH_card] at h1
          change Nat.card M = Nat.card Q * 2 at h1; omega
        have hK_norm_G : K.Normal :=
          normal_of_card_ne hall (by rw [hK_card, hH_card]; decide)
        have hM_eq_KH : M = K ⊔ H := by
          refine (Subgroup.eq_of_le_of_card_ge (sup_le hK_le_M hH_lt_norm.le) ?_).symm
          have h1 := card_sup_mul_card_inf_of_normal K H
          rw [hK_inf_H, Subgroup.card_bot, mul_one, hK_card, hH_card] at h1
          rw [h1, hM_card16]
        obtain ⟨x, hxM⟩ : ∃ x : G, x ∉ M := by
          by_contra h; push Not at h; exact hM_lt_top.ne (eq_top_iff.mpr fun g _ ↦ h g)
        obtain ⟨h, hhK, hx'a, hx'b⟩ := exists_mul_commute_of_quat_action ha4 hb4 hba_inv hab_inv
          (hza_norm.conj_mem a (Subgroup.mem_zpowers a) x)
          (hzb_norm.conj_mem b (Subgroup.mem_zpowers b) x)
        let x' : G := x * h
        have hx'M : x' ∉ M := fun hx'm ↦ hxM <| by
          have : x = x' * h⁻¹ := by dsimp only [x']; group
          exact this ▸ mul_mem hx'm (inv_mem (hK_le_M hhK))
        have hx'2_M : x' ^ 2 ∈ M := hpow_q_mem_M x'
        have hx'2_prod : x' ^ 2 ∈ (K : Set G) * (H : Set G) := by
          have hmul_KH : (K : Set G) * (H : Set G) = (K ⊔ H : Subgroup G) := by
            rw [← Subgroup.normal_mul K H]
          rw [hmul_KH, ← hM_eq_KH]; exact hx'2_M
        obtain ⟨u, huK, v, hvH, hx'2_eq⟩ := hx'2_prod
        have hx'_comm_K : ∀ t ∈ K, Commute x' t := fun t ht ↦ by
          have hle : K ≤ Subgroup.centralizer ({x'} : Set G) :=
            sup_le (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_iff.mpr
              fun w hw ↦ by rcases hw with rfl; exact hx'a.eq))
              (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_iff.mpr
                fun w hw ↦ by rcases hw with rfl; exact hx'b.eq))
          exact hle ht x' rfl
        have hx'_comm_v : Commute x' v := by
          have hv_eq : v = u⁻¹ * x' ^ 2 := eq_inv_mul_of_mul_eq hx'2_eq
          rw [hv_eq]
          exact ((hx'_comm_K u huK).inv_right).mul_right ((Commute.refl x').pow_right 2)
        have hv_eq_one : v = 1 := by
          by_contra hv1
          have hvy : v = y := eq_of_mem_zpowers_orderOf_two hy_ord (hH_eq_zy ▸ hvH) hv1
          exact hnot_comm_y_of_not_M x' hx'M (hvy ▸ hx'_comm_v)
        have hx'2_eq_u : x' ^ 2 = u := by
          change u * v = x' ^ 2 at hx'2_eq
          rw [← hx'2_eq, hv_eq_one, mul_one]
        have hu_comm_a : Commute u a := hx'2_eq_u ▸ hx'a.pow_left 2
        have hu_comm_b : Commute u b := hx'2_eq_u ▸ hx'b.pow_left 2
        have hu_prod : u ∈ (Subgroup.zpowers a : Set G) * (Subgroup.zpowers b : Set G) := by
          rw [← Subgroup.mul_normal (Subgroup.zpowers a) (Subgroup.zpowers b)]; exact huK
        obtain ⟨u₁, hu₁a, u₂, hu₂b, hu_eq⟩ := hu_prod
        have hu₂_comm_a : Commute u₂ a := by
          have : u₂ = u₁⁻¹ * u := eq_inv_mul_of_mul_eq hu_eq
          rw [this]
          obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu₁a
          exact ((Commute.refl a).zpow_left i).inv_left.mul_left hu_comm_a
        have hu₂_in_a2 : u₂ ∈ Subgroup.zpowers (a ^ 2) := by
          obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu₂b
          have hmod : (Int.toNat (j % 4) : ℤ) = j % 4 :=
            Int.toNat_of_nonneg (Int.emod_nonneg j (by decide))
          have hj' : b ^ (Int.toNat (j % 4)) = b ^ j := by
            rw [← zpow_natCast, hmod]
            calc b ^ (j % 4) = b ^ (((4 : ℕ) : ℤ) * (j / 4) + j % 4) := by
                  rw [zpow_add, zpow_mul, zpow_natCast, ← hb4,
                    pow_orderOf_eq_one, one_zpow, one_mul]
              _ = b ^ j := by norm_num; rw [Int.mul_ediv_add_emod]
          have hlt4 : Int.toNat (j % 4) < 4 := by omega
          rw [← hj'] at hu₂_comm_a ⊢
          interval_cases Int.toNat (j % 4)
          · rw [pow_zero]; exact one_mem _
          · exfalso; rw [pow_one] at hu₂_comm_a; exact hab_nc hu₂_comm_a.symm
          · rw [← ha2_eq_b2]; exact Subgroup.mem_zpowers (a ^ 2)
          · exfalso
            have hb3 : b ^ 3 = b ^ 2 * b := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one]
            rw [hb3, ← ha2_eq_b2] at hu₂_comm_a
            have ha2_ca : Commute (a ^ 2) a := (Commute.refl a).pow_left 2
            have hb_ca : Commute b a := by
              have : b = (a ^ 2)⁻¹ * (a ^ 2 * b) := by group
              exact this ▸ ha2_ca.inv_left.mul_left hu₂_comm_a
            exact hab_nc hb_ca.symm
        have hu_in_a : u ∈ Subgroup.zpowers a :=
          hu_eq ▸ mul_mem hu₁a ((Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers a) 2))
            hu₂_in_a2)
        have hu_1_or_a2 : u = 1 ∨ u = a ^ 2 := by
          obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hu_in_a
          have hmod : (Int.toNat (j % 4) : ℤ) = j % 4 :=
            Int.toNat_of_nonneg (Int.emod_nonneg j (by decide))
          have hj' : a ^ (Int.toNat (j % 4)) = u := by
            rw [← zpow_natCast, hmod]
            calc a ^ (j % 4) = a ^ (((4 : ℕ) : ℤ) * (j / 4) + j % 4) := by
                  rw [zpow_add, zpow_mul, zpow_natCast, ← ha4,
                    pow_orderOf_eq_one, one_zpow, one_mul]
              _ = a ^ j := by norm_num; rw [Int.mul_ediv_add_emod]
              _ = u := hj
          have hlt4 : Int.toNat (j % 4) < 4 := by omega
          rw [← hj'] at hu_comm_b ⊢
          interval_cases Int.toNat (j % 4)
          · left; rw [pow_zero]
          · exfalso; rw [pow_one] at hu_comm_b; exact hab_nc hu_comm_b
          · right; rfl
          · exfalso
            have ha3 : a ^ 3 = a ^ 2 * a := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one]
            rw [ha3, ha2_eq_b2] at hu_comm_b
            have hb2_cb : Commute (b ^ 2) b := (Commute.refl b).pow_left 2
            have ha_cb : Commute a b := by
              have : a = (b ^ 2)⁻¹ * (b ^ 2 * a) := by group
              exact this ▸ hb2_cb.inv_left.mul_left hu_comm_b
            exact hab_nc ha_cb
        rcases hu_1_or_a2 with hu1 | hua2
        · exact hnot_pow_q_of_not_M x' hx'M (hx'2_eq_u.trans hu1)
        · have hx'a_not_M : x' * a ∉ M := fun hmem ↦ hx'M <| by
            have : x' = (x' * a) * a⁻¹ := by group
            exact this ▸ mul_mem hmem (inv_mem ha_M_mem)
          have hx'a_sq : (x' * a) ^ 2 = 1 := by
            rw [hx'a.mul_pow, hx'2_eq_u, hua2, ← pow_add a 2 2,
              show 2 + 2 = 4 by rfl, ← ha4, pow_orderOf_eq_one]
          exact hnot_pow_q_of_not_M (x' * a) hx'a_not_M hx'a_sq
    -- Step B: `Q = M ⧸ H.subgroupOf M` is cyclic of order `q ^ m` (`m ≥ 1`).
    obtain ⟨m, hm_card⟩ := IsPGroup.iff_card.mp hQ_p
    have hm_pos : 1 ≤ m := by
      by_contra h0; have hm0 : m = 0 := by omega
      rw [hm0, pow_zero] at hm_card
      exact not_subsingleton Q (Nat.card_eq_one_iff_unique.mp hm_card).1
    obtain ⟨u_bar, hu_bar_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Q)
    rw [hm_card] at hu_bar_ord
    obtain ⟨u_M, hu_M⟩ := QuotientGroup.mk'_surjective (H.subgroupOf M) u_bar
    let u : G := u_M.1
    have hu_M_mem : u ∈ M := u_M.2
    have hM_card : Nat.card M = q ^ (m + 1) := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (H.subgroupOf M)
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH_lt_norm.le).toEquiv, hH_card] at h1
      change Nat.card M = Nat.card Q * q at h1
      rw [h1, hm_card, pow_succ]
    have hG_card : Nat.card G = q ^ (m + 2) := by
      have h1 := M.card_mul_index
      rw [hM_card, hM_index, ← pow_succ] at h1
      exact h1.symm
    have hM_eq_zuH : M = Subgroup.zpowers u ⊔ H := by
      refine (Subgroup.eq_of_le_of_card_ge (sup_le (Subgroup.zpowers_le.mpr hu_M_mem)
        hH_lt_norm.le) ?_).symm
      have hsurj : ((Subgroup.zpowers u ⊔ H).subgroupOf M).map
          (QuotientGroup.mk' (H.subgroupOf M)) = ⊤ := by
        have htop_Q : Subgroup.zpowers u_bar = ⊤ :=
          Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hu_bar_ord, hm_card])
        rw [eq_top_iff, ← htop_Q]
        intro t ht
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ht
        rw [← hu_M, ← map_zpow]
        exact ⟨u_M ^ k, le_sup_left (α := Subgroup G) (Subgroup.zpow_mem_zpowers u k), rfl⟩
      have hcom := congrArg (Subgroup.comap (QuotientGroup.mk' (H.subgroupOf M))) hsurj
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', Subgroup.comap_top] at hcom
      have hle_H : H.subgroupOf M ≤ (Subgroup.zpowers u ⊔ H).subgroupOf M :=
        fun _ hx ↦ le_sup_right (α := Subgroup G) hx
      rw [sup_eq_left.mpr hle_H] at hcom
      have hcard_eq : Nat.card ((Subgroup.zpowers u ⊔ H).subgroupOf M) = Nat.card M := by
        rw [hcom, Subgroup.card_top]
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
        (sup_le (Subgroup.zpowers_le.mpr hu_M_mem) hH_lt_norm.le)).toEquiv] at hcard_eq
      exact hcard_eq.ge
    have hM_comm : IsMulCommutative M := by
      have h1 := isMulCommutative_sup_zpowers (hy_comm_M u hu_M_mem)
      rw [hM_eq_zuH, hH_eq_zy]; exact h1
    have hu_ord : orderOf u = q ^ m := by
      obtain ⟨ku, hku⟩ := (IsPGroup.iff_orderOf.mp hG) u
      have hge : q ^ m ≤ orderOf u := by
        have hdvd : orderOf u_bar ∣ orderOf u := by
          rw [← hu_M, show orderOf u = orderOf u_M from Subgroup.orderOf_coe u_M]
          exact orderOf_map_dvd (QuotientGroup.mk' (H.subgroupOf M)) u_M
        rw [hu_bar_ord] at hdvd
        exact Nat.le_of_dvd (orderOf_pos u) hdvd
      have hle_M : orderOf u ≤ q ^ (m + 1) := by
        rw [← hM_card, show orderOf u = orderOf u_M from Subgroup.orderOf_coe u_M]
        exact Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard u_M)
      have hku_ge : m ≤ ku := (Nat.pow_le_pow_iff_right hq.one_lt).mp (hku ▸ hge)
      have hku_le : ku ≤ m + 1 := (Nat.pow_le_pow_iff_right hq.one_lt).mp (hku ▸ hle_M)
      have hku_ne : ku ≠ m + 1 := fun hku_eq ↦ hH_not_norm <| by
        have hM_eq_zu : M = Subgroup.zpowers u :=
          (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hu_M_mem)
            (by rw [Nat.card_zpowers, hku, hku_eq, hM_card])).symm
        have hM_cyc : IsCyclic M := ⟨⟨u_M, fun w ↦ by
          have hw_zu : (w : G) ∈ Subgroup.zpowers u := hM_eq_zu ▸ w.2
          obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hw_zu
          exact ⟨j, Subtype.ext hj⟩⟩⟩
        refine ⟨fun h hh g ↦ ?_⟩
        have hconj_M : g * h * g⁻¹ ∈ M := hM_norm.conj_mem h (hH_lt_norm.le hh) g
        have hord_h : orderOf (g * h * g⁻¹) = orderOf h := by
          simpa only [MulAut.conj_apply] using (MulAut.conj g).orderOf_eq h
        have hsub_eq : (Subgroup.zpowers (g * h * g⁻¹)).subgroupOf M =
            (Subgroup.zpowers h).subgroupOf M := by
          rw [IsCyclic.subgroup_eq_iff_card_eq,
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Subgroup.zpowers_le.mpr hconj_M)).toEquiv,
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe
              (Subgroup.zpowers_le.mpr (hH_lt_norm.le hh))).toEquiv,
            Nat.card_zpowers, Nat.card_zpowers, hord_h]
        have hmap := congrArg (Subgroup.map M.subtype) hsub_eq
        rw [Subgroup.map_subgroupOf_eq_of_le (Subgroup.zpowers_le.mpr hconj_M),
          Subgroup.map_subgroupOf_eq_of_le (Subgroup.zpowers_le.mpr (hH_lt_norm.le hh))] at hmap
        exact (Subgroup.zpowers_le.mpr hh) (hmap ▸ Subgroup.mem_zpowers (g * h * g⁻¹))
      rw [hku, show ku = m by omega]
    have hzu_inf_H : Subgroup.zpowers u ⊓ H = ⊥ := by
      have hdvd : Nat.card (Subgroup.zpowers u ⊓ H : Subgroup G) ∣ q := by
        simpa [hH_card] using Subgroup.card_dvd_of_le
          (inf_le_right : Subgroup.zpowers u ⊓ H ≤ H)
      rcases (Nat.dvd_prime hq).mp hdvd with h1 | hq_eq
      · exact (Subgroup.eq_bot_iff_card _).mpr h1
      · exfalso
        have hH_le_zu : H ≤ Subgroup.zpowers u :=
          (Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hq_eq, hH_card])).symm.le.trans
            inf_le_left
        have hM_eq_zu : M = Subgroup.zpowers u := by rw [hM_eq_zuH, sup_eq_left.mpr hH_le_zu]
        have h1 : q ^ (m + 1) = q ^ m := by
          rw [← hM_card, hM_eq_zu, Nat.card_zpowers, hu_ord]
        have := Nat.pow_right_injective hq.two_le h1; omega
    -- Every element of `M` writes as `u ^ r * y ^ e`.
    have hM_decomp : ∀ w ∈ M, ∃ r e : ℤ, w = u ^ r * y ^ e := fun w hw ↦ by
      have hw_M : (⟨w, hw⟩ : M) ∈
          ((Subgroup.zpowers u).subgroupOf M : Set M) * (H.subgroupOf M : Set M) := by
        rw [← Subgroup.mul_normal ((Subgroup.zpowers u).subgroupOf M) (H.subgroupOf M)]
        have htop : (Subgroup.zpowers u).subgroupOf M ⊔ H.subgroupOf M = ⊤ := by
          apply Subgroup.map_injective M.subtype_injective
          rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le (Subgroup.zpowers_le.mpr hu_M_mem),
            Subgroup.map_subgroupOf_eq_of_le hH_lt_norm.le, ← hM_eq_zuH, Subgroup.map_top,
            Subgroup.range_subtype]
        rw [htop]; exact Subgroup.mem_top _
      obtain ⟨⟨w₁, _⟩, hw₁, ⟨w₂, _⟩, hw₂, hmul⟩ := hw_M
      obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp
        (show w₁ ∈ Subgroup.zpowers u from hw₁)
      obtain ⟨e, he⟩ := Subgroup.mem_zpowers_iff.mp
        (show w₂ ∈ Subgroup.zpowers y from hH_eq_zy ▸ hw₂)
      have hm' : w₁ * w₂ = w := congrArg Subtype.val hmul
      exact ⟨r, e, by rw [← hm', ← hr, ← he]⟩
    have hu_comm_y : Commute u y := hy_comm_M u hu_M_mem
    obtain ⟨x, hxM⟩ : ∃ x : G, x ∉ M := by
      by_contra h; push Not at h; exact hM_lt_top.ne (eq_top_iff.mpr fun g _ ↦ h g)
    obtain ⟨r, e, hxq_eq⟩ := hM_decomp (x ^ q) (hpow_q_mem_M x)
    -- Subcase B1: prove `¬ (q : ℤ) ∣ r`.
    have hq_not_dvd_r : ¬ (q : ℤ) ∣ r := by
      rintro ⟨s, rfl⟩
      have hm_ge2 : 2 ≤ m := by
        by_contra hlt; have hm1 : m = 1 := by omega
        have hur1 : u ^ ((q : ℤ) * s) = 1 := by
          rw [zpow_mul, zpow_natCast, ← pow_one q, ← hm1, ← hu_ord,
            pow_orderOf_eq_one, one_zpow]
        rw [hur1, one_mul] at hxq_eq
        have hx_comm_ye : Commute x (y ^ e) := hxq_eq ▸ (Commute.refl x).pow_right q
        have hye1 : y ^ e = 1 := by
          by_contra hne1
          have hye_ord : orderOf (y ^ e) = q := by
            have h1 : (y ^ e) ^ q = 1 := by
              rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hy_ord,
                pow_orderOf_eq_one, one_zpow]
            exact ((Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one h1)).resolve_left
              fun h0 ↦ hne1 (orderOf_eq_one_iff.mp h0)
          have heq : Subgroup.zpowers (y ^ e) = Subgroup.zpowers y :=
            Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (Subgroup.zpow_mem_zpowers y e))
              (by rw [Nat.card_zpowers, Nat.card_zpowers, hye_ord, hy_ord])
          obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (heq.symm ▸ Subgroup.mem_zpowers y)
          exact hnot_comm_y_of_not_M x hxM (hj ▸ hx_comm_ye.zpow_right j)
        exact hnot_pow_q_of_not_M x hxM (hxq_eq.trans hye1)
      have hzu_norm : (Subgroup.zpowers u).Normal :=
        normal_of_card_ne hall (by
          rw [Nat.card_zpowers, hu_ord, hH_card]
          have : q < q ^ m := by simpa using Nat.pow_lt_pow_right hq.one_lt (show 1 < m by omega)
          omega)
      obtain ⟨lam, hlam⟩ := Subgroup.mem_zpowers_iff.mp
        (hzu_norm.conj_mem u (Subgroup.mem_zpowers u) x)
      have hlam_eq : x * u * x⁻¹ = u ^ lam := hlam.symm
      have hxq_comm_u : Commute (x ^ q) u :=
        congrArg Subtype.val (@mul_comm' M _ hM_comm ⟨x ^ q, hpow_q_mem_M x⟩ u_M)
      have hlam_q : ((lam : ZMod (q ^ m)) ^ q) = 1 := by
        have hconj_pow : ∀ k : ℕ, x ^ k * u * (x ^ k)⁻¹ = u ^ (lam ^ k) := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ihk =>
            calc x ^ (k + 1) * u * (x ^ (k + 1))⁻¹
                = x * (x ^ k * u * (x ^ k)⁻¹) * x⁻¹ := by rw [pow_succ']; group
              _ = (x * u * x⁻¹) ^ (lam ^ k) := by
                    rw [ihk, ← MulAut.conj_apply x, map_zpow, MulAut.conj_apply]
              _ = u ^ (lam ^ (k + 1)) := by rw [hlam_eq, ← zpow_mul, pow_succ']
        have h1 := hconj_pow q
        rw [mul_inv_eq_iff_eq_mul.mpr hxq_comm_u.eq] at h1
        have h2 : u ^ (lam ^ q - 1) = 1 := by rw [zpow_sub, zpow_one, ← h1, mul_inv_cancel]
        have hdvd : ((q ^ m : ℕ) : ℤ) ∣ lam ^ q - 1 := by
          simpa [hu_ord] using orderOf_dvd_iff_zpow_eq_one.mpr h2
        have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q ^ m)).mpr hdvd
        push_cast at h3; exact sub_eq_zero.mp h3
      have hzpow_u : ∀ a₁ a₂ : ℤ, (a₁ : ZMod (q ^ m)) = (a₂ : ZMod (q ^ m)) →
          u ^ a₁ = u ^ a₂ := fun a₁ a₂ h ↦ by
        obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a₁ - a₂) (q ^ m)).mp
          (by push_cast; rw [h, sub_self])
        rw [show a₁ = a₂ + ((q ^ m : ℕ) : ℤ) * c by linarith,
          zpow_add, zpow_mul, zpow_natCast,
          ← hu_ord, pow_orderOf_eq_one, one_zpow, mul_one]
      let x' : G := u ^ (-s) * x
      have hx'M : x' ∉ M := fun hx'm ↦ hxM <| by
        have : x = u ^ s * x' := by dsimp only [x']; group
        exact this ▸ mul_mem (zpow_mem hu_M_mem s) hx'm
      have hx'q :
          x' ^ q = u ^ (-s * ∑ i ∈ Finset.range q, lam ^ i + (q : ℤ) * s) * y ^ e := by
        dsimp only [x']
        rw [zpow_mul_pow_of_conj hlam_eq (-s) q, hxq_eq, ← mul_assoc, ← zpow_add]
      have hye_one_of_comm : ∀ (g : G) (w : G), g ∉ M → Commute g w → g ^ q = w * y ^ e →
          y ^ e = 1 := fun g w hgM hgw hgq ↦ by
        have hgye : Commute g (y ^ e) := by
          have : y ^ e = w⁻¹ * g ^ q := eq_inv_mul_of_mul_eq hgq.symm
          rw [this]; exact hgw.inv_right.mul_right ((Commute.refl g).pow_right q)
        by_contra hne1
        have hye_ord : orderOf (y ^ e) = q := by
          have h1 : (y ^ e) ^ q = 1 := by
            rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hy_ord,
              pow_orderOf_eq_one, one_zpow]
          exact ((Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one h1)).resolve_left
            fun h0 ↦ hne1 (orderOf_eq_one_iff.mp h0)
        have heq : Subgroup.zpowers (y ^ e) = Subgroup.zpowers y :=
          Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (Subgroup.zpow_mem_zpowers y e))
            (by rw [Nat.card_zpowers, Nat.card_zpowers, hye_ord, hy_ord])
        obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (heq.symm ▸ Subgroup.mem_zpowers y)
        exact hnot_comm_y_of_not_M g hgM (hj ▸ hgye.zpow_right j)
      by_cases hq2 : q = 2
      · subst hq2
        let z_u : G := u ^ (2 ^ (m - 1))
        have hzu_ord : orderOf z_u = 2 := by
          rw [orderOf_pow' u (pow_pos (by decide) _).ne', hu_ord,
            Nat.gcd_eq_right (Nat.pow_dvd_pow 2 (by omega))]
          calc 2 ^ m / 2 ^ (m - 1) = (2 ^ (m - 1) * 2) / 2 ^ (m - 1) := by
                rw [← pow_succ]; congr 2; omega
            _ = 2 := Nat.mul_div_cancel_left 2 (pow_pos (by decide) _)
        have hzu_not_H : z_u ∉ H := fun hzH ↦ by
          have hmem : z_u ∈ Subgroup.zpowers u ⊓ H :=
            ⟨pow_mem (Subgroup.mem_zpowers u) _, hzH⟩
          rw [hzu_inf_H, Subgroup.mem_bot] at hmem
          rw [hmem, orderOf_one] at hzu_ord; omega
        have hN_eq_zuy : N = Subgroup.zpowers z_u ⊔ H := by
          have hzu_M : z_u ∈ M := pow_mem hu_M_mem _
          have hzu_N : z_u ∈ N := by
            have h1 : QuotientGroup.mk' (H.subgroupOf M) ⟨z_u, hzu_M⟩ ∈
                (N.subgroupOf M).map (QuotientGroup.mk' (H.subgroupOf M)) := by
              have hord_bar :
                  orderOf (QuotientGroup.mk' (H.subgroupOf M) ⟨z_u, hzu_M⟩) = 2 := by
                have h2 : (QuotientGroup.mk' (H.subgroupOf M) ⟨z_u, hzu_M⟩) ^ 2 = 1 := by
                  rw [← map_pow]
                  have : (⟨z_u, hzu_M⟩ : M) ^ 2 = 1 := Subtype.ext (by
                    change z_u ^ 2 = 1; exact hzu_ord ▸ pow_orderOf_eq_one z_u)
                  rw [this, map_one]
                refine ((Nat.dvd_prime Nat.prime_two).mp
                  (orderOf_dvd_of_pow_eq_one h2)).resolve_left
                  fun h1 ↦ hzu_not_H <|
                    (QuotientGroup.eq_one_iff (N := H.subgroupOf M) ⟨z_u, hzu_M⟩).mp
                      (orderOf_eq_one_iff.mp h1)
              rw [hNH_eq_zq₀, ← hQ_uniq _ q₀ hord_bar hq₀_ord]; exact Subgroup.mem_zpowers _
            obtain ⟨v_M, hv_N, hv_eq⟩ := h1
            have hmul1 : QuotientGroup.mk' (H.subgroupOf M) (⟨z_u, hzu_M⟩ * v_M⁻¹) = 1 := by
              rw [map_mul, map_inv, hv_eq, mul_inv_cancel]
            have hmemH : z_u * (v_M : G)⁻¹ ∈ H :=
              (QuotientGroup.eq_one_iff (N := H.subgroupOf M) _).mp hmul1
            have : z_u = (z_u * (v_M : G)⁻¹) * (v_M : G) := by group
            exact this ▸ mul_mem (hH_le_N hmemH) hv_N
          refine le_antisymm ?_ (sup_le (Subgroup.zpowers_le.mpr hzu_N) hH_le_N)
          rw [sup_comm]
          exact hN_le_of_gt _ (lt_of_le_of_ne le_sup_left fun heq ↦ hzu_not_H
            (heq ▸ le_sup_right (α := Subgroup G) (Subgroup.mem_zpowers z_u)))
        have hzu_comm : ∀ g : G, Commute g z_u := fun g ↦ by
          have hgz_mem : g * z_u * g⁻¹ ∈ Subgroup.zpowers u :=
            hzu_norm.conj_mem z_u (pow_mem (Subgroup.mem_zpowers u) _) g
          have hgz_ord : orderOf (g * z_u * g⁻¹) = 2 := by
            simpa only [MulAut.conj_apply] using ((MulAut.conj g).orderOf_eq z_u).trans hzu_ord
          have heq := zpowers_eq_of_mem_zpowers_of_orderOf_eq hgz_mem
            (pow_mem (Subgroup.mem_zpowers u) _) (hgz_ord.trans hzu_ord.symm)
          exact commute_of_conj_mem_zpowers_prime Nat.prime_two hG hzu_ord
            (heq ▸ Subgroup.mem_zpowers (g * z_u * g⁻¹))
        have hconj_y_eq_zuy : ∀ g : G, g ∉ M → g * y * g⁻¹ = z_u * y := fun g hgM ↦ by
          have hgy_N : g * y * g⁻¹ ∈ N := hN_norm.conj_mem y (hH_le_N hy_mem) g
          have hgy_not_H : g * y * g⁻¹ ∉ H := fun hmemH ↦ hnot_comm_y_of_not_M g hgM <| by
            have hord' : orderOf (g * y * g⁻¹) = 2 := by
              simpa only [MulAut.conj_apply] using ((MulAut.conj g).orderOf_eq y).trans hy_ord
            have h1 : g * y * g⁻¹ = y :=
              eq_of_mem_zpowers_orderOf_two hy_ord (hH_eq_zy ▸ hmemH)
              (fun h0 ↦ by rw [h0, orderOf_one] at hord'; omega)
            exact mul_inv_eq_iff_eq_mul.mp h1
          have hgy_M : g * y * g⁻¹ ∈ M := hN_le_M hgy_N
          have hprod : (⟨g * y * g⁻¹, hgy_M⟩ : M) ∈
              ((Subgroup.zpowers z_u).subgroupOf M : Set M) * (H.subgroupOf M : Set M) := by
            rw [← Subgroup.mul_normal ((Subgroup.zpowers z_u).subgroupOf M) (H.subgroupOf M)]
            have hle :
                N.subgroupOf M ≤ (Subgroup.zpowers z_u).subgroupOf M ⊔ H.subgroupOf M := by
              intro ⟨w, hwM⟩ hwN
              have hmap : (((Subgroup.zpowers z_u).subgroupOf M ⊔ H.subgroupOf M).map M.subtype) =
                  N := by
                rw [Subgroup.map_sup,
                  Subgroup.map_subgroupOf_eq_of_le (Subgroup.zpowers_le.mpr (pow_mem hu_M_mem _)),
                  Subgroup.map_subgroupOf_eq_of_le hH_lt_norm.le, ← hN_eq_zuy]
              have hw_in :
                  w ∈ ((Subgroup.zpowers z_u).subgroupOf M ⊔ H.subgroupOf M).map M.subtype :=
                hmap.symm ▸ hwN
              obtain ⟨w', hw', hw'eq⟩ := hw_in
              have hw'_eq : w' = ⟨w, hwM⟩ := Subtype.ext hw'eq
              exact hw'_eq ▸ hw'
            exact hle hgy_N
          obtain ⟨⟨w₁, _⟩, hw₁, ⟨w₂, _⟩, hw₂, hmul⟩ := hprod
          have hmul_G : w₁ * w₂ = g * y * g⁻¹ := congrArg Subtype.val hmul
          have hw₁_ne1 : w₁ ≠ 1 :=
            fun h1 ↦ hgy_not_H (by rw [← hmul_G, h1, one_mul]; exact hw₂)
          have hw₁_eq : w₁ = z_u := eq_of_mem_zpowers_orderOf_two hzu_ord hw₁ hw₁_ne1
          have hw₂_ne1 : w₂ ≠ 1 := fun h1 ↦ by
            have hgy_zu : g * y * g⁻¹ = z_u := by rw [← hmul_G, hw₁_eq, h1, mul_one]
            have hy_zu : y = z_u := by
              have h1 := congrArg (fun t ↦ g⁻¹ * t * g) hgy_zu
              have h2 : g⁻¹ * z_u * g = z_u := calc
                g⁻¹ * z_u * g = g⁻¹ * (g * z_u) := by rw [mul_assoc, (hzu_comm g).symm.eq]
                _ = z_u := by group
              simpa [mul_assoc, h2] using h1
            exact hzu_not_H (hy_zu ▸ hy_mem)
          have hw₂_eq : w₂ = y :=
            eq_of_mem_zpowers_orderOf_two hy_ord (hH_eq_zy ▸ hw₂) hw₂_ne1
          rw [← hmul_G, hw₁_eq, hw₂_eq]
        have hkill_sq_eq_zu_or_one :
            ∀ g : G, g ∉ M → (g ^ 2 = 1 ∨ g ^ 2 = z_u) → False := by
          intro g hgM hcases
          rcases hcases with h1 | hzu
          · exact hnot_pow_q_of_not_M g hgM h1
          · have hgy_not_M : g * y ∉ M := fun hmem ↦ hgM <| by
              have : g = (g * y) * y⁻¹ := by group
              exact this ▸ mul_mem hmem (inv_mem (hH_lt_norm.le hy_mem))
            have hgy_sq : (g * y) ^ 2 = 1 := by
              have hgy_swap : g * y = z_u * y * g := by
                have := mul_inv_eq_iff_eq_mul.mp (hconj_y_eq_zuy g hgM)
                simpa [mul_assoc] using this
              have hy2 : y ^ 2 = 1 := hy_ord ▸ pow_orderOf_eq_one y
              have hzu2 : z_u ^ 2 = 1 := hzu_ord ▸ pow_orderOf_eq_one z_u
              calc (g * y) ^ 2 = (g * y * g⁻¹) * g ^ 2 * y := by rw [sq, sq]; group
                _ = (z_u * y) * z_u * y := by rw [hconj_y_eq_zuy g hgM, hzu]
                _ = z_u * (y * z_u) * y := by group
                _ = z_u * (z_u * y) * y := by rw [(hzu_comm y).eq]
                _ = z_u ^ 2 * y ^ 2 := by rw [sq, sq]; group
                _ = 1 := by rw [hzu2, hy2, mul_one]
            exact hnot_pow_q_of_not_M (g * y) hgy_not_M hgy_sq
        -- Evaluate `(x')^2 = u^(s * (1 - lam)) * y^e`!
        have hx'2_simp : x' ^ 2 = u ^ (s * (1 - lam)) * y ^ e := by
          rw [hx'q, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
          congr 2; ring
        have hzx_norm : (Subgroup.zpowers x).Normal := by
          by_contra hnn; exact hxM (hN_le_M (horb_le_N _ (hall _ hnn) (Subgroup.mem_zpowers x)))
        have hcomm_ux_zx : u ^ (1 - lam) ∈ Subgroup.zpowers x := by
          have h1 : ⁅u, x⁆ = u ^ (1 - lam) := by
            rw [commutatorElement_def, zpow_sub, zpow_one, ← hlam_eq]; group
          have h2 : ⁅u, x⁆ = (u * x * u⁻¹) * x⁻¹ := by rw [commutatorElement_def]
          rw [← h1, h2]
          exact mul_mem (hzx_norm.conj_mem x (Subgroup.mem_zpowers x) u)
            (inv_mem (Subgroup.mem_zpowers x))
        have hlam_sq_dvd : ((2 ^ m : ℕ) : ℤ) ∣ (1 - lam) ^ 2 := by
          have hx_comm_u1l : Commute x (u ^ (1 - lam)) := by
            obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hcomm_ux_zx
            rw [← hj]; exact Commute.zpow_right (Commute.refl x) j
          have h1 : x * u ^ (1 - lam) * x⁻¹ = u ^ (lam * (1 - lam)) := by
            calc x * u ^ (1 - lam) * x⁻¹ = (x * u * x⁻¹) ^ (1 - lam) := by
                  simpa only [MulAut.conj_apply] using map_zpow (MulAut.conj x) u (1 - lam)
              _ = u ^ (lam * (1 - lam)) := by rw [hlam_eq, ← zpow_mul]
          rw [mul_inv_eq_iff_eq_mul.mpr hx_comm_u1l.eq] at h1
          have h2 : u ^ ((1 - lam) ^ 2) = 1 := by
            have hexp : (1 - lam) ^ 2 = (1 - lam) - lam * (1 - lam) := by ring
            rw [hexp, zpow_sub, ← h1, mul_inv_cancel]
          simpa [hu_ord] using orderOf_dvd_iff_zpow_eq_one.mpr h2
        -- Check `m = 2` vs `m ≥ 3`!
        rcases eq_or_lt_of_le hm_ge2 with rfl | hm3
        · rcases (ZMod.sq_eq_one_four_iff (lam : ZMod (2 ^ 2))).mp hlam_q with h1 | hneg1
          · have hu1 : u ^ (s * (1 - lam)) = 1 := by
              rw [← zpow_zero u]
              exact hzpow_u _ 0 (by push_cast; rw [h1]; ring)
            rw [hu1, one_mul] at hx'2_simp
            have hye1 := hye_one_of_comm x' 1 hx'M (Commute.one_right x')
              (by simpa using hx'2_simp)
            exact hnot_pow_q_of_not_M x' hx'M (hx'2_simp.trans hye1)
          · have hus : u ^ (s * (1 - lam)) = z_u ^ s := by
              have hzu_def : z_u = u ^ ((2 : ℕ) : ℤ) := by dsimp only [z_u]; norm_num
              rw [hzu_def, ← zpow_mul]
              exact hzpow_u _ _ (by push_cast; rw [hneg1]; ring)
            rw [hus] at hx'2_simp
            have hye1 := hye_one_of_comm x' (z_u ^ s) hx'M ((hzu_comm x').zpow_right s) hx'2_simp
            rw [hye1, mul_one] at hx'2_simp
            have hzus_cases : z_u ^ s = 1 ∨ z_u ^ s = z_u := by
              by_cases h0 : z_u ^ s = 1
              · exact Or.inl h0
              · exact Or.inr
                  (eq_of_mem_zpowers_orderOf_two hzu_ord (Subgroup.zpow_mem_zpowers z_u s) h0)
            exact hkill_sq_eq_zu_or_one x' hx'M (hx'2_simp ▸ hzus_cases)
        · rcases (ZMod.sq_eq_one_two_pow_iff hm3 (lam : ZMod (2 ^ m))).mp hlam_q with
            h1 | hneg1 | hmod | hsd
          · have hu1 : u ^ (s * (1 - lam)) = 1 := by
              rw [← zpow_zero u]
              exact hzpow_u _ 0 (by push_cast; rw [h1]; ring)
            rw [hu1, one_mul] at hx'2_simp
            have hye1 := hye_one_of_comm x' 1 hx'M (Commute.one_right x')
              (by simpa using hx'2_simp)
            exact hnot_pow_q_of_not_M x' hx'M (hx'2_simp.trans hye1)
          · have h4 : ((4 : ℕ) : ZMod (2 ^ m)) = 0 := by
              have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((1 - lam) ^ 2) (2 ^ m)).mpr hlam_sq_dvd
              push_cast at h0; rw [hneg1] at h0
              have hexp : (1 - (-1 : ZMod (2 ^ m))) ^ 2 = ((4 : ℕ) : ZMod (2 ^ m)) := by
                norm_num
              rwa [hexp] at h0
            have hdvd := (ZMod.natCast_eq_zero_iff 4 (2 ^ m)).mp h4
            have h8 : 8 ≤ 2 ^ m := calc
              8 = 2 ^ 3 := by decide
              _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm3
            have hle := Nat.le_of_dvd (by decide) hdvd; omega
          · have hus : u ^ (s * (1 - lam)) = z_u ^ s := by
              have hzu_def : z_u = u ^ ((2 ^ (m - 1) : ℕ) : ℤ) := by
                dsimp only [z_u]; rw [zpow_natCast]
              rw [hzu_def, ← zpow_mul]
              refine hzpow_u _ _ ?_
              push_cast; rw [hmod]
              have h2m0 : (2 : ZMod (2 ^ m)) * (2 : ZMod (2 ^ m)) ^ (m - 1) = 0 := by
                rw [← pow_succ', show m - 1 + 1 = m by omega]
                exact_mod_cast ZMod.natCast_self (2 ^ m)
              have hneg_eq : -((2 : ZMod (2 ^ m)) ^ (m - 1)) = (2 : ZMod (2 ^ m)) ^ (m - 1) := by
                apply eq_of_sub_eq_zero
                calc -((2 : ZMod (2 ^ m)) ^ (m - 1)) - (2 : ZMod (2 ^ m)) ^ (m - 1)
                    = -(2 * (2 : ZMod (2 ^ m)) ^ (m - 1)) := by ring
                  _ = 0 := by rw [h2m0, neg_zero]
              calc (s : ZMod (2 ^ m)) * (1 - ((2 : ZMod (2 ^ m)) ^ (m - 1) + 1))
                  = (s : ZMod (2 ^ m)) * -((2 : ZMod (2 ^ m)) ^ (m - 1)) := by ring
                _ = (2 : ZMod (2 ^ m)) ^ (m - 1) * (s : ZMod (2 ^ m)) := by rw [hneg_eq]; ring
            rw [hus] at hx'2_simp
            have hye1 := hye_one_of_comm x' (z_u ^ s) hx'M ((hzu_comm x').zpow_right s) hx'2_simp
            rw [hye1, mul_one] at hx'2_simp
            have hzus_cases : z_u ^ s = 1 ∨ z_u ^ s = z_u := by
              by_cases h0 : z_u ^ s = 1
              · exact Or.inl h0
              · exact Or.inr
                  (eq_of_mem_zpowers_orderOf_two hzu_ord (Subgroup.zpow_mem_zpowers z_u s) h0)
            exact hkill_sq_eq_zu_or_one x' hx'M (hx'2_simp ▸ hzus_cases)
          · have h4 : ((4 : ℕ) : ZMod (2 ^ m)) = 0 := by
              have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((1 - lam) ^ 2) (2 ^ m)).mpr hlam_sq_dvd
              push_cast at h0; rw [hsd] at h0
              have h2m0 : (2 : ZMod (2 ^ m)) ^ (2 * (m - 1)) = 0 := by
                exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr
                  (Nat.pow_dvd_pow 2 (by omega : m ≤ 2 * (m - 1)))
              have h4m0 : (4 : ZMod (2 ^ m)) * (2 : ZMod (2 ^ m)) ^ (m - 1) = 0 := by
                have hdvd : 2 ^ m ∣ 4 * 2 ^ (m - 1) := by
                  rw [show 4 * 2 ^ (m - 1) = 2 ^ (m + 1) by
                    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; omega]
                  exact Nat.pow_dvd_pow 2 (by omega)
                exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
              have hexp : (1 - ((2 : ZMod (2 ^ m)) ^ (m - 1) - 1)) ^ 2 =
                  4 - 4 * (2 : ZMod (2 ^ m)) ^ (m - 1) + (2 : ZMod (2 ^ m)) ^ (2 * (m - 1)) := by
                rw [mul_comm 2 (m - 1), pow_mul]; ring
              rw [hexp, h4m0, h2m0, sub_zero, add_zero] at h0
              exact_mod_cast h0
            have hdvd := (ZMod.natCast_eq_zero_iff 4 (2 ^ m)).mp h4
            have h8 : 8 ≤ 2 ^ m := calc
              8 = 2 ^ 3 := by decide
              _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm3
            have hle := Nat.le_of_dvd (by decide) hdvd; omega
      · -- Odd prime `q`: `∑ lam^i ≡ q (mod q^m)`, so `(x')^q = y^e`, forcing `y^e = 1`.
        obtain ⟨c, hc⟩ := zmod_pow_prime_eq_one_odd hq hq2 hm_ge2 hlam_q
        have hgeom := zmod_geom_sum_eq_prime_odd hq hq2 hm_ge2 hc
        have hu1 : u ^ (-s * ∑ i ∈ Finset.range q, lam ^ i + (q : ℤ) * s) = 1 := by
          rw [← zpow_zero u]
          refine hzpow_u _ 0 ?_
          have hgeom' :
              ∑ i ∈ Finset.range q, (lam : ZMod (q ^ m)) ^ i = (q : ZMod (q ^ m)) := by
            simpa using hgeom
          push_cast; rw [hgeom']; ring
        rw [hu1, one_mul] at hx'q
        have hye1 := hye_one_of_comm x' 1 hx'M (Commute.one_right x') (by simpa using hx'q)
        exact hnot_pow_q_of_not_M x' hx'M (hx'q.trans hye1)
    -- Subcase B2: `¬ (q : ℤ) ∣ r`, so `orderOf (x^q) = q^m`, hence `orderOf x = q^(m+1)`!
    have hxq_ord : orderOf (x ^ q) = q ^ m := by
      have hxq_qm : (x ^ q) ^ (q ^ m) = 1 := by
        rw [hxq_eq, (hu_comm_y.zpow_left r |>.zpow_right e).mul_pow, ← zpow_natCast (u ^ r),
          ← zpow_mul, mul_comm r _, zpow_mul, zpow_natCast, ← hu_ord, pow_orderOf_eq_one,
          one_zpow, one_mul, ← zpow_natCast (y ^ e), ← zpow_mul,
          show e * ((orderOf u : ℕ) : ℤ) = (q : ℤ) * (e * ((q ^ (m - 1) : ℕ) : ℤ)) by
            rw [hu_ord]
            have : (q ^ m : ℕ) = q * q ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
            rw [this]; push_cast; ring,
          zpow_mul, zpow_natCast, ← hy_ord, pow_orderOf_eq_one, one_zpow]
      obtain ⟨k, hkm, hk_ord⟩ := (Nat.dvd_prime_pow hq).mp (orderOf_dvd_of_pow_eq_one hxq_qm)
      have hk_eq : k = m := by
        by_contra hk_ne
        have hpow_m1 : (x ^ q) ^ (q ^ (m - 1)) = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp (hk_ord ▸ Nat.pow_dvd_pow q (by omega))
        rcases eq_or_lt_of_le hm_pos with rfl | hm2
        · simp only [Nat.sub_self, pow_zero, pow_one] at hpow_m1
          exact hnot_pow_q_of_not_M x hxM hpow_m1
        · rw [hxq_eq, (hu_comm_y.zpow_left r |>.zpow_right e).mul_pow] at hpow_m1
          have hy_pow : (y ^ e) ^ (q ^ (m - 1)) = 1 := by
            rw [← zpow_natCast, ← zpow_mul,
              show e * ((q ^ (m - 1) : ℕ) : ℤ) =
                  (q : ℤ) * (e * ((q ^ (m - 2) : ℕ) : ℤ)) by
                have : (q ^ (m - 1) : ℕ) = q * q ^ (m - 2) := by
                  rw [← pow_succ']; congr 1; omega
                rw [this]; push_cast; ring,
              zpow_mul, zpow_natCast, ← hy_ord, pow_orderOf_eq_one, one_zpow]
          rw [hy_pow, mul_one, ← zpow_natCast, ← zpow_mul] at hpow_m1
          have hdvd : ((q ^ m : ℕ) : ℤ) ∣ r * ((q ^ (m - 1) : ℕ) : ℤ) := by
            simpa [hu_ord] using orderOf_dvd_iff_zpow_eq_one.mpr hpow_m1
          have hsplit : (q ^ m : ℕ) = q * q ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
          rw [hsplit, Nat.cast_mul] at hdvd
          have hpos : (0 : ℤ) < (q ^ (m - 1) : ℕ) := Nat.cast_pos.mpr (pow_pos hq.pos _)
          exact hq_not_dvd_r ((mul_dvd_mul_iff_right hpos.ne').mp hdvd)
      rw [hk_ord, hk_eq]
    have hx_ord : orderOf x = q ^ (m + 1) := by
      obtain ⟨kx, hkx⟩ := (IsPGroup.iff_orderOf.mp hG) x
      have hkx_pos : 1 ≤ kx := by
        by_contra h0; have hkx0 : kx = 0 := by omega
        rw [hkx0, pow_zero] at hkx
        exact hxM ((orderOf_eq_one_iff.mp hkx) ▸ M.one_mem)
      have h1 : orderOf (x ^ q) = q ^ (kx - 1) := by
        rw [orderOf_pow' x hq.ne_zero, hkx, Nat.gcd_eq_right (dvd_pow_self q (by omega))]
        calc q ^ kx / q = (q ^ (kx - 1) * q) / q := by
              rw [← pow_succ]; congr 2; omega
          _ = q ^ (kx - 1) := Nat.mul_div_cancel _ hq.pos
      have hkx_eq : kx - 1 = m := Nat.pow_right_injective hq.two_le (h1.symm.trans hxq_ord)
      rw [hkx, show kx = m + 1 by omega]
    have hzx_index : (Subgroup.zpowers x).index = q := by
      have h1 := (Subgroup.zpowers x).card_mul_index
      rw [Nat.card_zpowers, hx_ord, hG_card,
        show q ^ (m + 2) = q ^ (m + 1) * q from pow_succ q (m + 1)] at h1
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos _) h1
    by_cases hq2 : q = 2
    · subst hq2
      have hG_not_cyc : ¬ IsCyclic G := fun hcyc ↦ by
        have hcomm : IsMulCommutative G := hcyc.isMulCommutative
        have hded : IsDedekind G := ⟨fun K ↦ ⟨fun k hk g ↦ by
          rw [mul_comm' g k, mul_assoc, mul_inv_cancel, mul_one]; exact hk⟩⟩
        rw [nonNormalConjClassCount_eq_zero_of_isDedekind] at hγ; omega
      rcases IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two
          hG_card hG_not_cyc (A := Subgroup.zpowers x) hzx_index with
          ⟨⟨e⟩⟩ | ⟨hm4, ⟨e⟩⟩ | ⟨hm3, ⟨e⟩⟩ | ⟨hm3, ⟨e⟩⟩ | ⟨hm4, ⟨e⟩⟩
      · exfalso
        have h0 := nonNormalConjClassCount_congr e
        rw [hγ, nonNormalConjClassCount_eq_zero_of_isDedekind] at h0; omega
      · refine ⟨m + 2 - 3, Or.inr ?_, ⟨e⟩⟩
        by_contra h0
        have hk0 : m + 2 - 3 = 0 := by omega
        have hne1 := nonNormalConjClassCount_dihedral_two_pow_ne_one (m := 2) le_rfl
        have h1 := nonNormalConjClassCount_congr
          (e.trans (hk0 ▸ ModularMaximalCyclicGroup.mulEquivDihedralFour))
        exact hne1 (h1.symm.trans hγ)
      · exfalso
        have hne1 := nonNormalConjClassCount_dihedral_two_pow_ne_one (m := m + 2 - 1) (by omega)
        exact hne1 ((nonNormalConjClassCount_congr e).symm.trans hγ)
      · exfalso
        have hne1 := nonNormalConjClassCount_quaternion_two_pow_ne_one (m := m + 2 - 2) (by omega)
        exact hne1 ((nonNormalConjClassCount_congr e).symm.trans hγ)
      · exfalso
        have hne1 := nonNormalConjClassCount_semidihedral_ne_one (m + 2 - 4)
        exact hne1 ((nonNormalConjClassCount_congr e).symm.trans hγ)
    · -- Odd prime `q`: `G ≃* ModularMaximalCyclicGroup q k₀` where `m = k₀ + 1`!
      obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_of_le' hm_pos
      have hzx_norm : (Subgroup.zpowers x).Normal := by
        by_contra hnn; exact hxM (hN_le_M (horb_le_N _ (hall _ hnn) (Subgroup.mem_zpowers x)))
      exact ⟨k₀, Or.inl hq2, brandl_odd_prime_modular_equiv hq hq2 hG_card hx_ord hy_ord
        hzx_norm (hnot_comm_y_of_not_M x hxM)⟩

/-- **Brandl's theorem for finite $p$-groups**: every finite $p$-group ($p$ prime) with
$\gamma(G) = \mathrm{nonNormalConjClassCount}(G) = 1$ is isomorphic to
`ModularMaximalCyclicGroup p k` for some $k \in \mathbb{N}$ with $p \neq 2 \lor 0 < k$. -/
theorem brandl_of_isPGroup [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    (hγ : nonNormalConjClassCount G = 1) :
    ∃ (k : ℕ), (p ≠ 2 ∨ 0 < k) ∧ Nonempty (G ≃* ModularMaximalCyclicGroup p k) :=
  brandl_of_isPGroup_aux (Nat.card G) hp hG le_rfl hγ

end BrandlPGroup

end Group
