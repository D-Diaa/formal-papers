module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.TwoThreeDecoupling
public import TauCeti.GroupTheory.Perm.FinFour.Alternating
public import TauCeti.GroupTheory.QuotientGroup.MulAut

import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Quotient Recognition and Frattini Covers for $\{2, 3\}$-Group Classification

This module supplies the quotient recognition and Frattini-cover lemmas used by
`two_three_sylowMetacyclic_cases` in `TwoThreeStructure.lean`:
- `triv_frattini_action_of_metacyclic_index_two`: a metacyclic `2`-group containing an index-`2`
  homocyclic subgroup `(ZMod (2 ^ k))²` (`k ≥ 2`) acts trivially on its Frattini quotient;
- `card_quotient_three_or_six_of_pCore_two_eq_bot`: a finite solvable `{2, 3}`-group with trivial
  `2`-core and Sylow `3`-subgroups of order `≤ 3` has order `3` or `6`;
- `mulEquiv_perm_fin_four_of_card_twenty_four`: a group of order `24` with trivial `3`-core and
  a self-centralizing normal subgroup of order `4` is isomorphic to `Equiv.Perm (Fin 4)`;
- `pCore_two_mulEquiv_perm_finFour`, `exists_s3_quotient_of_surjective_perm_fin_four`,
  `fiber_product_equiv`, `exists_normal_sylow_three_semidirect`, `card_quotient_pCore_two_of_q8`,
  `pCore_two_frattini_cover_of_q8_gen`, and `pCore_two_quotient_center_eq`.

## Main declarations

- `TauCeti.Algebra.SchacherSonnProof.triv_frattini_action_of_metacyclic_index_two`
- `TauCeti.Algebra.SchacherSonnProof.card_quotient_three_or_six_of_pCore_two_eq_bot`
- `TauCeti.Algebra.SchacherSonnProof.mulEquiv_perm_fin_four_of_card_twenty_four`
- `TauCeti.Algebra.SchacherSonnProof.pCore_two_mulEquiv_perm_finFour`
- `TauCeti.Algebra.SchacherSonnProof.exists_s3_quotient_of_surjective_perm_fin_four`
- `TauCeti.Algebra.SchacherSonnProof.fiber_product_equiv`
- `TauCeti.Algebra.SchacherSonnProof.exists_normal_sylow_three_semidirect`
- `TauCeti.Algebra.SchacherSonnProof.card_quotient_pCore_two_of_q8`
- `TauCeti.Algebra.SchacherSonnProof.pCore_two_frattini_cover_of_q8_gen`
- `TauCeti.Algebra.SchacherSonnProof.pCore_two_quotient_center_eq`
-/

public section

open scoped commutatorElement Pointwise

namespace TauCeti.Algebra.SchacherSonnProof

private lemma card_quotient_of_subgroup_and_pow_two {Q : Type*} [Group Q]
    (K Z : Subgroup Q) [Z.Normal] (hZ_le_K : Z ≤ K) (hZ_card : Nat.card Z = 2)
    {M : Subgroup (Q ⧸ Z)} (hM_card : Nat.card M = 8)
    (hK_def : K = M.comap (QuotientGroup.mk' Z)) : Nat.card K = 16 := by
  let fK : K →* M :=
    ((QuotientGroup.mk' Z).comp K.subtype).codRestrict M fun x ↦ hK_def ▸ x.2
  have hfK_surj : Function.Surjective fK := fun ⟨y, hy⟩ ↦ by
    obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective Z y
    exact ⟨⟨q, hK_def.symm ▸ hy⟩, rfl⟩
  have hfK_ker : fK.ker = Z.subgroupOf K := by
    ext x; rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
    exact QuotientGroup.eq_one_iff x.1
  have hmK := fK.ker.card_mul_index
  rw [hfK_ker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ_le_K).toEquiv, hZ_card,
    Subgroup.index_eq_card] at hmK
  have hq : Nat.card (K ⧸ fK.ker) = Nat.card M :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective fK hfK_surj).toEquiv
  rw [← hfK_ker, hq, hM_card] at hmK
  omega

/-- A metacyclic `2`-group containing an index-`2` abelian homocyclic subgroup `A` of exponent
dividing `2 ^ k` (`k ≥ 2`) and order `2 ^ (2 * k)` acts trivially on `A / Φ(A)`. -/
theorem triv_frattini_action_of_metacyclic_index_two {S : Type*} [Group S] [Finite S]
    [Group.IsMetacyclic S] (hS : IsPGroup 2 S) (A : Subgroup S) [A.Normal] [IsMulCommutative A]
    {k : ℕ} (hk2 : 2 ≤ k) (hA_idx : A.index = 2) (hA_card : Nat.card A = 2 ^ (2 * k))
    (hA_exp : ∀ a : A, a ^ (2 ^ k) = 1) :
    (MulAut.mapQuotient (frattini A)).comp (MulAut.conjNormal (H := A)) = 1 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨N, hN_norm, hN_cyc, hSN_cyc⟩ :=
    Group.IsMetacyclic.exists_normal_isCyclic_quotient (G := S)
  let πN := QuotientGroup.mk' N
  let AN : Subgroup A := N.subgroupOf A
  have _ : IsCyclic AN := by
    have _ : IsCyclic N := hN_cyc
    let ιAN : AN →* N :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    have hι_inj : Function.Injective ιAN := fun x y h ↦
      Subtype.ext (Subtype.ext (Subtype.mk.inj h))
    exact isCyclic_of_injective ιAN hι_inj
  let πA : A →* A.map πN := (πN.comp A.subtype).codRestrict (A.map πN) fun a ↦ ⟨a.1, a.2, rfl⟩
  have hπA_surj : Function.Surjective πA := fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
  have _ : IsCyclic (A.map πN) :=
    isCyclic_of_injective (A.map πN).subtype (Subgroup.subtype_injective _)
  have hAN_le : Nat.card AN ≤ 2 ^ k := by
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic AN›
    have hg_pow : g ^ (2 ^ k) = 1 := Subtype.ext (Subtype.ext (congrArg Subtype.val (hA_exp g.1)))
    rw [← Subgroup.card_top (G := AN), ← hg, Nat.card_zpowers]
    exact Nat.le_of_dvd (pow_pos (by decide) k) (orderOf_dvd_of_pow_eq_one hg_pow)
  have hmap_le : Nat.card (A.map πN) ≤ 2 ^ k := by
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic (A.map πN)›
    obtain ⟨x, hxA, hgx⟩ := g.2
    have hpow : g ^ (2 ^ k) = 1 := Subtype.ext (by
      change g.1 ^ (2 ^ k) = 1
      rw [← hgx, ← map_pow, show x ^ (2 ^ k) = 1 from congrArg Subtype.val (hA_exp ⟨x, hxA⟩),
        map_one])
    rw [← Subgroup.card_top (G := A.map πN), ← hg, Nat.card_zpowers]
    exact Nat.le_of_dvd (pow_pos (by decide) k) (orderOf_dvd_of_pow_eq_one hpow)
  have hprod_A : Nat.card AN * Nat.card (A.map πN) = 2 ^ (2 * k) := by
    have hfA_ker : πA.ker = AN := by
      ext x; rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
      exact QuotientGroup.eq_one_iff x.1
    have hmul := πA.ker.card_mul_index
    rw [hfA_ker, Subgroup.index_eq_card, hA_card] at hmul
    have hq : Nat.card (A ⧸ AN) = Nat.card (A.map πN) :=
      Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hfA_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective πA hπA_surj)).toEquiv
    rw [hq] at hmul
    exact hmul
  have hAN_eq : Nat.card AN = 2 ^ k := by
    have hpow_eq : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← pow_add, two_mul]
    nlinarith [Nat.card_pos (α := AN), Nat.card_pos (α := A.map πN)]
  have hS_card : Nat.card S = 2 ^ (2 * k + 1) := by
    rw [← A.card_mul_index, hA_card, hA_idx, pow_succ]
  have hN_dvd : Nat.card N = 2 ^ k ∨ Nat.card N = 2 ^ (k + 1) := by
    have hAN_card'' : Nat.card (A ⊓ N : Subgroup S) = 2 ^ k := by
      let e : AN ≃ (A ⊓ N : Subgroup S) :=
        { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
          invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← hAN_eq, Nat.card_congr e]
    have hle1 : 2 ^ k ∣ Nat.card N := by
      rw [← hAN_card'']
      have he : Nat.card (A ⊓ N : Subgroup S) = Nat.card ((A ⊓ N).subgroupOf N) :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : A ⊓ N ≤ N)).symm.toEquiv
      rw [he]
      exact ((A ⊓ N).subgroupOf N).card_subgroup_dvd_card
    have hrel : Nat.card N ∣ 2 ^ (k + 1) := by
      have hm := N.card_mul_index
      rw [Subgroup.index_eq_card, hS_card] at hm
      have hmap_eq : Nat.card (A.map πN) = 2 ^ k := by
        have hp : Nat.card AN * Nat.card (A.map πN) = Nat.card AN * 2 ^ k := by
          rw [hprod_A, hAN_eq, ← pow_add, two_mul]
        exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hp
      have hquot_ge : 2 ^ k ≤ Nat.card (S ⧸ N) :=
        hmap_eq ▸ Nat.card_le_card_of_injective (A.map πN).subtype (Subgroup.subtype_injective _)
      obtain ⟨j, _, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (hS_card ▸ N.card_subgroup_dvd_card)
      have hj_le : j ≤ k + 1 := by
        by_contra hgt
        have hpow_ge : 2 ^ (k + 2) ≤ Nat.card N :=
          hj_eq ▸ Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 2 ^ (2 * k + 1) = 2 ^ (k + 2) * 2 ^ (k - 1) := by
          rw [← pow_add, show k + 2 + (k - 1) = 2 * k + 1 by omega]
        have hlt2 : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
        have hprod_le : 2 ^ (k + 2) * 2 ^ (k - 1) < Nat.card N * Nat.card (S ⧸ N) := by
          calc 2 ^ (k + 2) * 2 ^ (k - 1)
              < 2 ^ (k + 2) * 2 ^ k := Nat.mul_lt_mul_of_pos_left hlt2 (by positivity)
            _ ≤ Nat.card N * Nat.card (S ⧸ N) := Nat.mul_le_mul hpow_ge hquot_ge
        omega
      exact hj_eq ▸ Nat.pow_dvd_pow 2 hj_le
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hrel
    obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (ha ▸ hle1)
    have _ : b = k := Nat.pow_right_injective (by decide : 2 ≤ 2) hb.symm
    exact (by omega : a = k ∨ a = k + 1).elim (fun h ↦ Or.inl (h ▸ ha)) (fun h ↦ Or.inr (h ▸ ha))
  let φ : S →* MulAut (A ⧸ frattini A) :=
    (MulAut.mapQuotient (frattini A)).comp (MulAut.conjNormal (H := A))
  have hA_le_ker : A ≤ φ.ker := fun s hs ↦ MonoidHom.mem_ker.mpr (MulEquiv.ext fun q ↦ by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (frattini A) q
    change MulAut.mapQuotient (frattini A) (MulAut.conjNormal s) (a : A ⧸ frattini A) = _
    rw [MulAut.mapQuotient_mk, show (MulAut.conjNormal (H := A) s) a = a from Subtype.ext (by
      change s * a.1 * s⁻¹ = a.1
      have hc : (⟨s, hs⟩ : A).1 * a.1 = a.1 * (⟨s, hs⟩ : A).1 :=
        congrArg Subtype.val (mul_comm' (⟨s, hs⟩ : A) a)
      rw [hc, mul_inv_cancel_right])]; rfl)
  have hkey_of_out : ∀ g : S, g ∉ A → φ g = 1 → φ = 1 := fun g hg_out hg1 ↦ by
    have hlt : A < A ⊔ Subgroup.zpowers g := lt_of_le_of_ne le_sup_left fun h ↦
      hg_out (h ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers g))
    have hsup_top : A ⊔ Subgroup.zpowers g = ⊤ := by
      have hcard_sup_dvd : Nat.card (A ⊔ Subgroup.zpowers g : Subgroup S) ∣ Nat.card S :=
        (A ⊔ Subgroup.zpowers g).card_subgroup_dvd_card
      have hcard_A_dvd : Nat.card A ∣ Nat.card (A ⊔ Subgroup.zpowers g : Subgroup S) :=
        Subgroup.card_dvd_of_le le_sup_left
      have hcard_A_lt : Nat.card A < Nat.card (A ⊔ Subgroup.zpowers g : Subgroup S) := by
        obtain ⟨x, hx_sup, hx_nA⟩ : ∃ x ∈ (A ⊔ Subgroup.zpowers g : Subgroup S), x ∉ A := by
          by_contra! hall
          exact hlt.ne (le_antisymm le_sup_left (fun x hx ↦ hall x hx))
        exact lt_of_le_of_ne (Subgroup.card_le_of_le le_sup_left) fun heq ↦
          hx_nA ((Subgroup.eq_of_le_of_card_ge le_sup_left heq.ge) ▸ hx_sup)
      have hS_A : Nat.card S = Nat.card A * 2 := by rw [← A.card_mul_index, hA_idx]
      obtain ⟨c, hc⟩ := hcard_A_dvd
      have hc1 : 1 < c := by
        have hposA : 0 < Nat.card A := Nat.card_pos
        nlinarith
      have hc_dvd2 : c ∣ 2 := by
        obtain ⟨d, hd⟩ := hcard_sup_dvd
        rw [hc, hS_A] at hd
        have : Nat.card A * 2 = Nat.card A * (c * d) := by linarith
        exact ⟨d, Nat.eq_of_mul_eq_mul_left Nat.card_pos this⟩
      have hc2 : c = 2 := (Nat.dvd_prime Nat.prime_two).mp hc_dvd2 |>.resolve_left (by omega)
      exact Subgroup.eq_top_of_card_eq _ (by rw [hc, hc2, hS_A])
    have hker_top : φ.ker = ⊤ := top_unique (hsup_top ▸ sup_le hA_le_ker
      (Subgroup.zpowers_le.mpr (MonoidHom.mem_ker.mpr hg1)))
    ext s q; exact MulEquiv.congr_fun (MonoidHom.mem_ker.mp (hker_top ▸ Subgroup.mem_top s)) q
  have hA_2 : IsPGroup 2 A := hS.to_subgroup A
  have hsq_mem_A : ∀ s : S, s ^ 2 ∈ A := fun s ↦ by
    have hcard_qA : Nat.card (S ⧸ A) = 2 := A.index_eq_card ▸ hA_idx
    obtain ⟨j, hj1, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show orderOf (s : S ⧸ A) ∣ 2 ^ 1 by rw [pow_one, ← hcard_qA]; exact orderOf_dvd_natCard _)
    have hsq : (s : S ⧸ A) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (hj ▸ Nat.pow_dvd_pow 2 hj1)
    rw [← QuotientGroup.mk_pow] at hsq; exact (QuotientGroup.eq_one_iff _).mp hsq
  rcases hN_dvd with hNk | hNk1
  · have hN_le_A : N ≤ A := fun n hn ↦ by
      have hAN_eq' : Nat.card AN = Nat.card N := by rw [hAN_eq, hNk]
      let ι : AN →* N :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
      have hι_inj : Function.Injective ι := fun x y h ↦
        Subtype.ext (Subtype.ext (Subtype.mk.inj h))
      let _ := Fintype.ofFinite AN; let _ := Fintype.ofFinite N
      have hι_surj : Function.Surjective ι :=
        (Fintype.bijective_iff_injective_and_card ι).mpr
          ⟨hι_inj, by simpa only [Nat.card_eq_fintype_card] using hAN_eq'⟩ |>.2
      obtain ⟨x, hx⟩ := hι_surj ⟨n, hn⟩
      have hx_val : x.1.1 = n := congrArg Subtype.val hx
      exact hx_val ▸ x.1.2
    obtain ⟨q₀, hq₀⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hSN_cyc
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q₀
    have hg_out : g ∉ A := fun hgA ↦ by
      have htop : A = ⊤ := top_unique fun s _ ↦ by
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hq₀ ▸ Subgroup.mem_top (πN s))
        have hn : g ^ m * s⁻¹ ∈ N := (QuotientGroup.eq_one_iff _).mp (by
          rw [← QuotientGroup.mk'_apply, map_mul, map_inv, map_zpow, hm, mul_inv_cancel])
        rw [show s = (g ^ m * s⁻¹)⁻¹ * g ^ m by group]
        exact mul_mem (inv_mem (hN_le_A hn)) (zpow_mem hgA m)
      rw [htop, Subgroup.index_top] at hA_idx; omega
    have hg2_A : g ^ 2 ∈ A := hsq_mem_A g
    refine hkey_of_out g hg_out (MulEquiv.ext fun q ↦ ?_)
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (frattini A) q
    change MulAut.mapQuotient (frattini A) (MulAut.conjNormal g) (a : A ⧸ frattini A) = _
    rw [MulAut.mapQuotient_mk]
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hq₀ ▸ Subgroup.mem_top (πN a.1))
    have h_even : Even m := by
      by_contra hodd
      obtain ⟨r, rfl⟩ := Int.not_even_iff_odd.mp hodd
      have hn_mem : g ^ (2 * r + 1) * a.1⁻¹ ∈ N := (QuotientGroup.eq_one_iff _).mp (by
        rw [← QuotientGroup.mk'_apply, map_mul, map_inv, map_zpow, hm, mul_inv_cancel])
      have hg_in_A : (g ^ (2 : ℤ)) ^ r * g ∈ A := by
        have hpow_eq : (g ^ (2 : ℤ)) ^ r * g = (g ^ (2 * r + 1) * a.1⁻¹) * a.1 := by
          rw [← zpow_mul, show g ^ (2 * r + 1) = g ^ (2 * r) * g by rw [zpow_add, zpow_one]]
          group
        rw [hpow_eq]; exact mul_mem (hN_le_A hn_mem) a.2
      have hg2z : g ^ (2 : ℤ) ∈ A := mod_cast hg2_A
      exact hg_out ((mul_mem_cancel_left (zpow_mem hg2z r)).mp hg_in_A)
    obtain ⟨r, rfl⟩ := h_even
    have hn_mem : a.1 * ((g ^ 2) ^ r)⁻¹ ∈ N := (QuotientGroup.eq_one_iff _).mp (by
      rw [← QuotientGroup.mk'_apply, map_mul, map_inv, map_zpow, map_pow, ← zpow_natCast,
        ← zpow_mul, show ((2 : ℕ) : ℤ) * r = r + r by ring, ← hm, mul_inv_cancel])
    let n_sub : N := ⟨a.1 * ((g ^ 2) ^ r)⁻¹, hn_mem⟩
    have ha_decomp : a = ⟨n_sub.1, hN_le_A n_sub.2⟩ * ⟨g ^ 2, hg2_A⟩ ^ r := Subtype.ext (by
      change a.1 = (a.1 * ((g ^ 2) ^ r)⁻¹) * (g ^ 2) ^ r; group)
    let conjN_g : MulAut N := MulAut.conjNormal g
    obtain ⟨n₀, hn₀⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hN_cyc
    obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp (hn₀ ▸ Subgroup.mem_top (conjN_g n₀))
    have ht_odd : ¬ (2 : ℤ) ∣ t := fun ⟨s, hs⟩ ↦ by
      have hn₀_ord : orderOf n₀ = 2 ^ k := by
        rw [← Nat.card_zpowers, hn₀, Subgroup.card_top, hNk]
      have hpow_1 : (conjN_g n₀) ^ (2 ^ (k - 1)) = 1 := by
        have hmul_exp : t * (2 ^ (k - 1) : ℕ) = (2 ^ k : ℕ) * s := by
          rw [hs]; push_cast
          calc 2 * s * 2 ^ (k - 1) = (2 * 2 ^ (k - 1)) * s := by ring
            _ = 2 ^ k * s := by rw [← pow_succ', show k - 1 + 1 = k by omega]
        rw [← ht, ← zpow_natCast, ← zpow_mul, hmul_exp, zpow_mul, zpow_natCast,
          ← hn₀_ord, pow_orderOf_eq_one, one_zpow]
      have hdvd := orderOf_dvd_of_pow_eq_one hpow_1
      rw [conjN_g.orderOf_eq n₀, hn₀_ord] at hdvd
      have := Nat.le_of_dvd (pow_pos (by decide) _) hdvd
      have : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega); omega
    have ht_odd' : Odd t := Int.not_even_iff_odd.mp fun ⟨s, hs⟩ ↦ ht_odd ⟨s, by rw [hs, two_mul]⟩
    obtain ⟨v, hv⟩ := ht_odd'
    obtain ⟨c, hc_n⟩ := Subgroup.mem_zpowers_iff.mp (hn₀ ▸ Subgroup.mem_top n_sub)
    let w : N := (n₀ ^ c) ^ v
    have hw : conjN_g n_sub = n_sub * w ^ 2 := by
      have _ : IsMulCommutative N := ⟨⟨(IsCyclic.commGroup (α := N)).mul_comm⟩⟩
      calc conjN_g n_sub
          = (conjN_g n₀) ^ c := by rw [← hc_n, map_zpow]
        _ = (n₀ ^ (2 * v + 1)) ^ c := by rw [← ht, hv]
        _ = n₀ ^ (c + c * v * 2) := by rw [← zpow_mul]; congr 1; ring
        _ = n₀ ^ c * ((n₀ ^ c) ^ v) ^ (2 : ℤ) := by rw [zpow_add, zpow_mul, zpow_mul]
        _ = n_sub * w ^ 2 := by dsimp only [w]; rw [hc_n, zpow_two, ← sq]
    have hconj_a : (MulAut.conjNormal (H := A) g) a = a * ⟨w.1, hN_le_A w.2⟩ ^ 2 := by
      have hsub_conj : (MulAut.conjNormal (H := A) g) ⟨n_sub.1, hN_le_A n_sub.2⟩ =
          ⟨n_sub.1, hN_le_A n_sub.2⟩ * ⟨w.1, hN_le_A w.2⟩ ^ 2 := Subtype.ext (by
        change g * n_sub.1 * g⁻¹ = n_sub.1 * (w.1 ^ 2)
        exact congrArg Subtype.val hw)
      let wA : A := ⟨w.1, hN_le_A w.2⟩
      have hcomm_wg : wA ^ 2 * ⟨g ^ 2, hg2_A⟩ ^ r =
          ⟨g ^ 2, hg2_A⟩ ^ r * wA ^ 2 := mul_comm' _ _
      rw [ha_decomp, map_mul, map_zpow,
        show (MulAut.conjNormal (H := A) g) ⟨g ^ 2, hg2_A⟩ = ⟨g ^ 2, hg2_A⟩ from
          Subtype.ext (by change g * g ^ 2 * g⁻¹ = g ^ 2; group),
        hsub_conj, mul_assoc, hcomm_wg, ← mul_assoc, ← ha_decomp]
    have hfrat_w : (⟨w.1, hN_le_A w.2⟩ ^ 2 : A) ∈ frattini A := by
      rw [hA_2.frattini_eq_top_agemo_one, Subgroup.mem_top_agemo_iff_exists_pow, pow_one]
      exact ⟨⟨w.1, hN_le_A w.2⟩, rfl⟩
    change (QuotientGroup.mk' (frattini A)) ((MulAut.conjNormal (H := A) g) a) =
      (QuotientGroup.mk' (frattini A)) a
    have hq1 : (QuotientGroup.mk' (frattini A)) (⟨w.1, hN_le_A w.2⟩ ^ 2 : A) = 1 := by
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).mpr hfrat_w]
    rw [hconj_a, map_mul, hq1, mul_one]
  · obtain ⟨r, hr⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hN_cyc
    have hr_ord : orderOf r = 2 ^ (k + 1) := by
      rw [← Nat.card_zpowers, hr, Subgroup.card_top, hNk1]
    have hr_out : r.1 ∉ A := fun hrA ↦ by
      have hr_pow : r ^ (2 ^ k) = 1 :=
        Subtype.ext (congrArg (fun x : A ↦ x.1) (hA_exp ⟨r.1, hrA⟩))
      have := Nat.le_of_dvd (pow_pos (by decide) k) (hr_ord ▸ orderOf_dvd_of_pow_eq_one hr_pow)
      have : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (by omega); omega
    have hr2_A : r.1 ^ 2 ∈ A := hsq_mem_A r.1
    refine hkey_of_out r.1⁻¹ (fun h ↦ hr_out (inv_inv r.1 ▸ inv_mem h)) (MulEquiv.ext fun q ↦ ?_)
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (frattini A) q
    change MulAut.mapQuotient (frattini A) (MulAut.conjNormal r.1⁻¹) (a : A ⧸ frattini A) = _
    rw [MulAut.mapQuotient_mk]
    have _ : IsMulCommutative N := ⟨⟨(IsCyclic.commGroup (α := N)).mul_comm⟩⟩
    let r_conj : N := ⟨a.1 * r.1 * a.1⁻¹, hN_norm.conj_mem r.1 r.2 a.1⟩
    let d : N := r⁻¹ * r_conj
    have hd_sq : d ^ 2 = 1 := by
      have hc : Commute r d := mul_comm' r d
      have hr_conj_sq : r_conj ^ 2 = r ^ 2 := Subtype.ext (by
        change (a.1 * r.1 * a.1⁻¹) ^ 2 = r.1 ^ 2
        have hsq_conj : (a.1 * r.1 * a.1⁻¹) ^ 2 = a.1 * r.1 ^ 2 * a.1⁻¹ := by rw [sq, sq]; group
        have hca : a.1 * r.1 ^ 2 = r.1 ^ 2 * a.1 :=
          congrArg Subtype.val (mul_comm' a ⟨r.1 ^ 2, hr2_A⟩)
        rw [hsq_conj, hca, mul_inv_cancel_right])
      exact mul_left_cancel (a := r ^ 2)
        (by rw [← hc.mul_pow, mul_inv_cancel_left, hr_conj_sq, mul_one])
    obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp (hr ▸ Subgroup.mem_top d)
    let m := (t % (2 ^ (k + 1) : ℕ)).toNat
    have hd_m : d = r ^ m := ht.symm.trans (by
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg t (by positivity)),
        ← zpow_mod_orderOf, hr_ord])
    have hm_sq : r ^ (m * 2) = 1 := pow_mul r m 2 ▸ hd_m ▸ hd_sq
    obtain ⟨s, hs⟩ := hr_ord ▸ orderOf_dvd_of_pow_eq_one hm_sq
    have hm_dvd : 2 ^ k ∣ m := ⟨s, by
      have : 2 * (2 ^ k * s) = 2 * m := by
        calc 2 * (2 ^ k * s) = 2 ^ (k + 1) * s := by rw [pow_succ]; ring
          _ = 2 * m := hs.symm.trans (mul_comm m 2)
      omega⟩
    obtain ⟨c, hc_m⟩ := hm_dvd
    let w : A := ⟨r.1 ^ 2, hr2_A⟩ ^ (2 ^ (k - 2) * c)
    have hw : d.1 = (w ^ 2).1 := by
      change d.1 = ((r.1 ^ 2) ^ (2 ^ (k - 2) * c)) ^ 2
      have hdm : d.1 = r.1 ^ m := congrArg Subtype.val hd_m
      have hexp : 2 ^ k * c = 2 * (2 ^ (k - 2) * c) * 2 := by
        calc 2 ^ k * c = 2 ^ (k - 2 + 2) * c := by rw [show k - 2 + 2 = k by omega]
          _ = 2 * (2 ^ (k - 2) * c) * 2 := by rw [pow_add]; ring
      rw [hdm, hc_m, hexp, pow_mul, pow_mul]
    have hconj_eq : (MulAut.conjNormal (H := A) r.1⁻¹) a = w ^ 2 * a := Subtype.ext (by
      change r.1⁻¹ * a.1 * (r.1⁻¹)⁻¹ = (w ^ 2).1 * a.1
      have hd_val : d.1 = r.1⁻¹ * (a.1 * r.1 * a.1⁻¹) := rfl
      rw [← hw, hd_val]; group)
    have hfrat_w : w ^ 2 ∈ frattini A := by
      rw [hA_2.frattini_eq_top_agemo_one, Subgroup.mem_top_agemo_iff_exists_pow, pow_one]
      exact ⟨w, rfl⟩
    change (QuotientGroup.mk' (frattini A)) ((MulAut.conjNormal (H := A) r.1⁻¹) a) =
      (QuotientGroup.mk' (frattini A)) a
    have hq1 : (QuotientGroup.mk' (frattini A)) (w ^ 2) = 1 := by
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).mpr hfrat_w]
    rw [hconj_eq, map_mul, hq1, one_mul]

/-- A finite solvable `{2, 3}`-group with trivial `2`-core, `3 ∣ |U|`, and Sylow `3`-subgroups
of order `≤ 3` has order `3` or `6`. -/
theorem card_quotient_three_or_six_of_pCore_two_eq_bot {U : Type*} [Group U] [Finite U]
    [Group.IsSolvable U]
    (h23 : ∀ p : ℕ, p.Prime → p ∣ Nat.card U → p = 2 ∨ p = 3)
    (hO2 : Subgroup.pCore 2 U = ⊥) (h3 : 3 ∣ Nat.card U)
    (hS3_le : ∀ S₃ : Sylow 3 U, Nat.card S₃ ≤ 3) :
    Nat.card U = 3 ∨ Nat.card U = 6 := by
  have hF : Subgroup.fittingSubgroup U = Subgroup.pCore 3 U := by
    rw [Subgroup.fittingSubgroup_eq_iSup_pCore]
    apply le_antisymm
    · refine iSup₂_le fun p hp ↦ ?_
      rcases h23 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp) with
        rfl | rfl
      · rw [hO2]; exact bot_le
      · exact le_rfl
    · exact le_iSup₂ (f := fun p _ ↦ Subgroup.pCore p U) 3
        (Nat.mem_primeFactors.mpr ⟨by decide, h3, Nat.card_pos.ne'⟩)
  have hcent : Subgroup.centralizer (Subgroup.pCore 3 U : Set U) ≤ Subgroup.pCore 3 U := by
    simpa only [hF] using Subgroup.centralizer_fittingSubgroup_le_of_isSolvable (G := U)
  have _ : Nontrivial U := Finite.one_lt_card_iff_nontrivial.mp
    (by have := Nat.le_of_dvd Nat.card_pos h3; omega)
  have hO3_ne : Subgroup.pCore 3 U ≠ ⊥ := hF ▸ Subgroup.fittingSubgroup_ne_bot_of_isSolvable
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨S₃, hle_S₃⟩ := (Subgroup.isPGroup_pCore 3 U).exists_le_sylow
  have hO3_gt1 : 1 < Nat.card (Subgroup.pCore 3 U) :=
    (Subgroup.pCore 3 U).one_lt_card_iff_ne_bot.mpr hO3_ne
  have hO3_le3 : Nat.card (Subgroup.pCore 3 U) ≤ 3 :=
    (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hle_S₃)).trans (hS3_le S₃)
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (Subgroup.isPGroup_pCore 3 U)
  have hO3_card : Nat.card (Subgroup.pCore 3 U) = 3 := by
    rcases m with _ | _ | m
    · rw [pow_zero] at hm; omega
    · rwa [pow_one] at hm
    · exfalso
      have h9 : 9 ≤ 3 ^ (m + 2) :=
        (by decide : 9 ≤ 3 ^ 2).trans (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega))
      have h3m : 3 ^ (m + 2) ≤ 3 := hm ▸ hO3_le3
      omega
  have _ : IsCyclic (Subgroup.pCore 3 U) := isCyclic_of_prime_card hO3_card
  let φ : U →* MulAut (Subgroup.pCore 3 U) := MulAut.conjNormal
  have hker_eq : φ.ker = Subgroup.pCore 3 U := le_antisymm
    (fun u hu ↦ hcent (Subgroup.mem_centralizer_iff.mpr fun x hx ↦ by
      have hc : u * x * u⁻¹ = x :=
        congrArg Subtype.val (MulEquiv.congr_fun (MonoidHom.mem_ker.mp hu) ⟨x, hx⟩)
      exact (mul_inv_eq_iff_eq_mul.mp hc).symm))
    (fun u hu ↦ MonoidHom.mem_ker.mpr (MulEquiv.ext fun x ↦ Subtype.ext (by
      have _ : IsMulCommutative (Subgroup.pCore 3 U) :=
        ⟨⟨(IsCyclic.commGroup (α := Subgroup.pCore 3 U)).mul_comm⟩⟩
      change u * x.1 * u⁻¹ = x.1
      have hc : u * x.1 = x.1 * u :=
        congrArg Subtype.val (mul_comm' (⟨u, hu⟩ : Subgroup.pCore 3 U) x)
      rw [hc, mul_inv_cancel_right])))
  have hAut_card : Nat.card (MulAut (Subgroup.pCore 3 U)) = 2 := by
    rw [IsCyclic.card_mulAut, hO3_card]; decide
  have hmul := φ.ker.card_mul_index
  rw [Subgroup.index_ker, hker_eq, hO3_card] at hmul
  have hrng_le : Nat.card φ.range ≤ 2 :=
    Nat.le_of_dvd (by decide) (hAut_card ▸ φ.range.card_subgroup_dvd_card)
  have hpos_rng : 0 < Nat.card φ.range := Nat.card_pos
  rcases (by omega : Nat.card φ.range = 1 ∨ Nat.card φ.range = 2) with h1 | h2 <;> omega

/-- A finite group of order `24` with trivial `3`-core and a self-centralizing normal subgroup
of order `4` is isomorphic to `Equiv.Perm (Fin 4)`. -/
theorem mulEquiv_perm_fin_four_of_card_twenty_four {R : Type*} [Group R] [Finite R]
    (hcard : Nat.card R = 24) (hO3 : Subgroup.pCore 3 R = ⊥)
    (V : Subgroup R) [V.Normal] (hV4 : Nat.card V = 4)
    (hcentV : Subgroup.centralizer (V : Set R) ≤ V) :
    Nonempty (R ≃* Equiv.Perm (Fin 4)) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨S₃⟩ : Nonempty (Sylow 3 R) := inferInstance
  have hS₃_card : Nat.card S₃ = 3 := by
    have hm := S₃.card_eq_multiplicity
    have hfac : (24 : ℕ).factorization 3 = 1 := by
      have h24 : (24 : ℕ) = 3 ^ 1 * 2 ^ 3 := by decide
      rw [h24, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow (by decide : Nat.Prime 3), Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2 ^ 3), add_zero]
    rw [hcard, hfac, pow_one] at hm; exact hm
  have hS₃_not_norm : ¬ S₃.toSubgroup.Normal := fun hN ↦ by
    have hle : S₃.toSubgroup ≤ Subgroup.pCore 3 R :=
      Subgroup.le_pCore_iff_of_normal.mpr S₃.isPGroup
    rw [hO3] at hle
    have hc : Nat.card S₃ = 1 := Subgroup.card_eq_one.mpr (le_bot_iff.mp hle)
    omega
  let H := Subgroup.normalizer (S₃ : Set R)
  have hH_idx_ne1 : H.index ≠ 1 := fun h1 ↦
    hS₃_not_norm (Subgroup.normalizer_eq_top_iff.mp (Subgroup.index_eq_one.mp h1))
  have hS₃_idx : S₃.toSubgroup.index = 8 := by
    have hm := S₃.toSubgroup.card_mul_index; rw [hS₃_card, hcard] at hm; omega
  have hdvd8 : Nat.card (Sylow 3 R) ∣ 8 := hS₃_idx ▸ S₃.card_dvd_index
  have hmod3 : Nat.card (Sylow 3 R) % 3 = 1 := card_sylow_modEq_one 3 R
  have hnsyl4 : Nat.card (Sylow 3 R) = 4 := by
    have hle8 := Nat.le_of_dvd (by decide) hdvd8
    have hne1 : Nat.card (Sylow 3 R) ≠ 1 := S₃.card_eq_index_normalizer ▸ hH_idx_ne1
    have hpos : 0 < Nat.card (Sylow 3 R) := Nat.card_pos
    rcases (by omega : Nat.card (Sylow 3 R) = 4 ∨ Nat.card (Sylow 3 R) = 7) with h4 | h7
    · exact h4
    · exfalso; rw [h7] at hdvd8; exact absurd hdvd8 (by decide)
  have hH_idx : H.index = 4 := S₃.card_eq_index_normalizer.symm.trans hnsyl4
  have hH_card : Nat.card H = 6 := by
    have hm := H.card_mul_index; rw [hH_idx, hcard] at hm; omega
  let eFin : R ⧸ H ≃ Fin 4 := Finite.equivFinOfCardEq (H.index_eq_card ▸ hH_idx)
  let φ₄ : R →* Equiv.Perm (Fin 4) :=
    eFin.permCongrHom.toMonoidHom.comp (MulAction.toPermHom R (R ⧸ H))
  have hker_le_H : φ₄.ker ≤ H := fun g hg ↦ by
    let c0 : R ⧸ H := ((1 : R) : R ⧸ H)
    have h1 : MulAction.toPermHom R (R ⧸ H) g c0 = c0 := by
      have hg' : eFin.symm (φ₄ g (eFin c0)) = c0 := by
        rw [MonoidHom.mem_ker.mp hg]; exact eFin.symm_apply_apply _
      simpa [φ₄, Equiv.permCongrHom] using hg'
    have hmk : ((g * 1 : R) : R ⧸ H) = ((1 : R) : R ⧸ H) := h1
    rw [mul_one] at hmk
    exact (QuotientGroup.eq.mp hmk.symm) |> fun h ↦ by simpa using h
  have hCV_S3 : ∀ v ∈ V, (∀ s ∈ S₃.toSubgroup, s * v = v * s) → v = 1 := by
    obtain ⟨s₀, hs₀_ord⟩ := exists_prime_orderOf_dvd_card' (G := S₃.toSubgroup) (p := 3)
      (by rw [hS₃_card])
    have hs₀_ordR : orderOf s₀.1 = 3 := (Subgroup.orderOf_coe s₀).trans hs₀_ord
    have hs₀_nV : s₀.1 ∉ V := fun hV ↦ by
      have hdvd := orderOf_dvd_natCard (⟨s₀.1, hV⟩ : V)
      rw [← Subgroup.orderOf_coe ⟨s₀.1, hV⟩, hs₀_ordR, hV4] at hdvd
      exact absurd hdvd (by decide)
    have hs₀_nC : s₀.1 ∉ Subgroup.centralizer (V : Set R) := fun hc ↦ hs₀_nV (hcentV hc)
    obtain ⟨w, hwV, hnw⟩ : ∃ w ∈ V, w * s₀.1 ≠ s₀.1 * w := by
      by_contra! hall; exact hs₀_nC (Subgroup.mem_centralizer_iff.mpr hall)
    intro v hv hcomm_v
    by_contra hv1
    have hv_fix : s₀.1 * v * s₀.1⁻¹ = v := by
      rw [hcomm_v s₀.1 s₀.2, mul_inv_cancel_right]
    let sw : R := s₀.1 * w * s₀.1⁻¹
    have hsw_V : sw ∈ V := ‹V.Normal›.conj_mem w hwV s₀.1
    have hsw_ne_w : sw ≠ w := fun heq ↦ hnw (mul_inv_eq_iff_eq_mul.mp heq).symm
    have hsw_ne1 : sw ≠ 1 := fun h1 ↦ by
      have hw1 : w = 1 := (MulAut.conj s₀.1).injective (h1.trans (map_one _).symm)
      rw [hw1, one_mul, mul_one] at hnw; exact hnw rfl
    have hsw_ne_v : sw ≠ v := fun heq ↦ by
      have hwv : w = v := (MulAut.conj s₀.1).injective (heq.trans hv_fix.symm)
      exact hsw_ne_w (by change s₀.1 * w * s₀.1⁻¹ = w; rw [hwv, hv_fix])
    have hw_ne1 : w ≠ 1 := fun h1 ↦ by rw [h1, one_mul, mul_one] at hnw; exact hnw rfl
    have hw_ne_v : w ≠ v := fun heq ↦ hsw_ne_w (by
      change s₀.1 * w * s₀.1⁻¹ = w; rw [heq, hv_fix])
    have hV_exp2 : ∀ x : V, x ^ 2 = 1 := fun x ↦ by
      obtain ⟨j, hj2, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (show orderOf x ∣ 2 ^ 2 by
          rw [show (2 ^ 2 : ℕ) = 4 by decide, ← hV4]; exact orderOf_dvd_natCard x)
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · rw [orderOf_eq_one_iff.mp hj, one_pow]
      · exact orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hj)
      · exfalso
        have hcyc : Subgroup.zpowers x = ⊤ := Subgroup.eq_top_of_card_eq _
          (by rw [Nat.card_zpowers, hj, hV4]; rfl)
        have _ : IsCyclic V := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, hcyc⟩
        have hAutV : Nat.card (MulAut V) = 2 := by rw [IsCyclic.card_mulAut, hV4]; decide
        let αs : MulAut V := MulAut.conjNormal s₀.1
        have hs₀3 : s₀.1 ^ 3 = 1 := by
          have hpow := pow_orderOf_eq_one s₀.1
          rwa [hs₀_ordR] at hpow
        have hαs3 : αs ^ 3 = 1 := by rw [← map_pow, hs₀3, map_one]
        have hαs2 : αs ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp
          (hAutV ▸ orderOf_dvd_natCard αs)
        have hαs1 : αs = 1 := by
          calc αs = αs ^ 3 * (αs ^ 2)⁻¹ := by group
            _ = 1 := by rw [hαs3, hαs2, inv_one, mul_one]
        exact hsw_ne_w (congrArg Subtype.val (MulEquiv.congr_fun hαs1 ⟨w, hwV⟩))
    have hv_sub_ne1 : (⟨v, hv⟩ : V) ≠ 1 := fun h ↦ hv1 (congrArg Subtype.val h)
    have h4_elems : ∀ u ∈ V, u = 1 ∨ u = v ∨ u = w ∨ u = v * w := fun u hu ↦ by
      let Zv : Subgroup V := Subgroup.zpowers ⟨v, hv⟩
      have hv_ord2 : orderOf (⟨v, hv⟩ : V) = 2 :=
        orderOf_eq_prime (hV_exp2 ⟨v, hv⟩) hv_sub_ne1
      have hZv_card : Nat.card Zv = 2 := by rw [Nat.card_zpowers, hv_ord2]
      have hZv_elems := eq_one_or_eq_of_card_two_sq_eq_one hZv_card
        (Subgroup.mem_zpowers (⟨v, hv⟩ : V)) hv_sub_ne1 (hV_exp2 ⟨v, hv⟩)
      have _ : IsMulCommutative V := ⟨⟨fun a b ↦ by
        have ha : a = a⁻¹ := eq_inv_of_mul_eq_one_left (sq a ▸ hV_exp2 a)
        have hb : b = b⁻¹ := eq_inv_of_mul_eq_one_left (sq b ▸ hV_exp2 b)
        have hab : b * a = (b * a)⁻¹ := eq_inv_of_mul_eq_one_left (sq (b * a) ▸ hV_exp2 (b * a))
        calc a * b = a⁻¹ * b⁻¹ := by rw [← ha, ← hb]
          _ = (b * a)⁻¹ := (mul_inv_rev b a).symm
          _ = b * a := hab.symm⟩⟩
      have hw_nZv : (⟨w, hwV⟩ : V) ∉ Zv := fun hwZ ↦
        (hZv_elems ⟨w, hwV⟩ hwZ).elim (fun h1 ↦ hw_ne1 (congrArg Subtype.val h1))
          (fun h2 ↦ hw_ne_v (congrArg Subtype.val h2))
      have hq_card : Nat.card (V ⧸ Zv) = 2 := by
        have hm := Zv.card_mul_index; rw [hZv_card, Subgroup.index_eq_card, hV4] at hm; omega
      have hwq_ne1 : ((⟨w, hwV⟩ : V) : V ⧸ Zv) ≠ 1 :=
        fun h ↦ hw_nZv ((QuotientGroup.eq_one_iff _).mp h)
      have hwq_sq : ((⟨w, hwV⟩ : V) : V ⧸ Zv) ^ 2 = 1 := by
        rw [← QuotientGroup.mk_pow, hV_exp2, QuotientGroup.mk_one]
      rcases eq_one_or_eq_of_card_two_sq_eq_one (H := (⊤ : Subgroup (V ⧸ Zv)))
        (by rwa [Subgroup.card_top]) (Subgroup.mem_top _) hwq_ne1 hwq_sq
        ((⟨u, hu⟩ : V) : V ⧸ Zv) (Subgroup.mem_top _) with hq1 | hqw
      · exact (hZv_elems ⟨u, hu⟩ ((QuotientGroup.eq_one_iff _).mp hq1)).elim
          (fun h1 ↦ Or.inl (congrArg Subtype.val h1))
          (fun h2 ↦ Or.inr (Or.inl (congrArg Subtype.val h2)))
      · have hwu_Z : (⟨w, hwV⟩ : V)⁻¹ * ⟨u, hu⟩ ∈ Zv := QuotientGroup.eq.mp hqw.symm
        rcases hZv_elems _ hwu_Z with h1 | h2
        · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val (eq_of_inv_mul_eq_one h1).symm)))
        · have hu_eq : (⟨u, hu⟩ : V) = ⟨w, hwV⟩ * ⟨v, hv⟩ := eq_mul_of_inv_mul_eq h2
          have hcomm_wv : (⟨w, hwV⟩ : V) * ⟨v, hv⟩ = ⟨v, hv⟩ * ⟨w, hwV⟩ := mul_comm' _ _
          exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val (hu_eq.trans hcomm_wv))))
    have hsw_eq : sw = v * w := ((h4_elems sw hsw_V).resolve_left hsw_ne1
      |>.resolve_left hsw_ne_v).resolve_left hsw_ne_w
    have hv_sq : v ^ 2 = 1 := congrArg Subtype.val (hV_exp2 ⟨v, hv⟩)
    have h_s2 : s₀.1 ^ 2 * w * (s₀.1 ^ 2)⁻¹ = w := by
      have h1 : s₀.1 ^ 2 * w * (s₀.1 ^ 2)⁻¹ = s₀.1 * sw * s₀.1⁻¹ := by
        change s₀.1 ^ 2 * w * (s₀.1 ^ 2)⁻¹ = s₀.1 * (s₀.1 * w * s₀.1⁻¹) * s₀.1⁻¹
        rw [sq]; group
      rw [h1, hsw_eq]
      have h2 : s₀.1 * (v * w) * s₀.1⁻¹ = (s₀.1 * v * s₀.1⁻¹) * sw := by
        change s₀.1 * (v * w) * s₀.1⁻¹ = (s₀.1 * v * s₀.1⁻¹) * (s₀.1 * w * s₀.1⁻¹); group
      rw [h2, hv_fix, hsw_eq, ← mul_assoc, ← sq, hv_sq, one_mul]
    have hs₀3 : s₀.1 ^ 3 = 1 := by
      have hpow := pow_orderOf_eq_one s₀.1
      rwa [hs₀_ordR] at hpow
    have h_s3 : s₀.1 ^ 3 * w * (s₀.1 ^ 3)⁻¹ = sw := by
      have h1 : s₀.1 ^ 3 * w * (s₀.1 ^ 3)⁻¹ = s₀.1 * (s₀.1 ^ 2 * w * (s₀.1 ^ 2)⁻¹) * s₀.1⁻¹ := by
        rw [pow_succ']; group
      rw [h1, h_s2]
    rw [hs₀3, one_mul, inv_one, mul_one] at h_s3
    exact hsw_ne_w h_s3.symm
  have hker_ndvd3 : ¬ 3 ∣ Nat.card φ₄.ker := fun hd3 ↦ by
    obtain ⟨k₃, hk₃_ord⟩ := exists_prime_orderOf_dvd_card' (p := 3) hd3
    have hk₃_ordR : orderOf k₃.1 = 3 := (Subgroup.orderOf_coe k₃).trans hk₃_ord
    let k₃H : H := ⟨k₃.1, hker_le_H k₃.2⟩
    have hk₃H_ord : orderOf k₃H = 3 := (Subgroup.orderOf_coe k₃H).symm.trans hk₃_ordR
    have hZ_3 : IsPGroup 3 (Subgroup.zpowers k₃H) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hk₃H_ord, pow_one])
    let S₃H : Sylow 3 H := S₃.subtype S₃.toSubgroup.le_normalizer
    have _ : S₃H.toSubgroup.Normal := Subgroup.normal_in_normalizer
    have _ : Unique (Sylow 3 H) := Sylow.unique_of_normal S₃H inferInstance
    have hk₃_S₃ : k₃.1 ∈ S₃.toSubgroup := by
      obtain ⟨Q₃, hQ₃⟩ := hZ_3.exists_le_sylow
      have hQ₃_eq : Q₃ = S₃H := Subsingleton.elim Q₃ S₃H
      exact (hQ₃_eq ▸ hQ₃) (Subgroup.mem_zpowers k₃H)
    have hS₃_le_ker : S₃.toSubgroup ≤ φ₄.ker := by
      have heq : Subgroup.zpowers k₃.1 = S₃.toSubgroup :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hk₃_S₃)
          (by rw [hS₃_card, Nat.card_zpowers, hk₃_ordR])
      rw [← heq, Subgroup.zpowers_le]; exact k₃.2
    have hdvd6 : Nat.card φ₄.ker ∣ 6 := hH_card ▸ Subgroup.card_dvd_of_le hker_le_H
    have hle6 := Nat.le_of_dvd (by decide) hdvd6
    obtain ⟨c_k, hc_k⟩ := hd3
    have hc_cases : c_k = 1 ∨ c_k = 2 := by
      have : 3 * c_k ≤ 6 := hc_k ▸ hle6
      have : 0 < 3 * c_k := hc_k ▸ Nat.card_pos
      omega
    rcases hc_cases with rfl | rfl
    · have heq : S₃.toSubgroup = φ₄.ker :=
        Subgroup.eq_of_le_of_card_ge hS₃_le_ker (by rw [hc_k, hS₃_card])
      exact hS₃_not_norm (heq.symm ▸ inferInstance)
    · have hH_eq_ker : φ₄.ker = H :=
        Subgroup.eq_of_le_of_card_ge hker_le_H (by rw [hc_k, hH_card])
      have hH_norm : H.Normal := hH_eq_ker ▸ inferInstance
      let HV := H ⊓ V
      have _ : HV.Normal := inferInstance
      have hHV_dvd6 : Nat.card HV ∣ 6 := by
        have hd := Subgroup.card_dvd_of_le (inf_le_left : HV ≤ H); rw [hH_card] at hd; exact hd
      have hHV_dvd4 : Nat.card HV ∣ 4 := by
        have hd := Subgroup.card_dvd_of_le (inf_le_right : HV ≤ V); rw [hV4] at hd; exact hd
      have hHV_dvd2 : Nat.card HV ∣ 2 := by
        have hg := Nat.dvd_gcd hHV_dvd6 hHV_dvd4; simpa using hg
      have hHV_le2 := Nat.le_of_dvd (by decide) hHV_dvd2
      have hHV_pos : 0 < Nat.card HV := Nat.card_pos
      rcases (by omega : Nat.card HV = 1 ∨ Nat.card HV = 2) with h1 | h2
      · have hHV_bot : HV = ⊥ := Subgroup.eq_bot_of_card_eq _ h1
        obtain ⟨s₀, hs₀_ord⟩ := exists_prime_orderOf_dvd_card' (G := S₃.toSubgroup) (p := 3)
          (by rw [hS₃_card])
        have hs₀_ordR : orderOf s₀.1 = 3 := (Subgroup.orderOf_coe s₀).trans hs₀_ord
        have hs₀_cent : s₀.1 ∈ Subgroup.centralizer (V : Set R) :=
          Subgroup.mem_centralizer_iff.mpr fun v hv ↦ by
            have hs₀_H : s₀.1 ∈ H := S₃.toSubgroup.le_normalizer s₀.2
            have hcomm_HV : ⁅s₀.1, v⁆ ∈ HV := by
              rw [commutatorElement_def]
              refine ⟨?_, ?_⟩
              · have hv_conj : v * s₀.1⁻¹ * v⁻¹ ∈ H :=
                  hH_norm.conj_mem s₀.1⁻¹ (inv_mem hs₀_H) v
                simpa [mul_assoc] using mul_mem hs₀_H hv_conj
              · have hv_conj : s₀.1 * v * s₀.1⁻¹ ∈ V := ‹V.Normal›.conj_mem v hv s₀.1
                simpa [mul_assoc] using mul_mem hv_conj (inv_mem hv)
            rw [hHV_bot, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hcomm_HV
            exact hcomm_HV.symm
        have hs₀_V : s₀.1 ∈ V := hcentV hs₀_cent
        have hdvd := orderOf_dvd_natCard (⟨s₀.1, hs₀_V⟩ : V)
        rw [← Subgroup.orderOf_coe ⟨s₀.1, hs₀_V⟩, hs₀_ordR, hV4] at hdvd
        exact absurd hdvd (by decide)
      · have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have _ : IsCyclic HV := isCyclic_of_prime_card h2
        have hAut1 : Nat.card (MulAut HV) = 1 := by rw [IsCyclic.card_mulAut, h2]; decide
        have _ : Subsingleton (MulAut HV) := (Nat.card_eq_one_iff_unique.mp hAut1).1
        obtain ⟨u, hu_ord⟩ := exists_prime_orderOf_dvd_card' (G := HV) (p := 2) (by rw [h2])
        have hu_ne1 : u.1 ≠ 1 := fun h ↦ by
          rw [← Subgroup.orderOf_coe u, h, orderOf_one] at hu_ord; omega
        exact hu_ne1 (hCV_S3 u.1 u.2.2 fun s _ ↦ mul_inv_eq_iff_eq_mul.mp
          (congrArg Subtype.val (MulEquiv.congr_fun
            (Subsingleton.elim (MulAut.conjNormal (H := HV) s) 1) u)))
  have hker_dvd2 : Nat.card φ₄.ker ∣ 2 := by
    have hdvd6 : Nat.card φ₄.ker ∣ 6 := hH_card ▸ Subgroup.card_dvd_of_le hker_le_H
    have hcop : Nat.Coprime (Nat.card φ₄.ker) 3 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hker_ndvd3).symm
    exact hcop.dvd_of_dvd_mul_right (by simpa [mul_comm] using hdvd6)
  have hker_bot : φ₄.ker = ⊥ := by
    have hle2 := Nat.le_of_dvd (by decide) hker_dvd2
    have hpos : 0 < Nat.card φ₄.ker := Nat.card_pos
    rcases (by omega : Nat.card φ₄.ker = 1 ∨ Nat.card φ₄.ker = 2) with h1 | h2
    · exact Subgroup.eq_bot_of_card_eq _ h1
    · exfalso
      have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have _ : IsCyclic φ₄.ker := isCyclic_of_prime_card h2
      have hAut1 : Nat.card (MulAut φ₄.ker) = 1 := by rw [IsCyclic.card_mulAut, h2]; decide
      have _ : Subsingleton (MulAut φ₄.ker) := (Nat.card_eq_one_iff_unique.mp hAut1).1
      have hker_Z : φ₄.ker ≤ Subgroup.center R := fun k hk ↦
        Subgroup.mem_center_iff.mpr fun r ↦ mul_inv_eq_iff_eq_mul.mp
          (congrArg Subtype.val (MulEquiv.congr_fun
            (Subsingleton.elim (MulAut.conjNormal (H := φ₄.ker) r) 1) ⟨k, hk⟩))
      have hker_le_V : φ₄.ker ≤ V :=
        hker_Z.trans ((Subgroup.center_le_centralizer _).trans hcentV)
      obtain ⟨u, hu_ord⟩ := exists_prime_orderOf_dvd_card' (G := φ₄.ker) (p := 2) (by rw [h2])
      have hu_ne1 : u.1 ≠ 1 := fun h ↦ by
        rw [← Subgroup.orderOf_coe u, h, orderOf_one] at hu_ord; omega
      exact hu_ne1 (hCV_S3 u.1 (hker_le_V u.2) fun s _ ↦
        Subgroup.mem_center_iff.mp (hker_Z u.2) s)
  have hφ₄_inj : Function.Injective φ₄ := (MonoidHom.ker_eq_bot_iff φ₄).mp hker_bot
  let _ := Fintype.ofFinite R
  have hS4_card : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hφ₄_surj : Function.Surjective φ₄ :=
    (Fintype.bijective_iff_injective_and_card φ₄).mpr
      ⟨hφ₄_inj, by rw [← Nat.card_eq_fintype_card, hcard, hS4_card]⟩ |>.2
  exact ⟨MulEquiv.ofBijective φ₄ ⟨hφ₄_inj, hφ₄_surj⟩⟩

/-- Under any isomorphism `eQ : Q ≃* Equiv.Perm (Fin 4)`, `O₂(Q)` maps onto `V₄`. -/
theorem pCore_two_mulEquiv_perm_finFour {Q : Type*} [Group Q] [Finite Q]
    (P : Subgroup Q) (hP_eq : P = Subgroup.pCore 2 Q)
    (eQ : Q ≃* Equiv.Perm (Fin 4)) :
    P.map eQ.toMonoidHom = TauCeti.symmetricGroupFourMatchingHom.ker := by
  let V := TauCeti.symmetricGroupFourMatchingHom.ker
  have hV_norm : V.Normal := inferInstance
  have hS4_card : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hS3_card : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hV_card : Nat.card V = 4 := by
    have hm := V.card_mul_index
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr
      TauCeti.symmetricGroupFourMatchingHom_surjective, Subgroup.card_top, hS3_card,
      hS4_card] at hm
    omega
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hV_2 : IsPGroup 2 V := IsPGroup.of_card (n := 2) (by rw [hV_card]; decide)
  have hV_le_pCore : V ≤ Subgroup.pCore 2 (Equiv.Perm (Fin 4)) :=
    Subgroup.le_pCore_iff_of_normal.mpr hV_2
  have hP_card_dvd : Nat.card (Subgroup.pCore 2 (Equiv.Perm (Fin 4))) ∣ 8 := by
    have hm := (Subgroup.pCore 2 (Equiv.Perm (Fin 4))).card_subgroup_dvd_card
    rw [hS4_card] at hm
    obtain ⟨m, hm_eq⟩ := IsPGroup.iff_card.mp (Subgroup.isPGroup_pCore 2 (Equiv.Perm (Fin 4)))
    rw [hm_eq] at hm ⊢
    rcases m with _ | _ | _ | _ | m
    · decide
    · decide
    · decide
    · decide
    · exfalso
      have h16 : 16 ∣ 2 ^ (m + 4) := ⟨2 ^ m, by rw [pow_add]; ring⟩
      exact absurd (h16.trans hm) (by decide)
  have hV_eq_pCore : V = Subgroup.pCore 2 (Equiv.Perm (Fin 4)) := by
    apply Subgroup.eq_of_le_of_card_ge hV_le_pCore
    obtain ⟨m, hm_eq⟩ := IsPGroup.iff_card.mp (Subgroup.isPGroup_pCore 2 (Equiv.Perm (Fin 4)))
    have hV_dvd : 4 ∣ 2 ^ m := by
      rw [← hV_card, ← hm_eq]; exact Subgroup.card_dvd_of_le hV_le_pCore
    have h_dvd8 : 2 ^ m ∣ 8 := hm_eq ▸ hP_card_dvd
    have hm_cases : m = 2 ∨ m = 3 := by
      rcases m with _ | _ | _ | _ | m
      · exfalso; exact absurd hV_dvd (by decide)
      · exfalso; exact absurd hV_dvd (by decide)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso
        have h16 : 16 ∣ 2 ^ (m + 4) := ⟨2 ^ m, by rw [pow_add]; ring⟩
        exact absurd (h16.trans h_dvd8) (by decide)
    rcases hm_cases with rfl | rfl
    · rw [hm_eq, hV_card]; decide
    · exfalso
      let P₂ := Subgroup.pCore 2 (Equiv.Perm (Fin 4))
      have hP₂_card : Nat.card P₂ = 8 := by rw [hm_eq]; decide
      let S₂ : Sylow 2 (Equiv.Perm (Fin 4)) := Sylow.ofCard P₂ (by
        have h24_fac : (24 : ℕ).factorization 2 = 3 := by
          rw [show (24 : ℕ) = 3 ^ 1 * 2 ^ 3 by decide,
            Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3 ^ 1), zero_add]
        rw [hP₂_card, hS4_card, h24_fac]; decide)
      have _ : S₂.toSubgroup.Normal := inferInstanceAs P₂.Normal
      have _ : Unique (Sylow 2 (Equiv.Perm (Fin 4))) := Sylow.unique_of_normal S₂ inferInstance
      have hswap : Equiv.swap (0 : Fin 4) 1 ∈ (S₂ : Subgroup (Equiv.Perm (Fin 4))) := by
        let Zs : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1)
        have hord_s : orderOf (Equiv.swap (0 : Fin 4) 1) = 2 :=
          orderOf_eq_prime (by rw [sq, Equiv.swap_mul_self])
            (by intro h; have := DFunLike.congr_fun h 0; revert this; decide)
        have hZ2 : IsPGroup 2 Zs :=
          IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hord_s, pow_one])
        obtain ⟨Q₂, hQ₂⟩ := hZ2.exists_le_sylow
        exact ((Subsingleton.elim Q₂ S₂) ▸ hQ₂) (Subgroup.mem_zpowers _)
      have hswap' : Equiv.swap (1 : Fin 4) 2 ∈ (S₂ : Subgroup (Equiv.Perm (Fin 4))) := by
        let Zs : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.zpowers (Equiv.swap (1 : Fin 4) 2)
        have hord_s : orderOf (Equiv.swap (1 : Fin 4) 2) = 2 :=
          orderOf_eq_prime (by rw [sq, Equiv.swap_mul_self])
            (by intro h; have := DFunLike.congr_fun h 1; revert this; decide)
        have hZ2 : IsPGroup 2 Zs :=
          IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hord_s, pow_one])
        obtain ⟨Q₂, hQ₂⟩ := hZ2.exists_le_sylow
        exact ((Subsingleton.elim Q₂ S₂) ▸ hQ₂) (Subgroup.mem_zpowers _)
      have h3 : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2) ∈
          (S₂ : Subgroup (Equiv.Perm (Fin 4))) := mul_mem hswap hswap'
      have hpow3 : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2) ^ 3 = 1 := by
        ext i; fin_cases i <;> decide
      have hne1 : Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2 ≠ 1 := by
        intro h; have := DFunLike.congr_fun h 0; revert this; decide
      have hord : orderOf (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2) = 3 :=
        orderOf_eq_prime hpow3 hne1
      have hdvd : 3 ∣ Nat.card (S₂ : Subgroup (Equiv.Perm (Fin 4))) := by
        have hd := orderOf_dvd_natCard (⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2, h3⟩ : S₂)
        rwa [← Subgroup.orderOf_coe, hord] at hd
      have hcard_S2 : Nat.card (S₂ : Subgroup (Equiv.Perm (Fin 4))) = 8 := hP₂_card
      rw [hcard_S2] at hdvd
      exact absurd hdvd (by decide)
  have heQ_pCore : (Subgroup.pCore 2 Q).map eQ.toMonoidHom =
      Subgroup.pCore 2 (Equiv.Perm (Fin 4)) := by
    apply Subgroup.eq_of_le_of_card_ge
    · have _ : ((Subgroup.pCore 2 Q).map eQ.toMonoidHom).Normal :=
        Subgroup.Normal.map inferInstance eQ.toMonoidHom eQ.surjective
      exact Subgroup.le_pCore_iff_of_normal.mpr ((Subgroup.isPGroup_pCore 2 Q).map eQ.toMonoidHom)
    · have hker_eQ : eQ.toMonoidHom.ker = ⊥ :=
        (MonoidHom.ker_eq_bot_iff eQ.toMonoidHom).mpr eQ.injective
      have hle_pre : (Subgroup.pCore 2 (Equiv.Perm (Fin 4))).comap eQ.toMonoidHom ≤
          Subgroup.pCore 2 Q :=
        Subgroup.le_pCore_iff_of_normal.mpr
          ((Subgroup.isPGroup_pCore 2 (Equiv.Perm (Fin 4))).comap_of_ker_isPGroup
            eQ.toMonoidHom (by rw [hker_eQ]; exact IsPGroup.of_card (n := 0) Subgroup.card_bot))
      rw [Nat.card_congr ((Subgroup.pCore 2 Q).equivMapOfInjective
        eQ.toMonoidHom eQ.injective).symm.toEquiv]
      calc Nat.card (Subgroup.pCore 2 (Equiv.Perm (Fin 4)))
          = Nat.card ((Subgroup.pCore 2 (Equiv.Perm (Fin 4))).map eQ.symm.toMonoidHom) :=
            Nat.card_congr ((Subgroup.pCore 2 (Equiv.Perm (Fin 4))).equivMapOfInjective
              eQ.symm.toMonoidHom eQ.symm.injective).toEquiv
        _ ≤ Nat.card (Subgroup.pCore 2 Q) := Subgroup.card_le_of_le (by
            rintro x ⟨y, hy, rfl⟩
            exact hle_pre (by simpa [Subgroup.mem_comap] using hy))
  rw [hP_eq, heQ_pCore, ← hV_eq_pCore]

/-- Given `M₂, N₃ ◸ G` disjoint with `N₃` a `3`-group and `α : G ⧸ N₃ ↠ S₄` mapping `M₂` onto
`V₄`, `G ⧸ M₂` has a normal Sylow `3`-subgroup and a compatible surjection onto `S₃` with
`3`-group kernel. -/
theorem exists_s3_quotient_of_surjective_perm_fin_four {G : Type*} [Group G] [Finite G]
    (M₂ N₃ : Subgroup G) [M₂.Normal] [N₃.Normal]
    (hMN_inf : M₂ ⊓ N₃ = ⊥) (hN₃_3 : IsPGroup 3 N₃)
    (α : (G ⧸ N₃) →* Equiv.Perm (Fin 4)) (hα_surj : Function.Surjective α)
    (hM₂_map : M₂.map (QuotientGroup.mk' N₃) = TauCeti.symmetricGroupFourMatchingHom.ker.comap α) :
    (∃ P₃H : Sylow 3 (G ⧸ M₂), P₃H.toSubgroup.Normal) ∧
      ∃ πH : (G ⧸ M₂) →* Equiv.Perm (Fin 3),
        Function.Surjective πH ∧ IsPGroup 3 πH.ker ∧
        ∀ g : G,
          TauCeti.symmetricGroupFourMatchingHom (α (QuotientGroup.mk' N₃ g)) =
            πH (QuotientGroup.mk' M₂ g) := by
  let πN := QuotientGroup.mk' N₃
  let πM := QuotientGroup.mk' M₂
  let P := TauCeti.symmetricGroupFourMatchingHom.ker.comap α
  let q₃ : G →* Equiv.Perm (Fin 3) :=
    (TauCeti.symmetricGroupFourMatchingHom.comp α).comp πN
  have hM₂_le_ker : M₂ ≤ q₃.ker := fun m hm ↦ by
    have hm_map : πN m ∈ M₂.map πN := Subgroup.mem_map_of_mem πN hm
    rwa [hM₂_map] at hm_map
  let πH : (G ⧸ M₂) →* Equiv.Perm (Fin 3) := QuotientGroup.lift M₂ q₃ hM₂_le_ker
  have hπH_surj : Function.Surjective πH := fun σ ↦ by
    obtain ⟨τ, rfl⟩ := TauCeti.symmetricGroupFourMatchingHom_surjective σ
    obtain ⟨q, rfl⟩ := hα_surj τ
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N₃ q
    exact ⟨πM g, rfl⟩
  have hS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hP_card_mul : Nat.card (G ⧸ N₃) = Nat.card P * 6 := by
    let fQ : (G ⧸ N₃) →* Equiv.Perm (Fin 3) := TauCeti.symmetricGroupFourMatchingHom.comp α
    have hfQ_surj : Function.Surjective fQ :=
      TauCeti.symmetricGroupFourMatchingHom_surjective.comp hα_surj
    have hm := fQ.ker.card_mul_index
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hfQ_surj,
      Subgroup.card_top, hS3] at hm
    exact hm.symm
  have hM₂_card : Nat.card M₂ = Nat.card P := by
    let fM : M₂ →* P := (πN.comp M₂.subtype).codRestrict P fun ⟨m, hm⟩ ↦ by
      have hm_map : πN m ∈ M₂.map πN := Subgroup.mem_map_of_mem πN hm
      rwa [hM₂_map] at hm_map
    have hfM_inj : Function.Injective fM :=
      (MonoidHom.ker_eq_bot_iff fM).mp (eq_bot_iff.mpr fun ⟨m, hm⟩ hk ↦ by
        have hmN : m ∈ N₃ := (QuotientGroup.eq_one_iff m).mp (congrArg Subtype.val hk)
        have hbot : m ∈ M₂ ⊓ N₃ := ⟨hm, hmN⟩
        rw [hMN_inf, Subgroup.mem_bot] at hbot
        exact Subgroup.mem_bot.mpr (Subtype.ext hbot))
    have hfM_surj : Function.Surjective fM := fun ⟨p, hp⟩ ↦ by
      have hp' : p ∈ M₂.map πN := by rwa [hM₂_map]
      obtain ⟨m, hm, hmp⟩ := Subgroup.mem_map.mp hp'
      exact ⟨⟨m, hm⟩, Subtype.ext hmp⟩
    exact Nat.card_congr (MulEquiv.ofBijective fM ⟨hfM_inj, hfM_surj⟩).toEquiv
  have hGM₂_card : Nat.card (G ⧸ M₂) = Nat.card N₃ * 6 := by
    have hmN := N₃.card_mul_index
    rw [Subgroup.index_eq_card, hP_card_mul] at hmN
    have hmM := M₂.card_mul_index
    rw [Subgroup.index_eq_card, hM₂_card] at hmM
    have hpos : 0 < Nat.card P := Nat.card_pos
    nlinarith
  have hker_card : Nat.card πH.ker = Nat.card N₃ := by
    have hm := πH.ker.card_mul_index
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hπH_surj,
      Subgroup.card_top, hS3, hGM₂_card] at hm
    omega
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hN₃_3
  have hker_3 : IsPGroup 3 πH.ker := IsPGroup.of_card (n := a) (hker_card.trans ha)
  have hS3_sylow_card : (Nat.card (G ⧸ M₂)).factorization 3 = a + 1 := by
    rw [hGM₂_card, ha, show 3 ^ a * 6 = 3 ^ (a + 1) * 2 ^ 1 by ring,
      Nat.factorization_mul (pow_ne_zero _ (by decide)) (by decide), Finsupp.add_apply,
      Nat.Prime.factorization_pow (by decide : Nat.Prime 3), Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2 ^ 1), add_zero]
  let A₃ : Subgroup (Equiv.Perm (Fin 3)) := alternatingGroup (Fin 3)
  have hA₃_card : Nat.card A₃ = 3 := by
    have hm := A₃.index_mul_card
    rw [alternatingGroup.index_eq_two (α := Fin 3), hS3] at hm; omega
  let P₃H_sub : Subgroup (G ⧸ M₂) := A₃.comap πH
  have hP₃H_norm : P₃H_sub.Normal := inferInstance
  have hP₃H_card : Nat.card P₃H_sub = 3 ^ (a + 1) := by
    let fA : P₃H_sub →* A₃ := πH.subgroupComap A₃
    have hfA_surj : Function.Surjective fA := πH.subgroupComap_surjective A₃ hπH_surj
    have hker_le : πH.ker ≤ P₃H_sub := fun x hx ↦ by
      change πH x ∈ A₃; rw [MonoidHom.mem_ker.mp hx]; exact A₃.one_mem
    have hfA_ker : fA.ker = πH.ker.subgroupOf P₃H_sub := by
      ext x; rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]; rfl
    have hm := fA.ker.card_mul_index
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hfA_surj, Subgroup.card_top, hA₃_card,
      hfA_ker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hker_le).toEquiv, hker_card, ha,
      ← pow_succ] at hm
    exact hm.symm
  let P₃H : Sylow 3 (G ⧸ M₂) := Sylow.ofCard P₃H_sub (by rw [hP₃H_card, hS3_sylow_card])
  exact ⟨⟨P₃H, hP₃H_norm⟩, πH, hπH_surj, hker_3, fun g ↦ rfl⟩

/-- Subdirect fiber-product isomorphism from two surjective quotients with disjoint kernels
matching over a common quotient `H`. -/
theorem fiber_product_equiv {G Q R H : Type*} [Group G] [Group Q] [Group R] [Group H]
    (πQ : G →* Q) (πR : G →* R) (hπQ : Function.Surjective πQ) (hπR : Function.Surjective πR)
    (hinf : πQ.ker ⊓ πR.ker = ⊥)
    (fQ : Q →* H) (fR : R →* H)
    (hcompat : ∀ g : G, fQ (πQ g) = fR (πR g))
    (hker : (fQ.comp πQ).ker = πQ.ker ⊔ πR.ker) :
    Nonempty (G ≃* (fQ.comp (MonoidHom.fst Q R)).eqLocus (fR.comp (MonoidHom.snd Q R))) := by
  let L := (fQ.comp (MonoidHom.fst Q R)).eqLocus (fR.comp (MonoidHom.snd Q R))
  let ι : G →* L := (πQ.prod πR).codRestrict L fun g ↦ hcompat g
  have hι_inj : Function.Injective ι :=
    (MonoidHom.ker_eq_bot_iff ι).mp (eq_bot_iff.mpr fun g hg ↦ by
      have hp := Prod.ext_iff.mp (congrArg Subtype.val hg)
      have hg_inf : g ∈ πQ.ker ⊓ πR.ker := ⟨hp.1, hp.2⟩
      rwa [hinf] at hg_inf)
  have hι_surj : Function.Surjective ι := fun ⟨⟨q, r⟩, hqr⟩ ↦ by
    obtain ⟨g₁, rfl⟩ := hπQ q
    obtain ⟨g₂, rfl⟩ := hπR r
    have hdiff : g₁⁻¹ * g₂ ∈ (fQ.comp πQ).ker := by
      have hqr' : fQ (πQ g₁) = fR (πR g₂) := hqr
      rw [MonoidHom.mem_ker, map_mul, map_inv, MonoidHom.comp_apply, MonoidHom.comp_apply,
        hqr', hcompat g₂, inv_mul_cancel]
    have hdiff' : g₁⁻¹ * g₂ ∈ πQ.ker ⊔ πR.ker := hker ▸ hdiff
    have hdiff_mul : g₁⁻¹ * g₂ ∈ (πQ.ker : Set G) * (πR.ker : Set G) := by
      have hmem : g₁⁻¹ * g₂ ∈ ((πQ.ker ⊔ πR.ker : Subgroup G) : Set G) := hdiff'
      rwa [Subgroup.mul_normal πQ.ker πR.ker] at hmem
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp hdiff_mul
    refine ⟨g₁ * a, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change πQ (g₁ * a) = πQ g₁
      rw [map_mul, MonoidHom.mem_ker.mp ha, mul_one]
    · change πR (g₁ * a) = πR g₂
      have heq : g₁ * a = g₂ * b⁻¹ := by
        calc g₁ * a = g₁ * (a * b * b⁻¹) := by group
          _ = g₁ * ((g₁⁻¹ * g₂) * b⁻¹) := by rw [hab]
          _ = g₂ * b⁻¹ := by group
      rw [heq, map_mul, map_inv, MonoidHom.mem_ker.mp hb, inv_one, mul_one]
  exact ⟨MulEquiv.ofBijective ι ⟨hι_inj, hι_surj⟩⟩

/-- Splitting a finite Sylow-metacyclic `{2, 3}`-group with a normal Sylow `3`-subgroup as a
semidirect product `P₃ ⋊ P₂`. -/
theorem exists_normal_sylow_three_semidirect {H : Type} [Group H] [Finite H]
    [Group.HasMetacyclicSylowSubgroups H]
    (h23 : ∀ p : ℕ, p.Prime → p ∣ Nat.card H → p = 2 ∨ p = 3)
    (P₃ : Sylow 3 H) (hP₃_norm : P₃.toSubgroup.Normal) :
    ∃ (T₃ T₂ : Type) (_ : Group T₃) (_ : Finite T₃) (_ : Group.IsMetacyclic T₃)
      (_ : Group T₂) (_ : Finite T₂) (_ : Group.IsMetacyclic T₂)
      (φ : T₂ →* MulAut T₃), IsPGroup 3 T₃ ∧ IsPGroup 2 T₂ ∧ Nonempty (H ≃* T₃ ⋊[φ] T₂) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcop : Nat.Coprime (Nat.card P₃) P₃.toSubgroup.index := by
    have hfac := P₃.card_eq_multiplicity
    have hnd : ¬ 3 ∣ P₃.toSubgroup.index := P₃.not_dvd_index
    have hcop' : Nat.Coprime 3 P₃.toSubgroup.index :=
      (Nat.prime_three.coprime_iff_not_dvd).mpr hnd
    rw [hfac]; exact hcop'.pow_left _
  obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hK_2 : IsPGroup 2 K := isPGroup_of_prime_dvd_eq Nat.prime_two fun q hq hdvd ↦ by
    rcases h23 q hq (hdvd.trans K.card_subgroup_dvd_card) with rfl | rfl
    · rfl
    · exfalso
      have hdvd_idx : 3 ∣ P₃.toSubgroup.index := by
        rw [← hK.symm.index_eq_card] at hdvd; exact hdvd
      exact P₃.not_dvd_index hdvd_idx
  have _ : Group.IsMetacyclic P₃.toSubgroup :=
    (Group.hasMetacyclicSylowSubgroups_iff_of_isPGroup P₃.isPGroup).mp inferInstance
  have _ : Group.IsMetacyclic K :=
    (Group.hasMetacyclicSylowSubgroups_iff_of_isPGroup hK_2).mp inferInstance
  exact ⟨P₃.toSubgroup, K, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, _, P₃.isPGroup, hK_2,
    ⟨semidirectEquivOfNormalComplement hK⟩⟩

/-- Quotienting an order-`8` subgroup `P` by an order-`2` subgroup `Z ≤ P` yields order `4`. -/
theorem card_quotient_pCore_two_of_q8 {Q : Type*} [Group Q]
    (P Z : Subgroup Q) [Z.Normal] (hP_card : Nat.card P = 8) (hZ_card : Nat.card Z = 2)
    (hZ_le_P : Z ≤ P) :
    Nat.card (P.map (QuotientGroup.mk' Z)) = 4 := by
  let fPZ : P →* P.map (QuotientGroup.mk' Z) :=
    ((QuotientGroup.mk' Z).comp P.subtype).codRestrict _ fun p ↦ ⟨p.1, p.2, rfl⟩
  have hfPZ_surj : Function.Surjective fPZ := fun ⟨_, p, hp, rfl⟩ ↦ ⟨⟨p, hp⟩, rfl⟩
  have hfPZ_ker : fPZ.ker = Z.subgroupOf P := by
    ext x; rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
    exact QuotientGroup.eq_one_iff x.1
  have hm := fPZ.ker.card_mul_index
  rw [hfPZ_ker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ_le_P).toEquiv, hZ_card,
    Subgroup.index_eq_card] at hm
  have hq : Nat.card (P ⧸ fPZ.ker) = Nat.card (P.map (QuotientGroup.mk' Z)) :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective fPZ hfPZ_surj).toEquiv
  rw [← hfPZ_ker, hq, hP_card] at hm
  omega

/-- Any subgroup `H ≤ Q` mapping surjectively onto `A₄` (or `S₄`) under a quotient by `Z(P) ≅ C₂`
with `P ≅ Q₈` normal in `Q` equals `⊤`. -/
theorem pCore_two_frattini_cover_of_q8_gen {Q G : Type*} [Group Q] [Finite Q] [Group G]
    (P : Subgroup Q) (eP : P ≃* QuaternionGroup 2)
    (Z : Subgroup Q) [Z.Normal] (hZ_def : Z = (Subgroup.center P).map P.subtype)
    (hZ_card : Nat.card Z = 2) (hZ_le_P : Z ≤ P) (α : Q →* G)
    (hα_ker : α.ker = Z) (H : Subgroup Q) (hH : H.map α = ⊤) : H = ⊤ := by
  by_contra hH_ne
  have hZ_not_le : ¬ Z ≤ H := fun hZH ↦ hH_ne (eq_top_iff.mpr fun q _ ↦ by
    obtain ⟨h, hhH, hh_eq⟩ := Subgroup.mem_map.mp (hH ▸ Subgroup.mem_top (α q))
    have hdiff : q * h⁻¹ ∈ Z := by
      rw [← hα_ker, MonoidHom.mem_ker, map_mul, map_inv, hh_eq, mul_inv_cancel]
    rw [show q = (q * h⁻¹) * h by group]; exact mul_mem (hZH hdiff) hhH)
  have hinf_bot : H ⊓ Z = ⊥ := by
    have hdvd : Nat.card (H ⊓ Z : Subgroup Q) ∣ 2 :=
      hZ_card ▸ Subgroup.card_dvd_of_le (inf_le_right : H ⊓ Z ≤ Z)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact Subgroup.eq_bot_of_card_eq _ h1
    · exfalso
      have hle : Z ≤ H ⊓ Z :=
        (Subgroup.eq_of_le_of_card_ge (inf_le_right : H ⊓ Z ≤ Z) (by rw [h2, hZ_card])).ge
      exact hZ_not_le (hle.trans inf_le_left)
  have hP_card : Nat.card P = 8 := by
    rw [Nat.card_congr eP.toEquiv, QuaternionGroup.nat_card]
  have hPZ_card : Nat.card (P.map (QuotientGroup.mk' Z)) = 4 :=
    card_quotient_pCore_two_of_q8 P Z hP_card hZ_card hZ_le_P
  have hS₂H_card : Nat.card (P ⊓ H : Subgroup Q) = 4 := by
    let fP : (P ⊓ H : Subgroup Q) →* P.map (QuotientGroup.mk' Z) :=
      ((QuotientGroup.mk' Z).comp (P ⊓ H : Subgroup Q).subtype).codRestrict _
        fun ⟨x, hx⟩ ↦ ⟨x, hx.1, rfl⟩
    have hfP_inj : Function.Injective fP :=
      (MonoidHom.ker_eq_bot_iff fP).mp (eq_bot_iff.mpr fun ⟨x, hx⟩ hk ↦ by
        have hz : x ∈ Z := (QuotientGroup.eq_one_iff x).mp (congrArg Subtype.val hk)
        have hbot : x ∈ H ⊓ Z := ⟨hx.2, hz⟩
        rw [hinf_bot, Subgroup.mem_bot] at hbot; exact Subgroup.mem_bot.mpr (Subtype.ext hbot))
    have hfP_surj : Function.Surjective fP := fun ⟨_, ⟨p, hpP, rfl⟩⟩ ↦ by
      obtain ⟨h, hhH, hh_eq⟩ := Subgroup.mem_map.mp (hH ▸ Subgroup.mem_top (α p))
      have hp_h : h * p⁻¹ ∈ Z := by
        rw [← hα_ker, MonoidHom.mem_ker, map_mul, map_inv, hh_eq, mul_inv_cancel]
      have hhP : h ∈ P := by
        rw [show h = (h * p⁻¹) * p by group]; exact mul_mem (hZ_le_P hp_h) hpP
      exact ⟨⟨h, ⟨hhP, hhH⟩⟩, Subtype.ext (by
        have he : QuotientGroup.mk (s := Z) (h * p⁻¹) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hp_h
        change QuotientGroup.mk (s := Z) h = QuotientGroup.mk (s := Z) p
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one] at he
        exact he)⟩
    rw [Nat.card_congr (MulEquiv.ofBijective fP ⟨hfP_inj, hfP_surj⟩).toEquiv, hPZ_card]
  have hnot4 : ∀ x ∈ (P ⊓ H : Subgroup Q), x ^ 2 = 1 := fun x hx ↦ by
    have hsq_in_Z : eP ⟨x, hx.1⟩ ^ 2 ∈ Subgroup.center (QuaternionGroup 2) := by
      have hsq : eP ⟨x, hx.1⟩ ^ 2 = 1 ∨ eP ⟨x, hx.1⟩ ^ 2 = QuaternionGroup.a 2 := by
        rcases eP ⟨x, hx.1⟩ with i | i <;> fin_cases i <;> decide
      rcases hsq with h1 | h2
      · rw [h1]; exact one_mem _
      · rw [h2, QuaternionGroup.center_eq_zpowers_a (by decide)]; exact Subgroup.mem_zpowers _
    have hx2_Z : x ^ 2 ∈ Z := by
      have hmem : eP ⟨x ^ 2, P.pow_mem hx.1 2⟩ ∈ Subgroup.center (QuaternionGroup 2) := by
        have hpow : (⟨x ^ 2, P.pow_mem hx.1 2⟩ : P) = ⟨x, hx.1⟩ ^ 2 := Subtype.ext rfl
        rw [hpow, map_pow]; exact hsq_in_Z
      rw [hZ_def]
      refine ⟨⟨x ^ 2, P.pow_mem hx.1 2⟩, ?_, rfl⟩
      exact Subgroup.mem_center_iff.mpr fun y ↦ eP.injective (by
        rw [map_mul, map_mul]; exact Subgroup.mem_center_iff.mp hmem (eP y))
    have hx2_inf : x ^ 2 ∈ H ⊓ Z := ⟨H.pow_mem hx.2 2, hx2_Z⟩
    rw [hinf_bot, Subgroup.mem_bot] at hx2_inf; exact hx2_inf
  have hx_ne1 : ∃ x ∈ (P ⊓ H : Subgroup Q), x ≠ 1 := by
    by_contra! hall
    have hbot : (P ⊓ H : Subgroup Q) = ⊥ := (Subgroup.eq_bot_iff_forall _).mpr hall
    rw [hbot, Subgroup.card_bot] at hS₂H_card; omega
  obtain ⟨x, hxPH, hx_ne1⟩ := hx_ne1
  have hex_sq : eP ⟨x, hxPH.1⟩ ^ 2 = 1 := by
    rw [← map_pow, show (⟨x, hxPH.1⟩ : P) ^ 2 = 1 from Subtype.ext (hnot4 x hxPH), map_one]
  have hx_eq_a2 : eP ⟨x, hxPH.1⟩ = QuaternionGroup.a 2 := by
    have hcases : ∀ q : QuaternionGroup 2, q ^ 2 = 1 → q = 1 ∨ q = QuaternionGroup.a 2 := by
      decide
    exact (hcases (eP ⟨x, hxPH.1⟩) hex_sq).resolve_left fun h1 ↦
      hx_ne1 (congrArg Subtype.val (eP.injective (h1.trans (map_one eP).symm)))
  have hx_Z : x ∈ Z := by
    rw [hZ_def]
    refine ⟨⟨x, hxPH.1⟩, ?_, rfl⟩
    change (⟨x, hxPH.1⟩ : P) ∈ Subgroup.center P
    rw [Subgroup.mem_center_iff]; intro y
    apply eP.injective; rw [map_mul, map_mul, hx_eq_a2]
    have hmem : QuaternionGroup.a (2 : ℕ) ∈ Subgroup.center (QuaternionGroup 2) := by
      rw [QuaternionGroup.center_eq_zpowers_a (by decide)]; exact Subgroup.mem_zpowers _
    exact Subgroup.mem_center_iff.mp hmem (eP y)
  have hx_bot : x ∈ H ⊓ Z := ⟨hxPH.2, hx_Z⟩
  rw [hinf_bot, Subgroup.mem_bot] at hx_bot; exact hx_ne1 hx_bot

/-- In a finite group `Q` of order `48` with `P = O₂(Q)` of order `8` and order-`2` subgroup
`Z ≤ P`, `P / Z = O₂(Q / Z)`. -/
theorem pCore_two_quotient_center_eq {Q : Type*} [Group Q] [Finite Q]
    (P Z : Subgroup Q) [P.Normal] [Z.Normal]
    (hP_eq : P = Subgroup.pCore 2 Q) (hP_card : Nat.card P = 8) (hZ_card : Nat.card Z = 2)
    (hZ_le_P : Z ≤ P) (hQZ_card : Nat.card (Q ⧸ Z) = 24) :
    P.map (QuotientGroup.mk' Z) = Subgroup.pCore 2 (Q ⧸ Z) := by
  let PZ := P.map (QuotientGroup.mk' Z)
  have _ : PZ.Normal := Subgroup.Normal.map inferInstance (QuotientGroup.mk' Z)
    (QuotientGroup.mk'_surjective Z)
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hPZ_card : Nat.card PZ = 4 := card_quotient_pCore_two_of_q8 P Z hP_card hZ_card hZ_le_P
  have hPZ_le : PZ ≤ Subgroup.pCore 2 (Q ⧸ Z) :=
    Subgroup.le_pCore_iff_of_normal.mpr (IsPGroup.of_card (n := 2) (by rw [hPZ_card]; decide))
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (Subgroup.isPGroup_pCore 2 (Q ⧸ Z))
  have h4_dvd : 4 ∣ 2 ^ m := by
    rw [← hPZ_card, ← hm]; exact Subgroup.card_dvd_of_le hPZ_le
  have hdvd24 : 2 ^ m ∣ 24 :=
    hm ▸ (hQZ_card ▸ (Subgroup.pCore 2 (Q ⧸ Z)).card_subgroup_dvd_card)
  rcases m with _ | _ | _ | _ | m
  · exfalso; exact absurd h4_dvd (by decide)
  · exfalso; exact absurd h4_dvd (by decide)
  · have h_eq : PZ = Subgroup.pCore 2 (Q ⧸ Z) :=
      Subgroup.eq_of_le_of_card_ge hPZ_le (by rw [hm, hPZ_card]; norm_num)
    exact h_eq
  · exfalso
    let K₂ := (Subgroup.pCore 2 (Q ⧸ Z)).comap (QuotientGroup.mk' Z)
    have _ : K₂.Normal := inferInstance
    have hZ_le_K₂ : Z ≤ K₂ := fun z hz ↦ by
      change (z : Q ⧸ Z) ∈ Subgroup.pCore 2 (Q ⧸ Z)
      rw [(QuotientGroup.eq_one_iff z).mpr hz]; exact Subgroup.one_mem _
    have hK₂_card : Nat.card K₂ = 16 :=
      card_quotient_of_subgroup_and_pow_two K₂ Z hZ_le_K₂ hZ_card (by rw [hm]; decide) rfl
    have hK₂_le_P : K₂ ≤ P := hP_eq ▸ Subgroup.le_pCore_iff_of_normal.mpr
      (IsPGroup.of_card (n := 4) (by rw [hK₂_card]; decide))
    have hle := Subgroup.card_le_of_le hK₂_le_P
    rw [hK₂_card, hP_card] at hle; omega
  · exfalso
    have h16 : 16 ∣ 2 ^ (m + 4) := ⟨2 ^ m, by rw [pow_add]; ring⟩
    exact absurd (h16.trans hdvd24) (by decide)

end TauCeti.Algebra.SchacherSonnProof
