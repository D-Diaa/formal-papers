module

public import Mathlib.GroupTheory.Solvable
public import PaperLib.GroupTheory.Solvable.AndersonIhrig.BurnsideRoquette

import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

/-!
# Odd Core, Two-Core Centralizer Reduction, and Automorphism Rigidity

This module develops the radical subgroup and automorphism-group reductions needed for the
Anderson–Ihrig classification of finite solvable binary groups:
1. The *odd core* `oddCore G` ($O_{2'}(G)$), its normality and odd cardinality on finite groups,
   triviality of `oddCore (G ⧸ oddCore G)`, and preservation of `IsBinaryGroup` under odd-order
   normal quotients.
2. The *`2`-core* `twoCore G` ($O_2(G)$), the Fitting centralizer containment
   `C_H(twoCore H) ≤ twoCore H` when `oddCore H = ⊥` in finite solvable `H`, and the collapse
   `twoCore H = ⊤` whenever `MulAut (twoCore H)` is a `2`-group.
3. `2`-group automorphism rigidity for `Multiplicative (ZMod (2 ^ r))` (`r ≥ 0`) and
   `QuaternionGroup (2 ^ s)` (`s ≥ 2`), together with the exceptional isomorphism
   `MulAut (QuaternionGroup 2) ≃* Equiv.Perm (Fin 4)`.

## Main definitions

- `PaperLib.AndersonIhrig.oddCore`: largest normal odd-order subgroup $O_{2'}(G)$.
- `PaperLib.AndersonIhrig.twoCore`: largest normal `2`-subgroup $O_2(G)$.

## Main results

- `PaperLib.AndersonIhrig.normal_oddCore`, `PaperLib.AndersonIhrig.odd_natCard_oddCore`,
  `PaperLib.AndersonIhrig.le_oddCore_iff_of_normal`,
  `PaperLib.AndersonIhrig.oddCore_quotient_oddCore_eq_bot`,
  `PaperLib.AndersonIhrig.isBinaryGroup_quotient_of_odd_natCard`: odd-core and binary-quotient API.
- `PaperLib.AndersonIhrig.normal_twoCore`, `PaperLib.AndersonIhrig.isPGroup_two_twoCore`,
  `PaperLib.AndersonIhrig.le_twoCore_iff_of_normal`,
  `PaperLib.AndersonIhrig.centralizer_twoCore_le_of_oddCore_eq_bot`,
  `PaperLib.AndersonIhrig.eq_twoCore_of_isPGroup_two_mulAut`: Fitting `2`-core centralizer and
  automorphism rigidity reduction.
- `PaperLib.AndersonIhrig.isPGroup_two_mulAut_zmod_two_pow`,
  `PaperLib.AndersonIhrig.isPGroup_two_mulAut_quaternionGroup_two_pow`,
  `PaperLib.AndersonIhrig.nonempty_mulAut_quaternionGroup_two_mulEquiv_perm_fin_four`: automorphism
  groups of cyclic `2`-groups, higher generalized quaternion `2`-groups, and `Q₈`.

## References

- D. Gorenstein, *Finite Groups*, Harper & Row (1968), Chapter 6 (§6.1, §6.3).
- B. A. Anderson and E. C. Ihrig, *Every finite solvable group with a unique element of order two,
  except the quaternion group, has a symmetric sequencing*, J. Combin. Des. **1**(1) (1993), 3–14.
-/

public section

open scoped commutatorElement

namespace PaperLib.AndersonIhrig

section OddCoreAndTwoCore

private lemma card_subgroupOf_of_le {G : Type*} [Group G] {B L : Subgroup G} (hBL : B ≤ L) :
    Nat.card (B.subgroupOf L) = Nat.card B :=
  Nat.card_congr
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun b ↦ ⟨⟨b.1, hBL b.2⟩, b.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The odd core $O_{2'}(G)$: supremum of all normal subgroups of $G$ of odd finite cardinality. -/
def oddCore (G : Type*) [Group G] : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ Odd (Nat.card N)}

/-- The odd core `oddCore G` is a normal subgroup of `G`. -/
instance normal_oddCore (G : Type*) [Group G] : (oddCore G).Normal :=
  ⟨fun x hx g ↦ by
    have hle : oddCore G ≤ (oddCore G).comap (MulAut.conj g).toMonoidHom :=
      sSup_le fun N ⟨hN, hodd⟩ y hy ↦
        le_sSup (show N ∈ {K : Subgroup G | K.Normal ∧ Odd (Nat.card K)} from ⟨hN, hodd⟩)
          (hN.conj_mem y hy g)
    exact hle hx⟩

private lemma dvd_natCard_sup_of_normal {G : Type*} [Group G]
    (A B : Subgroup G) [B.Normal] :
    Nat.card ↥(A ⊔ B) ∣ Nat.card A * Nat.card B := by
  let B' : Subgroup ↥(A ⊔ B) := B.subgroupOf (A ⊔ B)
  have hB'_norm : B'.Normal := Subgroup.Normal.subgroupOf ‹_› (A ⊔ B)
  have hB'_card : Nat.card B' = Nat.card B := card_subgroupOf_of_le le_sup_right
  let φ : A →* ↥(A ⊔ B) ⧸ B' :=
    (QuotientGroup.mk' B').comp (Subgroup.inclusion le_sup_left)
  have hφ_surj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff]
    intro q _
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective B' q
    let L : Subgroup G := (φ.range.comap (QuotientGroup.mk' B')).map (A ⊔ B).subtype
    have hAL : A ≤ L := fun a ha ↦
      ⟨⟨a, (le_sup_left : A ≤ A ⊔ B) ha⟩, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
    have hBL : B ≤ L := fun b hb ↦
      ⟨⟨b, (le_sup_right : B ≤ A ⊔ B) hb⟩, by
        have h1 : (QuotientGroup.mk' B') ⟨b, (le_sup_right : B ≤ A ⊔ B) hb⟩ = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hb
        change (QuotientGroup.mk' B') ⟨b, (le_sup_right : B ≤ A ⊔ B) hb⟩ ∈ φ.range
        rw [h1]
        exact one_mem _, rfl⟩
    have huL : u.1 ∈ L := (sup_le hAL hBL) u.2
    obtain ⟨v, hv, huv⟩ := huL
    have heq : v = u := Subtype.ext huv
    exact heq ▸ hv
  have hdvdQ : Nat.card (↥(A ⊔ B) ⧸ B') ∣ Nat.card A := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    have hcardQ : Nat.card (A ⧸ φ.ker) = Nat.card (↥(A ⊔ B) ⧸ B') :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
    rw [hcardQ] at hmul
    exact ⟨Nat.card φ.ker, hmul⟩
  have hAB := Subgroup.card_eq_card_quotient_mul_card_subgroup B'
  rw [hAB, hB'_card]
  exact Nat.mul_dvd_mul_right hdvdQ (Nat.card B)

/-- For any finite group `G`, `oddCore G` has odd cardinality. -/
theorem odd_natCard_oddCore (G : Type*) [Group G] [Finite G] : Odd (Nat.card (oddCore G)) := by
  classical
  have : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let S : Finset (Subgroup G) := Finset.univ.filter fun N : Subgroup G ↦ N.Normal ∧ Odd (Nat.card N)
  have heq : oddCore G = S.sup id := by
    apply le_antisymm
    · exact sSup_le fun N hN ↦
        Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ N, hN⟩)
    · exact Finset.sup_le fun N hN ↦ le_sSup (Finset.mem_filter.mp hN).2
  rw [heq]
  suffices ∀ T : Finset (Subgroup G), T ⊆ S → (T.sup id).Normal ∧ Odd (Nat.card ↥(T.sup id)) from
    (this S Finset.Subset.rfl).2
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sup_empty]
    refine ⟨inferInstance, ?_⟩
    rw [Subgroup.card_bot]
    exact odd_one
  | @insert N T _ ih =>
    intro hsub
    obtain ⟨hTN, hTodd⟩ := ih (Finset.Subset.trans (Finset.subset_insert N T) hsub)
    obtain ⟨hNN, hNodd⟩ := (Finset.mem_filter.mp (hsub (Finset.mem_insert_self N T))).2
    rw [Finset.sup_insert, id_eq]
    refine ⟨@Subgroup.sup_normal _ _ _ _ hNN hTN, ?_⟩
    exact Odd.of_dvd_nat (hNodd.mul hTodd) (@dvd_natCard_sup_of_normal G _ N (T.sup id) hTN)

/-- A normal subgroup of a finite group lies in `oddCore G` iff its cardinality is odd. -/
theorem le_oddCore_iff_of_normal {G : Type*} [Group G] [Finite G] {N : Subgroup G}
    [hN : N.Normal] : N ≤ oddCore G ↔ Odd (Nat.card N) :=
  ⟨fun hle ↦ Odd.of_dvd_nat (odd_natCard_oddCore G) (Subgroup.card_dvd_of_le hle),
   fun hodd ↦ le_sSup ⟨hN, hodd⟩⟩

/-- Quotienting a finite group by `oddCore G` trivializes the odd core. -/
theorem oddCore_quotient_oddCore_eq_bot (G : Type*) [Group G] [Finite G] :
    oddCore (G ⧸ oddCore G) = ⊥ := by
  let N := oddCore G
  let K := oddCore (G ⧸ N)
  let L := K.comap (QuotientGroup.mk' N)
  have hL_norm : L.Normal := (normal_oddCore (G ⧸ N)).comap _
  have hNL : N ≤ L := fun n hn ↦ by
    have h1 : (QuotientGroup.mk' N) n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
    rw [Subgroup.mem_comap, h1]
    exact one_mem K
  let N' : Subgroup L := N.subgroupOf L
  have hN'_card : Nat.card N' = Nat.card N := card_subgroupOf_of_le hNL
  let ψ : L →* K :=
    { toFun := fun x ↦ ⟨QuotientGroup.mk' N x.1, x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ x.1 y.1) }
  have hψ_surj : Function.Surjective ψ := fun y ↦ by
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective N y.1
    exact ⟨⟨g, by rw [Subgroup.mem_comap, hg]; exact y.2⟩, Subtype.ext hg⟩
  have hψ_ker : ψ.ker = N' := by
    ext x
    simp only [MonoidHom.mem_ker, ψ, MonoidHom.coe_mk, OneHom.coe_mk, N',
      Subgroup.mem_subgroupOf]
    exact Subtype.ext_iff.trans (QuotientGroup.eq_one_iff x.1)
  have hL_card : Nat.card L = Nat.card K * Nat.card N := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
    have hQ : Nat.card (L ⧸ ψ.ker) = Nat.card K :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv
    rw [hQ, hψ_ker, hN'_card] at hmul
    exact hmul
  have hL_odd : Odd (Nat.card L) := by
    rw [hL_card]
    exact (odd_natCard_oddCore (G ⧸ N)).mul (odd_natCard_oddCore G)
  have hL_le : L ≤ N := @le_oddCore_iff_of_normal G _ _ L hL_norm |>.mpr hL_odd
  rw [eq_bot_iff]
  intro q hq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  exact (QuotientGroup.eq_one_iff g).mpr (hL_le hq)

/-- Quotienting a binary group by a normal odd-order subgroup preserves `IsBinaryGroup`. -/
theorem isBinaryGroup_quotient_of_odd_natCard {G : Type*} [Group G]
    (hbin : IsBinaryGroup G) (N : Subgroup G) [N.Normal] (hodd : Odd (Nat.card N)) :
    IsBinaryGroup (G ⧸ N) := by
  let z := binaryInvolution hbin
  let π := QuotientGroup.mk' N
  have hz_notN : z ∉ N := fun hzN ↦ by
    let zN : N := ⟨z, hzN⟩
    have hord2 : orderOf zN = 2 := by rw [← Subgroup.orderOf_coe, orderOf_binaryInvolution]
    have hdvd : 2 ∣ Nat.card N := hord2 ▸ orderOf_dvd_natCard zN
    obtain ⟨k, hk⟩ := hodd
    omega
  have hπz_ord : orderOf (π z) = 2 := by
    rw [orderOf_eq_two_iff_ne_one_and_sq_eq_one]
    refine ⟨fun h1 ↦ hz_notN ((QuotientGroup.eq_one_iff z).mp h1), ?_⟩
    rw [← map_pow, binaryInvolution_sq, map_one]
  refine ⟨π z, hπz_ord, fun y hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
  obtain ⟨ hy_ne1, hy_sq ⟩ := (orderOf_eq_two_iff_ne_one_and_sq_eq_one (π x)).mp hy
  have hx2N : x ^ 2 ∈ N := by
    have h1 : π (x ^ 2) = 1 := by rw [map_pow]; exact hy_sq
    exact (QuotientGroup.eq_one_iff (x ^ 2)).mp h1
  let u : N := ⟨x ^ 2, hx2N⟩
  have hu_odd : Odd (orderOf u) := Odd.of_dvd_nat hodd (orderOf_dvd_natCard u)
  let d := orderOf u
  have hxd_sq : (x ^ d) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    have hud : u ^ d = 1 := pow_orderOf_eq_one u
    exact congrArg Subtype.val hud
  have hπxd : π (x ^ d) = π x := by
    obtain ⟨r, hr⟩ := hu_odd
    dsimp only [d]
    rw [map_pow, hr, pow_add, pow_one, pow_mul, hy_sq, one_pow, one_mul]
  have hxd_ne1 : x ^ d ≠ 1 := fun h1 ↦ hy_ne1 (by rw [← hπxd, h1, map_one])
  have hxd_ord : orderOf (x ^ d) = 2 :=
    (orderOf_eq_two_iff_ne_one_and_sq_eq_one _).mpr ⟨hxd_ne1, hxd_sq⟩
  have hxd_eq : x ^ d = z := eq_binaryInvolution_of_orderOf_eq_two hbin hxd_ord
  rw [← hπxd, hxd_eq]

/-- The `2`-core $O_2(G)$: supremum of all normal `2`-subgroups of $G$. -/
def twoCore (G : Type*) [Group G] : Subgroup G :=
  sSup {P : Subgroup G | P.Normal ∧ IsPGroup 2 P}

/-- The `2`-core `twoCore G` is a normal subgroup of `G`. -/
instance normal_twoCore (G : Type*) [Group G] : (twoCore G).Normal :=
  ⟨fun x hx g ↦ by
    have hle : twoCore G ≤ (twoCore G).comap (MulAut.conj g).toMonoidHom :=
      sSup_le fun P ⟨hP, hP2⟩ y hy ↦
        le_sSup (show P ∈ {K : Subgroup G | K.Normal ∧ IsPGroup 2 K} from ⟨hP, hP2⟩)
          (hP.conj_mem y hy g)
    exact hle hx⟩

/-- For any finite group `G`, `twoCore G` is a `2`-group. -/
theorem isPGroup_two_twoCore (G : Type*) [Group G] [Finite G] : IsPGroup 2 (twoCore G) := by
  classical
  have : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let S : Finset (Subgroup G) :=
    Finset.univ.filter fun P : Subgroup G ↦ P.Normal ∧ IsPGroup 2 P
  have heq : twoCore G = S.sup id := by
    apply le_antisymm
    · exact sSup_le fun P hP ↦
        Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ P, hP⟩)
    · exact Finset.sup_le fun P hP ↦ le_sSup (Finset.mem_filter.mp hP).2
  rw [heq]
  suffices ∀ T : Finset (Subgroup G), T ⊆ S → (T.sup id).Normal ∧ IsPGroup 2 ↥(T.sup id) from
    (this S Finset.Subset.rfl).2
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sup_empty]
    refine ⟨inferInstance, IsPGroup.of_card (n := 0) ?_⟩
    simp only [Finset.sup_empty, Subgroup.card_bot, pow_zero]
  | @insert P T _ ih =>
    intro hsub
    obtain ⟨hTN, hT2⟩ := ih (Finset.Subset.trans (Finset.subset_insert P T) hsub)
    obtain ⟨hPN, hP2⟩ := (Finset.mem_filter.mp (hsub (Finset.mem_insert_self P T))).2
    rw [Finset.sup_insert, id_eq]
    refine ⟨@Subgroup.sup_normal _ _ _ _ hPN hTN, ?_⟩
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hP2
    obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hT2
    have hdvd := @dvd_natCard_sup_of_normal G _ P (T.sup id) hTN
    rw [ha, hb, ← pow_add] at hdvd
    obtain ⟨c, _, hc⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    exact IsPGroup.of_card hc

/-- A normal subgroup of a finite group lies in `twoCore G` iff it is a `2`-group. -/
theorem le_twoCore_iff_of_normal {G : Type*} [Group G] [Finite G] {P : Subgroup G}
    [hP : P.Normal] : P ≤ twoCore G ↔ IsPGroup 2 P :=
  ⟨fun hle ↦ by
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (isPGroup_two_twoCore G)
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hm ▸ Subgroup.card_dvd_of_le hle)
    exact IsPGroup.of_card hk,
   fun hP2 ↦ le_sSup ⟨hP, hP2⟩⟩

private lemma map_derivedSeries_aut {Q : Type*} [Group Q] (β : MulAut Q) :
    ∀ d : ℕ, (Subgroup.derivedSeries Q d).map β.toMonoidHom = Subgroup.derivedSeries Q d
  | 0 => by
    rw [Subgroup.derivedSeries_zero, Subgroup.map_top_of_surjective _ β.surjective]
  | d + 1 => by
    rw [Subgroup.derivedSeries_succ, Subgroup.map_commutator, map_derivedSeries_aut β d]

/-- When `oddCore H = ⊥` in a finite solvable group `H`, `C_H(twoCore H) ≤ twoCore H`. -/
theorem centralizer_twoCore_le_of_oddCore_eq_bot {H : Type*} [Group H] [Finite H]
    [Group.IsSolvable H] (hodd0 : oddCore H = ⊥) :
    Subgroup.centralizer (twoCore H : Set H) ≤ twoCore H := by
  by_contra hnot_le
  let P₀ := twoCore H
  let C : Subgroup H := Subgroup.centralizer (P₀ : Set H)
  have hC_norm : C.Normal :=
    ⟨fun c hc g ↦ Subgroup.mem_centralizer_iff.mpr fun p hp ↦ by
      have hp' : g⁻¹ * p * g ∈ P₀ := by
        simpa [mul_assoc] using (normal_twoCore H).conj_mem p hp g⁻¹
      have hc' : g⁻¹ * p * g * c = c * (g⁻¹ * p * g) :=
        Subgroup.mem_centralizer_iff.mp hc _ hp'
      calc p * (g * c * g⁻¹) = g * (g⁻¹ * p * g * c) * g⁻¹ := by group
        _ = g * (c * (g⁻¹ * p * g)) * g⁻¹ := by rw [hc']
        _ = (g * c * g⁻¹) * p := by group⟩
  let M₀ : Subgroup C := P₀.subgroupOf C
  have hM₀_cent : M₀ ≤ Subgroup.center C := fun z hz ↦
    Subgroup.mem_center_iff.mpr fun c ↦
      Subtype.ext (Subgroup.mem_centralizer_iff.mp c.2 z.1 hz).symm
  have hM₀_norm : M₀.Normal := Subgroup.normal_of_le_center hM₀_cent
  have hM₀_ne_top : M₀ ≠ ⊤ := fun htop ↦ hnot_le fun c hc ↦ by
    have hmem : (⟨c, hc⟩ : C) ∈ M₀ := htop ▸ Subgroup.mem_top (⟨c, hc⟩ : C)
    exact hmem
  let Q := C ⧸ M₀
  have : Nontrivial Q := QuotientGroup.nontrivial_iff.mpr hM₀_ne_top
  have hQ_solv : Group.IsSolvable Q :=
    Group.isSolvable_of_surjective (QuotientGroup.mk'_surjective M₀)
  obtain ⟨n₀, hn₀⟩ := hQ_solv.solvable
  have hex_d : ∃ d : ℕ, Subgroup.derivedSeries Q d ≠ ⊥ ∧ Subgroup.derivedSeries Q (d + 1) = ⊥ := by
    have h0 : Subgroup.derivedSeries Q 0 ≠ ⊥ := by
      rw [Subgroup.derivedSeries_zero]; exact top_ne_bot
    let Ppred : ℕ → Prop := fun k ↦ Subgroup.derivedSeries Q k = ⊥
    classical
    let m := Nat.find (⟨n₀, hn₀⟩ : ∃ k, Ppred k)
    have hm_spec : Subgroup.derivedSeries Q m = ⊥ := Nat.find_spec (⟨n₀, hn₀⟩ : ∃ k, Ppred k)
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ h0 (hm0 ▸ hm_spec)
    refine ⟨m - 1, Nat.find_min (⟨n₀, hn₀⟩ : ∃ k, Ppred k) (by omega), ?_⟩
    rwa [Nat.sub_add_cancel hm_pos]
  obtain ⟨d, hd_ne, hd_succ⟩ := hex_d
  let A : Subgroup Q := Subgroup.derivedSeries Q d
  have hA_comm : ∀ x y : Q, x ∈ A → y ∈ A → x * y = y * x := fun x y hx hy ↦ by
    have hcomm_mem : ⁅x, y⁆ ∈ Subgroup.derivedSeries Q (d + 1) := by
      rw [Subgroup.derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator hx hy
    rw [hd_succ, Subgroup.mem_bot] at hcomm_mem
    exact commutatorElement_eq_one_iff_mul_comm.mp hcomm_mem
  have hA_nt : 1 < Nat.card A := by
    have : Nontrivial A := (Subgroup.nontrivial_iff_ne_bot A).mpr hd_ne
    exact Finite.one_lt_card
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card A ≠ 1)
  have : Fact p.Prime := ⟨hp_prime⟩
  let B : Subgroup Q :=
    { carrier := {q : Q | q ∈ A ∧ q ^ p = 1}
      one_mem' := ⟨one_mem A, one_pow p⟩
      mul_mem' := fun {x y} hx hy ↦ ⟨A.mul_mem hx.1 hy.1, by
        have hc : Commute x y := hA_comm x y hx.1 hy.1
        rw [hc.mul_pow, hx.2, hy.2, mul_one]⟩
      inv_mem' := fun {x} hx ↦ ⟨A.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ }
  obtain ⟨a₀, ha₀_ord⟩ := exists_prime_orderOf_dvd_card' p hp_dvd
  have ha₀_B : a₀.1 ∈ B := by
    refine ⟨a₀.2, ?_⟩
    have ho : orderOf a₀.1 = p := by rw [Subgroup.orderOf_coe, ha₀_ord]
    rw [← ho, pow_orderOf_eq_one]
  have hB_ne_bot : B ≠ ⊥ := fun hbot ↦ by
    have h1 : a₀.1 = 1 := Subgroup.mem_bot.mp (hbot ▸ ha₀_B)
    have ho : orderOf a₀.1 = p := by rw [Subgroup.orderOf_coe, ha₀_ord]
    rw [h1, orderOf_one] at ho
    exact hp_prime.ne_one ho.symm
  have hB_p : IsPGroup p B := fun b ↦
    ⟨1, Subtype.ext (by rw [Subgroup.coe_pow, pow_one]; exact b.2.2)⟩
  let πC := QuotientGroup.mk' M₀
  let K : Subgroup H := (B.comap πC).map C.subtype
  have hK_norm : K.Normal := by
    refine ⟨fun k hk g ↦ ?_⟩
    obtain ⟨c, hcB, rfl⟩ := hk
    let αC : MulAut C := MulAut.conjNormal g
    have hαM₀ : M₀.map αC.toMonoidHom = M₀ := by
      apply le_antisymm
      · rintro _ ⟨z, hz, rfl⟩
        exact (normal_twoCore H).conj_mem z.1 hz g
      · intro z hz
        refine ⟨αC.symm z, (normal_twoCore H).conj_mem z.1 hz g⁻¹, ?_⟩
        exact αC.apply_symm_apply z
    let βQ : MulAut Q := QuotientGroup.congr M₀ M₀ αC hαM₀
    have hβ_mk : ∀ u : C, βQ (πC u) = πC (αC u) := fun _ ↦ rfl
    have hβ_B : βQ (πC c) ∈ B := by
      have hmemA : βQ (πC c) ∈ A := by
        dsimp only [A]
        rw [← map_derivedSeries_aut βQ d]
        exact ⟨πC c, hcB.1, rfl⟩
      exact ⟨hmemA, by rw [← map_pow, hcB.2, map_one]⟩
    refine ⟨αC c, ?_, rfl⟩
    change πC (αC c) ∈ B
    rwa [← hβ_mk]
  have hM₀_2 : IsPGroup 2 M₀ := by
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (isPGroup_two_twoCore H)
    have hsub : M₀.map C.subtype ≤ P₀ := by rintro _ ⟨z, hz, rfl⟩; exact hz
    have hcard_eq : Nat.card M₀ = Nat.card ↥(M₀.map C.subtype) :=
      Nat.card_congr (Subgroup.equivMapOfInjective M₀ C.subtype Subtype.val_injective).toEquiv
    obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (hm ▸ Subgroup.card_dvd_of_le hsub)
    exact IsPGroup.of_card (hcard_eq.trans hr)
  let K' : Subgroup C := B.comap πC
  have hM₀K' : M₀ ≤ K' := fun z hz ↦ by
    have h1 : πC z = 1 := (QuotientGroup.eq_one_iff z).mpr hz
    change πC z ∈ B
    rw [h1]
    exact one_mem B
  have hK'_card : Nat.card K' = Nat.card B * Nat.card M₀ := by
    let ψ : K' →* B :=
      { toFun := fun x ↦ ⟨πC x.1, x.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y ↦ Subtype.ext (map_mul _ x.1 y.1) }
    have hψ_surj : Function.Surjective ψ := fun b ↦ by
      obtain ⟨c, hc⟩ := QuotientGroup.mk'_surjective M₀ b.1
      exact ⟨⟨c, by change πC c ∈ B; rw [hc]; exact b.2⟩, Subtype.ext hc⟩
    have hψ_ker : Nat.card ψ.ker = Nat.card M₀ := by
      have hker_eq : ψ.ker = M₀.subgroupOf K' := by
        ext x
        simp only [MonoidHom.mem_ker, ψ, MonoidHom.coe_mk, OneHom.coe_mk,
          Subgroup.mem_subgroupOf]
        exact Subtype.ext_iff.trans (QuotientGroup.eq_one_iff x.1)
      rw [hker_eq, card_subgroupOf_of_le hM₀K']
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
    have hQ : Nat.card (K' ⧸ ψ.ker) = Nat.card B :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv
    rwa [hQ, hψ_ker] at hmul
  have hK_card : Nat.card K = Nat.card B * Nat.card M₀ := by
    have heq : Nat.card K = Nat.card K' := (Nat.card_congr
      (Subgroup.equivMapOfInjective K' C.subtype Subtype.val_injective).toEquiv).symm
    exact heq.trans hK'_card
  have hK_not_le : ¬ (K ≤ P₀) := fun hle ↦ by
    obtain ⟨c₀, hc₀⟩ := QuotientGroup.mk'_surjective M₀ a₀.1
    have hc₀_K : c₀.1 ∈ K := ⟨c₀, by change πC c₀ ∈ B; rw [hc₀]; exact ha₀_B, rfl⟩
    have hc₀_M₀ : c₀ ∈ M₀ := hle hc₀_K
    have h1 : a₀.1 = 1 := hc₀ ▸ (QuotientGroup.eq_one_iff c₀).mpr hc₀_M₀
    have ho : orderOf a₀.1 = p := by rw [Subgroup.orderOf_coe, ha₀_ord]
    rw [h1, orderOf_one] at ho
    exact hp_prime.ne_one ho.symm
  obtain ⟨e, he⟩ := IsPGroup.iff_card.mp hB_p
  obtain ⟨f, hf⟩ := IsPGroup.iff_card.mp hM₀_2
  by_cases hp2 : p = 2
  · subst hp2
    have hK2 : IsPGroup 2 K := IsPGroup.of_card (n := e + f) (by rw [hK_card, he, hf, pow_add])
    exact hK_not_le (@le_twoCore_iff_of_normal H _ _ K hK_norm |>.mpr hK2)
  · have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
    have hK'_comm : ∀ x y : C, x ∈ K' → y ∈ K' → x * y = y * x := fun x y hx hy ↦ by
      have hxyB : ⁅πC x, πC y⁆ = 1 :=
        commutatorElement_eq_one_iff_mul_comm.mpr (hA_comm _ _ hx.1 hy.1)
      let z : C := ⁅x, y⁆
      have hzM₀ : z ∈ M₀ := by
        have h1 : πC z = 1 := by dsimp [z]; rw [map_commutatorElement]; exact hxyB
        exact (QuotientGroup.eq_one_iff z).mp h1
      have hz_cent : ∀ u : C, z * u = u * z := fun u ↦
        (Subgroup.mem_center_iff.mp (hM₀_cent hzM₀) u).symm
      have hconj_n : ∀ m : ℕ, x ^ m * y * (x ^ m)⁻¹ = z ^ m * y := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have hxy1 : x * y * x⁻¹ = z * y := by
            dsimp [z]; rw [commutatorElement_def]; group
          calc x ^ (m + 1) * y * (x ^ (m + 1))⁻¹
              = x * (x ^ m * y * (x ^ m)⁻¹) * x⁻¹ := by simp [pow_succ', mul_assoc]
            _ = x * (z ^ m * y) * x⁻¹ := by rw [ih]
            _ = x * z ^ m * x⁻¹ * (x * y * x⁻¹) := by group
            _ = z ^ m * (z * y) := by
              have hzm : x * z ^ m * x⁻¹ = z ^ m := by
                have hc : Commute x z := (hz_cent x).symm
                rw [(hc.pow_right m).eq, mul_inv_cancel_right]
              rw [hzm, hxy1]
            _ = z ^ (m + 1) * y := by rw [← mul_assoc, ← pow_succ]
      have hxpM₀ : x ^ p ∈ M₀ := by
        have h1 : πC (x ^ p) = 1 := by rw [map_pow]; exact hx.2
        exact (QuotientGroup.eq_one_iff (x ^ p)).mp h1
      have hxp_y : x ^ p * y * (x ^ p)⁻¹ = y := by
        have hc := (Subgroup.mem_center_iff.mp (hM₀_cent hxpM₀) y).symm
        rw [hc, mul_inv_cancel_right]
      have hzp : z ^ p = 1 := by
        have h := (hconj_n p).symm.trans hxp_y
        exact mul_right_cancel (h.trans (one_mul y).symm)
      have hz2f : z ^ (2 ^ f) = 1 := by
        let zM : M₀ := ⟨z, hzM₀⟩
        have hdvd : orderOf z ∣ 2 ^ f := by
          rw [Subgroup.orderOf_coe zM, ← hf]
          exact orderOf_dvd_natCard zM
        exact orderOf_dvd_iff_pow_eq_one.mp hdvd
      have hcop : Nat.Coprime p (2 ^ f) := (Nat.coprime_two_right.mpr hp_odd).pow_right f
      have hdvd1 : orderOf z ∣ 1 :=
        Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hzp) (orderOf_dvd_of_pow_eq_one hz2f) |>.trans
          (by rw [hcop.gcd_eq_one])
      have hz1 : z = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hdvd1)
      exact commutatorElement_eq_one_iff_mul_comm.mp hz1
    have hK_comm : ∀ x y : H, x ∈ K → y ∈ K → x * y = y * x := by
      rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact congrArg Subtype.val (hK'_comm x y hx hy)
    let S : Subgroup H :=
      { carrier := {x : H | x ∈ K ∧ x ^ p = 1}
        one_mem' := ⟨one_mem K, one_pow p⟩
        mul_mem' := fun {x y} hx hy ↦ ⟨K.mul_mem hx.1 hy.1, by
          have hc : Commute x y := hK_comm x y hx.1 hy.1
          rw [hc.mul_pow, hx.2, hy.2, mul_one]⟩
        inv_mem' := fun {x} hx ↦ ⟨K.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ }
    have hS_norm : S.Normal :=
      ⟨fun x hx g ↦ ⟨hK_norm.conj_mem x hx.1 g, by
        have hmap := map_pow (MulAut.conj g) x p
        simp only [MulAut.conj_apply] at hmap
        rw [← hmap, hx.2, mul_one, mul_inv_cancel]⟩⟩
    have hp_dvd_K : p ∣ Nat.card K := by
      have he_pos : 1 ≤ e := by
        rcases eq_or_ne e 0 with rfl | h0
        · exfalso
          have hle1 : Nat.card B ≤ 1 := by rw [he, pow_zero]
          have : Subsingleton B := Finite.card_le_one_iff_subsingleton.mp hle1
          exact hB_ne_bot (eq_bot_iff.mpr fun b hb ↦ Subsingleton.elim (⟨b, hb⟩ : B) 1 |>
            congrArg Subtype.val |> Subgroup.mem_bot.mpr)
        · omega
      rw [hK_card, he, show e = 1 + (e - 1) by omega, pow_add, pow_one, mul_assoc]
      exact dvd_mul_right p _
    obtain ⟨s₀, hs₀_ord⟩ := exists_prime_orderOf_dvd_card' p hp_dvd_K
    have hs₀_S : s₀.1 ∈ S := ⟨s₀.2, by
      have ho : orderOf s₀.1 = p := by rw [Subgroup.orderOf_coe, hs₀_ord]
      rw [← ho, pow_orderOf_eq_one]⟩
    have hS_p : IsPGroup p S := fun s ↦
      ⟨1, Subtype.ext (by rw [Subgroup.coe_pow, pow_one]; exact s.2.2)⟩
    obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp hS_p
    have hS_odd : Odd (Nat.card S) := hr ▸ hp_odd.pow
    have hS_le : S ≤ oddCore H := @le_oddCore_iff_of_normal H _ _ S hS_norm |>.mpr hS_odd
    rw [hodd0] at hS_le
    have hs₀_1 : s₀.1 = 1 := Subgroup.mem_bot.mp (hS_le hs₀_S)
    have ho : orderOf s₀.1 = p := by rw [Subgroup.orderOf_coe, hs₀_ord]
    rw [hs₀_1, orderOf_one] at ho
    exact hp_prime.ne_one ho.symm

/-- In a finite solvable group `H` with `oddCore H = ⊥`, if `MulAut (twoCore H)` is a `2`-group,
then `twoCore H = ⊤`. -/
theorem eq_twoCore_of_isPGroup_two_mulAut {H : Type*} [Group H] [Finite H] [Group.IsSolvable H]
    (hodd0 : oddCore H = ⊥) (haut : IsPGroup 2 (MulAut (twoCore H))) :
    twoCore H = ⊤ := by
  let P₀ := twoCore H
  let Φ : H →* MulAut P₀ := MulAut.conjNormal
  have hker_le : Φ.ker ≤ P₀ := by
    refine le_trans (fun g hg ↦ Subgroup.mem_centralizer_iff.mpr fun p hp ↦ ?_)
      (centralizer_twoCore_le_of_oddCore_eq_bot hodd0)
    have h1 : Φ g ⟨p, hp⟩ = ⟨p, hp⟩ := by rw [MonoidHom.mem_ker.mp hg]; rfl
    have h2 : g * p * g⁻¹ = p := congrArg Subtype.val h1
    exact (mul_inv_eq_iff_eq_mul.mp h2).symm
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (isPGroup_two_twoCore H)
  obtain ⟨k₁, _, hk₁⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (ha ▸ Subgroup.card_dvd_of_le hker_le)
  have : Finite (MulAut P₀) := by infer_instance
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp haut
  have hdvd_range : Nat.card (H ⧸ Φ.ker) ∣ 2 ^ b := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange Φ).toEquiv]
    exact hb ▸ Subgroup.card_subgroup_dvd_card Φ.range
  obtain ⟨k₂, _, hk₂⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_range
  have hH_card : Nat.card H = 2 ^ (k₂ + k₁) := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup Φ.ker, hk₂, hk₁, pow_add]
  have htop2 : IsPGroup 2 (⊤ : Subgroup H) :=
    IsPGroup.of_card (by rw [Subgroup.card_top, hH_card])
  exact top_unique (le_twoCore_iff_of_normal.mpr htop2)

/-- For every `r : ℕ`, `MulAut (Multiplicative (ZMod (2 ^ r)))` is a `2`-group. -/
theorem isPGroup_two_mulAut_zmod_two_pow (r : ℕ) :
    IsPGroup 2 (MulAut (Multiplicative (ZMod (2 ^ r)))) := by
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r two_ne_zero⟩
  rcases r with _ | r
  · change IsPGroup 2 (MulAut (Multiplicative (ZMod 1)))
    have : Unique (MulAut (Multiplicative (ZMod 1))) :=
      ⟨⟨1⟩, fun α ↦ MulEquiv.ext fun x ↦ Subsingleton.elim _ _⟩
    exact IsPGroup.of_card (n := 0) (by rw [pow_zero, Nat.card_unique])
  · have hhom_apply : ∀ (f : Multiplicative (ZMod (2 ^ (r + 1))) →*
        Multiplicative (ZMod (2 ^ (r + 1)))) (x : ZMod (2 ^ (r + 1))),
        Multiplicative.toAdd (f (Multiplicative.ofAdd x)) =
          x * Multiplicative.toAdd (f (Multiplicative.ofAdd 1)) := fun f x ↦ by
      have hnat : ∀ k : ℕ,
          Multiplicative.toAdd (f (Multiplicative.ofAdd (k : ZMod (2 ^ (r + 1))))) =
            (k : ZMod (2 ^ (r + 1))) * Multiplicative.toAdd (f (Multiplicative.ofAdd 1)) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.cast_add, Nat.cast_one, ofAdd_add, map_mul, toAdd_mul, ih, add_mul, one_mul]
      have hx := hnat x.val
      rwa [ZMod.natCast_zmod_val] at hx
    let ψ : MulAut (Multiplicative (ZMod (2 ^ (r + 1)))) → (ZMod (2 ^ (r + 1)))ˣ := fun α ↦
      { val := Multiplicative.toAdd (α (Multiplicative.ofAdd 1))
        inv := Multiplicative.toAdd (α.symm (Multiplicative.ofAdd 1))
        val_inv := by
          have h := hhom_apply α.symm.toMonoidHom
            (Multiplicative.toAdd (α (Multiplicative.ofAdd 1)))
          change Multiplicative.toAdd (α.symm (Multiplicative.ofAdd
            (Multiplicative.toAdd (α (Multiplicative.ofAdd 1))))) = _ at h
          rw [ofAdd_toAdd, α.symm_apply_apply, toAdd_ofAdd] at h
          exact h.symm
        inv_val := by
          have h := hhom_apply α.toMonoidHom
            (Multiplicative.toAdd (α.symm (Multiplicative.ofAdd 1)))
          change Multiplicative.toAdd (α (Multiplicative.ofAdd
            (Multiplicative.toAdd (α.symm (Multiplicative.ofAdd 1))))) = _ at h
          rw [ofAdd_toAdd, α.apply_symm_apply, toAdd_ofAdd] at h
          exact h.symm }
    let hψ_hom : MulAut (Multiplicative (ZMod (2 ^ (r + 1)))) →* (ZMod (2 ^ (r + 1)))ˣ :=
      { toFun := ψ
        map_one' := Units.ext (by simp [ψ])
        map_mul' := fun α₁ α₂ ↦ Units.ext (by
          change Multiplicative.toAdd (α₁ (α₂ (Multiplicative.ofAdd 1))) =
            Multiplicative.toAdd (α₁ (Multiplicative.ofAdd 1)) *
              Multiplicative.toAdd (α₂ (Multiplicative.ofAdd 1))
          have h := hhom_apply α₁.toMonoidHom
            (Multiplicative.toAdd (α₂ (Multiplicative.ofAdd 1)))
          change Multiplicative.toAdd (α₁ (Multiplicative.ofAdd
            (Multiplicative.toAdd (α₂ (Multiplicative.ofAdd 1))))) = _ at h
          rw [ofAdd_toAdd] at h
          exact h.trans (mul_comm _ _)) }
    have hψ_inj : Function.Injective hψ_hom := by
      intro α₁ α₂ heq
      refine MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective ?_
      have h1 := hhom_apply α₁.toMonoidHom (Multiplicative.toAdd x)
      have h2 := hhom_apply α₂.toMonoidHom (Multiplicative.toAdd x)
      change Multiplicative.toAdd (α₁ (Multiplicative.ofAdd (Multiplicative.toAdd x))) = _ at h1
      change Multiplicative.toAdd (α₂ (Multiplicative.ofAdd (Multiplicative.toAdd x))) = _ at h2
      rw [ofAdd_toAdd] at h1 h2
      have hval : Multiplicative.toAdd (α₁.toMonoidHom (Multiplicative.ofAdd 1)) =
          Multiplicative.toAdd (α₂.toMonoidHom (Multiplicative.ofAdd 1)) :=
        congrArg Units.val heq
      rw [hval] at h1
      exact h1.trans h2.symm
    have hu_card : Nat.card (ZMod (2 ^ (r + 1)))ˣ = 2 ^ r := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime_pow Nat.prime_two (by omega)]
      simp
    have hdvd : Nat.card (MulAut (Multiplicative (ZMod (2 ^ (r + 1))))) ∣ 2 ^ r := by
      rw [← hu_card]
      exact Subgroup.card_dvd_of_injective hψ_hom hψ_inj
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    exact IsPGroup.of_card hk

/-- For every `s ≥ 2`, `MulAut (QuaternionGroup (2 ^ s))` has cardinality `2 ^ (2 * s + 1)` and is
therefore a `2`-group. -/
theorem isPGroup_two_mulAut_quaternionGroup_two_pow {s : ℕ} (hs : 2 ≤ s) :
    IsPGroup 2 (MulAut (QuaternionGroup (2 ^ s))) := by
  let n := 2 ^ s
  have hn_pos : 0 < n := by positivity
  have : NeZero n := ⟨by omega⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  have h2n_ge8 : 8 ≤ 2 * n := by
    dsimp [n]
    calc 8 = 2 * 2 ^ 2 := by decide
      _ ≤ 2 * 2 ^ s := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hs)
  have ha1_ord : orderOf (QuaternionGroup.a (1 : ZMod (2 * n))) = 2 * n := by
    simp
  have ha1_pow : ∀ k : ℕ, (QuaternionGroup.a (1 : ZMod (2 * n))) ^ k =
      QuaternionGroup.a (k : ZMod (2 * n)) := by
    intro k; induction k with
    | zero => rw [pow_zero, QuaternionGroup.one_def, Nat.cast_zero]
    | succ k ih => rw [pow_succ, ih, QuaternionGroup.a_mul_a, Nat.cast_add, Nat.cast_one]
  have hgen_std : Subgroup.closure ({QuaternionGroup.a 1, QuaternionGroup.xa 0} :
      Set (QuaternionGroup n)) = ⊤ := by
    rw [eq_top_iff]
    rintro (i | i) _
    · have hi : QuaternionGroup.a i = (QuaternionGroup.a 1) ^ i.val := by
        rw [ha1_pow, ZMod.natCast_zmod_val]
      rw [hi]
      exact pow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) i.val
    · have hxi : QuaternionGroup.xa i = QuaternionGroup.xa 0 * QuaternionGroup.a i := by
        rw [QuaternionGroup.xa_mul_a, zero_add]
      have hai : QuaternionGroup.a i ∈ Subgroup.closure
          ({QuaternionGroup.a 1, QuaternionGroup.xa 0} : Set (QuaternionGroup n)) := by
        rw [← ZMod.natCast_zmod_val i, ← ha1_pow]
        exact pow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) i.val
      rw [hxi]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_insert_of_mem _ (by simp))) hai
  let ofUV : (ZMod (2 * n))ˣ × ZMod (2 * n) → MulAut (QuaternionGroup n) := fun ⟨u, v⟩ ↦ by
    let c := QuaternionGroup.a (u : ZMod (2 * n))
    let x := QuaternionGroup.xa v
    have hc_pow : ∀ k : ℕ, c ^ k = QuaternionGroup.a ((k : ZMod (2 * n)) * (u : ZMod (2 * n))) := by
      intro k; induction k with
      | zero => rw [pow_zero, QuaternionGroup.one_def, Nat.cast_zero, zero_mul]
      | succ k ih =>
        rw [pow_succ, ih, QuaternionGroup.a_mul_a, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have hc_gen : QuaternionGroup.a 1 ∈ Subgroup.zpowers c := by
      let w : ZMod (2 * n) := ↑u⁻¹
      refine Subgroup.mem_zpowers_iff.mpr ⟨w.val, ?_⟩
      rw [zpow_natCast, hc_pow, ZMod.natCast_zmod_val]
      dsimp only [w]
      rw [Units.inv_mul]
    have hc_ord : orderOf c = 2 * n := by
      apply Nat.dvd_antisymm
      · exact orderOf_dvd_of_pow_eq_one (by rw [hc_pow, ZMod.natCast_self, zero_mul]; rfl)
      · rw [← ha1_ord, ← Nat.card_zpowers, ← Nat.card_zpowers]
        exact Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hc_gen)
    have hu_odd : Odd (u : ZMod (2 * n)).val := by
      have hcop : Nat.Coprime (u : ZMod (2 * n)).val (2 * n) :=
        (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
      have hcop2 : Nat.Coprime (u : ZMod (2 * n)).val 2 :=
        hcop.coprime_dvd_right (dvd_mul_right 2 n)
      exact Nat.odd_iff.mpr (by
        have := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mp hcop2.symm
        omega)
    have hx_sq : x ^ 2 = c ^ n := by
      rw [sq, QuaternionGroup.xa_mul_xa, add_sub_cancel_right, hc_pow]
      congr 1
      obtain ⟨r, hr⟩ := hu_odd
      rw [← ZMod.natCast_zmod_val (u : ZMod (2 * n)), hr]
      push_cast
      have h2n0 : ((2 * n : ℕ) : ZMod (2 * n)) = 0 := ZMod.natCast_self (2 * n)
      calc (n : ZMod (2 * n))
          = (n : ZMod (2 * n)) + ((2 * n : ℕ) : ZMod (2 * n)) * (r : ZMod (2 * n)) := by
            rw [h2n0, zero_mul, add_zero]
        _ = (n : ZMod (2 * n)) * (2 * (r : ZMod (2 * n)) + 1) := by push_cast; ring
    have hconj : x * c * x⁻¹ = c⁻¹ :=
      TauCeti.conj_eq_inv_of_notMem_quaternionRotations (TauCeti.xa_notMem_quaternionRotations v)
        (TauCeti.a_mem_quaternionRotations _)
    have hx_not : x ∉ Subgroup.zpowers c := fun hmem ↦
      TauCeti.xa_notMem_quaternionRotations v
        ((Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations _)) hmem)
    have hgen : Subgroup.closure ({c, x} : Set (QuaternionGroup n)) = ⊤ := by
      rw [eq_top_iff, ← hgen_std, Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (Set.mem_insert c _))) hc_gen
      · have hxa0 : QuaternionGroup.xa 0 = x * c ^ ((-v * ↑u⁻¹ : ZMod (2 * n)).val) := by
          rw [hc_pow, ZMod.natCast_zmod_val, mul_assoc, Units.inv_mul, mul_one,
            QuaternionGroup.xa_mul_a, add_neg_cancel]
        rw [hxa0]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_insert_of_mem _ (by simp)))
          (pow_mem (Subgroup.subset_closure (Set.mem_insert c _)) _)
    exact MulEquiv.ofBijective _ (qLiftHom_bijective hc_ord hx_sq hconj hx_not hgen)
  have ha_zpow_one : ∀ u : ZMod (2 * n),
      (QuaternionGroup.a u) ^ (ZMod.cast (1 : ZMod (2 * n)) : ℤ) = QuaternionGroup.a u := fun u ↦ by
    have hpow2n : (QuaternionGroup.a u) ^ (2 * n) = 1 := by
      have hp : ∀ k : ℕ,
          (QuaternionGroup.a u) ^ k = QuaternionGroup.a ((k : ZMod (2 * n)) * u) := by
        intro k; induction k with
        | zero => rw [pow_zero, QuaternionGroup.one_def, Nat.cast_zero, zero_mul]
        | succ k ih =>
          rw [pow_succ, ih, QuaternionGroup.a_mul_a, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      rw [hp, ZMod.natCast_self, zero_mul]; rfl
    conv_rhs => rw [← zpow_one (QuaternionGroup.a u)]
    rw [zpow_eq_zpow_iff_modEq]
    apply Int.ModEq.of_dvd ((orderOf_dvd_of_pow_eq_one hpow2n).natCast)
    rw [← ZMod.intCast_eq_intCast_iff, ZMod.intCast_zmod_cast, Int.cast_one]
  have hofUV_surj : Function.Surjective ofUV := by
    intro α
    have hord_a : orderOf (α (.a 1)) = 2 * n := by rw [MulEquiv.orderOf_eq, ha1_ord]
    have ha_rot : α (.a 1) ∈ TauCeti.quaternionRotations n := by
      rcases h : α (.a 1) with u | u
      · exact TauCeti.a_mem_quaternionRotations u
      · exfalso
        rw [h, QuaternionGroup.orderOf_xa] at hord_a
        omega
    obtain ⟨u, hu⟩ := TauCeti.mem_quaternionRotations_iff.mp ha_rot
    have hu_unit : IsUnit u := by
      rw [← ZMod.natCast_zmod_val u, ZMod.isUnit_iff_coprime]
      rw [hu, QuaternionGroup.orderOf_a] at hord_a
      let g := (2 * n).gcd u.val
      have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
      have hg1 : g = 1 := by
        have := congrArg (· * g) hord_a
        dsimp only [g] at this
        rw [Nat.div_mul_cancel (Nat.gcd_dvd_left (2 * n) u.val)] at this
        nlinarith
      exact Nat.Coprime.symm hg1
    have hxa_not : α (.xa 0) ∉ TauCeti.quaternionRotations n := fun hmem ↦ by
      have hle : (⊤ : Subgroup (QuaternionGroup n)) ≤
          (TauCeti.quaternionRotations n).comap α.toMonoidHom := by
        rw [← hgen_std, Subgroup.closure_le]
        rintro g (rfl | rfl)
        · exact ha_rot
        · exact hmem
      obtain ⟨x, hx⟩ := α.surjective (.xa 0)
      have hx_mem : α x ∈ TauCeti.quaternionRotations n := hle (Subgroup.mem_top x)
      rw [hx] at hx_mem
      exact TauCeti.xa_notMem_quaternionRotations 0 hx_mem
    have hex_v : ∃ v : ZMod (2 * n), α (.xa 0) = .xa v := by
      rcases h : α (.xa 0) with v | v
      · exact absurd (h ▸ TauCeti.a_mem_quaternionRotations v) hxa_not
      · exact ⟨v, rfl⟩
    obtain ⟨v, hv⟩ := hex_v
    refine ⟨(hu_unit.unit, v), ?_⟩
    have h_a1 : ofUV (hu_unit.unit, v) (.a 1) = α (.a 1) := by
      rw [hu]
      exact ha_zpow_one u
    have h_xa0 : ofUV (hu_unit.unit, v) (.xa 0) = α (.xa 0) := by
      rw [hv]
      change QuaternionGroup.xa v * (QuaternionGroup.a u) ^ (ZMod.cast (0 : ZMod (2 * n)) : ℤ) = _
      simp
    have heq_sub : MonoidHom.eqLocus (ofUV (hu_unit.unit, v)).toMonoidHom α.toMonoidHom = ⊤ := by
      rw [eq_top_iff, ← hgen_std, Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact h_a1
      · exact h_xa0
    refine MulEquiv.ext fun g ↦ ?_
    have hg_mem : g ∈ MonoidHom.eqLocus (ofUV (hu_unit.unit, v)).toMonoidHom α.toMonoidHom :=
      heq_sub ▸ Subgroup.mem_top g
    exact hg_mem
  have hofUV_inj : Function.Injective ofUV := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
    have h1 := DFunLike.congr_fun heq (.a 1)
    have h2 := DFunLike.congr_fun heq (.xa 0)
    change (QuaternionGroup.a (u₁ : ZMod (2 * n))) ^ (ZMod.cast (1 : ZMod (2 * n)) : ℤ) =
      (QuaternionGroup.a (u₂ : ZMod (2 * n))) ^ (ZMod.cast (1 : ZMod (2 * n)) : ℤ) at h1
    rw [ha_zpow_one, ha_zpow_one] at h1
    change QuaternionGroup.xa v₁ * _ ^ (ZMod.cast (0 : ZMod (2 * n)) : ℤ) =
      QuaternionGroup.xa v₂ * _ ^ (ZMod.cast (0 : ZMod (2 * n)) : ℤ) at h2
    simp only [ZMod.cast_zero, zpow_zero, mul_one] at h2
    exact Prod.ext (Units.ext (QuaternionGroup.a.inj h1)) (QuaternionGroup.xa.inj h2)
  have hcard : Nat.card (MulAut (QuaternionGroup n)) = 2 ^ (2 * s + 1) := by
    rw [← Nat.card_congr (Equiv.ofBijective ofUV ⟨hofUV_inj, hofUV_surj⟩), Nat.card_prod,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.card_zmod]
    have h2n_pow : 2 * n = 2 ^ (s + 1) := by dsimp [n]; rw [pow_succ']
    rw [h2n_pow, Nat.totient_prime_pow Nat.prime_two (by omega)]
    simp only [Nat.add_one_sub_one, mul_one]
    rw [← pow_add]
    congr 1; omega
  exact IsPGroup.of_card hcard

private def q8Gen : Fin 3 → QuaternionGroup 2 := ![.xa 0, .a 1, .xa 1]

private def q8Vert (v : Fin 3 → Bool) : Finset (QuaternionGroup 2) :=
  Finset.univ.image fun r : Fin 3 ↦ if v r then q8Gen r else (q8Gen r)⁻¹

private def q8DiagVec : Fin 4 → Fin 3 → Bool :=
  ![![true, true, true], ![true, false, false], ![false, true, false], ![false, false, true]]

private def q8Diag (k : Fin 4) : Finset (Finset (QuaternionGroup 2)) :=
  {q8Vert (q8DiagVec k), q8Vert (fun r ↦ !(q8DiagVec k r))}

private def isValidQ8Pair (p : QuaternionGroup 2 × QuaternionGroup 2) : Bool :=
  p.1 ^ 2 == .a 2 && p.2 ^ 2 == .a 2 && p.2 * p.1 * p.2⁻¹ == p.1⁻¹

private lemma isValidQ8Pair_aut (α : MulAut (QuaternionGroup 2)) :
    isValidQ8Pair (α (.a 1), α (.xa 0)) = true := by
  have ha2_fix : α (.a 2) = .a 2 := by
    have hne : α (.a 2) ≠ 1 := fun h1 ↦
      (by decide : (QuaternionGroup.a 2 : QuaternionGroup 2) ≠ 1)
        (α.injective (h1.trans (map_one α).symm))
    have hsq : (α (.a 2)) ^ 2 = 1 := by
      rw [← map_pow, show (QuaternionGroup.a 2 : QuaternionGroup 2) ^ 2 = 1 by decide, map_one]
    exact (by decide : ∀ g : QuaternionGroup 2, g ≠ 1 → g ^ 2 = 1 → g = .a 2) (α (.a 2)) hne hsq
  have h1 : (α (.a 1)) ^ 2 = .a 2 := by
    rw [← map_pow, show (QuaternionGroup.a 1 : QuaternionGroup 2) ^ 2 = .a 2 by decide, ha2_fix]
  have h2 : (α (.xa 0)) ^ 2 = .a 2 := by
    rw [← map_pow, show (QuaternionGroup.xa 0 : QuaternionGroup 2) ^ 2 = .a 2 by decide, ha2_fix]
  have h3 : α (.xa 0) * α (.a 1) * (α (.xa 0))⁻¹ = (α (.a 1))⁻¹ := by
    rw [← map_inv, ← map_mul, ← map_mul, ← map_inv,
      show (QuaternionGroup.xa 0 : QuaternionGroup 2) * .a 1 * (.xa 0)⁻¹ = (.a 1)⁻¹ by decide]
  simp [isValidQ8Pair, h1, h2, h3]

private lemma qLiftFun_aut_eq (α : MulAut (QuaternionGroup 2)) (g : QuaternionGroup 2) :
    qLiftFun (α (.a 1)) (α (.xa 0)) g = α g := by
  rcases g with i | i <;> fin_cases i
  · change (α (.a 1)) ^ (0 : ℤ) = α (1 : QuaternionGroup 2)
    rw [zpow_zero, map_one]
  · change (α (.a 1)) ^ (1 : ℤ) = α (.a 1)
    rw [zpow_one]
  · change (α (.a 1)) ^ (2 : ℤ) = α (.a 2)
    rw [← map_zpow, show (QuaternionGroup.a 1 : QuaternionGroup 2) ^ (2 : ℤ) = .a 2 by decide]
  · change (α (.a 1)) ^ (3 : ℤ) = α (.a 3)
    rw [← map_zpow, show (QuaternionGroup.a 1 : QuaternionGroup 2) ^ (3 : ℤ) = .a 3 by decide]
  · change α (.xa 0) * (α (.a 1)) ^ (0 : ℤ) = α (.xa 0)
    rw [zpow_zero, mul_one]
  · change α (.xa 0) * (α (.a 1)) ^ (1 : ℤ) = α (.xa 1)
    rw [zpow_one, ← map_mul,
      show (QuaternionGroup.xa 0 : QuaternionGroup 2) * .a 1 = .xa 1 by decide]
  · change α (.xa 0) * (α (.a 1)) ^ (2 : ℤ) = α (.xa 2)
    rw [← map_zpow, ← map_mul,
      show (QuaternionGroup.xa 0 : QuaternionGroup 2) * (.a 1) ^ (2 : ℤ) = .xa 2 by decide]
  · change α (.xa 0) * (α (.a 1)) ^ (3 : ℤ) = α (.xa 3)
    rw [← map_zpow, ← map_mul,
      show (QuaternionGroup.xa 0 : QuaternionGroup 2) * (.a 1) ^ (3 : ℤ) = .xa 3 by decide]

/-- The automorphism group `MulAut (QuaternionGroup 2)` of `Q₈` is isomorphic to
`Equiv.Perm (Fin 4)`. -/
theorem nonempty_mulAut_quaternionGroup_two_mulEquiv_perm_fin_four :
    Nonempty (MulAut (QuaternionGroup 2) ≃* Equiv.Perm (Fin 4)) := by
  have hdiag_inj : Function.Injective q8Diag := by decide
  have hex_idx : ∀ p : QuaternionGroup 2 × QuaternionGroup 2, isValidQ8Pair p = true →
      ∀ k : Fin 4, ∃ l : Fin 4,
        (q8Diag k).image (fun s ↦ s.image (qLiftFun p.1 p.2)) = q8Diag l := by decide
  have hfix_id : ∀ p : QuaternionGroup 2 × QuaternionGroup 2, isValidQ8Pair p = true →
      (∀ k : Fin 4, (q8Diag k).image (fun s ↦ s.image (qLiftFun p.1 p.2)) = q8Diag k) →
      p = (.a 1, .xa 0) := by decide
  let actSet (α : MulAut (QuaternionGroup 2)) (d : Finset (Finset (QuaternionGroup 2))) :
      Finset (Finset (QuaternionGroup 2)) :=
    d.image (fun s ↦ s.image α)
  have hact_eq (α : MulAut (QuaternionGroup 2)) (k : Fin 4) :
      actSet α (q8Diag k) =
        (q8Diag k).image (fun s ↦ s.image (qLiftFun (α (.a 1)) (α (.xa 0)))) := by
    dsimp [actSet]
    congr 1; funext s; congr 1; funext g; exact (qLiftFun_aut_eq α g).symm
  have hact_one (d : Finset (Finset (QuaternionGroup 2))) : actSet 1 d = d := by
    simp [actSet]
  have hact_mul (α β : MulAut (QuaternionGroup 2)) (d : Finset (Finset (QuaternionGroup 2))) :
      actSet (α * β) d = actSet α (actSet β d) := by
    simp [actSet, Finset.image_image, Function.comp_def]
  let idxOf (α : MulAut (QuaternionGroup 2)) (k : Fin 4) : Fin 4 :=
    (hex_idx (α (.a 1), α (.xa 0)) (isValidQ8Pair_aut α) k).choose
  have hidx_spec (α : MulAut (QuaternionGroup 2)) (k : Fin 4) :
      actSet α (q8Diag k) = q8Diag (idxOf α k) := by
    rw [hact_eq]
    exact (hex_idx (α (.a 1), α (.xa 0)) (isValidQ8Pair_aut α) k).choose_spec
  let Φ : MulAut (QuaternionGroup 2) →* Equiv.Perm (Fin 4) :=
    { toFun := fun α ↦
        { toFun := idxOf α
          invFun := idxOf α⁻¹
          left_inv := fun k ↦ hdiag_inj <| by
            rw [← hidx_spec, ← hidx_spec, ← hact_mul, inv_mul_cancel, hact_one]
          right_inv := fun k ↦ hdiag_inj <| by
            rw [← hidx_spec, ← hidx_spec, ← hact_mul, mul_inv_cancel, hact_one] }
      map_one' := Equiv.ext fun k ↦ hdiag_inj <| by
        change q8Diag (idxOf 1 k) = q8Diag k
        rw [← hidx_spec, hact_one]
      map_mul' := fun α β ↦ Equiv.ext fun k ↦ hdiag_inj <| by
        change q8Diag (idxOf (α * β) k) = q8Diag (idxOf α (idxOf β k))
        rw [← hidx_spec, hact_mul, hidx_spec, hidx_spec] }
  have hΦ_inj : Function.Injective Φ := (injective_iff_map_eq_one Φ).mpr fun α hα ↦ by
    have hfix : ∀ k : Fin 4,
        (q8Diag k).image (fun s ↦ s.image (qLiftFun (α (.a 1)) (α (.xa 0)))) = q8Diag k := by
      intro k
      rw [← hact_eq, hidx_spec]
      exact congrArg q8Diag (DFunLike.congr_fun hα k)
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hfix_id (α (.a 1), α (.xa 0)) (isValidQ8Pair_aut α) hfix)
    ext g
    rw [← qLiftFun_aut_eq α g, ← qLiftFun_aut_eq 1 g]
    change qLiftFun (α (.a 1)) (α (.xa 0)) g = qLiftFun (.a 1) (.xa 0) g
    rw [h1, h2]
  -- Construct two explicit automorphisms generating Perm (Fin 4):
  let fCyc := qLiftHom (G := QuaternionGroup 2) (n := 2) (c := .a 1) (x := .xa 1)
    (by decide) (by decide) (by decide)
  have hfCyc_bij : Function.Bijective fCyc := by
    refine (Fintype.bijective_iff_injective_and_card fCyc).mpr ⟨?_, rfl⟩
    change Function.Injective (qLiftFun (n := 2) (QuaternionGroup.a 1) (QuaternionGroup.xa 1))
    decide
  let αCyc : MulAut (QuaternionGroup 2) := MulEquiv.ofBijective fCyc hfCyc_bij
  let fSwap := qLiftHom (G := QuaternionGroup 2) (n := 2) (c := .xa 0) (x := .a 1)
    (by decide) (by decide) (by decide)
  have hfSwap_bij : Function.Bijective fSwap := by
    refine (Fintype.bijective_iff_injective_and_card fSwap).mpr ⟨?_, rfl⟩
    change Function.Injective (qLiftFun (n := 2) (QuaternionGroup.xa 0) (QuaternionGroup.a 1))
    decide
  let αSwap : MulAut (QuaternionGroup 2) := MulEquiv.ofBijective fSwap hfSwap_bij
  have hαCyc_1 : αCyc (.a 1) = .a 1 := by
    change qLiftFun (n := 2) (QuaternionGroup.a 1) (QuaternionGroup.xa 1) (.a 1) = .a 1; decide
  have hαCyc_2 : αCyc (.xa 0) = .xa 1 := by
    change qLiftFun (n := 2) (QuaternionGroup.a 1) (QuaternionGroup.xa 1) (.xa 0) = .xa 1; decide
  have hαSwap_1 : αSwap (.a 1) = .xa 0 := by
    change qLiftFun (n := 2) (QuaternionGroup.xa 0) (QuaternionGroup.a 1) (.a 1) = .xa 0; decide
  have hαSwap_2 : αSwap (.xa 0) = .a 1 := by
    change qLiftFun (n := 2) (QuaternionGroup.xa 0) (QuaternionGroup.a 1) (.xa 0) = .a 1; decide
  let σCyc := Φ αCyc
  let σSwap := Φ αSwap
  have hσCyc_act : ∀ k : Fin 4,
      q8Diag (σCyc k) = (q8Diag k).image (fun s ↦ s.image (qLiftFun (.a 1) (.xa 1))) := fun k ↦ by
    change q8Diag (idxOf αCyc k) = _
    rw [← hidx_spec, hact_eq, hαCyc_1, hαCyc_2]
  have hσSwap_act : ∀ k : Fin 4,
      q8Diag (σSwap k) = (q8Diag k).image (fun s ↦ s.image (qLiftFun (.xa 0) (.a 1))) := fun k ↦ by
    change q8Diag (idxOf αSwap k) = _
    rw [← hidx_spec, hact_eq, hαSwap_1, hαSwap_2]
  have hσCyc_eq : σCyc = ([0, 1, 2, 3] : List (Fin 4)).formPerm := by
    ext k
    have hk := hσCyc_act k
    revert hk
    generalize σCyc k = l
    revert k l
    decide
  have hσSwap_eq : σSwap = Equiv.swap 3 0 := by
    ext k
    have hk := hσSwap_act k
    revert hk
    generalize σSwap k = l
    revert k l
    decide
  have hΦ_surj : Function.Surjective Φ := by
    have hnodup : ([0, 1, 2, 3] : List (Fin 4)).Nodup := by decide
    have hcycle : ([0, 1, 2, 3] : List (Fin 4)).formPerm.IsCycle :=
      List.isCycle_formPerm hnodup (by decide)
    have hsupp : ([0, 1, 2, 3] : List (Fin 4)).formPerm.support = Finset.univ := by
      rw [List.support_formPerm_of_nodup _ hnodup (by simp)]
      decide
    have htop := Equiv.Perm.closure_cycle_adjacent_swap hcycle hsupp 3
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← htop, Subgroup.closure_le]
    rintro τ (rfl | rfl)
    · exact ⟨αCyc, hσCyc_eq⟩
    · exact ⟨αSwap, hσSwap_eq.trans (by decide)⟩
  exact ⟨MulEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩⟩

end OddCoreAndTwoCore

end PaperLib.AndersonIhrig
