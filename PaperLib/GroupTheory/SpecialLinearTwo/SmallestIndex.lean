module

public import PaperLib.GroupTheory.SpecialLinearTwo.Subgroups

import PaperLib.GroupTheory.SpecialLinearTwo.Burnside
import PaperLib.GroupTheory.SpecialLinearTwo.ParabolicSubfield
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Smallest-Index Subgroup Bounds for Nonabelian Simple Groups, `A₇`, and `PSL(2, F_p)`

This module establishes minimal-index subgroup bounds and odd-prime element existence for
finite nonabelian simple groups, the degree-7 alternating group `alternatingGroup (Fin 7)`,
and the projective special linear groups `PSL(2, ZMod p)`:

1. **General finite nonabelian simple groups**:
   every proper subgroup `H < ⊤` of a finite nonabelian simple group `G` has index `2 < H.index`,
   and `G` contains an element of odd prime order `p ≥ 3`.
2. **`alternatingGroup (Fin 7)`**:
   every proper subgroup `H ≠ ⊤` of `alternatingGroup (Fin 7)` satisfies `7 ≤ H.index`
   (as `2520 ∤ 6!`), while `finRotate 7` lies in `alternatingGroup (Fin 7)` and generates a
   cyclic subgroup of order `7`.
3. **Galois's smallest-index theorem for `PSL(2, ZMod p)`**:
   * For every prime `p`, `upperUnipotent (ZMod p)` has cardinality `p` and is cyclic, and
     `PSL(2, ZMod p)` is non-commutative.
   * For every prime `p ≥ 5`, every proper subgroup `H ≠ ⊤` of `PSL(2, ZMod p)` satisfies
     `p ≤ H.index`.
   * For every prime `p > 11`, every proper subgroup `H ≠ ⊤` of `PSL(2, ZMod p)` satisfies
     `p + 1 ≤ H.index`.
   * Sharpness at `p = 5`: `PSL(2, ZMod 5)` contains an explicit tetrahedral subgroup `A₄` of
     order `12` and index `5`.

## Main declarations

* `Group.IsSimpleGroup.two_lt_index_of_ne_top`, `Group.IsSimpleGroup.two_lt_index_of_lt_top`:
  no proper subgroup of index `≤ 2` in a finite nonabelian simple group.
* `Group.exists_element_odd_prime_order_of_isNonabelianSimple`:
  existence of an element of odd prime order `p ≥ 3` in any finite nonabelian simple group.
* `Equiv.Perm.seven_le_index_of_ne_top_alternatingGroup_seven`:
  `7 ≤ H.index` for every proper subgroup `H < alternatingGroup (Fin 7)`.
* `Equiv.Perm.finRotate_seven_mem_alternatingGroup`, `Equiv.Perm.orderOf_finRotate_seven`,
  `Equiv.Perm.natCard_zpowers_finRotate_seven`:
  `finRotate 7 ∈ alternatingGroup (Fin 7)` generates a subgroup of order `7`.
* `Matrix.ProjectiveSpecialLinearGroup.natCard_upperUnipotent_zmod`:
  `upperUnipotent (ZMod p)` has cardinality `p` and is cyclic.
* `Matrix.ProjectiveSpecialLinearGroup.not_isMulCommutative_zmod`:
  `PSL(2, ZMod p)` is non-commutative for every prime `p`.
* `Matrix.ProjectiveSpecialLinearGroup.le_index_of_ne_top_zmod`:
  `p ≤ H.index` for every proper subgroup `H < PSL(2, ZMod p)` when `p ≥ 5` is prime.
* `Matrix.ProjectiveSpecialLinearGroup.succ_le_index_of_ne_top_zmod`:
  `p + 1 ≤ H.index` for every proper subgroup `H < PSL(2, ZMod p)` when `p > 11` is prime.
* `Matrix.ProjectiveSpecialLinearGroup.exists_subgroup_index_five_zmod_five`:
  sharpness witness for `p = 5` (`PSL(2, ZMod 5)` has a subgroup of index `5`).
-/

public section

open scoped MatrixGroups Nat
open OnePoint

/-! ### 1. General nonabelian finite simple group bounds -/

namespace Group

/-- Every proper subgroup `H ≠ ⊤` of a finite nonabelian simple group has index strictly greater
than `2`. -/
theorem IsSimpleGroup.two_lt_index_of_ne_top {G : Type*} [Group G] [Finite G]
    [_root_.IsSimpleGroup G] (hnc : ¬ IsMulCommutative G) {H : Subgroup G} (hH : H ≠ ⊤) :
    2 < H.index := by
  have hne0 : H.index ≠ 0 := H.index_ne_zero_of_finite
  have hne1 : H.index ≠ 1 := fun h1 ↦ hH (Subgroup.index_eq_one.mp h1)
  have hne2 : H.index ≠ 2 := by
    intro h2
    have _ : H.Normal := Subgroup.normal_of_index_eq_two h2
    rcases _root_.IsSimpleGroup.eq_bot_or_eq_top_of_normal H with hbot | htop
    · have hcard : Nat.card G = 2 := by
        have hmul := Subgroup.card_mul_index H
        rw [h2, hbot, Subgroup.card_bot, one_mul] at hmul
        exact hmul.symm
      have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have _ : IsCyclic G := isCyclic_of_prime_card hcard
      exact hnc IsCyclic.isMulCommutative
    · exact hH htop
  omega

/-- Strict-order variant of `Group.IsSimpleGroup.two_lt_index_of_ne_top`: every proper subgroup
`H < ⊤` of a finite nonabelian simple group has index strictly greater than `2`. -/
theorem IsSimpleGroup.two_lt_index_of_lt_top {G : Type*} [Group G] [Finite G]
    [_root_.IsSimpleGroup G] (hnc : ¬ IsMulCommutative G) {H : Subgroup G} (hH : H < ⊤) :
    2 < H.index :=
  IsSimpleGroup.two_lt_index_of_ne_top hnc hH.ne

/-- Every finite nonabelian simple group contains an element `g : G` of odd prime order `p ≥ 3`
(in particular, `2 < orderOf g`). -/
theorem exists_element_odd_prime_order_of_isNonabelianSimple
    {G : Type*} [Group G] [Finite G] [_root_.IsSimpleGroup G] (hnc : ¬ IsMulCommutative G) :
    ∃ g : G, (orderOf g).Prime ∧ 2 < orderOf g := by
  have hodd : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ Nat.card G := by
    by_contra! hall
    have hk := Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {q} hq hqdvd ↦
      by_contra fun hq2 ↦ hall q hq hq2 hqdvd
    have h2p : IsPGroup 2 G := IsPGroup.of_card hk
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcard2 : Nat.card G = 2 := h2p.isSimpleGroup_iff_card_eq.mp inferInstance
    have _ : IsCyclic G := isCyclic_of_prime_card hcard2
    exact hnc IsCyclic.isMulCommutative
  obtain ⟨p, hp, hp2, hdvd⟩ := hodd
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) p hdvd
  have hp_gt2 : 2 < p := by have := hp.two_le; omega
  exact ⟨g, hg ▸ hp, hg ▸ hp_gt2⟩

end Group

/-! ### 2. `alternatingGroup (Fin 7)` -/

namespace Equiv.Perm

/-- Every proper subgroup `H ≠ ⊤` of `alternatingGroup (Fin 7)` has index at least `7`. -/
theorem seven_le_index_of_ne_top_alternatingGroup_seven
    {H : Subgroup (alternatingGroup (Fin 7))} (hH : H ≠ ⊤) :
    7 ≤ H.index := by
  have _ : IsSimpleGroup (alternatingGroup (Fin 7)) := alternatingGroup.isSimpleGroup (by simp)
  have hcore : H.normalCore = ⊥ :=
    (H.normalCore_normal.eq_bot_or_eq_top).resolve_right fun htop ↦
      hH (top_unique (htop.symm.trans_le H.normalCore_le))
  have hdvd : 2520 ∣ (H.index)! := by
    have h := H.index_normalCore_dvd_factorial_index
    have h2520 : (7 : ℕ)! / 2 = 2520 := by decide
    rw [hcore, Subgroup.index_bot, nat_card_alternatingGroup, Nat.card_fin, h2520] at h
    exact h
  have hle : 2520 ≤ (H.index)! := Nat.le_of_dvd (Nat.factorial_pos H.index) hdvd
  by_contra! hlt
  have hle6 : H.index ≤ 6 := Nat.le_sub_one_of_lt hlt
  have hfac : (H.index)! ≤ 6! := Nat.factorial_le hle6
  have h6 : 6! = 720 := by decide
  omega

/-- The `7`-cycle `finRotate 7` lies in `alternatingGroup (Fin 7)`. -/
theorem finRotate_seven_mem_alternatingGroup :
    finRotate 7 ∈ alternatingGroup (Fin 7) :=
  finRotate_bit1_mem_alternatingGroup (n := 3)

/-- `finRotate 7` has order `7`. -/
theorem orderOf_finRotate_seven : orderOf (finRotate 7) = 7 := by
  rw [isCycle_finRotate.orderOf, support_finRotate, Finset.card_univ, Fintype.card_fin]

/-- The subgroup generated by `finRotate 7` inside `alternatingGroup (Fin 7)` has order `7`. -/
theorem natCard_zpowers_finRotate_seven :
    Nat.card (Subgroup.zpowers
      (⟨finRotate 7, finRotate_seven_mem_alternatingGroup⟩ : alternatingGroup (Fin 7))) = 7 := by
  rw [Nat.card_zpowers, Subgroup.orderOf_mk, orderOf_finRotate_seven]

end Equiv.Perm

/-! ### 3. Galois's smallest-index theorem for `PSL(2, ZMod p)` -/

namespace Matrix.ProjectiveSpecialLinearGroup

section ZModBasics

/-- For every prime `p`, the upper unipotent subgroup `upperUnipotent (ZMod p)` of
`PSL(2, ZMod p)` has cardinality `p` and is cyclic. -/
theorem natCard_upperUnipotent_zmod (p : ℕ) [hp : Fact p.Prime] :
    Nat.card (upperUnipotent (ZMod p)) = p ∧ IsCyclic (upperUnipotent (ZMod p)) := by
  have hcard : Nat.card (upperUnipotent (ZMod p)) = p := by
    rw [natCard_upperUnipotent, Nat.card_zmod]
  exact ⟨hcard, isCyclic_of_prime_card hcard⟩

/-- For every prime `p`, `PSL(2, ZMod p)` is not commutative. -/
theorem not_isMulCommutative_zmod (p : ℕ) [Fact p.Prime] :
    ¬ IsMulCommutative PSL(2, ZMod p) := by
  intro hcomm
  have hcomm_el : Commute
      (Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) (1 : ZMod p) :
        PSL(2, ZMod p))
      (upperRightHom (1 : ZMod p)) :=
    hcomm.is_comm.comm _ _
  obtain ⟨y, hy⟩ := exists_eq_upperRightHom_of_commute (one_ne_zero : (1 : ZMod p) ≠ 0) hcomm_el
  rw [upperRightHom_apply, mk_eq_mk_iff] at hy
  rcases hy with hy | hy
  · have h10 := congrArg
      (fun M : SL(2, ZMod p) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0) hy
    simp [Matrix.SpecialLinearGroup.transvection_coe] at h10
  · have h10 := congrArg
      (fun M : SL(2, ZMod p) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0) hy
    simp [Matrix.SpecialLinearGroup.transvection_coe] at h10

private lemma neZero_two_zmod {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) :
    NeZero (2 : ZMod p) := by
  refine ⟨fun h ↦ ?_⟩
  have h0 : ((2 : ℕ) : ZMod p) = 0 := by simpa using h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma neZero_two_algClosed (p : ℕ) [hp : Fact p.Prime] (hp2 : 2 < p) :
    NeZero (2 : AlgebraicClosure (ZMod p)) := by
  have _ : NeZero (2 : ZMod p) := neZero_two_zmod hp2
  refine ⟨fun h0 ↦ NeZero.ne (2 : ZMod p)
    ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
      (by rw [map_ofNat, map_zero]; exact h0))⟩

private lemma two_dvd_sq_sub_one {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) : 2 ∣ p ^ 2 - 1 := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨k, rfl⟩ := hodd
  refine ⟨2 * k * (k + 1), ?_⟩
  zify [show 1 ≤ (2 * k + 1) ^ 2 by nlinarith]
  ring

private lemma not_dvd_half_sq_sub_one {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ¬ p ∣ (p ^ 2 - 1) / 2 := by
  intro hdvd
  have h2dvd := two_dvd_sq_sub_one hp hp2
  have hmul_dvd : (p ^ 2 - 1) / 2 ∣ p ^ 2 - 1 :=
    ⟨2, (Nat.div_mul_cancel h2dvd).symm⟩
  have hpsq1 : p ∣ p ^ 2 - 1 := hdvd.trans hmul_dvd
  have h1le : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  have hp1 : p ∣ 1 := by
    have hsub := Nat.dvd_sub (dvd_pow_self p (by decide : 2 ≠ 0)) hpsq1
    rwa [Nat.sub_sub_self h1le] at hsub
  exact hp.not_dvd_one hp1

private lemma natCard_psl2_zmod {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) :
    Nat.card PSL(2, ZMod p) = p * ((p ^ 2 - 1) / 2) := by
  have _ : NeZero (2 : ZMod p) := neZero_two_zmod hp2
  rw [natCard_fin_two_of_two_ne_zero (ZMod p), Nat.card_zmod]
  exact Nat.mul_div_assoc p (two_dvd_sq_sub_one hp.1 hp2)

private lemma not_dvd_index_of_natCard_eq_prime {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    {P : Subgroup PSL(2, ZMod p)} (hP : Nat.card P = p) : ¬ p ∣ P.index := by
  intro hd
  have hmul := P.card_mul_index
  rw [hP, natCard_psl2_zmod hp2] at hmul
  have hidx : P.index = (p ^ 2 - 1) / 2 := Nat.eq_of_mul_eq_mul_left hp.1.pos hmul
  exact not_dvd_half_sq_sub_one hp.1 hp2 (hidx ▸ hd)

private lemma eq_top_of_upperUnipotent_le_of_lowerUnipotent_le {k : Type*} [Field k]
    {H : Subgroup PSL(2, k)} (hU : upperUnipotent k ≤ H) (hL : lowerUnipotent k ≤ H) :
    H = ⊤ := by
  rw [eq_top_iff]
  rintro g -
  obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective g
  suffices (M : PSL(2, k)) ∈ H from this
  induction M using Matrix.SL2.transvection_induction with
  | htransvec i j hij x =>
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hU (mem_upperUnipotent_iff.mpr ⟨x, upperRightHom_apply x⟩)
    · exact hL (mem_lowerUnipotent_iff.mpr ⟨x, rfl⟩)
    · exact (hij rfl).elim
  | hmul A B hA hB =>
    rw [QuotientGroup.mk_mul]
    exact H.mul_mem hA hB

private lemma normalizer_upperUnipotent_eq_stabilizer_infty {k : Type*} [Field k] [DecidableEq k]
    [NeZero (2 : k)] :
    Subgroup.normalizer (upperUnipotent k : Set PSL(2, k)) =
      MulAction.stabilizer PSL(2, k) (∞ : OnePoint k) := by
  ext g
  rw [Subgroup.mem_normalizer_iff, MulAction.mem_stabilizer_iff]
  constructor
  · intro hnorm
    have h1 : upperRightHom (1 : k) ∈ upperUnipotent k := mem_upperUnipotent_iff.mpr ⟨1, rfl⟩
    have hconj : g * upperRightHom (1 : k) * g⁻¹ ∈ upperUnipotent k := (hnorm _).mp h1
    obtain ⟨c, hc⟩ := mem_upperUnipotent_iff.mp hconj
    have hc0 : c ≠ 0 := by
      intro hc0
      subst hc0
      rw [AddChar.map_zero_eq_one] at hc
      have h1eq : upperRightHom (1 : k) = 1 := by
        calc upperRightHom (1 : k) = g⁻¹ * (g * upperRightHom (1 : k) * g⁻¹) * g := by group
          _ = 1 := by rw [← hc]; group
      exact one_ne_zero
        (upperRightHom_injective (h1eq.trans (AddChar.map_zero_eq_one upperRightHom).symm))
    have hpar1 : IsParabolic (upperRightHom (1 : k)) :=
      isParabolic_upperRightHom_iff.mpr one_ne_zero
    have hfp := hpar1.parabolicFixedPoint_conj g
    rw [← hc, parabolicFixedPoint_upperRightHom, parabolicFixedPoint_upperRightHom] at hfp
    exact hfp.symm
  · intro hfix u
    constructor
    · intro hu
      obtain ⟨x, rfl⟩ := mem_upperUnipotent_iff.mp hu
      obtain ⟨t, _, ht⟩ := exists_conj_upperRightHom_of_smul_infty hfix
      rw [ht x]
      exact mem_upperUnipotent_iff.mpr ⟨t ^ 2 * x, rfl⟩
    · intro hconj
      obtain ⟨x, hx⟩ := mem_upperUnipotent_iff.mp hconj
      have hfix_inv : g⁻¹ • (∞ : OnePoint k) = ∞ := by
        rw [inv_smul_eq_iff, hfix]
      obtain ⟨t, _, ht⟩ := exists_conj_upperRightHom_of_smul_infty hfix_inv
      have hu_eq : u = g⁻¹ * (g * u * g⁻¹) * g⁻¹⁻¹ := by group
      rw [hu_eq, ← hx, ht x]
      exact mem_upperUnipotent_iff.mpr ⟨t ^ 2 * x, rfl⟩

private lemma card_sylow_psl2_zmod {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) :
    Nat.card (Sylow p PSL(2, ZMod p)) = p + 1 := by
  classical
  have _ : NeZero (2 : ZMod p) := neZero_two_zmod hp2
  let U := upperUnipotent (ZMod p)
  have hU_card : Nat.card U = p := (natCard_upperUnipotent_zmod p).1
  have hU_p : IsPGroup p U := IsPGroup.of_card (n := 1) (by rw [hU_card, pow_one])
  have hU_not_dvd : ¬ p ∣ U.index := not_dvd_index_of_natCard_eq_prime hp2 hU_card
  let P₀ : Sylow p PSL(2, ZMod p) := hU_p.toSylow hU_not_dvd
  rw [P₀.card_eq_index_normalizer]
  have hnorm_eq :
      Subgroup.normalizer (P₀ : Set PSL(2, ZMod p)) =
        MulAction.stabilizer PSL(2, ZMod p) (∞ : OnePoint (ZMod p)) :=
    normalizer_upperUnipotent_eq_stabilizer_infty
  rw [hnorm_eq]
  have hcard_orb :
      Nat.card (MulAction.orbit PSL(2, ZMod p) (∞ : OnePoint (ZMod p))) =
        (MulAction.stabilizer PSL(2, ZMod p) (∞ : OnePoint (ZMod p))).index := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer PSL(2, ZMod p) (∞ : OnePoint _))
  rw [← hcard_orb, MulAction.orbit_eq_univ, Nat.card_coe_set_eq, Set.ncard_univ]
  let e : OnePoint (ZMod p) ≃ Option (ZMod p) :=
    { toFun := fun x ↦ x.elim none Option.some
      invFun := fun x ↦ x.elim ∞ OnePoint.some
      left_inv := fun x ↦ by induction x using OnePoint.rec <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]

private lemma succ_le_index_of_dvd_card {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    {H : Subgroup PSL(2, ZMod p)} (hH : H ≠ ⊤) (hdvd : p ∣ Nat.card H) :
    p + 1 ≤ H.index := by
  classical
  have _ : NeZero (2 : ZMod p) := neZero_two_zmod hp2
  have hG_card : Nat.card PSL(2, ZMod p) = p * ((p ^ 2 - 1) / 2) := natCard_psl2_zmod hp2
  have hnot_p2_G : ¬ p ^ 2 ∣ Nat.card PSL(2, ZMod p) := by
    intro h2
    have h2' : p * p ∣ p * ((p ^ 2 - 1) / 2) := by rw [← hG_card, ← sq]; exact h2
    exact not_dvd_half_sq_sub_one hp.1 hp2 (Nat.dvd_of_mul_dvd_mul_left hp.1.pos h2')
  have hnot_p2_H : ¬ p ^ 2 ∣ Nat.card H := fun h2 ↦
    hnot_p2_G (h2.trans (Subgroup.card_subgroup_dvd_card H))
  have hQ_card : ∀ Q : Sylow p H, Nat.card Q = p := by
    intro Q
    rw [Q.card_eq_multiplicity]
    have hpos : 0 < (Nat.card H).factorization p :=
      hp.1.factorization_pos_of_dvd Nat.card_pos.ne' hdvd
    have hle1 : (Nat.card H).factorization p ≤ 1 := by
      by_contra! hgt
      exact hnot_p2_H ((pow_dvd_pow p hgt).trans (Nat.ordProj_dvd (Nat.card H) p))
    rw [le_antisymm hle1 hpos, pow_one]
  let toSylowPSL : Sylow p H → Sylow p PSL(2, ZMod p) := fun Q ↦
    let Psub : Subgroup PSL(2, ZMod p) := (Q : Subgroup H).map H.subtype
    have hP_card : Nat.card Psub = p := by
      rw [Subgroup.card_map_of_injective H.subtype_injective]; exact hQ_card Q
    (IsPGroup.of_card (n := 1) (by rw [hP_card, pow_one])).toSylow
      (not_dvd_index_of_natCard_eq_prime hp2 hP_card)
  have hto_inj : Function.Injective toSylowPSL := by
    intro Q₁ Q₂ hEq
    have hsub_eq : (Q₁ : Subgroup H).map H.subtype = (Q₂ : Subgroup H).map H.subtype :=
      congrArg (fun P : Sylow p PSL(2, ZMod p) ↦ (P : Subgroup PSL(2, ZMod p))) hEq
    exact Sylow.ext (Subgroup.map_subtype_inj.mp hsub_eq)
  have hnp_le : Nat.card (Sylow p H) ≤ p + 1 := by
    calc Nat.card (Sylow p H)
        ≤ Nat.card (Sylow p PSL(2, ZMod p)) := Nat.card_le_card_of_injective toSylowPSL hto_inj
      _ = p + 1 := card_sylow_psl2_zmod hp2
  have hmod : Nat.card (Sylow p H) ≡ 1 [MOD p] := card_sylow_modEq_one p H
  have hnp_pos : 0 < Nat.card (Sylow p H) := Nat.card_pos
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hnp_pos).mp hmod.symm
  have hk_cases : k = 0 ∨ k = 1 := by
    by_contra! hk2
    have hk_ge2 : 2 ≤ k := by omega
    have : 2 * p ≤ p * k := by nlinarith
    omega
  rcases hk_cases with rfl | rfl
  · have hnp1 : Nat.card (Sylow p H) = 1 := by omega
    have _ : Subsingleton (Sylow p H) :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card, hnp1])
    let Q : Sylow p H := default
    have hQ_norm : Q.Normal := Sylow.normal_of_subsingleton Q
    let P₀ : Sylow p PSL(2, ZMod p) := toSylowPSL Q
    have hH_le_norm : H ≤ Subgroup.normalizer (P₀ : Set PSL(2, ZMod p)) := by
      intro h hh
      change h ∈ Subgroup.normalizer ((P₀ : Subgroup PSL(2, ZMod p)) : Set PSL(2, ZMod p))
      rw [Subgroup.mem_normalizer_iff]
      intro x
      change x ∈ (Q : Subgroup H).map H.subtype ↔ h * x * h⁻¹ ∈ (Q : Subgroup H).map H.subtype
      simp only [Subgroup.mem_map, Subgroup.coe_subtype]
      constructor
      · rintro ⟨q, hqQ, rfl⟩
        exact ⟨⟨h, hh⟩ * q * ⟨h, hh⟩⁻¹, hQ_norm.conj_mem q hqQ ⟨h, hh⟩, rfl⟩
      · rintro ⟨q, hqQ, hq_eq⟩
        have hconj_mem : ⟨h, hh⟩⁻¹ * q * ⟨h, hh⟩ ∈ (Q : Subgroup H) := by
          simpa [mul_assoc] using hQ_norm.conj_mem q hqQ ⟨h, hh⟩⁻¹
        refine ⟨⟨h, hh⟩⁻¹ * q * ⟨h, hh⟩, hconj_mem, ?_⟩
        simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
        rw [hq_eq]; group
    have hdvd_idx : (Subgroup.normalizer (P₀ : Set PSL(2, ZMod p))).index ∣ H.index :=
      Subgroup.index_dvd_of_le hH_le_norm
    rw [← P₀.card_eq_index_normalizer, card_sylow_psl2_zmod hp2] at hdvd_idx
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero H.index_ne_zero_of_finite) hdvd_idx
  · have hnp_eq : Nat.card (Sylow p H) = p + 1 := by omega
    have hcard_eq : Nat.card (Sylow p H) = Nat.card (Sylow p PSL(2, ZMod p)) := by
      rw [hnp_eq, card_sylow_psl2_zmod hp2]
    have hto_surj : Function.Surjective toSylowPSL := by
      let _ : Fintype (Sylow p H) := Fintype.ofFinite _
      let _ : Fintype (Sylow p PSL(2, ZMod p)) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard_eq
      exact (Fintype.bijective_iff_injective_and_card toSylowPSL).mpr ⟨hto_inj, hcard_eq⟩ |>.2
    have hsub_le_H : ∀ P : Subgroup PSL(2, ZMod p), Nat.card P = p → P ≤ H := by
      intro P hP_card
      have hP_p : IsPGroup p P := IsPGroup.of_card (n := 1) (by rw [hP_card, pow_one])
      obtain ⟨Q, hQ⟩ := hto_surj (hP_p.toSylow (not_dvd_index_of_natCard_eq_prime hp2 hP_card))
      have hP_eq : (Q : Subgroup H).map H.subtype = P :=
        congrArg (fun S : Sylow p PSL(2, ZMod p) ↦ (S : Subgroup PSL(2, ZMod p))) hQ
      rw [← hP_eq]
      exact Subgroup.map_subtype_le (Q : Subgroup H)
    have hU_le : upperUnipotent (ZMod p) ≤ H :=
      hsub_le_H _ (natCard_upperUnipotent_zmod p).1
    have hL_le : lowerUnipotent (ZMod p) ≤ H :=
      hsub_le_H _ (by rw [natCard_lowerUnipotent, Nat.card_zmod])
    exact absurd (eq_top_of_upperUnipotent_le_of_lowerUnipotent_le hU_le hL_le) hH

/-- For every prime `p ≥ 5`, every proper subgroup `H ≠ ⊤` of `PSL(2, ZMod p)` has index at
least `p`. -/
theorem le_index_of_ne_top_zmod {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {H : Subgroup PSL(2, ZMod p)} (hH : H ≠ ⊤) :
    p ≤ H.index := by
  have hp2 : 2 < p := by omega
  by_cases hdvd : p ∣ Nat.card H
  · exact Nat.le_of_succ_le (succ_le_index_of_dvd_card hp2 hH hdvd)
  · have hmul := Subgroup.card_mul_index H
    rw [natCard_psl2_zmod hp2] at hmul
    have hpdvd_prod : p ∣ Nat.card H * H.index := ⟨(p ^ 2 - 1) / 2, hmul⟩
    have hpdvd_idx : p ∣ H.index := (hp.1.dvd_mul.mp hpdvd_prod).resolve_left hdvd
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero H.index_ne_zero_of_finite) hpdvd_idx

private lemma exists_stab_index_le_two_of_not_dvd {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    [DecidableEq (AlgebraicClosure (ZMod p))]
    {H : Subgroup PSL(2, ZMod p)} (hnot_p : ¬ p ∣ Nat.card H) (hgt60 : 60 < Nat.card H) :
    ∃ (x : OnePoint (AlgebraicClosure (ZMod p))) (K : Subgroup PSL(2, ZMod p)),
      K ≤ H ∧ Nat.card H ≤ 2 * Nat.card K ∧
        ∀ g ∈ K, TauCeti.SpecialLinear.projectiveMap 2
          (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) g • x = x := by
  classical
  let L := AlgebraicClosure (ZMod p)
  let ιPSL : PSL(2, ZMod p) →* PSL(2, L) :=
    TauCeti.SpecialLinear.projectiveMap 2 (algebraMap (ZMod p) L)
  have hι_inj : Function.Injective ιPSL :=
    Matrix.SpecialLinearGroup.projectiveMap_injective_of_field (algebraMap (ZMod p) L)
  have _ : NeZero (2 : ZMod p) := neZero_two_zmod hp2
  have _ : NeZero (2 : L) := neZero_two_algClosed p hp2
  have _ : Fintype H := Fintype.ofFinite H
  have hno_par : ∀ g : H, g ≠ 1 → ¬ IsParabolic g.1 := by
    intro g hg1 hpar
    have hgp : g ^ p = 1 :=
      Subtype.ext (Matrix.SpecialLinearGroup.orderOf_parabolic_eq_char p hpar)
    have hord : orderOf g = p :=
      ((Nat.Prime.dvd_iff_eq hp.1 (mt orderOf_eq_one_iff.mp hg1)).mp
        (orderOf_dvd_of_pow_eq_one hgp)).symm
    have hdvd : orderOf g ∣ Nat.card H := by
      rw [Nat.card_eq_fintype_card]; exact orderOf_dvd_card
    rw [hord] at hdvd
    exact hnot_p hdvd
  have hpar_iff : ∀ g : PSL(2, ZMod p), IsParabolic (ιPSL g) ↔ IsParabolic g := by
    intro g
    obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective g
    rw [TauCeti.SpecialLinear.projectiveMap_mk]
    by_cases hM1 : (M : PSL(2, ZMod p)) = 1
    · have hι1 : (Matrix.SpecialLinearGroup.map (algebraMap (ZMod p) L) M : PSL(2, L)) = 1 := by
        rw [← TauCeti.SpecialLinear.projectiveMap_mk, hM1, map_one]
      rw [hM1, hι1]
      exact ⟨fun h ↦ (h.ne_one rfl).elim, fun h ↦ (h.ne_one rfl).elim⟩
    · have hι1 : (Matrix.SpecialLinearGroup.map (algebraMap (ZMod p) L) M : PSL(2, L)) ≠ 1 :=
        fun h ↦ hM1 (hι_inj (by rw [TauCeti.SpecialLinear.projectiveMap_mk, map_one]; exact h))
      have htr_map : ((Matrix.SpecialLinearGroup.map (algebraMap (ZMod p) L) M : SL(2, L)) :
          Matrix (Fin 2) (Fin 2) L).trace =
          algebraMap (ZMod p) L (M : Matrix (Fin 2) (Fin 2) (ZMod p)).trace := by
        simp [Matrix.trace_fin_two, Matrix.SpecialLinearGroup.map_apply_coe]
      constructor
      · intro hpar
        have hsq : ((Matrix.SpecialLinearGroup.map (algebraMap (ZMod p) L) M : SL(2, L)) :
            Matrix (Fin 2) (Fin 2) L).trace ^ 2 = 4 := by
          have h := (isParabolic_mk_iff _).mp hpar
          rw [Matrix.GeneralLinearGroup.IsParabolic, Matrix.IsParabolic,
            Matrix.discr_fin_two] at h
          simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix] at h
          linear_combination h.2 +
            4 * (Matrix.SpecialLinearGroup.map (algebraMap (ZMod p) L) M).det_coe
        rw [htr_map, ← map_pow, show (4 : L) = algebraMap (ZMod p) L 4 by rw [map_ofNat]] at hsq
        exact (eq_one_or_isParabolic_of_trace_sq_eq_four
          ((algebraMap (ZMod p) L).injective hsq)).resolve_left hM1
      · intro hpar
        have hsq : (M : Matrix (Fin 2) (Fin 2) (ZMod p)).trace ^ 2 = 4 := by
          have h := (isParabolic_mk_iff _).mp hpar
          rw [Matrix.GeneralLinearGroup.IsParabolic, Matrix.IsParabolic,
            Matrix.discr_fin_two] at h
          simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix] at h
          linear_combination h.2 + 4 * M.det_coe
        have hsqL : ((Matrix.SpecialLinearGroup.map (algebraMap (ZMod p) L) M : SL(2, L)) :
            Matrix (Fin 2) (Fin 2) L).trace ^ 2 = 4 := by
          rw [htr_map, ← map_pow, hsq, map_ofNat]
        exact (eq_one_or_isParabolic_of_trace_sq_eq_four hsqL).resolve_left hι1
  let _ : MulAction H (OnePoint L) := MulAction.compHom (OnePoint L) (ιPSL.comp H.subtype)
  let S : Set (OnePoint L) := { x : OnePoint L | ∃ g : H, g ≠ 1 ∧ ιPSL g.1 • x = x }
  have hS_fin : S.Finite := by
    have hsub : S ⊆ ⋃ g ∈ ({ g : H | g ≠ 1 } : Set H), MulAction.fixedBy (OnePoint L) g := by
      intro x ⟨g, hg1, hgx⟩; exact Set.mem_biUnion hg1 hgx
    refine Set.Finite.subset (Set.Finite.biUnion (Set.toFinite _) fun g hg ↦ ?_) hsub
    have hιg_ne1 : ιPSL g.1 ≠ 1 := fun h ↦
      hg (Subtype.ext (hι_inj (h.trans (map_one ιPSL).symm)))
    have hpair := Matrix.SpecialLinearGroup.natCard_fixedBy_eq_one_or_two_algClosed hιg_ne1
    have hcard_pos : 0 < Nat.card (MulAction.fixedBy (OnePoint L) (ιPSL g.1)) := by
      by_cases hp_par : IsParabolic (ιPSL g.1)
      · rw [hpair.1 hp_par]; omega
      · rw [hpair.2 hp_par]; omega
    exact Set.finite_of_ncard_pos (by rwa [← Nat.card_coe_set_eq])
  let _ : Finite S := hS_fin.to_subtype
  let _ : MulAction H S :=
    { smul := fun g x ↦ ⟨ιPSL g.1 • x.1, by
        obtain ⟨h, hh1, hhx⟩ := x.2
        refine ⟨g * h * g⁻¹, fun h1 ↦ hh1 (by
          calc h = g⁻¹ * (g * h * g⁻¹) * g := by group
            _ = 1 := by rw [h1]; group), ?_⟩
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_smul,
          inv_smul_smul, hhx]⟩
      one_smul := fun x ↦ Subtype.ext (by change ιPSL (1 : H).1 • x.1 = x.1; simp)
      mul_smul := fun g₁ g₂ x ↦ Subtype.ext (by
        change ιPSL (g₁ * g₂ : H).1 • x.1 = ιPSL g₁.1 • ιPSL g₂.1 • x.1
        simp [mul_smul]) }
  have hS_fix2 : ∀ g : H, g ≠ 1 → Nat.card (MulAction.fixedBy S g) = 2 := by
    intro g hg1
    have hcongr : Nat.card (MulAction.fixedBy S g) =
        Nat.card (MulAction.fixedBy (OnePoint L) (ιPSL g.1)) :=
      Nat.card_congr (Equiv.ofBijective
        (fun x : MulAction.fixedBy S g ↦
          (⟨x.1.1, congrArg Subtype.val x.2⟩ : MulAction.fixedBy (OnePoint L) (ιPSL g.1)))
        ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg
          (fun z : MulAction.fixedBy (OnePoint L) (ιPSL g.1) ↦ z.1) h)),
         fun ⟨x, hx⟩ ↦ ⟨⟨⟨x, g, hg1, hx⟩, Subtype.ext hx⟩, rfl⟩⟩)
    rw [hcongr]
    have hι_ne : ιPSL g.1 ≠ 1 := fun h ↦
      hg1 (Subtype.ext (hι_inj (h.trans (map_one ιPSL).symm)))
    exact (Matrix.SpecialLinearGroup.natCard_fixedBy_eq_one_or_two_algClosed hι_ne).2
      (mt (hpar_iff g.1).mp (hno_par g hg1))
  have hS_act : ∀ x : S, ∃ g : H, g ≠ 1 ∧ g • x = x := fun x ↦ by
    obtain ⟨g, hg1, hgx⟩ := x.2
    exact ⟨g, hg1, Subtype.ext hgx⟩
  rcases Matrix.SpecialLinearGroup.exists_stab_index_le_two_or_card_le_sixty_of_fixedBy_two
      hS_fix2 hS_act with hle60 | ⟨x, hidx2⟩
  · rw [← Nat.card_eq_fintype_card] at hle60
    omega
  · let K_sub : Subgroup H := MulAction.stabilizer H x
    let K : Subgroup PSL(2, ZMod p) := K_sub.map H.subtype
    refine ⟨x.1, K, Subgroup.map_subtype_le K_sub, ?_, ?_⟩
    · have hmul := Subgroup.card_mul_index K_sub
      have hcard_eq : Nat.card K_sub = Nat.card K :=
        Nat.card_congr (Equiv.ofBijective
          (fun k : K_sub ↦ (⟨k.1.1, Subgroup.mem_map_of_mem H.subtype k.2⟩ : K))
          ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : K ↦ z.1) h)),
           fun ⟨_, y, hy, h⟩ ↦ ⟨⟨y, hy⟩, Subtype.ext h⟩⟩)
      rw [hcard_eq] at hmul
      calc Nat.card H = Nat.card K * K_sub.index := hmul.symm
        _ ≤ Nat.card K * 2 := Nat.mul_le_mul_left _ hidx2
        _ = 2 * Nat.card K := mul_comm _ _
    · rintro _ ⟨g, hgK, rfl⟩
      exact congrArg Subtype.val hgK

private lemma borel_conj_diag_order_dvd {p : ℕ} [hp : Fact p.Prime]
    {P B₀ : SL(2, AlgebraicClosure (ZMod p))} {A₀ : SL(2, ZMod p)}
    (hB₀_eq : B₀ =
      P * Matrix.SpecialLinearGroup.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) A₀ * P⁻¹)
    (hB₀_10 : (B₀ : Matrix (Fin 2) (Fin 2) (AlgebraicClosure (ZMod p))) 1 0 = 0) :
    orderOf ((B₀ : Matrix (Fin 2) (Fin 2) (AlgebraicClosure (ZMod p))) 0 0) ∣ p - 1 ∨
      orderOf ((B₀ : Matrix (Fin 2) (Fin 2) (AlgebraicClosure (ZMod p))) 0 0) ∣ p + 1 := by
  let L := AlgebraicClosure (ZMod p)
  set lam : L := (B₀ : Matrix (Fin 2) (Fin 2) L) 0 0
  have hB₀_11 : (B₀ : Matrix (Fin 2) (Fin 2) L) 1 1 = lam⁻¹ := by
    have hdet := B₀.det_coe
    rw [Matrix.det_fin_two, hB₀_10, mul_zero, sub_zero] at hdet
    have hlam_ne0 : lam ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    exact mul_left_cancel₀ hlam_ne0 (by rw [hdet, mul_inv_cancel₀ hlam_ne0])
  have hlam_ne0 : lam ≠ 0 := by
    have hdet := B₀.det_coe
    rw [Matrix.det_fin_two, hB₀_10, mul_zero, sub_zero] at hdet
    exact left_ne_zero_of_mul_eq_one hdet
  have htr_lam : (B₀ : Matrix (Fin 2) (Fin 2) L).trace = lam + lam⁻¹ := by
    rw [Matrix.trace_fin_two, hB₀_11]
  set t₀ : ZMod p := (A₀ : Matrix (Fin 2) (Fin 2) (ZMod p)).trace
  set t : L := algebraMap (ZMod p) L t₀
  have htr_eq : (B₀ : Matrix (Fin 2) (Fin 2) L).trace = t := by
    have hmat : (B₀ : Matrix (Fin 2) (Fin 2) L) =
        (P : Matrix (Fin 2) (Fin 2) L) *
          (Matrix.SpecialLinearGroup.map (algebraMap (ZMod p) L) A₀ :
            Matrix (Fin 2) (Fin 2) L) *
          ((P⁻¹ : SL(2, L)) : Matrix (Fin 2) (Fin 2) L) := by
      rw [hB₀_eq, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    have hPinv : ((P⁻¹ : SL(2, L)) : Matrix (Fin 2) (Fin 2) L) *
        (P : Matrix (Fin 2) (Fin 2) L) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    rw [hmat, Matrix.trace_mul_cycle, hPinv, one_mul, Matrix.trace_fin_two,
      Matrix.SpecialLinearGroup.map_apply_coe]
    simp [t, t₀, Matrix.trace_fin_two]
  have hquad : lam ^ 2 - t * lam + 1 = 0 := by
    have h1 : lam + lam⁻¹ = t := htr_lam.symm.trans htr_eq
    field_simp [hlam_ne0] at h1 ⊢
    linear_combination h1
  have ht_pow : t ^ p = t := by dsimp only [t]; rw [← map_pow, ZMod.pow_card t₀]
  have hquad_p : (lam ^ p) ^ 2 - t * (lam ^ p) + 1 = 0 := by
    have h0 : (lam ^ 2 - t * lam + 1) ^ p = 0 := by rw [hquad, zero_pow hp.1.ne_zero]
    rw [add_pow_char, sub_pow_char, one_pow, mul_pow, ht_pow, ← pow_mul, mul_comm 2 p,
      pow_mul] at h0
    exact h0
  have hfact : (lam ^ p - lam) * (lam ^ p - lam⁻¹) = 0 := by
    have h1 : lam + lam⁻¹ = t := htr_lam.symm.trans htr_eq
    calc (lam ^ p - lam) * (lam ^ p - lam⁻¹)
        = (lam ^ p) ^ 2 - (lam + lam⁻¹) * (lam ^ p) + lam * lam⁻¹ := by ring
      _ = (lam ^ p) ^ 2 - t * (lam ^ p) + 1 := by rw [h1, mul_inv_cancel₀ hlam_ne0]
      _ = 0 := hquad_p
  rcases mul_eq_zero.mp hfact with hsub | hsub
  · left
    have hlam_p : lam ^ p = lam := sub_eq_zero.mp hsub
    have hlam_p1 : lam ^ (p - 1) = 1 := mul_right_cancel₀ hlam_ne0 (by
      rw [← pow_succ, Nat.sub_add_cancel hp.1.pos, hlam_p, one_mul])
    exact orderOf_dvd_of_pow_eq_one hlam_p1
  · right
    have hlam_p : lam ^ p = lam⁻¹ := sub_eq_zero.mp hsub
    exact orderOf_dvd_of_pow_eq_one (by rw [pow_succ, hlam_p, inv_mul_cancel₀ hlam_ne0])

private lemma natCard_le_succ_of_fix_onePoint_algClosed {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    [DecidableEq (AlgebraicClosure (ZMod p))]
    {K : Subgroup PSL(2, ZMod p)} (hnot_p : ¬ p ∣ Nat.card K)
    {x : OnePoint (AlgebraicClosure (ZMod p))}
    (hfix : ∀ g ∈ K, TauCeti.SpecialLinear.projectiveMap 2
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) g • x = x) :
    2 * Nat.card K ≤ p + 1 := by
  classical
  let L := AlgebraicClosure (ZMod p)
  have _ : NeZero (2 : ZMod p) := neZero_two_zmod hp2
  have _ : NeZero (2 : L) := neZero_two_algClosed p hp2
  let π := QuotientGroup.mk' (Subgroup.center SL(2, ZMod p))
  let K_SL : Subgroup SL(2, ZMod p) := K.comap π
  have hcard_K_SL : Nat.card K_SL = 2 * Nat.card K := by
    have hker_le : π.ker ≤ K_SL := fun x hx ↦ by
      rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp hx]; exact K.one_mem
    have hrel_mul := Subgroup.relIndex_mul_card (H := π.ker) (K := K_SL)
    have hrel_eq : π.ker.relIndex K_SL = Nat.card K := by
      rw [Subgroup.relIndex_ker (K := K_SL) π,
        Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) K]
    have hinf_eq : (π.ker ⊓ K_SL : Subgroup SL(2, ZMod p)) = Subgroup.center SL(2, ZMod p) := by
      rw [inf_eq_left.mpr hker_le, QuotientGroup.ker_mk']
    have hneg_ne : (-1 : SL(2, ZMod p)) ≠ 1 := by
      intro h
      have h00 := congrArg (fun M : SL(2, ZMod p) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0) h
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
        Matrix.neg_apply, Matrix.one_apply_eq] at h00
      exact NeZero.ne (2 : ZMod p) (by linear_combination -h00)
    rw [hrel_eq, hinf_eq, Matrix.SpecialLinearGroup.card_center_eq_two hneg_ne] at hrel_mul
    linarith
  obtain ⟨P, hP⟩ := Matrix.SpecialLinearGroup.exists_conj_borel_of_fix_onePoint (H' := K_SL)
    (x := x) fun h hh ↦ hfix (h : PSL(2, ZMod p)) hh
  let toBorel : K_SL →* TauCeti.SL2Borel L :=
    { toFun := fun A ↦
        ⟨P * Matrix.SpecialLinearGroup.map (algebraMap (ZMod p) L) A.1 * P⁻¹, hP A.1 A.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun A B ↦ Subtype.ext (by simp only [Subgroup.coe_mul, map_mul]; group) }
  let toUnits : K_SL →* Lˣ := TauCeti.SL2Borel.diag.comp toBorel
  let toField : K_SL →* L := (Units.coeHom L).comp toUnits
  have htoField_inj : Function.Injective toField := by
    rw [injective_iff_map_eq_one]
    intro A hA
    have hφu : toUnits A = 1 := Units.ext (by simpa [toField] using hA)
    set B : SL(2, L) := (toBorel A).1
    have hB10 : (B : Matrix (Fin 2) (Fin 2) L) 1 0 = 0 :=
      TauCeti.SL2Borel.apply_one_zero (toBorel A)
    have hB00 : (B : Matrix (Fin 2) (Fin 2) L) 0 0 = 1 := by
      have := congrArg Units.val hφu; simpa [toUnits, TauCeti.SL2Borel.diag_val, B] using this
    have hB11 : (B : Matrix (Fin 2) (Fin 2) L) 1 1 = 1 := by
      have hdet := B.det_coe
      rw [Matrix.det_fin_two, hB10, hB00, one_mul, mul_zero, sub_zero] at hdet; exact hdet
    have hB_trans : B = Matrix.SpecialLinearGroup.transvection (zero_ne_one' (Fin 2))
        ((B : Matrix (Fin 2) (Fin 2) L) 0 1) := by
      apply Subtype.ext; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.SpecialLinearGroup.transvection_coe, hB00, hB10, hB11]
    have hB_pow : B ^ p = 1 := by
      have hpow : ∀ n : ℕ, B ^ n = Matrix.SpecialLinearGroup.transvection (zero_ne_one' (Fin 2))
          ((n : L) * (B : Matrix (Fin 2) (Fin 2) L) 0 1) := by
        intro n; induction n with
        | zero => simp [Matrix.SpecialLinearGroup.transvection_coeff_zero]
        | succ n ih =>
          rw [pow_succ, ih]; nth_rw 2 [hB_trans]; rw [← Matrix.SpecialLinearGroup.transvection_add]
          congr 1; push_cast; ring
      rw [hpow p, CharP.cast_eq_zero L p, zero_mul,
        Matrix.SpecialLinearGroup.transvection_coeff_zero]
    have hconj_pow :
        P * Matrix.SpecialLinearGroup.map (algebraMap (ZMod p) L) (A.1 ^ p) * P⁻¹ = 1 := by
      have h1 : ∀ n : ℕ,
          (P * Matrix.SpecialLinearGroup.map (algebraMap (ZMod p) L) A.1 * P⁻¹) ^ n =
            P * Matrix.SpecialLinearGroup.map (algebraMap (ZMod p) L) (A.1 ^ n) * P⁻¹ := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, ih, pow_succ, map_mul]; group
      rw [← h1 p]; exact hB_pow
    have hmap_pow : Matrix.SpecialLinearGroup.map (algebraMap (ZMod p) L) (A.1 ^ p) = 1 := by
      calc Matrix.SpecialLinearGroup.map (algebraMap (ZMod p) L) (A.1 ^ p)
          = P⁻¹ * (P * Matrix.SpecialLinearGroup.map (algebraMap (ZMod p) L) (A.1 ^ p) * P⁻¹) *
              P := by group
        _ = 1 := by rw [hconj_pow]; group
    have hA_pow : A.1 ^ p = 1 :=
      Matrix.SpecialLinearGroup.map_injective (algebraMap (ZMod p) L).injective
        (hmap_pow.trans (map_one _).symm)
    let kA : K := ⟨(A.1 : PSL(2, ZMod p)), A.2⟩
    have hkA_pow : kA ^ p = 1 := Subtype.ext (by
      change (A.1 : PSL(2, ZMod p)) ^ p = 1
      rw [← QuotientGroup.mk_pow, hA_pow, QuotientGroup.mk_one])
    have hkA_ord1 : orderOf kA = 1 := by
      have hdvd_p : orderOf kA ∣ p := orderOf_dvd_of_pow_eq_one hkA_pow
      have hdvd_K : orderOf kA ∣ Nat.card K := by
        rw [Nat.card_eq_fintype_card]; exact orderOf_dvd_card
      rcases (Nat.dvd_prime hp.1).mp hdvd_p with h1 | hp_eq
      · exact h1
      · exfalso; exact hnot_p (dvd_trans hp_eq.symm.dvd hdvd_K)
    have hπA_eq1 : (A.1 : PSL(2, ZMod p)) = 1 :=
      congrArg Subtype.val (orderOf_eq_one_iff.mp hkA_ord1)
    rw [QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
      at hπA_eq1
    rcases hπA_eq1 with h1 | hneg
    · exact Subtype.ext h1
    · exfalso
      have hB_neg : B = -1 := by
        change (P * Matrix.SpecialLinearGroup.map (algebraMap (ZMod p) L) A.1 * P⁻¹ :
          SL(2, L)) = -1
        have hmap_neg :
            Matrix.SpecialLinearGroup.map (algebraMap (ZMod p) L) (-1 : SL(2, ZMod p)) = -1 := by
          apply Subtype.ext; ext i j
          by_cases hij : i = j <;> simp [Matrix.SpecialLinearGroup.map_apply_coe, hij]
        rw [hneg, hmap_neg, mul_neg, neg_mul, mul_one, mul_inv_cancel]
      rw [hB_neg] at hB00
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq] at hB00
      exact NeZero.ne (2 : L) (by linear_combination -hB00)
  have _ : Finite K_SL := inferInstance
  have _ : IsCyclic K_SL := isCyclic_of_injective_ringHom toField htoField_inj
  obtain ⟨A₀, hgen⟩ := IsCyclic.exists_generator (α := K_SL)
  have hord_A₀ : orderOf A₀ = Nat.card K_SL := orderOf_eq_card_of_forall_mem_zpowers hgen
  have hord_lam : orderOf (toField A₀) = Nat.card K_SL := by
    rw [← hord_A₀]; exact orderOf_injective toField htoField_inj A₀
  have hlam_eq : toField A₀ = ((toBorel A₀).1 : Matrix (Fin 2) (Fin 2) L) 0 0 := by
    change ((TauCeti.SL2Borel.diag (toBorel A₀) : Lˣ) : L) = _
    rw [TauCeti.SL2Borel.diag_val]
  have hdvd_pm := borel_conj_diag_order_dvd (P := P) (B₀ := (toBorel A₀).1) (A₀ := A₀.1)
    rfl (TauCeti.SL2Borel.apply_one_zero (toBorel A₀))
  rw [← hlam_eq, hord_lam] at hdvd_pm
  have hKSL_le : Nat.card K_SL ≤ p + 1 := by
    rcases hdvd_pm with hd1 | hd2
    · have := Nat.le_of_dvd (by omega) hd1; omega
    · exact Nat.le_of_dvd (by omega) hd2
  linarith

/-- **Galois's smallest-index theorem for `PSL(2, ZMod p)` (`p > 11`)**: for every prime
`p > 11`, every proper subgroup `H ≠ ⊤` of `PSL(2, ZMod p)` has index at least `p + 1`. -/
theorem succ_le_index_of_ne_top_zmod {p : ℕ} [hp : Fact p.Prime] (hp11 : 11 < p)
    {H : Subgroup PSL(2, ZMod p)} (hH : H ≠ ⊤) :
    p + 1 ≤ H.index := by
  classical
  have hp2 : 2 < p := by omega
  have hp5 : 5 ≤ p := by omega
  by_cases hdvd : p ∣ Nat.card H
  · exact succ_le_index_of_dvd_card hp2 hH hdvd
  · have hle : p ≤ H.index := le_index_of_ne_top_zmod hp5 hH
    by_contra! hlt
    have hidx_eq : H.index = p := by omega
    have hH_card : Nat.card H = (p ^ 2 - 1) / 2 := by
      have hmul := Subgroup.card_mul_index H
      rw [hidx_eq, natCard_psl2_zmod hp2] at hmul
      exact Nat.eq_of_mul_eq_mul_right hp.1.pos (hmul.trans (mul_comm _ _))
    have hp12 : p ≠ 12 := fun h ↦ absurd (h ▸ hp.1) (by decide)
    have hp13 : 13 ≤ p := by omega
    have h2 : 2 * ((p ^ 2 - 1) / 2) = p ^ 2 - 1 :=
      Nat.mul_div_cancel' (two_dvd_sq_sub_one hp.1 hp2)
    have hgt60 : 60 < Nat.card H := by
      have h169 : 169 ≤ p ^ 2 := by nlinarith
      have h168 : 168 ≤ 2 * ((p ^ 2 - 1) / 2) := by rw [h2]; omega
      rw [hH_card]; omega
    obtain ⟨x, K, hKH, hHK, hfix⟩ := exists_stab_index_le_two_of_not_dvd hp2 hdvd hgt60
    have hK_not_dvd : ¬ p ∣ Nat.card K := fun hd ↦
      hdvd (hd.trans (Subgroup.card_dvd_of_le hKH))
    have hK_le := natCard_le_succ_of_fix_onePoint_algClosed hp2 hK_not_dvd hfix
    have hbad : (p ^ 2 - 1) / 2 ≤ p + 1 := by
      rw [← hH_card]
      exact hHK.trans hK_le
    have h169 : 169 ≤ p ^ 2 := by nlinarith
    have hbad2 : p ^ 2 ≤ 2 * p + 3 := by omega
    nlinarith

end ZModBasics

section SharpnessWitness

private def zmod5A : SL(2, ZMod 5) :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 0 | 0, 1 => 4 | 1, 0 => 1 | 1, 1 => 0, by rw [Matrix.det_fin_two]; decide⟩

private def zmod5B : SL(2, ZMod 5) :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 2 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 3, by rw [Matrix.det_fin_two]; decide⟩

private def zmod5C : SL(2, ZMod 5) :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 2 | 1, 1 => 3, by rw [Matrix.det_fin_two]; decide⟩

private def zmod5VSL : Fin 4 → SL(2, ZMod 5)
  | 0 => 1 | 1 => zmod5A | 2 => zmod5B | 3 => zmod5A * zmod5B

private noncomputable def zmod5HFun (q : Fin 4 × Fin 3) : PSL(2, ZMod 5) :=
  (zmod5VSL q.1 : PSL(2, ZMod 5)) * (zmod5C : PSL(2, ZMod 5)) ^ q.2.1

private lemma zmod5_mk_eq_mk_of_mat {A B : SL(2, ZMod 5)}
    (h : (A : Matrix (Fin 2) (Fin 2) (ZMod 5)) = B) : (A : PSL(2, ZMod 5)) = B :=
  congrArg QuotientGroup.mk (Subtype.ext h)

private lemma zmod5_mk_eq_neg_mk_of_mat {A B : SL(2, ZMod 5)}
    (h : (A : Matrix (Fin 2) (Fin 2) (ZMod 5)) = -B) : (A : PSL(2, ZMod 5)) = B := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [mk_eq_mk_iff]; right
  exact Subtype.ext (by
    rw [Matrix.SpecialLinearGroup.coe_neg]
    exact (neg_neg _).symm.trans (congrArg Neg.neg h).symm)

private lemma zmod5_a_sq : (zmod5A : PSL(2, ZMod 5)) ^ 2 = 1 := by
  rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_one]; exact zmod5_mk_eq_neg_mk_of_mat (by decide)

private lemma zmod5_b_sq : (zmod5B : PSL(2, ZMod 5)) ^ 2 = 1 := by
  rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_one]; exact zmod5_mk_eq_neg_mk_of_mat (by decide)

private lemma zmod5_ba_eq : (zmod5B : PSL(2, ZMod 5)) * zmod5A = zmod5A * zmod5B := by
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]; exact zmod5_mk_eq_neg_mk_of_mat (by decide)

private lemma zmod5_c_cube : (zmod5C : PSL(2, ZMod 5)) ^ 3 = 1 := by
  rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_one]; exact zmod5_mk_eq_mk_of_mat (by decide)

private lemma zmod5_c_conj (i : Fin 4) :
    ∃ i' : Fin 4, (zmod5C : PSL(2, ZMod 5)) * (zmod5VSL i : PSL(2, ZMod 5)) =
      (zmod5VSL i' : PSL(2, ZMod 5)) * zmod5C := by
  fin_cases i
  · exact ⟨0, by simp [zmod5VSL]⟩
  · refine ⟨3, ?_⟩; simpa [zmod5VSL, QuotientGroup.mk_mul, mul_assoc] using
      zmod5_mk_eq_neg_mk_of_mat (A := zmod5C * zmod5A) (B := zmod5A * zmod5B * zmod5C) (by decide)
  · refine ⟨1, ?_⟩; simpa [zmod5VSL, QuotientGroup.mk_mul] using
      zmod5_mk_eq_neg_mk_of_mat (A := zmod5C * zmod5B) (B := zmod5A * zmod5C) (by decide)
  · refine ⟨2, ?_⟩; simpa [zmod5VSL, QuotientGroup.mk_mul] using
      zmod5_mk_eq_mk_of_mat (A := zmod5C * (zmod5A * zmod5B)) (B := zmod5B * zmod5C) (by decide)

private lemma zmod5_c_pow_conj : ∀ (k : ℕ) (i : Fin 4),
    ∃ i' : Fin 4, (zmod5C : PSL(2, ZMod 5)) ^ k * (zmod5VSL i : PSL(2, ZMod 5)) =
      (zmod5VSL i' : PSL(2, ZMod 5)) * (zmod5C : PSL(2, ZMod 5)) ^ k
  | 0, i => ⟨i, by simp⟩
  | k + 1, i => by
    obtain ⟨j, hj⟩ := zmod5_c_pow_conj k i; obtain ⟨i', hi'⟩ := zmod5_c_conj j
    exact ⟨i', by rw [pow_succ', mul_assoc, hj, ← mul_assoc, hi', mul_assoc, ← pow_succ']⟩

private lemma zmod5_v_mul (i₁ i₂ : Fin 4) :
    ∃ i₃ : Fin 4, (zmod5VSL i₁ : PSL(2, ZMod 5)) * (zmod5VSL i₂ : PSL(2, ZMod 5)) =
      (zmod5VSL i₃ : PSL(2, ZMod 5)) := by
  have ha2 : (zmod5A : PSL(2, ZMod 5)) * zmod5A = 1 := by simpa [sq] using zmod5_a_sq
  have hb2 : (zmod5B : PSL(2, ZMod 5)) * zmod5B = 1 := by simpa [sq] using zmod5_b_sq
  fin_cases i₁
  · exact ⟨i₂, by simp [zmod5VSL]⟩
  · fin_cases i₂
    · exact ⟨1, by simp [zmod5VSL]⟩
    · exact ⟨0, by simp [zmod5VSL, ha2]⟩
    · exact ⟨3, by simp [zmod5VSL, QuotientGroup.mk_mul]⟩
    · exact ⟨2, by simp [zmod5VSL, QuotientGroup.mk_mul, ← mul_assoc, ha2]⟩
  · fin_cases i₂
    · exact ⟨2, by simp [zmod5VSL]⟩
    · exact ⟨3, by simp [zmod5VSL, QuotientGroup.mk_mul, zmod5_ba_eq]⟩
    · exact ⟨0, by simp [zmod5VSL, hb2]⟩
    · exact ⟨1, by simp only [zmod5VSL, QuotientGroup.mk_mul]; rw [← mul_assoc, zmod5_ba_eq,
        mul_assoc, hb2, mul_one]⟩
  · fin_cases i₂
    · exact ⟨3, by simp [zmod5VSL]⟩
    · exact ⟨2, by simp only [zmod5VSL, QuotientGroup.mk_mul]; rw [mul_assoc, zmod5_ba_eq,
        ← mul_assoc, ha2, one_mul]⟩
    · exact ⟨1, by simp only [zmod5VSL, QuotientGroup.mk_mul]; rw [mul_assoc, hb2, mul_one]⟩
    · exact ⟨0, by simp only [zmod5VSL, QuotientGroup.mk_mul, QuotientGroup.mk_one]; rw [mul_assoc,
        ← mul_assoc (zmod5B : PSL(2, ZMod 5)), zmod5_ba_eq,
        mul_assoc (zmod5A : PSL(2, ZMod 5)) zmod5B zmod5B, hb2, mul_one, ha2]⟩

private lemma zmod5_v_inv (i : Fin 4) :
    (zmod5VSL i : PSL(2, ZMod 5))⁻¹ = (zmod5VSL i : PSL(2, ZMod 5)) := by
  have ha2 : (zmod5A : PSL(2, ZMod 5)) * zmod5A = 1 := by simpa [sq] using zmod5_a_sq
  have hb2 : (zmod5B : PSL(2, ZMod 5)) * zmod5B = 1 := by simpa [sq] using zmod5_b_sq
  apply inv_eq_of_mul_eq_one_right
  fin_cases i
  · simp [zmod5VSL]
  · exact ha2
  · exact hb2
  · simp only [zmod5VSL, QuotientGroup.mk_mul]; rw [mul_assoc,
      ← mul_assoc (zmod5B : PSL(2, ZMod 5)), zmod5_ba_eq,
      mul_assoc (zmod5A : PSL(2, ZMod 5)) zmod5B zmod5B, hb2, mul_one, ha2]

private lemma zmod5_c_pow_mod (n : ℕ) :
    (zmod5C : PSL(2, ZMod 5)) ^ n = (zmod5C : PSL(2, ZMod 5)) ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3]; rw [pow_add, pow_mul, zmod5_c_cube, one_pow, one_mul]

private lemma zmod5_sl_ne_mk {A B : SL(2, ZMod 5)}
    (h1 : (A : Matrix (Fin 2) (Fin 2) (ZMod 5)) ≠ B)
    (h2 : (A : Matrix (Fin 2) (Fin 2) (ZMod 5)) ≠ -B) :
    (A : PSL(2, ZMod 5)) ≠ B := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro hEq; rw [mk_eq_mk_iff] at hEq
  rcases hEq with h | h
  · exact h1 (congrArg (fun M : SL(2, ZMod 5) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod 5))) h.symm)
  · have hneg := congrArg (fun M : SL(2, ZMod 5) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod 5))) h.symm
    exact h2 (by simpa [neg_eq_iff_eq_neg] using hneg)

private lemma zmod5_v_eq_c_pow_iff (i : Fin 4) (k : Fin 3) :
    (zmod5VSL i : PSL(2, ZMod 5)) = (zmod5C : PSL(2, ZMod 5)) ^ k.1 → i = 0 ∧ k = 0 := by
  intro hEq; fin_cases k
  · refine ⟨?_, rfl⟩; rw [pow_zero, ← QuotientGroup.mk_one] at hEq; fin_cases i
    · rfl
    all_goals exact absurd hEq (zmod5_sl_ne_mk (by decide) (by decide))
  · exfalso; rw [pow_one] at hEq
    fin_cases i <;> exact absurd hEq (zmod5_sl_ne_mk (by decide) (by decide))
  · exfalso; rw [← QuotientGroup.mk_pow] at hEq
    fin_cases i <;> exact absurd hEq (zmod5_sl_ne_mk (by decide) (by decide))

private lemma zmod5HFun_injective : Function.Injective zmod5HFun := by
  rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ hEq
  dsimp only [zmod5HFun] at hEq
  have h1 : (zmod5VSL i₂ : PSL(2, ZMod 5))⁻¹ * (zmod5VSL i₁ : PSL(2, ZMod 5)) =
      (zmod5C : PSL(2, ZMod 5)) ^ k₂.1 * ((zmod5C : PSL(2, ZMod 5)) ^ k₁.1)⁻¹ := by
    calc (zmod5VSL i₂ : PSL(2, ZMod 5))⁻¹ * (zmod5VSL i₁ : PSL(2, ZMod 5))
        = (zmod5VSL i₂ : PSL(2, ZMod 5))⁻¹ *
            ((zmod5VSL i₁ : PSL(2, ZMod 5)) * (zmod5C : PSL(2, ZMod 5)) ^ k₁.1) *
            ((zmod5C : PSL(2, ZMod 5)) ^ k₁.1)⁻¹ := by group
      _ = (zmod5C : PSL(2, ZMod 5)) ^ k₂.1 * ((zmod5C : PSL(2, ZMod 5)) ^ k₁.1)⁻¹ := by
            rw [hEq]; group
  rw [zmod5_v_inv] at h1
  obtain ⟨i₃, hi₃⟩ := zmod5_v_mul i₂ i₁
  have hcinv : ((zmod5C : PSL(2, ZMod 5)) ^ k₁.1)⁻¹ = (zmod5C : PSL(2, ZMod 5)) ^ (3 - k₁.1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, Nat.add_sub_cancel' (le_of_lt k₁.2), zmod5_c_cube]
  rw [hi₃, hcinv, ← pow_add, zmod5_c_pow_mod] at h1
  let kdiff : Fin 3 := ⟨(k₂.1 + (3 - k₁.1)) % 3, Nat.mod_lt _ (by decide)⟩
  obtain ⟨_, hkdiff0⟩ := zmod5_v_eq_c_pow_iff i₃ kdiff h1
  have hk_eq : k₁ = k₂ := by
    have hk_mod : (k₂.1 + (3 - k₁.1)) % 3 = 0 := congrArg Fin.val hkdiff0
    ext; omega
  subst hk_eq
  have hi_eq : (zmod5VSL i₁ : PSL(2, ZMod 5)) = (zmod5VSL i₂ : PSL(2, ZMod 5)) :=
    mul_right_cancel hEq
  have hi₁₂ : i₁ = i₂ := by
    fin_cases i₁ <;> fin_cases i₂
    all_goals first | rfl | exact absurd hi_eq (zmod5_sl_ne_mk (by decide) (by decide))
  exact Prod.ext hi₁₂ rfl

/-- **Sharpness witness at `p = 5`**: `PSL(2, ZMod 5)` possesses a proper subgroup `H ≠ ⊤` of
index `5` (isomorphic to `A₄`, of order `12`). -/
theorem exists_subgroup_index_five_zmod_five :
    ∃ H : Subgroup PSL(2, ZMod 5), H ≠ ⊤ ∧ H.index = 5 := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let H : Subgroup PSL(2, ZMod 5) :=
    { carrier := Set.range zmod5HFun
      one_mem' := ⟨(0, 0), by simp [zmod5HFun, zmod5VSL]⟩
      mul_mem' := by
        rintro _ _ ⟨⟨i₁, k₁⟩, rfl⟩ ⟨⟨i₂, k₂⟩, rfl⟩
        obtain ⟨j, hj⟩ := zmod5_c_pow_conj k₁.1 i₂
        obtain ⟨i₃, hi₃⟩ := zmod5_v_mul i₁ j
        refine ⟨(i₃, ⟨(k₁.1 + k₂.1) % 3, Nat.mod_lt _ (by decide)⟩), ?_⟩
        dsimp only [zmod5HFun]
        rw [← zmod5_c_pow_mod, pow_add, ← mul_assoc, ← hi₃]
        simp only [mul_assoc]
        rw [← mul_assoc ((zmod5C : PSL(2, ZMod 5)) ^ k₁.1), hj, mul_assoc]
      inv_mem' := by
        rintro _ ⟨⟨i, k⟩, rfl⟩
        have hcinv : ((zmod5C : PSL(2, ZMod 5)) ^ k.1)⁻¹ =
            (zmod5C : PSL(2, ZMod 5)) ^ (3 - k.1) := by
          apply inv_eq_of_mul_eq_one_right
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt k.2), zmod5_c_cube]
        obtain ⟨j, hj⟩ := zmod5_c_pow_conj (3 - k.1) i
        refine ⟨(j, ⟨(3 - k.1) % 3, Nat.mod_lt _ (by decide)⟩), ?_⟩
        dsimp only [zmod5HFun]
        rw [← zmod5_c_pow_mod, ← hj, ← hcinv, _root_.mul_inv_rev, zmod5_v_inv] }
  have hH_card : Nat.card H = 12 := by
    have heqv : Fin 4 × Fin 3 ≃ H :=
      Equiv.ofBijective (fun q ↦ ⟨zmod5HFun q, ⟨q, rfl⟩⟩)
        ⟨fun _ _ h ↦ zmod5HFun_injective (congrArg Subtype.val h),
         fun ⟨_, q, hq⟩ ↦ ⟨q, Subtype.ext hq⟩⟩
    rw [← Nat.card_congr heqv, Nat.card_prod, Nat.card_fin, Nat.card_fin]
  have hG_card : Nat.card PSL(2, ZMod 5) = 60 := by
    rw [natCard_psl2_zmod (p := 5) (by decide)]; decide
  have hidx : H.index = 5 := by
    have hmul := Subgroup.card_mul_index H
    rw [hH_card, hG_card] at hmul; omega
  exact ⟨H, fun htop ↦ by rw [htop, Subgroup.index_top] at hidx; omega, hidx⟩

end SharpnessWitness

end Matrix.ProjectiveSpecialLinearGroup
