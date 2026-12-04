module

public import PaperLib.RingTheory.Noncommutative.CentrallyEssential.NonUnital
public import PaperLib.RingTheory.Noncommutative.CentrallyEssential.ClassicalFraction
public import PaperLib.RingTheory.Noncommutative.CentrallyEssential.SemigroupDelta

import PaperLib.Algebra.MonoidAlgebra.ConnellArtinian
import PaperLib.FieldTheory.IsAlgClosed.Steinitz
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import TauCeti.Algebra.MonoidAlgebra.CosetBasis
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# Centrally Essential Group Algebras and Semigroup-Algebra Transfers

This module develops the theory of centrally essential group algebras and cancellative semigroup
algebras following Markov–Tuganbaev, Passman (1977, Thm. 4.2.12, Lemma 4.4.4), and Okniński
(1991, Chapter 9):

1. **FC-group necessity**: if `MonoidAlgebra R G` is centrally essential over a nontrivial
   associative unital ring `R`, then `G` is an FC-group; over a field `F` with torsion-free
   `Group.fcCenter G`, `MonoidAlgebra F G` and `G` are commutative.
2. **Semiprimeness in characteristic zero**: for any field `F` of characteristic `0` and group `G`,
   `MonoidAlgebra F G` is semiprime, so any centrally essential group algebra over `F` is
   commutative.
3. **Passman's central denominator theorem**: when `G` is an FC-group and `F` is a field, every
   `b ∈ (MonoidAlgebra F G)⁰` admits `x ∈ (MonoidAlgebra F G)⁰` with
   `b * x ∈ Subring.center (MonoidAlgebra F G)` and `x * b = b * x`, yielding both Ore conditions
   and an `OreLocalization.OreSet` structure on `(MonoidAlgebra F G)⁰`.
4. **Classical quotient characterization and semigroup transfer**: over an FC-group `G` and field
   `F`, `MonoidAlgebra F G` is centrally essential iff any right Ore localization at
   `(MonoidAlgebra F G)⁰` is centrally essential. Over a cancellative semigroup `S` with right
   group of fractions `G`, we transfer semiprimeness, central essentiality, and central
   denominators.

## Main definitions

* `PaperLib.MonoidAlgebra.oreSetNonZeroDivisorsOfIsFCGroup`.

## Main results

* `PaperLib.MonoidAlgebra.isFCGroup_of_isCentrallyEssential`,
  `PaperLib.MonoidAlgebra.mul_comm_of_isMulTorsionFree_fcCenter_of_isCentrallyEssential`,
  `PaperLib.MonoidAlgebra.group_mul_comm_of_isMulTorsionFree_fcCenter_of_isCentrallyEssential`.
* `PaperLib.MonoidAlgebra.isSemiprimeRing_of_charZero`,
  `PaperLib.MonoidAlgebra.mul_comm_of_isCentrallyEssential_of_charZero`,
  `PaperLib.MonoidAlgebra.group_mul_comm_of_isCentrallyEssential_of_charZero`.
* `PaperLib.MonoidAlgebra.exists_regular_mul_mem_center_of_isFCGroup`,
  `PaperLib.MonoidAlgebra.satisfiesRightOre_nonZeroDivisors_of_isFCGroup`,
  `PaperLib.MonoidAlgebra.satisfiesLeftOre_nonZeroDivisors_of_isFCGroup`.
* `PaperLib.MonoidAlgebra.isCentrallyEssential_iff_of_isRightOreLocalization`,
  `PaperLib.MonoidAlgebra.isSemiprimeRing_semigroup_iff_group`,
  `PaperLib.MonoidAlgebra.isCentrallyEssential_semigroup_iff_group`,
  `PaperLib.MonoidAlgebra.isFCGroup_of_isRightClassicalQuotient_semigroup`,
  `PaperLib.MonoidAlgebra.isCentrallyEssential_semigroup_of_isRightClassicalQuotient`.

## References

* D. S. Passman, *The Algebraic Structure of Group Rings*, Wiley-Interscience, 1977.
* J. Okniński, *Semigroup Algebras*, Marcel Dekker, 1991, Chapter 9.
* V. T. Markov and A. A. Tuganbaev, *Centrally essential group algebras*, J. Algebra **512**
  (2018), 109–118.
-/

public section

open scoped nonZeroDivisors Cardinal Polynomial

namespace PaperLib

namespace MonoidAlgebra

open _root_.MonoidAlgebra

/-! ### 1. Centrally essential group algebras force FC-groups -/

section FCGroupNecessity

/-- If the group ring `MonoidAlgebra R G` over a nontrivial associative unital ring `R` is
centrally essential, then `G` is an FC-group. -/
theorem isFCGroup_of_isCentrallyEssential {R G : Type*} [Ring R] [Nontrivial R] [Group G]
    (hce : NonUnitalRing.IsCentrallyEssential (MonoidAlgebra R G)) : Group.IsFCGroup G := by
  rw [Group.isFCGroup_iff]
  intro g
  obtain ⟨x, hxZ, hgxZ, hgx0⟩ :=
    NonUnitalRing.isCentrallyEssential_iff_forall_ne_zero.mp hce
      (single g (1 : R)) (single_ne_zero.mpr one_ne_zero)
  have hxZ' : x ∈ NonUnitalSubring.center (MonoidAlgebra R G) := by
    rw [← Subring.toNonUnitalSubring_center]; exact hxZ
  have hgxZ' : single g (1 : R) * x ∈ NonUnitalSubring.center (MonoidAlgebra R G) := by
    rw [← Subring.toNonUnitalSubring_center]; exact hgxZ
  obtain ⟨h, hh⟩ := Finsupp.support_nonempty_iff.mpr (coeff_injective.ne hgx0)
  have hh_fc : h ∈ Group.fcCenter G := Semigroup.mem_fcCenter_iff_group.mp
    (support_subset_semigroupFcCenter_of_mem_center hgxZ' hh)
  have hgh_coeff : x.coeff (g⁻¹ * h) ≠ 0 := by
    have hmem := Finsupp.mem_support_iff.mp hh
    rwa [coeff_single_mul_apply, one_mul] at hmem
  have hgh_fc : g⁻¹ * h ∈ Group.fcCenter G := Semigroup.mem_fcCenter_iff_group.mp
    (support_subset_semigroupFcCenter_of_mem_center hxZ'
      (Finsupp.mem_support_iff.mpr hgh_coeff))
  have hg_fc : g ∈ Group.fcCenter G :=
    (show h * (g⁻¹ * h)⁻¹ = g by group) ▸
      (Group.fcCenter G).mul_mem hh_fc ((Group.fcCenter G).inv_mem hgh_fc)
  have hcarr : (ConjClasses.mk g).carrier = conjugatesOf g := by
    ext k; rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]
    rfl
  rw [hcarr]
  exact Group.mem_fcCenter_iff.mp hg_fc

/-- Over a field `F`, if `Group.fcCenter G` is torsion-free and `MonoidAlgebra F G` is centrally
essential, then `MonoidAlgebra F G` is commutative. -/
theorem mul_comm_of_isMulTorsionFree_fcCenter_of_isCentrallyEssential {F G : Type*}
    [Field F] [Group G] [IsMulTorsionFree ↥(Group.fcCenter G)]
    [NonUnitalRing.IsCentrallyEssential (MonoidAlgebra F G)] (a b : MonoidAlgebra F G) :
    a * b = b * a := by
  have hprime : IsPrimeRing (MonoidAlgebra F G) :=
    isPrimeRing_iff_isMulTorsionFree_fcCenter.mpr ⟨inferInstance, inferInstance⟩
  have hsp : IsSemiprimeRing (MonoidAlgebra F G) := IsPrimeRing.toIsSemiprimeRing
  exact NonUnitalRing.IsCentrallyEssential.mul_comm_of_isSemiprimeRing a b

/-- Over a field `F`, if `Group.fcCenter G` is torsion-free and `MonoidAlgebra F G` is centrally
essential, then `G` is commutative. -/
theorem group_mul_comm_of_isMulTorsionFree_fcCenter_of_isCentrallyEssential (F : Type*)
    {G : Type*} [Field F] [Group G] [IsMulTorsionFree ↥(Group.fcCenter G)]
    [NonUnitalRing.IsCentrallyEssential (MonoidAlgebra F G)] (x y : G) : x * y = y * x := by
  have hcomm := mul_comm_of_isMulTorsionFree_fcCenter_of_isCentrallyEssential
    (single x (1 : F)) (single y (1 : F))
  rw [single_mul_single, single_mul_single, one_mul] at hcomm
  exact single_left_injective one_ne_zero hcomm

end FCGroupNecessity

/-! ### 2. Semiprimeness of group algebras in characteristic zero -/

section CharZeroSemiprime

private noncomputable def starAlg {G : Type*} [Group G]
    (x : MonoidAlgebra ℂ G) : MonoidAlgebra ℂ G :=
  MonoidAlgebra.map (starRingEnd ℂ : ℂ →+ ℂ) (mapDomainAddEquiv ℂ (Equiv.inv G) x)

private lemma coeff_starAlg {G : Type*} [Group G] (x : MonoidAlgebra ℂ G) (g : G) :
    (starAlg x).coeff g = starRingEnd ℂ (x.coeff g⁻¹) := by
  simp [starAlg, Finsupp.equivMapDomain_apply]

private lemma starAlg_involutive {G : Type*} [Group G] (x : MonoidAlgebra ℂ G) :
    starAlg (starAlg x) = x := by
  ext g; simp [coeff_starAlg]

private lemma starAlg_single {G : Type*} [Group G] (g : G) (c : ℂ) :
    starAlg (single g c) = single g⁻¹ (starRingEnd ℂ c) := by
  ext k; rw [coeff_starAlg, coeff_single, coeff_single]
  by_cases h : g = k⁻¹
  · subst h; simp
  · have h' : g⁻¹ ≠ k := fun heq ↦ h (by rw [← heq, inv_inv])
    rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (Ne.symm h'), map_zero]

private lemma starAlg_mul {G : Type*} [Group G] (x y : MonoidAlgebra ℂ G) :
    starAlg (x * y) = starAlg y * starAlg x := by
  have hzero : starAlg (0 : MonoidAlgebra ℂ G) = 0 := by ext g; simp [coeff_starAlg]
  have hadd : ∀ u v : MonoidAlgebra ℂ G, starAlg (u + v) = starAlg u + starAlg v := fun u v ↦ by
    ext g; simp [coeff_starAlg]
  induction x using induction_linear with
  | zero => simp [hzero]
  | add _ _ hx₁ hx₂ => rw [add_mul, hadd, hx₁, hx₂, hadd, mul_add]
  | single g₁ c₁ =>
    induction y using induction_linear with
    | zero => simp [hzero]
    | add _ _ hy₁ hy₂ => rw [mul_add, hadd, hy₁, hy₂, hadd, add_mul]
    | single g₂ c₂ =>
      rw [single_mul_single, starAlg_single, starAlg_single, starAlg_single,
        single_mul_single, mul_inv_rev, map_mul, mul_comm]

private lemma eq_zero_of_mul_starAlg_eq_zero {G : Type*} [Group G] {x : MonoidAlgebra ℂ G}
    (hx : (x * starAlg x).coeff 1 = 0) : x = 0 := by
  classical
  have hsum : (x * starAlg x).coeff 1 =
      ((∑ g ∈ x.coeff.support, Complex.normSq (x.coeff g) : ℝ) : ℂ) := by
    rw [coeff_mul_apply_left, Finsupp.sum]
    push_cast
    exact Finset.sum_congr rfl fun g _ ↦ by rw [coeff_starAlg, mul_one, inv_inv, Complex.mul_conj]
  rw [hsum] at hx
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun g _ ↦ Complex.normSq_nonneg (x.coeff g))).mp
    (Complex.ofReal_injective (hx.trans Complex.ofReal_zero.symm))
  ext g
  by_cases hg : g ∈ x.coeff.support
  · exact Complex.normSq_eq_zero.mp (hzero g hg)
  · exact Finsupp.notMem_support_iff.mp hg

/-- Passman's semiprimeness theorem: for every field `F` of characteristic `0` and every group `G`,
the group algebra `MonoidAlgebra F G` is semiprime. -/
theorem isSemiprimeRing_of_charZero {F G : Type*} [Field F] [CharZero F] [Group G] :
    IsSemiprimeRing (MonoidAlgebra F G) := by
  classical
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]
  intro a ha
  by_contra ha0
  let S : Set F := a.coeff '' (a.coeff.support : Set G)
  let K₀ : Subfield F := Subfield.closure S
  have hK₀_le : #↥K₀ ≤ ℵ₀ := (Subfield.cardinalMk_closure_le_max S).trans
    (max_le (Set.Finite.lt_aleph0 (a.coeff.support.finite_toSet.image a.coeff)).le le_rfl)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ↥K₀
  have htr_le : Field.absTrdeg ↥K₀ ≤ ℵ₀ := by
    rw [Field.absTrdeg_eq_trdeg_rat, ← hs.cardinalMk_eq_trdeg]
    exact (Cardinal.mk_le_of_injective Subtype.val_injective).trans hK₀_le
  have hC_lt : ℵ₀ < Field.absTrdeg ℂ := by
    have hlt : ℵ₀ < #ℂ := by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
    rwa [← IsAlgClosed.cardinalMk_eq_absTrdeg_of_aleph0_lt hlt]
  have hchar : ringChar ↥K₀ = ringChar ℂ := by rw [ringChar.eq ↥K₀ 0, ringChar.eq ℂ 0]
  have htr_lift : Cardinal.lift.{0} (Field.absTrdeg ↥K₀) ≤
      Cardinal.lift.{_} (Field.absTrdeg ℂ) := by
    rw [Cardinal.lift_uzero]
    calc
      Field.absTrdeg ↥K₀ ≤ ℵ₀ := htr_le
      _ = Cardinal.lift.{_} (ℵ₀ : Cardinal.{0}) := Cardinal.lift_aleph0.symm
      _ ≤ Cardinal.lift.{_} (Field.absTrdeg ℂ) := Cardinal.lift_le.mpr hC_lt.le
  obtain ⟨φ⟩ := (IsAlgClosed.nonempty_ringHom_iff_lift_absTrdeg_le ↥K₀ ℂ).mpr ⟨hchar, htr_lift⟩
  let a₀ : MonoidAlgebra ↥K₀ G := ∑ g ∈ a.coeff.support.attach,
    single g.1 ⟨a.coeff g.1, Subfield.subset_closure ⟨g.1, g.2, rfl⟩⟩
  have ha₀_map : mapRingHom G K₀.subtype a₀ = a := by
    rw [map_sum]
    calc
      ∑ g ∈ a.coeff.support.attach, mapRingHom G K₀.subtype
          (single g.1 ⟨a.coeff g.1, Subfield.subset_closure ⟨g.1, g.2, rfl⟩⟩)
        = ∑ g ∈ a.coeff.support.attach, single g.1 (a.coeff g.1) :=
          Finset.sum_congr rfl fun g _ ↦ by simp
      _ = ∑ g ∈ a.coeff.support, single g (a.coeff g) :=
          Finset.sum_attach a.coeff.support (fun g ↦ single g (a.coeff g))
      _ = a := by rw [← Finsupp.sum, sum_coeff_single]
  have ha₀_ne : a₀ ≠ 0 := fun h0 ↦ ha0 (by rw [← ha₀_map, h0, map_zero])
  let aC : MonoidAlgebra ℂ G := mapRingHom G φ a₀
  have haC_ne : aC ≠ 0 := fun h0 ↦
    ha₀_ne (map_injective φ.toAddMonoidHom φ.injective
      (h0.trans (map_zero (mapRingHom G φ)).symm))
  have ha₀_single : ∀ g : G, a₀ * single g 1 * a₀ = 0 := fun g ↦
    map_injective (M := G) K₀.subtype.toAddMonoidHom K₀.subtype_injective <| by
      change mapRingHom G K₀.subtype (a₀ * single g 1 * a₀) = mapRingHom G K₀.subtype 0
      rw [map_mul, map_mul, ha₀_map, mapRingHom_single, map_one, ha (single g 1), map_zero]
  have haC_single : ∀ g : G, aC * single g 1 * aC = 0 := fun g ↦ by
    simpa only [map_mul, mapRingHom_single, map_one, map_zero] using
      congrArg (mapRingHom G φ) (ha₀_single g)
  have haC_all : ∀ r : MonoidAlgebra ℂ G, aC * r * aC = 0 := fun r ↦ by
    induction r using induction_linear with
    | zero => simp
    | add _ _ hu hv => rw [mul_add, add_mul, hu, hv, add_zero]
    | single g c =>
      rw [show single g c = c • single g (1 : ℂ) by rw [smul_single, smul_eq_mul, mul_one],
        mul_smul_comm, smul_mul_assoc, haC_single g, smul_zero]
  let x : MonoidAlgebra ℂ G := aC * starAlg aC
  have hx_star : starAlg x = x := by dsimp only [x]; rw [starAlg_mul, starAlg_involutive]
  have hx_sq : x * x = 0 := by
    calc
      x * x = (aC * starAlg aC * aC) * starAlg aC := by
        dsimp only [x]; rw [mul_assoc (aC * starAlg aC)]
      _ = 0 := by rw [haC_all (starAlg aC), zero_mul]
  have hx0 : x = 0 :=
    eq_zero_of_mul_starAlg_eq_zero (by rw [hx_star, hx_sq, coeff_zero, Finsupp.zero_apply])
  exact haC_ne (eq_zero_of_mul_starAlg_eq_zero
    (by rw [show aC * starAlg aC = x from rfl, hx0, coeff_zero, Finsupp.zero_apply]))

/-- Every centrally essential group algebra over a field of characteristic `0` is commutative. -/
theorem mul_comm_of_isCentrallyEssential_of_charZero {F G : Type*} [Field F] [CharZero F]
    [Group G] [NonUnitalRing.IsCentrallyEssential (MonoidAlgebra F G)] (a b : MonoidAlgebra F G) :
    a * b = b * a := by
  have hsp : IsSemiprimeRing (MonoidAlgebra F G) := isSemiprimeRing_of_charZero
  exact NonUnitalRing.IsCentrallyEssential.mul_comm_of_isSemiprimeRing a b

/-- If `MonoidAlgebra F G` is centrally essential over a field `F` of characteristic `0`, then
`G` is commutative. -/
theorem group_mul_comm_of_isCentrallyEssential_of_charZero (F : Type*) {G : Type*} [Field F]
    [CharZero F] [Group G] [NonUnitalRing.IsCentrallyEssential (MonoidAlgebra F G)] (x y : G) :
    x * y = y * x := by
  have hcomm := mul_comm_of_isCentrallyEssential_of_charZero (single x (1 : F)) (single y (1 : F))
  rw [single_mul_single, single_mul_single, one_mul] at hcomm
  exact single_left_injective one_ne_zero hcomm

end CharZeroSemiprime

/-! ### 3. Passman's central denominator theorem for FC-group algebras -/

section CentralDenominator

private lemma finiteIndex_subgroupOf_center_of_isFCGroup {G : Type*} [Group G]
    [Group.IsFCGroup G] (H : Subgroup G) [Group.FG H] :
    ((Subgroup.center G).subgroupOf H).FiniteIndex := by
  classical
  have hHFC : Group.IsFCGroup H := Group.IsFCGroup.subgroup H
  have hZHfi : (Subgroup.center H).FiniteIndex :=
    @Group.IsFCGroup.hasFiniteIndex_center_of_fg H _ ‹_› hHFC
  have hZHFG : Group.FG (Subgroup.center H) :=
    @Subgroup.fg_of_index_ne_zero H _ (Subgroup.center H) ‹_› hZHfi
  let Z₀ : Subgroup H := (Subgroup.center G).subgroupOf H
  have hZ₀_le : Z₀ ≤ Subgroup.center H := fun z hz ↦
    Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext (Subgroup.mem_center_iff.mp hz y.1)
  let _ : CommGroup ↥(Subgroup.center H) :=
    { (inferInstance : Group ↥(Subgroup.center H)) with
      mul_comm := fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp b.2 a.1) }
  let K : Subgroup (Subgroup.center H) := Z₀.subgroupOf (Subgroup.center H)
  obtain ⟨T, hT⟩ := Group.exists_of_isMulFG (Subgroup.center H)
  have hpow : ∀ t : T, ∃ n : ℕ, 1 ≤ n ∧ (t.1 : Subgroup.center H) ^ n ∈ K := fun t ↦ by
    obtain ⟨n, hn1, hgn⟩ := Group.IsFCGroup.exists_pow_mem_center (t.1.1 : G)
    exact ⟨n, hn1, hgn⟩
  choose n hn1 htn using hpow
  let π := QuotientGroup.mk' K
  have hrep : ∀ z ∈ Subgroup.closure (T : Set (Subgroup.center H)),
      ∃ f : T → ℕ, (∀ t : T, f t < n t) ∧ π z = ∏ t : T, (π t.1) ^ f t := by
    intro z hz
    induction hz using Subgroup.closure_induction with
    | mem x hx =>
      let t₀ : T := ⟨x, hx⟩
      refine ⟨fun t ↦ if t = t₀ then 1 % n t else 0, fun t ↦ by
        dsimp only; split_ifs
        · exact Nat.mod_lt _ (hn1 t)
        · exact hn1 t, ?_⟩
      rw [Finset.prod_eq_single t₀]
      · simp only [↓reduceIte, t₀]
        rcases Nat.eq_or_lt_of_le (hn1 t₀) with hn_eq | hn_gt
        · rw [show 1 % n t₀ = 0 by rw [← hn_eq], pow_zero]
          exact (QuotientGroup.eq_one_iff _).mpr (by simpa [← hn_eq] using htn t₀)
        · rw [Nat.mod_eq_of_lt hn_gt, pow_one]
      · intro t _ htt₀; simp [htt₀]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    | one =>
      refine ⟨fun _ ↦ 0, fun t ↦ hn1 t, ?_⟩
      simp
    | mul _ _ _ _ hx hy =>
      obtain ⟨fx, _, hfx_eq⟩ := hx; obtain ⟨fy, _, hfy_eq⟩ := hy
      refine ⟨fun t ↦ (fx t + fy t) % n t, fun t ↦ Nat.mod_lt _ (hn1 t), ?_⟩
      rw [map_mul, hfx_eq, hfy_eq, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      have hpowK : (π t.1) ^ n t = 1 := by
        rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact htn t
      rw [← pow_add]
      conv_lhs => rw [← Nat.div_add_mod (fx t + fy t) (n t), pow_add, pow_mul, hpowK, one_pow,
        one_mul]
    | inv _ _ hx =>
      obtain ⟨fx, hfx_lt, hfx_eq⟩ := hx
      refine ⟨fun t ↦ (n t - fx t) % n t, fun t ↦ Nat.mod_lt _ (hn1 t), ?_⟩
      rw [map_inv, hfx_eq, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      have hpowK : (π t.1) ^ n t = 1 := by
        rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact htn t
      by_cases h0 : fx t = 0
      · simp [h0]
      · have hlt : n t - fx t < n t := Nat.sub_lt (hn1 t) (Nat.pos_of_ne_zero h0)
        have hsum : fx t + (n t - fx t) % n t = n t := by
          rw [Nat.mod_eq_of_lt hlt]
          have := hfx_lt t
          omega
        exact (eq_inv_of_mul_eq_one_right (by rw [← pow_add, hsum, hpowK])).symm
  have hQfin : Finite (Subgroup.center H ⧸ K) := Finite.of_surjective
      (fun f : ∀ t : T, Fin (n t) ↦ ∏ t : T, (π t.1) ^ (f t).1) fun q ↦ by
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective K q
    obtain ⟨f, hf_lt, hf_eq⟩ := hrep z (hT ▸ Subgroup.mem_top z)
    exact ⟨fun t ↦ ⟨f t, hf_lt t⟩, hf_eq.symm⟩
  have hZ₀_idx : Z₀.index ≠ 0 := by
    rw [← Subgroup.relIndex_mul_index hZ₀_le]
    exact mul_ne_zero (@Subgroup.index_ne_zero_of_finite _ _ K hQfin)
      (@Subgroup.FiniteIndex.index_ne_zero H _ (Subgroup.center H) hZHfi)
  exact ⟨hZ₀_idx⟩

private lemma exists_regular_mul_mem_center_of_fg_isFCGroup {F G : Type*} [Field F] [Group G]
    [Group.IsFCGroup G] (b : MonoidAlgebra F G) (hb : b ∈ (MonoidAlgebra F G)⁰) :
    ∃ x ∈ (MonoidAlgebra F G)⁰, b * x ∈ Subring.center (MonoidAlgebra F G) ∧ x * b = b * x := by
  classical
  let H : Subgroup G := Subgroup.closure (b.coeff.support : Set G)
  have hHFG : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr
    ((Subgroup.fg_iff H).mpr ⟨b.coeff.support, rfl, b.coeff.support.finite_toSet⟩)
  have hZ₀fi : ((Subgroup.center G).subgroupOf H).FiniteIndex :=
    finiteIndex_subgroupOf_center_of_isFCGroup H
  let Z₀ : Subgroup H := (Subgroup.center G).subgroupOf H
  have hZ₀_le : Z₀ ≤ Subgroup.center H := fun z hz ↦
    Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext (Subgroup.mem_center_iff.mp hz y.1)
  let Z₀' : Subgroup (Subgroup.center H) := Z₀.subgroupOf (Subgroup.center H)
  let _ : CommGroup ↥Z₀' :=
    { (inferInstance : Group ↥Z₀') with
      mul_comm := fun x y ↦ Subtype.ext (Subtype.ext (Subgroup.mem_center_iff.mp y.1.2 x.1.1)) }
  let p : ↥Z₀' →* H := (Subgroup.center H).subtype.comp Z₀'.subtype
  have hp_inj : Function.Injective p :=
    (Subgroup.center H).subtype_injective.comp Z₀'.subtype_injective
  have hp_range : p.range = Z₀ := by
    ext x
    refine ⟨fun ⟨y, hyx⟩ ↦ hyx ▸ y.2, fun hx ↦ ⟨⟨⟨x, hZ₀_le hx⟩, hx⟩, rfl⟩⟩
  have hQuotFin : Finite (H ⧸ p.range) :=
    hp_range ▸ @Subgroup.finite_quotient_of_finiteIndex H _ Z₀ hZ₀fi
  let _ : Fintype (H ⧸ p.range) := Fintype.ofFinite (H ⧸ p.range)
  have hcomm_p : ∀ (c : MonoidAlgebra F ↥Z₀') (y : MonoidAlgebra F H),
      mapDomainRingHom F p c * y = y * mapDomainRingHom F p c := by
    intro c y
    induction c using induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => rw [map_add, add_mul, mul_add, h₁, h₂]
    | single z r =>
      rw [mapDomainRingHom_apply, mapDomain_single]
      exact (single_commute (fun m ↦ (Subgroup.mem_center_iff.mp z.1.2 m).symm)
        (fun s ↦ mul_comm r s) y).eq
  let _ : Algebra (MonoidAlgebra F ↥Z₀') (MonoidAlgebra F H) :=
    (mapDomainRingHom F p).toAlgebra' hcomm_p
  let basH : Module.Basis (H ⧸ p.range) (MonoidAlgebra F ↥Z₀') (MonoidAlgebra F H) :=
    TauCeti.MonoidAlgebra.basisCosets F p hp_inj
  let bH : MonoidAlgebra F H := comapDomain H.subtype H.subtype_injective b
  have hbH_map : mapDomainRingHom F H.subtype bH = b := by
    rw [mapDomainRingHom_apply]
    exact mapDomain_comapDomain (fun x hx ↦ ⟨⟨x, Subgroup.subset_closure hx⟩, rfl⟩)
      H.subtype_injective
  have hbH_reg : IsRegular bH := by
    have hbreg : IsRegular b := isRegular_iff_mem_nonZeroDivisors.mpr hb
    refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩ <;>
      apply mapDomain_injective H.subtype_injective <;>
      have hmul := congrArg (mapDomainRingHom F H.subtype) huv <;>
      rw [map_mul, map_mul, hbH_map] at hmul
    · exact hbreg.left hmul
    · exact hbreg.right hmul
  let M : Matrix (H ⧸ p.range) (H ⧸ p.range) (MonoidAlgebra F ↥Z₀') :=
    Algebra.leftMulMatrix basH bH
  have hM_reg : IsLeftRegular M := by
    rw [Matrix.isLeftRegular_iff_mulVec_injective]
    intro v₁ v₂ hv
    have hrepr : ∀ v : H ⧸ p.range → MonoidAlgebra F ↥Z₀',
        ⇑(basH.repr (basH.equivFun.symm v)) = v := fun v ↦ funext fun i ↦ by
      simp [Module.Basis.equivFun_symm_apply, Finsupp.single_apply]
    have heq : Matrix.toLin basH basH M (basH.equivFun.symm v₁) =
        Matrix.toLin basH basH M (basH.equivFun.symm v₂) := by
      apply basH.repr.injective
      apply DFunLike.coe_injective
      rw [Matrix.repr_toLin basH basH M, Matrix.repr_toLin basH basH M, hrepr, hrepr, hv]
    have htoLin : Matrix.toLin basH basH M = Algebra.lmul (MonoidAlgebra F ↥Z₀') _ bH := by
      dsimp only [M]
      rw [← Algebra.toMatrix_lmul_eq basH bH, Matrix.toLin_toMatrix]
      rfl
    rw [htoLin] at heq
    exact basH.equivFun.symm.injective (hbH_reg.left heq)
  have hM_det : M.det ∈ (MonoidAlgebra F ↥Z₀')⁰ :=
    Matrix.nonsingular_iff_det_mem_nonZeroDivisors.mp (Matrix.Nonsingular.of_leftRegular hM_reg)
  let P : (MonoidAlgebra F ↥Z₀')[X] := M.charpoly
  have haeval : Polynomial.aeval bH P = 0 := Algebra.aeval_charpoly_leftMulMatrix basH bH
  let d : MonoidAlgebra F ↥Z₀' := P.coeff 0
  have hd_eq : d = (-1) ^ Fintype.card (H ⧸ p.range) * M.det := by
    rw [Matrix.det_eq_sign_charpoly_coeff M, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow, one_mul]
  have hd_reg : d ∈ (MonoidAlgebra F ↥Z₀')⁰ :=
    hd_eq ▸ Submonoid.mul_mem _ (IsUnit.mem_nonZeroDivisors (isUnit_neg_one.pow _)) hM_det
  let xH : MonoidAlgebra F H := -(Polynomial.aeval bH P.divX)
  have hxH_right : bH * xH = mapDomainRingHom F p d := by
    have h0 := congrArg (Polynomial.aeval bH) (Polynomial.X_mul_divX_add P)
    rw [haeval, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h0
    have h1 : bH * Polynomial.aeval bH P.divX = -mapDomainRingHom F p d :=
      eq_neg_of_add_eq_zero_left h0
    dsimp only [xH]; rw [mul_neg, h1, neg_neg]
  have hxH_left : xH * bH = mapDomainRingHom F p d := by
    have h0 := congrArg (Polynomial.aeval bH) (Polynomial.divX_mul_X_add P)
    rw [haeval, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h0
    have h1 : Polynomial.aeval bH P.divX * bH = -mapDomainRingHom F p d :=
      eq_neg_of_add_eq_zero_left h0
    dsimp only [xH]; rw [neg_mul, h1, neg_neg]
  let x : MonoidAlgebra F G := mapDomainRingHom F H.subtype xH
  let pG : ↥Z₀' →* G := H.subtype.comp p
  have hpG_inj : Function.Injective pG := H.subtype_injective.comp hp_inj
  have hcomm_pG : ∀ (c : MonoidAlgebra F ↥Z₀') (y : MonoidAlgebra F G),
      mapDomainRingHom F pG c * y = y * mapDomainRingHom F pG c := by
    intro c y
    induction c using induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => rw [map_add, add_mul, mul_add, h₁, h₂]
    | single z r =>
      rw [mapDomainRingHom_apply, mapDomain_single]
      exact (single_commute (fun m ↦ (Subgroup.mem_center_iff.mp z.2 m).symm)
        (fun s ↦ mul_comm r s) y).eq
  let _ : Algebra (MonoidAlgebra F ↥Z₀') (MonoidAlgebra F G) :=
    (mapDomainRingHom F pG).toAlgebra' hcomm_pG
  let dG : MonoidAlgebra F G := mapDomainRingHom F pG d
  have hdG_center : dG ∈ Subring.center (MonoidAlgebra F G) :=
    Subring.mem_center_iff.mpr fun y ↦ (hcomm_pG d y).symm
  have hbx_eq : b * x = dG := by
    calc
      b * x = mapDomainRingHom F H.subtype (bH * xH) := by rw [← hbH_map, map_mul]
      _ = dG := by
        rw [hxH_right]
        exact (RingHom.congr_fun (mapDomainRingHom_comp H.subtype p) d).symm
  have hxb_eq : x * b = b * x := by
    calc
      x * b = mapDomainRingHom F H.subtype (xH * bH) := by rw [← hbH_map, map_mul]
      _ = b * x := by rw [hxH_left, ← hxH_right, map_mul, hbH_map]
  let basG : Module.Basis (G ⧸ pG.range) (MonoidAlgebra F ↥Z₀') (MonoidAlgebra F G) :=
    TauCeti.MonoidAlgebra.basisCosets F pG hpG_inj
  have hd_smul : ∀ y : MonoidAlgebra F G, dG * y = 0 → y = 0 := fun y hy ↦ by
    have hsmul : d • y = 0 := hy
    refine basG.repr.injective (Finsupp.ext fun q ↦ ?_)
    have h0 : (basG.repr (d • y)) q = 0 := by rw [hsmul, map_zero, Finsupp.zero_apply]
    rw [basG.repr.map_smul, Finsupp.smul_apply, smul_eq_mul] at h0
    rw [map_zero, Finsupp.zero_apply]
    exact (mem_nonZeroDivisors_iff.mp hd_reg).1 _ h0
  have hdG_reg : dG ∈ (MonoidAlgebra F G)⁰ := mem_nonZeroDivisors_iff.mpr
    ⟨hd_smul, fun y hy ↦ hd_smul y ((Subring.mem_center_iff.mp hdG_center y).symm.trans hy)⟩
  have hx_reg : x ∈ (MonoidAlgebra F G)⁰ := mem_nonZeroDivisors_iff.mpr
    ⟨fun y hy ↦ (mem_nonZeroDivisors_iff.mp hdG_reg).1 _
        (by rw [← hbx_eq, mul_assoc, hy, mul_zero]),
     fun y hy ↦ (mem_nonZeroDivisors_iff.mp hdG_reg).2 _
        (by rw [← hbx_eq, ← hxb_eq, ← mul_assoc, hy, zero_mul])⟩
  exact ⟨x, hx_reg, hbx_eq ▸ hdG_center, hxb_eq⟩

/-- **Passman's central denominator theorem**: over a field `F` and an FC-group `G`, every
non-zero-divisor `b ∈ (MonoidAlgebra F G)⁰` admits a non-zero-divisor `x ∈ (MonoidAlgebra F G)⁰`
such that `b * x ∈ Subring.center (MonoidAlgebra F G)` and `x * b = b * x`. -/
theorem exists_regular_mul_mem_center_of_isFCGroup {F G : Type*} [Field F] [Group G]
    [Group.IsFCGroup G] :
    ∀ b ∈ (MonoidAlgebra F G)⁰,
      ∃ x ∈ (MonoidAlgebra F G)⁰, b * x ∈ Subring.center (MonoidAlgebra F G) ∧ x * b = b * x :=
  exists_regular_mul_mem_center_of_fg_isFCGroup

/-- Over a field `F` and an FC-group `G`, `(MonoidAlgebra F G)⁰` satisfies the right Ore
condition `OreLocalization.SatisfiesRightOre`. -/
theorem satisfiesRightOre_nonZeroDivisors_of_isFCGroup {F G : Type*} [Field F] [Group G]
    [Group.IsFCGroup G] : OreLocalization.SatisfiesRightOre (MonoidAlgebra F G)⁰ :=
  OreLocalization.satisfiesRightOre_nonZeroDivisors_of_forall_exists_mul_mem_center
    fun b hb ↦
      let ⟨x, hx, hbx, _⟩ := exists_regular_mul_mem_center_of_isFCGroup b hb
      ⟨x, hx, hbx⟩

/-- Over a field `F` and an FC-group `G`, `(MonoidAlgebra F G)⁰` satisfies the left Ore
condition `OreLocalization.SatisfiesLeftOre`. -/
theorem satisfiesLeftOre_nonZeroDivisors_of_isFCGroup {F G : Type*} [Field F] [Group G]
    [Group.IsFCGroup G] : OreLocalization.SatisfiesLeftOre (MonoidAlgebra F G)⁰ :=
  OreLocalization.satisfiesLeftOre_nonZeroDivisors_of_forall_exists_mul_mem_center
    fun b hb ↦
      let ⟨x, hx, hbx, hxb⟩ := exists_regular_mul_mem_center_of_isFCGroup b hb
      ⟨x, hx, hxb.symm ▸ hbx⟩

/-- Canonical `OreLocalization.OreSet` instance structure on `(MonoidAlgebra F G)⁰` over a field
`F` and an FC-group `G`. -/
@[instance_reducible]
noncomputable def oreSetNonZeroDivisorsOfIsFCGroup (F G : Type*) [Field F] [Group G]
    [Group.IsFCGroup G] : OreLocalization.OreSet (MonoidAlgebra F G)⁰ :=
  OreLocalization.oreSetOfRegularAndLeftOre
    (OreLocalization.isRegularSubmonoid_iff.mpr le_rfl)
    satisfiesLeftOre_nonZeroDivisors_of_isFCGroup

end CentralDenominator

/-! ### 4. Classical quotient characterization and semigroup-algebra transfers -/

section ClassicalQuotientAndSemigroupTransfer

/-- Over a field `F` and an FC-group `G`, `MonoidAlgebra F G` is centrally essential if and only
if any right Ore localization `Q` at `(MonoidAlgebra F G)⁰` is centrally essential. -/
theorem isCentrallyEssential_iff_of_isRightOreLocalization {F G Q : Type*} [Field F] [Group G]
    [Group.IsFCGroup G] [Ring Q] {h : MonoidAlgebra F G →+* Q}
    (hh : OreLocalization.IsRightOreLocalization (MonoidAlgebra F G)⁰ h) :
    NonUnitalRing.IsCentrallyEssential (MonoidAlgebra F G) ↔
      NonUnitalRing.IsCentrallyEssential Q := by
  have hh' : NonUnitalRing.IsRightClassicalQuotient h.toNonUnitalRingHom :=
    (NonUnitalRing.isRightClassicalQuotient_toNonUnitalRingHom_iff h).mpr hh
  constructor
  · intro hce
    rw [NonUnitalRing.isCentrallyEssential_iff_forall_ne_zero]
    intro q hq0
    obtain ⟨a, s, hqs⟩ := hh.exists_mul_eq q
    have ha0 : a ≠ 0 := fun ha ↦ by
      rw [ha, map_zero] at hqs
      exact hq0 ((hh.isUnit s).mul_left_eq_zero.mp hqs)
    obtain ⟨x, hxreg, hsxZ, _⟩ := exists_regular_mul_mem_center_of_isFCGroup s.1 s.2
    have hax0 : a * x ≠ 0 := fun h0 ↦ ha0 ((mem_nonZeroDivisors_iff.mp hxreg).2 a h0)
    obtain ⟨c, hcZ, haxcZ, haxc0⟩ :=
      NonUnitalRing.isCentrallyEssential_iff_forall_ne_zero.mp hce (a * x) hax0
    have hsxcZ' : (s.1 * x) * c ∈ NonUnitalSubring.center (MonoidAlgebra F G) := by
      rw [← Subring.toNonUnitalSubring_center]
      exact (Subring.center _).mul_mem hsxZ hcZ
    have haxcZ' : (a * x) * c ∈ NonUnitalSubring.center (MonoidAlgebra F G) := by
      rw [← Subring.toNonUnitalSubring_center]; exact haxcZ
    have hmul : q * h ((s.1 * x) * c) = h ((a * x) * c) := by
      calc
        q * h ((s.1 * x) * c) = (q * h s.1) * h (x * c) := by
          rw [mul_assoc (s.1 : MonoidAlgebra F G) x c, map_mul, mul_assoc]
        _ = h a * h (x * c) := by rw [hqs]
        _ = h ((a * x) * c) := by rw [← map_mul, mul_assoc]
    refine ⟨h ((s.1 * x) * c), hh'.mem_center_of_mem_center hsxcZ', ?_, ?_⟩
    · rw [hmul]; exact hh'.mem_center_of_mem_center haxcZ'
    · rw [hmul]; exact fun h0 ↦ haxc0 (hh.injective (h0.trans (map_zero h).symm))
  · intro hce
    rw [NonUnitalRing.isCentrallyEssential_iff_forall_ne_zero]
    intro a ha0
    have hha0 : h a ≠ 0 := fun h0 ↦ ha0 (hh.injective (h0.trans (map_zero h).symm))
    obtain ⟨c, hcZ, hhacZ, hhac0⟩ :=
      NonUnitalRing.isCentrallyEssential_iff_forall_ne_zero.mp hce (h a) hha0
    obtain ⟨r, s, hcs⟩ := hh.exists_mul_eq c
    obtain ⟨x, hxreg, hsxZ, _⟩ := exists_regular_mul_mem_center_of_isFCGroup s.1 s.2
    let d : MonoidAlgebra F G := s.1 * x
    have hdZ' : d ∈ NonUnitalSubring.center (MonoidAlgebra F G) := by
      rw [← Subring.toNonUnitalSubring_center]; exact hsxZ
    have hhdZ : h d ∈ Subring.center Q := hh'.mem_center_of_mem_center hdZ'
    have hcrx : c * h d = h (r * x) := by
      calc
        c * h d = (c * h s.1) * h x := by dsimp only [d]; rw [map_mul, mul_assoc]
        _ = h (r * x) := by rw [hcs, map_mul]
    have hrxZ : r * x ∈ Subring.center (MonoidAlgebra F G) := by
      have hmem : r * x ∈ NonUnitalSubring.center (MonoidAlgebra F G) :=
        hh'.map_mem_center_iff.mp (hcrx ▸ (Subring.center Q).mul_mem hcZ hhdZ)
      exact Subring.mem_center_iff.mpr (NonUnitalSubring.mem_center_iff.mp hmem)
    have harxZ : a * (r * x) ∈ Subring.center (MonoidAlgebra F G) := by
      have hmap : h (a * (r * x)) = (h a * c) * h d := by rw [map_mul, ← hcrx, mul_assoc]
      have hmem : a * (r * x) ∈ NonUnitalSubring.center (MonoidAlgebra F G) :=
        hh'.map_mem_center_iff.mp (hmap ▸ (Subring.center Q).mul_mem hhacZ hhdZ)
      exact Subring.mem_center_iff.mpr (NonUnitalSubring.mem_center_iff.mp hmem)
    have harx0 : a * (r * x) ≠ 0 := fun h0 ↦ by
      have h0' : (h a * c) * h d = 0 := by rw [mul_assoc, hcrx, ← map_mul, h0, map_zero]
      exact hhac0 ((hh.isUnit ⟨d, Submonoid.mul_mem _ s.2 hxreg⟩).mul_left_eq_zero.mp h0')
    exact ⟨r * x, hrxZ, harxZ, harx0⟩

private lemma isSemiprimeRing_iff_nonUnital {R : Type*} [NonUnitalRing R] :
    IsSemiprimeRing R ↔ ∀ a : R, a * a = 0 → (∀ r : R, a * r * a = 0) → a = 0 := by
  rw [isSemiprimeRing_iff_isSemiprime_bot, TwoSidedIdeal.isSemiprime_iff]
  refine ⟨fun h a haa ha ↦ ?_, fun h J hJ a haJ ↦ ?_⟩
  · let I : TwoSidedIdeal R := TwoSidedIdeal.span {a}
    have hleft : ∀ x ∈ I, x * a = 0 ∧ ∀ r : R, x * r * a = 0 := by
      intro x hx
      induction hx using TwoSidedIdeal.span_induction with
      | mem z hz => rw [Set.mem_singleton_iff.mp hz]; exact ⟨haa, ha⟩
      | zero => exact ⟨zero_mul a, fun _ ↦ by simp⟩
      | add _ _ _ _ hx₁ hx₂ =>
        exact ⟨by rw [add_mul, hx₁.1, hx₂.1, add_zero],
          fun r ↦ by rw [add_mul, add_mul, hx₁.2 r, hx₂.2 r, add_zero]⟩
      | neg _ _ hx =>
        exact ⟨by rw [neg_mul, hx.1, neg_zero],
          fun r ↦ by rw [neg_mul, neg_mul, hx.2 r, neg_zero]⟩
      | left_absorb r x _ hx =>
        exact ⟨by rw [mul_assoc, hx.1, mul_zero],
          fun s ↦ by rw [mul_assoc r x s, mul_assoc r (x * s) a, hx.2 s, mul_zero]⟩
      | right_absorb r x _ hx =>
        exact ⟨hx.2 r, fun s ↦ by rw [mul_assoc x r s]; exact hx.2 (r * s)⟩
    have hmul_zero : ∀ y ∈ I, ∀ x ∈ I, x * y = 0 := by
      intro y hy
      induction hy using TwoSidedIdeal.span_induction with
      | mem z hz => intro x hx; rw [Set.mem_singleton_iff.mp hz]; exact (hleft x hx).1
      | zero => intro x _; exact mul_zero x
      | add _ _ _ _ hy₁ hy₂ => intro x hx; rw [mul_add, hy₁ x hx, hy₂ x hx, add_zero]
      | neg _ _ hy => intro x hx; rw [mul_neg, hy x hx, neg_zero]
      | left_absorb r _ _ hy =>
        intro x hx; rw [← mul_assoc]; exact hy (x * r) (I.mul_mem_right x r hx)
      | right_absorb _ _ _ hy => intro x hx; rw [← mul_assoc, hy x hx, zero_mul]
    have hII : I * I ≤ (⊥ : TwoSidedIdeal R) :=
      TwoSidedIdeal.mul_le.mpr fun x hx y hy ↦ (TwoSidedIdeal.mem_bot R).mpr (hmul_zero y hy x hx)
    exact (TwoSidedIdeal.mem_bot R).mp (h hII (TwoSidedIdeal.subset_span rfl))
  · rw [TwoSidedIdeal.mem_bot]
    exact h a ((TwoSidedIdeal.mem_bot R).mp (hJ (TwoSidedIdeal.mul_mem_mul haJ haJ)))
      fun r ↦ (TwoSidedIdeal.mem_bot R).mp
        (hJ (TwoSidedIdeal.mul_mem_mul (J.mul_mem_right a r haJ) haJ))

private lemma isRegular_single_one_semigroup {F S : Type*} [Ring F]
    [Semigroup S] [IsCancelMul S] (s : S) : IsRegular (single s (1 : F)) := by
  refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
  · ext t
    have h := congrArg (fun f : MonoidAlgebra F S ↦ f.coeff (s * t)) hxy
    have hx : (single s (1 : F) * x).coeff (s * t) = x.coeff t := by
      simpa only [one_mul] using coeff_single_mul_eq_mul_coeff (x := x) (r := (1 : F)) (m := s)
        (m₁ := s * t) t (fun _ _ ↦ mul_left_cancel_iff)
    have hy : (single s (1 : F) * y).coeff (s * t) = y.coeff t := by
      simpa only [one_mul] using coeff_single_mul_eq_mul_coeff (x := y) (r := (1 : F)) (m := s)
        (m₁ := s * t) t (fun _ _ ↦ mul_left_cancel_iff)
    rwa [hx, hy] at h
  · ext t
    have h := congrArg (fun f : MonoidAlgebra F S ↦ f.coeff (t * s)) hxy
    have hx : (x * single s (1 : F)).coeff (t * s) = x.coeff t := by
      simpa only [mul_one] using coeff_mul_single_eq_coeff_mul (x := x) (r := (1 : F)) (m := s)
        (m₁ := t * s) t (fun _ _ ↦ mul_right_cancel_iff)
    have hy : (y * single s (1 : F)).coeff (t * s) = y.coeff t := by
      simpa only [mul_one] using coeff_mul_single_eq_coeff_mul (x := y) (r := (1 : F)) (m := s)
        (m₁ := t * s) t (fun _ _ ↦ mul_right_cancel_iff)
    rwa [hx, hy] at h

private lemma exists_mapDomain_eq_mul_single_of_forall {F S G : Type*} [Semiring F] [Semigroup S]
    [Group G] (ι : S →ₙ* G) (x : MonoidAlgebra F G) {t : S}
    (ht : ∀ g ∈ x.coeff.support, ∃ s : S, g * ι t = ι s) :
    ∃ xS : MonoidAlgebra F S, x * single (ι t) (1 : F) = mapDomainNonUnitalRingHom F ι xS := by
  classical
  choose s hs using fun g : x.coeff.support ↦ ht g.1 g.2
  let xS : MonoidAlgebra F S := ∑ g ∈ x.coeff.support.attach, single (s g) (x.coeff g.1)
  refine ⟨xS, ?_⟩
  calc
    x * single (ι t) (1 : F)
      = (∑ g ∈ x.coeff.support, single g (x.coeff g)) * single (ι t) (1 : F) := by
        rw [← Finsupp.sum, sum_coeff_single]
    _ = ∑ g ∈ x.coeff.support, single (g * ι t) (x.coeff g * 1) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun g _ ↦ single_mul_single ..
    _ = ∑ g ∈ x.coeff.support.attach, single (ι (s g)) (x.coeff g.1) := by
        rw [← Finset.sum_attach x.coeff.support fun g ↦ single (g * ι t) (x.coeff g * 1)]
        exact Finset.sum_congr rfl fun g _ ↦ by rw [mul_one, hs g]
    _ = mapDomainNonUnitalRingHom F ι xS := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun g _ ↦ by simp

private lemma exists_common_center_denom {S G : Type*} [Semigroup S] [Group G] (ι : S →ₙ* G)
    (hZ : ∀ g : G, ∃ s : S, ∃ z ∈ Subsemigroup.center S, g = ι s * (ι z)⁻¹)
    (T : Finset G) :
    ∃ z ∈ Subsemigroup.center S, ∀ g ∈ T, ∃ s : S, g * ι z = ι s := by
  classical
  induction T using Finset.induction with
  | empty =>
    obtain ⟨_, z₀, hz₀, _⟩ := hZ 1
    exact ⟨z₀, hz₀, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert g T _ ih =>
    obtain ⟨z₁, hz₁, hT⟩ := ih
    obtain ⟨sg, zg, hzg, hgeq⟩ := hZ g
    refine ⟨z₁ * zg, (Subsemigroup.center S).mul_mem hz₁ hzg, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxT
    · refine ⟨sg * z₁, ?_⟩
      rw [(Subsemigroup.mem_center_iff.mp hz₁ zg).symm, map_mul, ← mul_assoc, hgeq, map_mul]
      group
    · obtain ⟨s, hs⟩ := hT x hxT
      exact ⟨s * zg, by rw [map_mul, ← mul_assoc, hs, map_mul]⟩

private lemma exists_central_denom_mul_eq_mapDomain {F S G : Type*} [Field F] [Semigroup S]
    [Group G] {ι : S →ₙ* G} (hι : Semigroup.IsRightGroupOfFractions ι)
    (hZ : ∀ g : G, ∃ s : S, ∃ z ∈ Subsemigroup.center S, g = ι s * (ι z)⁻¹)
    (x : MonoidAlgebra F G) :
    ∃ z ∈ Subsemigroup.center S, ∃ xS : MonoidAlgebra F S,
      single (ι z) (1 : F) ∈ Subring.center (MonoidAlgebra F G) ∧
      x * single (ι z) (1 : F) = mapDomainNonUnitalRingHom F ι xS := by
  obtain ⟨z, hz, hT⟩ := exists_common_center_denom ι hZ x.coeff.support
  have hsingZ : single z (1 : F) ∈ NonUnitalSubring.center (MonoidAlgebra F S) :=
    NonUnitalSubring.mem_center_iff.mpr fun y ↦
      (single_commute (fun m ↦ (Subsemigroup.mem_center_iff.mp hz m).symm)
        (fun r ↦ Commute.one_left r) y).symm.eq
  have hsingG : single (ι z) (1 : F) ∈ Subring.center (MonoidAlgebra F G) := by
    rw [← show mapDomainNonUnitalRingHom F ι (single z (1 : F)) = single (ι z) 1 by simp]
    exact mapDomainNonUnitalRingHom_mem_center_of_isRightGroupOfFractions hι hsingZ
  obtain ⟨xS, hx_eq⟩ := exists_mapDomain_eq_mul_single_of_forall ι x hT
  exact ⟨z, hz, xS, hsingG, hx_eq⟩

private lemma single_one_unit_cancel_right {F G : Type*} [Semiring F] [Group G] (g : G)
    {x y : MonoidAlgebra F G} (h : x * single g (1 : F) = y * single g (1 : F)) : x = y := by
  have h1 := congrArg (· * single g⁻¹ (1 : F)) h
  simpa [mul_assoc, single_mul_single, ← one_def] using h1

private lemma mem_center_of_mapDomain_mem_center {F S G : Type*} [Ring F] [Semigroup S]
    [Group G] {ι : S →ₙ* G} (hinj : Function.Injective ι) {c : MonoidAlgebra F S}
    (hc : mapDomainNonUnitalRingHom F ι c ∈ Subring.center (MonoidAlgebra F G)) :
    c ∈ NonUnitalSubring.center (MonoidAlgebra F S) := by
  rw [NonUnitalSubring.mem_center_iff]
  intro r
  apply mapDomain_injective hinj
  change mapDomainNonUnitalRingHom F ι (r * c) = mapDomainNonUnitalRingHom F ι (c * r)
  rw [map_mul, map_mul]
  exact Subring.mem_center_iff.mp hc (mapDomainNonUnitalRingHom F ι r)

/-- Semiprimeness transfer between a cancellative semigroup algebra `MonoidAlgebra F S` and its
group-of-fractions algebra `MonoidAlgebra F G` when `G = ι(S) ι(Z(S))⁻¹`. -/
theorem isSemiprimeRing_semigroup_iff_group {F S G : Type*} [Field F] [Semigroup S]
    [Group G] {ι : S →ₙ* G}
    (hι : Semigroup.IsRightGroupOfFractions ι)
    (hZ : ∀ g : G, ∃ s : S, ∃ z ∈ Subsemigroup.center S, g = ι s * (ι z)⁻¹) :
    IsSemiprimeRing (MonoidAlgebra F S) ↔ IsSemiprimeRing (MonoidAlgebra F G) := by
  let φ : MonoidAlgebra F S →ₙ+* MonoidAlgebra F G := mapDomainNonUnitalRingHom F ι
  have hφ_inj : Function.Injective φ := mapDomain_injective hι.1
  constructor
  · intro hspS
    rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]
    intro aG haG
    obtain ⟨z, _, aS, _, ha_eq⟩ := exists_central_denom_mul_eq_mapDomain hι hZ aG
    have haS_sq : aS * aS = 0 := hφ_inj <| by
      rw [map_mul, map_zero, ← ha_eq]
      calc
        (aG * single (ι z) 1) * (aG * single (ι z) 1)
          = (aG * single (ι z) 1 * aG) * single (ι z) 1 := by simp only [mul_assoc]
        _ = 0 := by rw [haG (single (ι z) 1), zero_mul]
    have haS_all : ∀ rS : MonoidAlgebra F S, aS * rS * aS = 0 := fun rS ↦ hφ_inj <| by
      rw [map_mul, map_mul, map_zero, ← ha_eq]
      calc
        (aG * single (ι z) 1) * φ rS * (aG * single (ι z) 1)
          = (aG * (single (ι z) 1 * φ rS) * aG) * single (ι z) 1 := by simp only [mul_assoc]
        _ = 0 := by rw [haG _, zero_mul]
    have haS0 : aS = 0 := isSemiprimeRing_iff_nonUnital.mp hspS aS haS_sq haS_all
    rw [haS0, map_zero] at ha_eq
    exact single_one_unit_cancel_right (ι z) (ha_eq.trans (zero_mul _).symm)
  · intro hspG
    rw [isSemiprimeRing_iff_nonUnital]
    intro a _ ha
    apply hφ_inj
    rw [map_zero]
    refine (isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp hspG) (φ a) fun rG ↦ ?_
    obtain ⟨z, _, rS, hsingZ, hr_eq⟩ := exists_central_denom_mul_eq_mapDomain hι hZ rG
    apply single_one_unit_cancel_right (ι z)
    rw [zero_mul]
    calc
      (φ a * rG * φ a) * single (ι z) 1
        = (φ a * rG) * (single (ι z) 1 * φ a) := by
          rw [mul_assoc, Subring.mem_center_iff.mp hsingZ (φ a)]
      _ = φ a * (rG * single (ι z) 1) * φ a := by simp only [mul_assoc]
      _ = φ (a * rS * a) := by rw [hr_eq, map_mul, map_mul]
      _ = 0 := by rw [ha rS, map_zero]

/-- Central-essentiality transfer between a cancellative semigroup algebra `MonoidAlgebra F S` and
its group-of-fractions algebra `MonoidAlgebra F G` when `G = ι(S) ι(Z(S))⁻¹`. -/
theorem isCentrallyEssential_semigroup_iff_group {F S G : Type*} [Field F] [Semigroup S]
    [Group G] {ι : S →ₙ* G}
    (hι : Semigroup.IsRightGroupOfFractions ι)
    (hZ : ∀ g : G, ∃ s : S, ∃ z ∈ Subsemigroup.center S, g = ι s * (ι z)⁻¹) :
    NonUnitalRing.IsCentrallyEssential (MonoidAlgebra F S) ↔
      NonUnitalRing.IsCentrallyEssential (MonoidAlgebra F G) := by
  let φ : MonoidAlgebra F S →ₙ+* MonoidAlgebra F G := mapDomainNonUnitalRingHom F ι
  have hφ_inj : Function.Injective φ := mapDomain_injective hι.1
  constructor
  · intro hceS
    rw [NonUnitalRing.isCentrallyEssential_iff_forall_ne_zero]
    intro aG haG0
    obtain ⟨z, _, aS, hsingZ, ha_eq⟩ := exists_central_denom_mul_eq_mapDomain hι hZ aG
    have haS0 : aS ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at ha_eq
      exact haG0 (single_one_unit_cancel_right (ι z) (ha_eq.trans (zero_mul _).symm))
    by_cases haSZ : aS ∈ NonUnitalSubring.center (MonoidAlgebra F S)
    · have hmem : φ aS ∈ Subring.center (MonoidAlgebra F G) :=
        mapDomainNonUnitalRingHom_mem_center_of_isRightGroupOfFractions hι haSZ
      refine ⟨single (ι z) 1, hsingZ, ha_eq ▸ hmem, ?_⟩
      rw [ha_eq]
      exact fun h0 ↦ haS0 (hφ_inj (h0.trans (map_zero φ).symm))
    · obtain ⟨xS, hxSZ, yS, hySZ, _, hyS0, haxy⟩ :=
        NonUnitalRing.IsCentrallyEssential.exists_mul_mem_center haSZ
      have hxG : φ xS ∈ Subring.center (MonoidAlgebra F G) :=
        mapDomainNonUnitalRingHom_mem_center_of_isRightGroupOfFractions hι hxSZ
      have hyG : φ yS ∈ Subring.center (MonoidAlgebra F G) :=
        mapDomainNonUnitalRingHom_mem_center_of_isRightGroupOfFractions hι hySZ
      have hprod : aG * (single (ι z) 1 * φ xS) = φ yS := by
        rw [← mul_assoc, ha_eq, ← map_mul, haxy]
      refine ⟨single (ι z) 1 * φ xS, (Subring.center _).mul_mem hsingZ hxG,
        hprod ▸ hyG, ?_⟩
      rw [hprod]
      exact fun h0 ↦ hyS0 (hφ_inj (h0.trans (map_zero φ).symm))
  · intro hceG
    rw [NonUnitalRing.isCentrallyEssential_iff]
    intro aS haSZ
    have haS0 : aS ≠ 0 := fun h0 ↦ haSZ (h0 ▸ (NonUnitalSubring.center _).zero_mem)
    have hφaS0 : φ aS ≠ 0 := fun h0 ↦ haS0 (hφ_inj (h0.trans (map_zero φ).symm))
    obtain ⟨xG, hxGZ, haxGZ, haxG0⟩ :=
      NonUnitalRing.isCentrallyEssential_iff_forall_ne_zero.mp hceG (φ aS) hφaS0
    have hxG0 : xG ≠ 0 := fun h0 ↦ haxG0 (by rw [h0, mul_zero])
    obtain ⟨z, _, xS, hsingZ, hx_eq⟩ := exists_central_denom_mul_eq_mapDomain hι hZ xG
    have hxS0 : xS ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hx_eq
      exact hxG0 (single_one_unit_cancel_right (ι z) (hx_eq.trans (zero_mul _).symm))
    have hxSZ : xS ∈ NonUnitalSubring.center (MonoidAlgebra F S) :=
      mem_center_of_mapDomain_mem_center hι.1 (hx_eq ▸ (Subring.center _).mul_mem hxGZ hsingZ)
    have haySZ : aS * xS ∈ NonUnitalSubring.center (MonoidAlgebra F S) := by
      refine mem_center_of_mapDomain_mem_center hι.1 ?_
      rw [map_mul, ← hx_eq, ← mul_assoc]
      exact (Subring.center _).mul_mem haxGZ hsingZ
    have hay0 : aS * xS ≠ 0 := fun h0 ↦ by
      have h0' : φ aS * xG * single (ι z) 1 = 0 := by
        rw [mul_assoc, hx_eq, ← map_mul, h0, map_zero]
      exact haxG0 (single_one_unit_cancel_right (ι z) (h0'.trans (zero_mul _).symm))
    exact ⟨xS, hxSZ, aS * xS, haySZ, hxS0, hay0, rfl⟩

/-- If `S` is a nonempty cancellative semigroup with right group of fractions `G` that is an
FC-group, then every regular element `b` of `MonoidAlgebra F S` admits a regular multiplier
`z` with `b * z ∈ NonUnitalSubring.center (MonoidAlgebra F S)` and `z * b = b * z`. -/
theorem exists_regular_mul_mem_center_semigroup_of_isFCGroup {F S G : Type*} [Field F]
    [Semigroup S] [Group G] {ι : S →ₙ* G}
    (hι : Semigroup.IsRightGroupOfFractions ι) [Group.IsFCGroup G]
    {b : MonoidAlgebra F S} (hb : IsRegular b) :
    ∃ z : MonoidAlgebra F S,
      IsRegular z ∧ b * z ∈ NonUnitalSubring.center (MonoidAlgebra F S) ∧ z * b = b * z := by
  let φ : MonoidAlgebra F S →ₙ+* MonoidAlgebra F G := mapDomainNonUnitalRingHom F ι
  have hφ_inj : Function.Injective φ := mapDomain_injective hι.1
  have hZ := hι.exists_mul_inv_center_of_isFCGroup
  have hbG_reg : φ b ∈ (MonoidAlgebra F G)⁰ := by
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨c, _, yS, _, hy_eq⟩ := exists_central_denom_mul_eq_mapDomain hι hZ y
      have h0 : b * yS = b * 0 := by
        apply hφ_inj
        rw [map_mul, ← hy_eq, ← mul_assoc, hy, zero_mul, mul_zero, map_zero]
      rw [hb.left h0, map_zero] at hy_eq
      exact single_one_unit_cancel_right (ι c) (hy_eq.trans (zero_mul _).symm)
    · obtain ⟨c, _, yS, hsingZ, hy_eq⟩ := exists_central_denom_mul_eq_mapDomain hι hZ y
      have h0 : yS * b = 0 * b := by
        apply hφ_inj
        rw [map_mul, ← hy_eq, mul_assoc, ← Subring.mem_center_iff.mp hsingZ (φ b),
          ← mul_assoc, hy, zero_mul, zero_mul, map_zero]
      rw [hb.right h0, map_zero] at hy_eq
      exact single_one_unit_cancel_right (ι c) (hy_eq.trans (zero_mul _).symm)
  obtain ⟨xG, hxG_reg, hbxZ, hxb_eq⟩ := exists_regular_mul_mem_center_of_isFCGroup (φ b) hbG_reg
  obtain ⟨c, _, z, hsingZ, hz_eq⟩ := exists_central_denom_mul_eq_mapDomain hι hZ xG
  have hsing_unit : IsUnit (single (ι c) (1 : F)) :=
    ⟨⟨single (ι c) 1, single (ι c)⁻¹ 1, by simp [one_def], by simp [one_def]⟩, rfl⟩
  have hzG_reg : IsRegular (φ z) := by
    rw [← hz_eq]
    exact IsRegular.mul (isRegular_iff_mem_nonZeroDivisors.mpr hxG_reg)
      (isRegular_iff_mem_nonZeroDivisors.mpr hsing_unit.mem_nonZeroDivisors)
  have hz_reg : IsRegular z :=
    ⟨fun u v huv ↦ hφ_inj (hzG_reg.left (show φ z * φ u = φ z * φ v by
        dsimp only at huv; rw [← map_mul, huv, map_mul])),
     fun u v huv ↦ hφ_inj (hzG_reg.right (show φ u * φ z = φ v * φ z by
        dsimp only at huv; rw [← map_mul, huv, map_mul]))⟩
  have hbzZ : b * z ∈ NonUnitalSubring.center (MonoidAlgebra F S) := by
    refine mem_center_of_mapDomain_mem_center hι.1 ?_
    rw [map_mul, ← hz_eq, ← mul_assoc]
    exact (Subring.center _).mul_mem hbxZ hsingZ
  have hzb_eq : z * b = b * z := by
    apply hφ_inj
    rw [map_mul, map_mul, ← hz_eq, mul_assoc xG (single (ι c) 1) (φ b),
      ← Subring.mem_center_iff.mp hsingZ (φ b), ← mul_assoc, hxb_eq, mul_assoc]
  exact ⟨z, hz_reg, hbzZ, hzb_eq⟩

/-- Left dual of `MonoidAlgebra.exists_regular_mul_mem_center_semigroup_of_isFCGroup`. -/
theorem exists_regular_mul_left_mem_center_semigroup_of_isFCGroup {F S G : Type*} [Field F]
    [Semigroup S] [Group G] {ι : S →ₙ* G}
    (hι : Semigroup.IsRightGroupOfFractions ι) [Group.IsFCGroup G]
    {b : MonoidAlgebra F S} (hb : IsRegular b) :
    ∃ z : MonoidAlgebra F S, IsRegular z ∧ z * b ∈ NonUnitalSubring.center (MonoidAlgebra F S) :=
  let ⟨z, hz, hbzZ, hzb⟩ := exists_regular_mul_mem_center_semigroup_of_isFCGroup hι hb
  ⟨z, hz, hzb.symm ▸ hbzZ⟩

/-- If the semigroup algebra `MonoidAlgebra F S` over a field `F` and a cancellative semigroup `S`
satisfies the right regular Ore condition, then `S` satisfies `Semigroup.HasRightOreProperty`. -/
theorem hasRightOreProperty_of_satisfiesRightOreRegular_monoidAlgebra (F : Type*) {S : Type*}
    [Field F] [Semigroup S] [IsCancelMul S]
    (hore : NonUnitalRing.SatisfiesRightOreRegular (MonoidAlgebra F S)) :
    Semigroup.HasRightOreProperty S := by
  intro x y
  obtain ⟨c, d, hd, hcd⟩ := hore (single x (1 : F)) (single y (1 : F))
    (isRegular_single_one_semigroup y)
  have hd0 : d ≠ 0 := fun h0 ↦ by
    have hreg0 : IsRegular (0 : MonoidAlgebra F S) := h0 ▸ hd
    exact one_ne_zero (single_eq_zero.mp (hreg0.left (by simp) : single x (1 : F) = 0))
  obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr (coeff_injective.ne hd0)
  have hdxk : (single x (1 : F) * d).coeff (x * k) ≠ 0 := by
    have hcoeff : (single x (1 : F) * d).coeff (x * k) = d.coeff k := by
      simpa only [one_mul] using coeff_single_mul_eq_mul_coeff (x := d) (r := (1 : F)) (m := x)
        (m₁ := x * k) k (fun _ _ ↦ mul_left_cancel_iff)
    rw [hcoeff]
    exact Finsupp.mem_support_iff.mp hk
  rw [← hcd] at hdxk
  by_contra hnone
  push Not at hnone
  exact hdxk (coeff_single_mul_of_forall_mul_ne (1 : F) c fun u hu ↦ hnone k u hu.symm)

private noncomputable def extendSemigroupQuotientRingHom {F S G Q : Type*} [Field F]
    [Semigroup S] [IsCancelMul S] [Nonempty S] [Group G] [Ring Q] {ι : S →ₙ* G}
    (hι : Semigroup.IsRightGroupOfFractions ι) {h : MonoidAlgebra F S →ₙ+* Q}
    (hh : NonUnitalRing.IsRightClassicalQuotient h) :
    {φ : MonoidAlgebra F G →+* Q //
      Function.Injective φ ∧
        ∀ x : MonoidAlgebra F S, φ (mapDomainNonUnitalRingHom F ι x) = h x} := by
  let s₀ : S := Classical.arbitrary S
  let u : S →ₙ* Qˣ :=
    { toFun := fun s ↦ hh.unit (single s (1 : F)) (isRegular_single_one_semigroup s)
      map_mul' := fun s₁ s₂ ↦ Units.ext <| by
        simp only [hh.coe_unit, Units.val_mul, ← map_mul, single_mul_single, one_mul] }
  let uG_units : G →* Qˣ := Semigroup.IsRightGroupOfFractions.liftHom hι u
  let uG : G →* Q := (Units.coeHom Q).comp uG_units
  have huG_iota : ∀ s : S, uG (ι s) = h (single s (1 : F)) := fun s ↦ by simp [uG, uG_units, u]
  let v₀ : Qˣ := u s₀
  let fFun : F → Q := fun r ↦ h (single s₀ r) * ↑v₀⁻¹
  have hv₀_val : (v₀ : Q) = h (single s₀ (1 : F)) :=
    hh.coe_unit _ (isRegular_single_one_semigroup s₀)
  have hsingle_comm_v₀ : ∀ (s : S) (r : F),
      h (single s r) * (v₀ : Q) = h (single s (1 : F)) * h (single s₀ r) := fun s r ↦ by
    rw [hv₀_val, ← map_mul, ← map_mul, single_mul_single, single_mul_single, mul_one, one_mul]
  have hv₀_comm_single : ∀ (s : S) (r : F),
      (v₀ : Q) * h (single s r) = h (single s₀ r) * h (single s (1 : F)) := fun s r ↦ by
    rw [hv₀_val, ← map_mul, ← map_mul, single_mul_single, single_mul_single, one_mul, mul_one]
  have hfFun_single_right : ∀ (s : S) (r : F), h (single s r) = h (single s (1 : F)) * fFun r :=
    fun s r ↦ by
      dsimp only [fFun]
      rw [← mul_assoc, ← hsingle_comm_v₀ s r, mul_assoc, Units.mul_inv, mul_one]
  have hfFun_eq_left : ∀ r : F, fFun r = ↑v₀⁻¹ * h (single s₀ r) := fun r ↦ by
    refine v₀.isUnit.mul_left_cancel ?_
    dsimp only [fFun]
    rw [← mul_assoc, hv₀_comm_single s₀ r, ← hv₀_val, mul_assoc, Units.mul_inv, mul_one,
      ← mul_assoc, Units.mul_inv, one_mul]
  have hfFun_single_left : ∀ (s : S) (r : F), h (single s r) = fFun r * h (single s (1 : F)) :=
    fun s r ↦ by
      rw [hfFun_eq_left, mul_assoc, ← hv₀_comm_single s r, ← mul_assoc, Units.inv_mul, one_mul]
  let f : F →+* Q :=
    { toFun := fFun
      map_one' := by dsimp only [fFun]; rw [← hv₀_val, Units.mul_inv]
      map_mul' := fun r₁ r₂ ↦ (v₀.isUnit.mul_right_cancel <| by
        calc
          (fFun r₁ * fFun r₂) * (v₀ : Q) = fFun r₁ * (fFun r₂ * h (single s₀ (1 : F))) := by
            rw [mul_assoc, hv₀_val]
          _ = (↑v₀⁻¹ * h (single s₀ r₁)) * h (single s₀ r₂) := by
            rw [← hfFun_single_left s₀ r₂, hfFun_eq_left r₁]
          _ = ↑v₀⁻¹ * h (single s₀ (r₁ * r₂) * single s₀ (1 : F)) := by
            rw [mul_assoc, ← map_mul, single_mul_single, single_mul_single, mul_one]
          _ = (↑v₀⁻¹ * h (single s₀ (r₁ * r₂))) * (v₀ : Q) := by rw [map_mul, ← hv₀_val, mul_assoc]
          _ = fFun (r₁ * r₂) * (v₀ : Q) := by rw [← hfFun_eq_left]).symm
      map_zero' := by simp [fFun]
      map_add' := fun r₁ r₂ ↦ by simp [fFun, add_mul] }
  have hcomm_s : ∀ (r : F) (s : S), Commute (f r) (uG_units (ι s) : Q) := fun r s ↦ by
    rw [Commute, SemiconjBy]
    change fFun r * uG (ι s) = uG (ι s) * fFun r
    rw [huG_iota]
    exact (hfFun_single_left s r).symm.trans (hfFun_single_right s r)
  have hcomm : ∀ (r : F) (g : G), Commute (f r) (uG g) := fun r g ↦ by
    obtain ⟨a, b, rfl⟩ := hι.2 g
    change Commute (f r) ((uG_units (ι a * (ι b)⁻¹) : Qˣ) : Q)
    rw [map_mul, map_inv, Units.val_mul]
    exact (hcomm_s r a).mul_right (hcomm_s r b).units_inv_right
  let φ : MonoidAlgebra F G →+* Q := liftNCRingHom f uG hcomm
  have hφ_comp : ∀ x : MonoidAlgebra F S, φ (mapDomainNonUnitalRingHom F ι x) = h x := fun x ↦ by
    induction x using induction_linear with
    | zero => simp
    | add _ _ hx₁ hx₂ => rw [map_add, map_add, map_add, hx₁, hx₂]
    | single s r =>
      rw [mapDomainNonUnitalRingHom_apply, mapDomain_single, liftNCRingHom_single, huG_iota]
      exact (hfFun_single_left s r).symm
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨t, ht⟩ := hι.exists_common_denom x.coeff.support
    obtain ⟨xS, hmul⟩ := exists_mapDomain_eq_mul_single_of_forall ι x ht
    have hxS0 : h xS = 0 := by rw [← hφ_comp xS, ← hmul, map_mul, hx, zero_mul]
    have hxS_zero : xS = 0 := hh.injective (hxS0.trans (map_zero h).symm)
    rw [hxS_zero, map_zero] at hmul
    exact single_one_unit_cancel_right (ι t) (hmul.trans (zero_mul _).symm)
  exact ⟨φ, hφ_inj, hφ_comp⟩

/-- If a cancellative semigroup `S` admits a right group of fractions `ι : S →ₙ* G` and
`MonoidAlgebra F S` admits a centrally essential right classical quotient ring `Q`, then `G` is an
FC-group. -/
theorem isFCGroup_of_isRightClassicalQuotient_semigroup {F S G Q : Type*} [Field F]
    [Semigroup S] [IsCancelMul S] [Nonempty S] [Group G] [Ring Q] {ι : S →ₙ* G}
    (hι : Semigroup.IsRightGroupOfFractions ι) {h : MonoidAlgebra F S →ₙ+* Q}
    (hh : NonUnitalRing.IsRightClassicalQuotient h)
    (hce : NonUnitalRing.IsCentrallyEssential Q) :
    Group.IsFCGroup G := by
  classical
  obtain ⟨φ, hφ_inj, hφ_comp⟩ := extendSemigroupQuotientRingHom hι hh
  rw [Group.isFCGroup_iff]
  intro g
  have hcarr : (ConjClasses.mk g).carrier = conjugatesOf g := by
    ext k; rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]
    rfl
  rw [hcarr]
  have hconj_eq : ∀ x : G,
      φ (single (x * g * x⁻¹) (1 : F)) = φ (single x 1) * φ (single g 1) * φ (single x⁻¹ 1) :=
    fun x ↦ by
      rw [← map_mul, ← map_mul, single_mul_single, single_mul_single, one_mul, one_mul]
  have hx_inv : ∀ x : G, φ (single x (1 : F)) * φ (single x⁻¹ (1 : F)) = 1 := fun x ↦ by
    rw [← map_mul, single_mul_single, mul_inv_cancel, one_mul, ← one_def, map_one]
  by_cases hgZ : φ (single g (1 : F)) ∈ NonUnitalSubring.center Q
  · refine (Set.finite_singleton g).subset fun k hk ↦ ?_
    rcases isConj_iff.mp hk with ⟨x, rfl⟩
    rw [Set.mem_singleton_iff]
    apply single_left_injective (R := F) one_ne_zero
    apply hφ_inj
    rw [hconj_eq x, NonUnitalSubring.mem_center_iff.mp hgZ (φ (single x (1 : F))),
      mul_assoc, hx_inv x, mul_one]
  · obtain ⟨c, hcZ, d, hdZ, hc0, _, hcd⟩ :=
      @NonUnitalRing.IsCentrallyEssential.exists_mul_mem_center Q _ hce
        (φ (single g (1 : F))) hgZ
    obtain ⟨α, β, hβ, hcβ⟩ := hh.exists_mul_eq c
    have hα0 : α ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hcβ
      exact hc0 ((hh.isUnit β hβ).mul_left_eq_zero.mp hcβ)
    let αG : MonoidAlgebra F G := mapDomainNonUnitalRingHom F ι α
    have hαG0 : αG ≠ 0 := fun h0 ↦ hα0 (mapDomain_injective hι.1 h0)
    obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr (coeff_injective.ne hαG0)
    refine (αG.coeff.support.image fun t : G ↦ g * t * k⁻¹).finite_toSet.subset fun y hy ↦ ?_
    rcases isConj_iff.mp hy with ⟨x, rfl⟩
    have hmul_c : φ (single (x * g * x⁻¹) (1 : F)) * c = φ (single g (1 : F)) * c := by
      calc
        φ (single (x * g * x⁻¹) (1 : F)) * c
          = φ (single x 1) * (φ (single g 1) * (φ (single x⁻¹ 1) * c)) := by
            rw [hconj_eq x, mul_assoc (φ (single x 1)), mul_assoc (φ (single x 1)),
              mul_assoc (φ (single g 1))]
        _ = φ (single x 1) * (φ (single g 1) * c) * φ (single x⁻¹ 1) := by
            rw [NonUnitalSubring.mem_center_iff.mp hcZ (φ (single x⁻¹ 1)),
              ← mul_assoc (φ (single g 1)), ← mul_assoc (φ (single x 1))]
        _ = (φ (single x 1) * d) * φ (single x⁻¹ 1) := by rw [hcd]
        _ = d * (φ (single x 1) * φ (single x⁻¹ 1)) := by
            rw [NonUnitalSubring.mem_center_iff.mp hdZ (φ (single x 1)), mul_assoc]
        _ = φ (single g (1 : F)) * c := by rw [hx_inv x, mul_one, hcd]
    have hmul_α : single (x * g * x⁻¹) (1 : F) * αG = single g (1 : F) * αG := hφ_inj <| by
      rw [map_mul, map_mul, show φ αG = h α from hφ_comp α, ← hcβ, ← mul_assoc, ← mul_assoc, hmul_c]
    have hcoeff : αG.coeff (g⁻¹ * (x * g * x⁻¹ * k)) ≠ 0 := by
      have hk' := Finsupp.mem_support_iff.mp hk
      have h1 : (single (x * g * x⁻¹) (1 : F) * αG).coeff (x * g * x⁻¹ * k) = αG.coeff k := by
        rw [coeff_single_mul_apply, one_mul, inv_mul_cancel_left]
      have h2 : (single g (1 : F) * αG).coeff (x * g * x⁻¹ * k) =
          αG.coeff (g⁻¹ * (x * g * x⁻¹ * k)) := by
        rw [coeff_single_mul_apply, one_mul]
      rwa [← h2, ← hmul_α, h1]
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨g⁻¹ * (x * g * x⁻¹ * k), Finsupp.mem_support_iff.mpr hcoeff, ?_⟩)
    group

/-- If a cancellative semigroup algebra `MonoidAlgebra F S` over a field `F` admits a centrally
essential right classical quotient ring `Q`, then `MonoidAlgebra F S` is itself centrally
essential. -/
theorem isCentrallyEssential_semigroup_of_isRightClassicalQuotient {F S Q : Type*} [Field F]
    [Semigroup S] [IsCancelMul S] [Nonempty S] [Ring Q] {h : MonoidAlgebra F S →ₙ+* Q}
    (hh : NonUnitalRing.IsRightClassicalQuotient h)
    (hce : NonUnitalRing.IsCentrallyEssential Q) :
    NonUnitalRing.IsCentrallyEssential (MonoidAlgebra F S) := by
  have hOre : Semigroup.HasRightOreProperty S :=
    hasRightOreProperty_of_satisfiesRightOreRegular_monoidAlgebra F hh.satisfiesRightOreRegular
  have hι : Semigroup.IsRightGroupOfFractions (Semigroup.RightOreGroup.of hOre) :=
    Semigroup.RightOreGroup.isRightGroupOfFractions hOre
  have hFC : Group.IsFCGroup (Semigroup.RightOreGroup hOre) :=
    isFCGroup_of_isRightClassicalQuotient_semigroup hι hh hce
  rw [NonUnitalRing.isCentrallyEssential_iff]
  intro a haZ
  have ha0 : a ≠ 0 := fun h0 ↦ haZ (h0 ▸ (NonUnitalSubring.center _).zero_mem)
  have hha0 : h a ≠ 0 := fun h0 ↦ ha0 (hh.injective (h0.trans (map_zero h).symm))
  obtain ⟨c, hcZ, hhacZ, hhac0⟩ :=
    (@NonUnitalRing.isCentrallyEssential_iff_forall_ne_zero Q _).mp hce (h a) hha0
  obtain ⟨r, b, hb, hcb⟩ := hh.exists_mul_eq c
  obtain ⟨z, hz, hbzZ, _⟩ := exists_regular_mul_mem_center_semigroup_of_isFCGroup hι hb
  let d : MonoidAlgebra F S := b * z
  have hd_reg : IsRegular d := hb.mul hz
  have hhdZ : h d ∈ Subring.center Q := hh.mem_center_of_mem_center hbzZ
  have hcrz : c * h d = h (r * z) := by
    calc
      c * h d = (c * h b) * h z := by dsimp only [d]; rw [map_mul, mul_assoc]
      _ = h (r * z) := by rw [hcb, map_mul]
  have hrzZ : r * z ∈ NonUnitalSubring.center (MonoidAlgebra F S) := by
    rw [← hh.map_mem_center_iff, ← hcrz]
    exact (Subring.center Q).mul_mem hcZ hhdZ
  have harzZ : a * (r * z) ∈ NonUnitalSubring.center (MonoidAlgebra F S) := by
    rw [← hh.map_mem_center_iff, map_mul, ← hcrz, ← mul_assoc]
    exact (Subring.center Q).mul_mem hhacZ hhdZ
  have hrz0 : r * z ≠ 0 := fun h0 ↦ by
    have h0' : c * h d = 0 := by rw [hcrz, h0, map_zero]
    have hc0 : c ≠ 0 := fun hc ↦ hhac0 (by rw [hc, mul_zero])
    exact hc0 ((hh.isUnit d hd_reg).mul_left_eq_zero.mp h0')
  have harz0 : a * (r * z) ≠ 0 := fun h0 ↦ by
    have h0' : (h a * c) * h d = 0 := by rw [mul_assoc, hcrz, ← map_mul, h0, map_zero]
    exact hhac0 ((hh.isUnit d hd_reg).mul_left_eq_zero.mp h0')
  exact ⟨r * z, hrzZ, a * (r * z), harzZ, hrz0, harz0, rfl⟩

end ClassicalQuotientAndSemigroupTransfer

/-! ### 5. Noncommutative positive and negative group-algebra witnesses -/

section Witnesses

private lemma mem_center_groupAlgebra_comm_iff {R G : Type*} [CommRing R] [Group G]
    {f : MonoidAlgebra R G} :
    f ∈ NonUnitalSubring.center (MonoidAlgebra R G) ↔
      ∀ u g : G, f.coeff (u * g * u⁻¹) = f.coeff g := by
  rw [NonUnitalSubring.mem_center_iff]
  refine ⟨fun h u g ↦ ?_, fun h y ↦ ?_⟩
  · have hcomm := congrArg (fun a : MonoidAlgebra R G ↦ a.coeff (u * g)) (h (single u 1))
    simpa [coeff_single_mul_apply, coeff_mul_single_apply, mul_assoc] using hcomm.symm
  · induction y using induction_linear with
    | zero => simp
    | add _ _ hx hy => rw [add_mul, mul_add, hx, hy]
    | single u r =>
      ext k
      rw [coeff_single_mul_apply, coeff_mul_single_apply, mul_comm r _]
      have hk := (h u (u⁻¹ * k)).symm
      rw [mul_inv_cancel_left] at hk
      rw [hk]

private lemma dihedral_four_conj_eq_self_or_mul_r_two (u g : DihedralGroup 4) :
    u * g * u⁻¹ = g ∨ u * g * u⁻¹ = g * DihedralGroup.r 2 := by
  revert u g; decide

private lemma dihedral_four_conj_eq_one_iff (u g : DihedralGroup 4) :
    u * g * u⁻¹ = 1 ↔ g = 1 := by
  revert u g; decide

private lemma dihedral_four_conj_eq_r_two_iff (u g : DihedralGroup 4) :
    u * g * u⁻¹ = DihedralGroup.r 2 ↔ g = DihedralGroup.r 2 := by
  revert u g; decide

private lemma dihedral_four_r_two_mul_r_two :
    (DihedralGroup.r 2 : DihedralGroup 4) * DihedralGroup.r 2 = 1 := by decide

private lemma dihedral_four_inv_r_two :
    (DihedralGroup.r 2 : DihedralGroup 4)⁻¹ = DihedralGroup.r 2 := by decide

/-- Positive noncommutative modular group-algebra witness:
`MonoidAlgebra (ZMod 2) (DihedralGroup 4)` is centrally essential. -/
theorem isCentrallyEssential_zmod_two_dihedral_four :
    NonUnitalRing.IsCentrallyEssential (MonoidAlgebra (ZMod 2) (DihedralGroup 4)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [NonUnitalRing.isCentrallyEssential_iff]
  intro a haZ
  let z₂ : MonoidAlgebra (ZMod 2) (DihedralGroup 4) := single (DihedralGroup.r 2) 1
  let x : MonoidAlgebra (ZMod 2) (DihedralGroup 4) := 1 + z₂
  have hx_coeff : ∀ g : DihedralGroup 4,
      (a * x).coeff g = a.coeff g + a.coeff (g * DihedralGroup.r 2) := fun g ↦ by
    dsimp only [x, z₂]
    rw [mul_add, mul_one, coeff_add, Finsupp.add_apply, coeff_mul_single_apply,
      dihedral_four_inv_r_two, mul_one]
  have hxZ : x ∈ NonUnitalSubring.center (MonoidAlgebra (ZMod 2) (DihedralGroup 4)) := by
    rw [mem_center_groupAlgebra_comm_iff]
    intro u g
    simp only [x, z₂, coeff_add, Finsupp.add_apply, one_def, coeff_single,
      Finsupp.single_apply, eq_comm (a := (1 : DihedralGroup 4)),
      eq_comm (a := DihedralGroup.r 2), dihedral_four_conj_eq_one_iff,
      dihedral_four_conj_eq_r_two_iff]
  have haxZ : a * x ∈ NonUnitalSubring.center (MonoidAlgebra (ZMod 2) (DihedralGroup 4)) := by
    rw [mem_center_groupAlgebra_comm_iff]
    intro u g
    rw [hx_coeff (u * g * u⁻¹), hx_coeff g]
    rcases dihedral_four_conj_eq_self_or_mul_r_two u g with hconj | hconj
    · rw [hconj]
    · rw [hconj, mul_assoc, dihedral_four_r_two_mul_r_two, mul_one, add_comm]
  have hx0 : x ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun f : MonoidAlgebra (ZMod 2) (DihedralGroup 4) ↦ f.coeff 1) h0
    have hne : (DihedralGroup.r 2 : DihedralGroup 4) ≠ 1 := by decide
    dsimp only [x, z₂] at hc
    rw [coeff_add, Finsupp.add_apply, coeff_one_one, coeff_single,
      Finsupp.single_eq_of_ne hne.symm, add_zero, coeff_zero, Finsupp.zero_apply] at hc
    exact one_ne_zero hc
  have hax0 : a * x ≠ 0 := fun h0 ↦ by
    apply haZ
    rw [mem_center_groupAlgebra_comm_iff]
    intro u g
    have hcoeff_eq : ∀ k : DihedralGroup 4, a.coeff (k * DihedralGroup.r 2) = a.coeff k :=
      fun k ↦ by
        have hk0 : (a * x).coeff k = 0 := by rw [h0, coeff_zero, Finsupp.zero_apply]
        rw [hx_coeff k] at hk0
        have hchar : ∀ y z : ZMod 2, y + z = 0 → z = y := by decide
        exact hchar _ _ hk0
    rcases dihedral_four_conj_eq_self_or_mul_r_two u g with hconj | hconj
    · rw [hconj]
    · rw [hconj, hcoeff_eq g]
  exact ⟨x, hxZ, a * x, haxZ, hx0, hax0, rfl⟩

/-- `MonoidAlgebra (ZMod 2) (DihedralGroup 4)` is noncommutative. -/
theorem exists_mul_ne_zmod_two_dihedral_four :
    ∃ a b : MonoidAlgebra (ZMod 2) (DihedralGroup 4), a * b ≠ b * a := by
  refine ⟨single (DihedralGroup.r 1) 1, single (DihedralGroup.sr 0) 1, fun h ↦ ?_⟩
  rw [single_mul_single, single_mul_single] at h
  have hgroup : (DihedralGroup.r 1 : DihedralGroup 4) * DihedralGroup.sr 0 =
      DihedralGroup.sr 0 * DihedralGroup.r 1 :=
    single_left_injective (by decide : (1 : ZMod 2) * 1 ≠ 0) h
  revert hgroup
  decide

/-- Negative characteristic-zero witness: `MonoidAlgebra ℚ (Equiv.Perm (Fin 3))` (`ℚ[S₃]`) is not
centrally essential. -/
theorem not_isCentrallyEssential_rat_perm_fin_three :
    ¬ NonUnitalRing.IsCentrallyEssential (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) := by
  intro hce
  have hcomm := group_mul_comm_of_isCentrallyEssential_of_charZero ℚ
    (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (0 : Fin 3) 2)
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) hcomm
  revert h0
  decide

end Witnesses

end MonoidAlgebra

end PaperLib
