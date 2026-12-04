/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Augmentation
public import TauCeti.GroupTheory.LocallyFinite

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Nil Augmentation Ideals and the Connell–Passman Local Finiteness Conjecture

This module defines `PaperLib.MonoidAlgebra.NilAugmentationLocallyFiniteConjecture`, the open
problem of Connell (1963) and Passman asking whether a group $G$ whose group-algebra augmentation
ideal $\ker(\varepsilon \colon F[G] \to F)$ over a field $F$ is nil must be locally finite. All
structural theorems and sharpness witnesses in this module are proved unconditionally under
standard Lean axioms:

* In prime characteristic $p$, nilness of the augmentation ideal forces $G$ to be a $p$-group.
* In characteristic $0$, nilness of the augmentation ideal forces $G$ to be trivial (and hence
  locally finite), yielding equivalence between the general-field and prime-characteristic
  $p$-group formulations of the conjecture.
* For commutative groups $G$, nilness of the augmentation ideal unconditionally implies local
  finiteness.
* Realizability and sharpness witnesses demonstrate that nilness holds on $\mathbb{F}_2[C_2]$,
  whereas local finiteness fails without nilness ($\mathbb{F}_2[\mathbb{Z}]$) and nilness fails on
  finite groups when $\mathrm{char}(F) \nmid |G|$ ($\mathbb{F}_3[C_2]$).

## Main definitions

* `PaperLib.MonoidAlgebra.NilAugmentationLocallyFiniteConjecture`: the Connell–Passman nil
  augmentation conjecture over fields.

## Main results

* `PaperLib.MonoidAlgebra.nilAugmentationLocallyFiniteConjecture_def` and
  `PaperLib.MonoidAlgebra.nilAugmentationLocallyFiniteConjecture_iff`: definitional and unfolding
  APIs.
* `PaperLib.MonoidAlgebra.isPGroup_of_charP_of_nil_ker_augmentation`: in prime characteristic $p$,
  a nil augmentation ideal forces $G$ to be a $p$-group.
* `PaperLib.MonoidAlgebra.subsingleton_of_charZero_of_nil_ker_augmentation` and
  `PaperLib.MonoidAlgebra.isLocallyFinite_of_charZero_of_nil_ker_augmentation`: in characteristic
  $0$, a nil augmentation ideal forces $G$ to be trivial and locally finite.
* `PaperLib.MonoidAlgebra.nilAugmentationLocallyFiniteConjecture_iff_charP_isPGroup`: equivalence
  of the general conjecture with its restriction to prime-characteristic fields and $p$-groups.
* `PaperLib.MonoidAlgebra.isLocallyFinite_of_commGroup_of_nil_ker_augmentation`: unconditional
  abelian case.
* `PaperLib.MonoidAlgebra.forall_mem_ker_augmentation_isNilpotent_zmod_two`,
  `PaperLib.MonoidAlgebra.not_isLocallyFinite_multiplicative_int`, and
  `PaperLib.MonoidAlgebra.not_isNilpotent_single_sub_one_zmod_three`: realizability and sharpness
  results.

## References

* I. G. Connell, *On the group ring*, Canad. J. Math. **15** (1963), 650–685,
  doi:10.4153/cjm-1963-067-0.
* D. S. Passman, *The Algebraic Structure of Group Rings*, Wiley-Interscience, New York, 1977.
* J. Okniński, *Semigroup Algebras*, Monographs and Textbooks in Pure and Applied Mathematics
  **138**, Marcel Dekker, New York, 1991.
* S. K. Sehgal, *Units in Integral Group Rings*, Pitman Monographs and Surveys in Pure and Applied
  Mathematics **69**, Longman Scientific & Technical, Harlow, 1993.
-/

public section

open MonoidAlgebra (augmentation augmentation_single coeff_add coeff_single coeff_sub coeff_sum
  coeff_zero one_def single single_mul_single single_pow smul_single)

namespace PaperLib.MonoidAlgebra

section ConjectureDefinition

universe u v

/-- The Connell–Passman nil augmentation ideal conjecture: for any field $F$ and group $G$, if
every element of the augmentation ideal $\ker(\varepsilon \colon F[G] \to F)$ is nilpotent, then
$G$ is locally finite.

Formulated universally across all fields (`Type u`) and groups (`Type v`); by
`PaperLib.MonoidAlgebra.nilAugmentationLocallyFiniteConjecture_iff_charP_isPGroup`, this is
equivalent to the characteristic-$p$ $p$-group formulation (Passman, *The Algebraic Structure of
Group Rings*, Problem 4). -/
@[expose] def NilAugmentationLocallyFiniteConjecture : Prop :=
  ∀ (F : Type u) [Field F] (G : Type v) [Group G],
    (∀ α ∈ RingHom.ker (augmentation F G), IsNilpotent α) →
      TauCeti.Group.IsLocallyFinite G

/-- Definitional equality for `PaperLib.MonoidAlgebra.NilAugmentationLocallyFiniteConjecture`. -/
lemma nilAugmentationLocallyFiniteConjecture_def :
    NilAugmentationLocallyFiniteConjecture.{u, v} =
      ∀ (F : Type u) [Field F] (G : Type v) [Group G],
        (∀ α ∈ RingHom.ker (augmentation F G), IsNilpotent α) →
          TauCeti.Group.IsLocallyFinite G :=
  rfl

/-- Unfolding equivalence for `PaperLib.MonoidAlgebra.NilAugmentationLocallyFiniteConjecture`. -/
lemma nilAugmentationLocallyFiniteConjecture_iff :
    NilAugmentationLocallyFiniteConjecture.{u, v} ↔
      ∀ (F : Type u) [Field F] (G : Type v) [Group G],
        (∀ α ∈ RingHom.ker (augmentation F G), IsNilpotent α) →
          TauCeti.Group.IsLocallyFinite G :=
  Iff.rfl

end ConjectureDefinition

section StructuralTheorems

private lemma single_sub_one_mem_ker_augmentation {F G : Type*} [Field F] [Group G] (g : G) :
    single g (1 : F) - 1 ∈ RingHom.ker (augmentation F G) := by
  rw [RingHom.mem_ker, map_sub, map_one, augmentation_single, sub_self]

private lemma aeval_X_sub_one {F G : Type*} [Field F] [Group G] (g : G) :
    Polynomial.aeval (single g (1 : F)) (Polynomial.X - 1 : Polynomial F) =
      single g (1 : F) - 1 := by
  simp

private lemma aeval_X_pow {F G : Type*} [Field F] [Group G] (g : G) (m : ℕ) :
    Polynomial.aeval (single g (1 : F)) (Polynomial.X ^ m : Polynomial F) =
      single (g ^ m) (1 : F) := by
  simp [single_pow]

/-- In prime characteristic $p$, if every element of the augmentation ideal of $F[G]$ is
nilpotent, then $G$ is a $p$-group. -/
theorem isPGroup_of_charP_of_nil_ker_augmentation {F G : Type*} [Field F] [Group G] {p : ℕ}
    (hp : p.Prime) [CharP F p]
    (hnil : ∀ α ∈ RingHom.ker (augmentation F G), IsNilpotent α) :
    IsPGroup p G := by
  have : Fact p.Prime := ⟨hp⟩
  rw [isPGroup_iff_orderOf_dvd_pow]
  intro g
  obtain ⟨n, hn⟩ := hnil (single g (1 : F) - 1) (single_sub_one_mem_ker_augmentation g)
  have hpow0 : (single g (1 : F) - 1) ^ p ^ n = 0 :=
    pow_eq_zero_of_le (Nat.lt_pow_self hp.one_lt).le hn
  have haeval :
      Polynomial.aeval (single g (1 : F)) ((Polynomial.X - 1 : Polynomial F) ^ p ^ n) = 0 := by
    rw [map_pow, aeval_X_sub_one, hpow0]
  rw [sub_pow_char_pow, one_pow, map_sub, aeval_X_pow, map_one, sub_eq_zero] at haeval
  have hgn : g ^ p ^ n = 1 := by
    have hcoeff := congrArg (fun x : MonoidAlgebra F G ↦ x.coeff (g ^ p ^ n)) haeval
    rw [one_def, coeff_single, coeff_single] at hcoeff
    by_contra hne
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hcoeff
    exact one_ne_zero hcoeff
  exact ⟨n, orderOf_dvd_iff_pow_eq_one.mpr hgn⟩

private lemma aeval_sum_single {F G : Type*} [Field F] [Group G] (g : G) (q : Polynomial F) :
    Polynomial.aeval (single g (1 : F)) q =
      ∑ i ∈ q.support, single (g ^ i) (q.coeff i) := by
  conv_lhs => rw [q.as_sum_support_C_mul_X_pow]
  simp only [map_sum, map_mul, Polynomial.aeval_C, aeval_X_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_single, smul_eq_mul, mul_one]

private lemma aeval_injective_of_not_isOfFinOrder {F G : Type*} [Field F] [Group G] {g : G}
    (hg : ¬ IsOfFinOrder g) :
    Function.Injective
      (Polynomial.aeval (R := F) (A := MonoidAlgebra F G) (single g (1 : F))) := by
  have hinj_pow : Function.Injective (fun i : ℕ ↦ g ^ i) := by
    intro i j hij
    dsimp only at hij
    wlog hle : i ≤ j generalizing i j
    · exact (this hij.symm (le_of_not_ge hle)).symm
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · exfalso
      apply hg
      rw [isOfFinOrder_iff_pow_eq_one]
      refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
      have hmul : g ^ (j - i) * g ^ i = 1 * g ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hle, one_mul, hij]
      exact mul_right_cancel hmul
  rw [injective_iff_map_eq_zero]
  intro q hq
  ext k
  rw [Polynomial.coeff_zero]
  by_cases hk : k ∈ q.support
  · have hcoeff := congrArg (fun x : MonoidAlgebra F G ↦ x.coeff (g ^ k)) hq
    rw [aeval_sum_single, coeff_zero, coeff_sum, Finset.sum_apply'] at hcoeff
    simp_rw [coeff_single] at hcoeff
    rw [Finset.sum_eq_single_of_mem k hk] at hcoeff
    · simpa using hcoeff
    · intro i _ hik
      exact Finsupp.single_eq_of_ne fun heq ↦ hik (hinj_pow heq).symm
  · exact Polynomial.notMem_support_iff.mp hk

private lemma eq_one_of_isOfFinOrder_of_single_sub_one_pow_eq_zero {F G : Type*} [Field F]
    [CharZero F] [Group G] {g : G} (hfin : IsOfFinOrder g) {n : ℕ}
    (hn : (single g (1 : F) - 1) ^ n = 0) : g = 1 := by
  set m := orderOf g
  have hm_pos : 0 < m := hfin.orderOf_pos
  let S : Polynomial F := ∑ i ∈ Finset.range m, Polynomial.X ^ i
  have hmul_S : (Polynomial.X - 1) * S = Polynomial.X ^ m - 1 := by
    simpa [S, mul_comm] using geom_sum_mul Polynomial.X m
  have hnot_dvd : ¬ (Polynomial.X - Polynomial.C (1 : F)) ∣ S := by
    intro hdvd
    have hev : S.eval 1 = 0 := Polynomial.dvd_iff_isRoot.mp hdvd
    have hS1 : S.eval 1 = (m : F) := by simp [S]
    rw [hS1, Nat.cast_eq_zero] at hev
    omega
  have hcop : IsCoprime ((Polynomial.X - Polynomial.C (1 : F)) ^ n) S :=
    ((Polynomial.irreducible_X_sub_C (1 : F)).coprime_iff_not_dvd.mpr hnot_dvd).pow_left
  obtain ⟨u, v, huv⟩ := hcop
  rw [Polynomial.C_1] at huv
  have haeval_pow :
      Polynomial.aeval (single g (1 : F)) ((Polynomial.X - 1 : Polynomial F) ^ n) = 0 := by
    rw [map_pow, aeval_X_sub_one, hn]
  have huv_alg := congrArg (Polynomial.aeval (single g (1 : F))) huv
  rw [map_add, map_mul, map_mul, map_one, haeval_pow, mul_zero, zero_add] at huv_alg
  have hprod0 : (single g (1 : F) - 1) * Polynomial.aeval (single g (1 : F)) S = 0 := by
    rw [← aeval_X_sub_one g, ← map_mul, hmul_S, map_sub, aeval_X_pow, map_one, pow_orderOf_eq_one,
      ← one_def, sub_self]
  have hcomm : Commute (Polynomial.aeval (single g (1 : F)) S)
      (Polynomial.aeval (single g (1 : F)) v) :=
    (Commute.all S v).map (Polynomial.aeval (single g (1 : F)))
  have hsub0 : single g (1 : F) - 1 = 0 := by
    calc single g (1 : F) - 1
        = (single g (1 : F) - 1) *
            (Polynomial.aeval (single g (1 : F)) S * Polynomial.aeval (single g (1 : F)) v) := by
          rw [hcomm.eq, huv_alg, mul_one]
      _ = ((single g (1 : F) - 1) * Polynomial.aeval (single g (1 : F)) S) *
            Polynomial.aeval (single g (1 : F)) v := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hprod0, zero_mul]
  have h1 : single g (1 : F) = (1 : MonoidAlgebra F G) := sub_eq_zero.mp hsub0
  have hcoeff := congrArg (fun x : MonoidAlgebra F G ↦ x.coeff g) h1
  rw [one_def, coeff_single, coeff_single] at hcoeff
  by_contra hg1
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hg1] at hcoeff
  exact one_ne_zero hcoeff

/-- In characteristic $0$, if every element of the augmentation ideal of $F[G]$ is nilpotent, then
$G$ is a subsingleton (trivial group). -/
theorem subsingleton_of_charZero_of_nil_ker_augmentation {F G : Type*} [Field F] [CharZero F]
    [Group G]
    (hnil : ∀ α ∈ RingHom.ker (augmentation F G), IsNilpotent α) :
    Subsingleton G := by
  refine ⟨fun a b ↦ ?_⟩
  rw [← mul_inv_eq_one]
  set g := a * b⁻¹
  obtain ⟨n, hn⟩ := hnil (single g (1 : F) - 1) (single_sub_one_mem_ker_augmentation g)
  by_cases hfin : IsOfFinOrder g
  · exact eq_one_of_isOfFinOrder_of_single_sub_one_pow_eq_zero hfin hn
  · exfalso
    have hinj := aeval_injective_of_not_isOfFinOrder (F := F) hfin
    have haeval0 : Polynomial.aeval (single g (1 : F)) ((Polynomial.X - 1 : Polynomial F) ^ n) =
        Polynomial.aeval (single g (1 : F)) (0 : Polynomial F) := by
      rw [map_pow, aeval_X_sub_one, hn, map_zero]
    exact pow_ne_zero n (Polynomial.X_sub_C_ne_zero (1 : F)) (hinj haeval0)

/-- In characteristic $0$, if every element of the augmentation ideal of $F[G]$ is nilpotent, then
$G$ is locally finite. -/
theorem isLocallyFinite_of_charZero_of_nil_ker_augmentation {F G : Type*} [Field F] [CharZero F]
    [Group G]
    (hnil : ∀ α ∈ RingHom.ker (augmentation F G), IsNilpotent α) :
    TauCeti.Group.IsLocallyFinite G := by
  have : Subsingleton G := subsingleton_of_charZero_of_nil_ker_augmentation hnil
  exact TauCeti.Group.IsLocallyFinite.of_finite

/-- `PaperLib.MonoidAlgebra.NilAugmentationLocallyFiniteConjecture` is equivalent to its
restriction to fields of prime characteristic $p$ and $p$-groups. -/
theorem nilAugmentationLocallyFiniteConjecture_iff_charP_isPGroup.{u, v} :
    NilAugmentationLocallyFiniteConjecture.{u, v} ↔
      ∀ (F : Type u) [Field F] (G : Type v) [Group G] (p : ℕ),
        p.Prime → CharP F p → IsPGroup p G →
          (∀ α ∈ RingHom.ker (augmentation F G), IsNilpotent α) →
            TauCeti.Group.IsLocallyFinite G := by
  constructor
  · intro h F _ G _ _ _ _ _ hnil
    exact h F G hnil
  · intro h F _ G _ hnil
    rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
    · have : CharP F (ringChar F) := ringChar.charP F
      exact h F G (ringChar F) hp this (isPGroup_of_charP_of_nil_ker_augmentation hp hnil) hnil
    · have : CharP F 0 := h0 ▸ ringChar.charP F
      have : CharZero F := CharP.charP_to_charZero F
      exact isLocallyFinite_of_charZero_of_nil_ker_augmentation hnil

/-- Unconditional abelian case: for any field $F$ and commutative group $G$, if every element of
the augmentation ideal of $F[G]$ is nilpotent, then $G$ is locally finite. -/
theorem isLocallyFinite_of_commGroup_of_nil_ker_augmentation {F G : Type*} [Field F] [CommGroup G]
    (hnil : ∀ α ∈ RingHom.ker (augmentation F G), IsNilpotent α) :
    TauCeti.Group.IsLocallyFinite G := by
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
  · have : CharP F (ringChar F) := ringChar.charP F
    have hP : IsPGroup (ringChar F) G := isPGroup_of_charP_of_nil_ker_augmentation hp hnil
    rw [TauCeti.Group.isLocallyFinite_iff_isMulTorsion]
    intro g
    rw [isOfFinOrder_iff_pow_eq_one]
    obtain ⟨k, hk⟩ := hP g
    exact ⟨ringChar F ^ k, pow_pos hp.pos k, hk⟩
  · have : CharP F 0 := h0 ▸ ringChar.charP F
    have : CharZero F := CharP.charP_to_charZero F
    exact isLocallyFinite_of_charZero_of_nil_ker_augmentation hnil

end StructuralTheorems

section WitnessesAndSharpness

private lemma one_ne_ofAdd_one_zmod_two :
    (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1 := fun h ↦ by
  have : (0 : ZMod 2) = 1 := Multiplicative.ofAdd.injective h
  exact absurd this (by decide)

private lemma eq_one_or_ofAdd_one_zmod_two (h : Multiplicative (ZMod 2)) :
    h = 1 ∨ h = Multiplicative.ofAdd 1 := by
  have hadd : Multiplicative.toAdd h = 0 ∨ Multiplicative.toAdd h = 1 := by
    generalize Multiplicative.toAdd h = t
    fin_cases t
    · left; rfl
    · right; rfl
  rcases hadd with h0 | h1
  · left; exact Multiplicative.toAdd.injective h0
  · right; exact Multiplicative.toAdd.injective h1

private lemma not_isOfFinOrder_ofAdd_int_one :
    ¬ IsOfFinOrder (Multiplicative.ofAdd (1 : ℤ)) := by
  intro htor
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp htor
  have heq : Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ) ^ n) = 0 :=
    congrArg Multiplicative.toAdd hpow
  change n • (1 : ℤ) = 0 at heq
  rw [nsmul_eq_mul, mul_one, Int.natCast_eq_zero] at heq
  omega

/-- Over $\mathbb{F}_2$ and $C_2$, every element $\alpha$ of the augmentation ideal satisfies
$\alpha^2 = 0$. -/
theorem forall_mem_ker_augmentation_sq_eq_zero_zmod_two :
    ∀ α ∈ RingHom.ker (augmentation (ZMod 2) (Multiplicative (ZMod 2))),
      α ^ 2 = 0 := by
  let g₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have h1_ne : (1 : Multiplicative (ZMod 2)) ≠ g₁ := one_ne_ofAdd_one_zmod_two
  intro α hα
  rw [RingHom.mem_ker] at hα
  have hx : α = single 1 (α.coeff 1) + single g₁ (α.coeff g₁) := by
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro h
    rcases eq_one_or_ofAdd_one_zmod_two h with rfl | rfl
    · simp [coeff_add, coeff_single, h1_ne.symm]
    · simp [coeff_add, coeff_single, g₁]
  have haug : α.coeff 1 + α.coeff g₁ = 0 := by
    have hsum : augmentation (ZMod 2) (Multiplicative (ZMod 2)) α =
        α.coeff 1 + α.coeff g₁ := by
      conv_lhs => rw [hx, map_add, augmentation_single, augmentation_single]
    rwa [hsum] at hα
  have hcases2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by
    fin_cases z
    · left; rfl
    · right; rfl
  have hcoeff : α.coeff 1 = α.coeff g₁ := by
    rcases hcases2 (α.coeff 1) with h0 | h0 <;> rcases hcases2 (α.coeff g₁) with h1 | h1
    · rw [h0, h1]
    · rw [h0, h1] at haug; exact absurd haug (by decide)
    · rw [h0, h1] at haug; exact absurd haug (by decide)
    · rw [h0, h1]
  have h01 : α = (α.coeff 1) • (1 + single g₁ (1 : ZMod 2)) := by
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro h
    rcases eq_one_or_ofAdd_one_zmod_two h with rfl | rfl
    · simp [coeff_add, one_def, coeff_single, h1_ne.symm]
    · simp [coeff_add, one_def, coeff_single, g₁, hcoeff]
  have hbase : (1 + single g₁ (1 : ZMod 2)) ^ 2 = 0 := by
    have hm : g₁ * g₁ = 1 := by
      change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0
      congr 1
    rw [pow_two, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, single_mul_single,
      mul_one, hm, ← one_def]
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro h
    simp only [coeff_add, coeff_zero]
    have h2_0 : ∀ z : ZMod 2, z + z = 0 := fun z ↦ by fin_cases z <;> decide
    calc (1 : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))).coeff h +
          (single g₁ (1 : ZMod 2)).coeff h +
          ((single g₁ (1 : ZMod 2)).coeff h +
            (1 : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))).coeff h)
        = ((1 : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))).coeff h +
            (1 : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))).coeff h) +
          ((single g₁ (1 : ZMod 2)).coeff h + (single g₁ (1 : ZMod 2)).coeff h) := by ring
      _ = 0 := by rw [h2_0 _, h2_0 _, add_zero]
  have hsm : α.coeff 1 • (1 + single g₁ (1 : ZMod 2)) =
      (α.coeff 1 • (1 : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)))) *
        (1 + single g₁ (1 : ZMod 2)) := by
    rw [smul_mul_assoc, one_mul]
  have hc : Commute
      (α.coeff 1 • (1 : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))))
      (1 + single g₁ (1 : ZMod 2)) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Algebra.commute_algebraMap_left _ _
  rw [h01, hsm, hc.mul_pow, hbase, mul_zero]

/-- Realizability witness: over $\mathbb{F}_2$ and $C_2$, every element of the augmentation ideal
is nilpotent (in fact satisfies $\alpha^2 = 0$ by
`PaperLib.MonoidAlgebra.forall_mem_ker_augmentation_sq_eq_zero_zmod_two`), and $C_2$ is locally
finite. -/
theorem forall_mem_ker_augmentation_isNilpotent_zmod_two :
    (∀ α ∈ RingHom.ker (augmentation (ZMod 2) (Multiplicative (ZMod 2))),
        IsNilpotent α) ∧
      TauCeti.Group.IsLocallyFinite (Multiplicative (ZMod 2)) :=
  ⟨fun α hα ↦ ⟨2, forall_mem_ker_augmentation_sq_eq_zero_zmod_two α hα⟩,
    TauCeti.Group.IsLocallyFinite.of_finite⟩

/-- In $\mathbb{F}_2[\mathbb{Z}]$, for the generator $g = 1 \in \mathbb{Z}$, the element
$g - 1$ belongs to the augmentation ideal and is not nilpotent. -/
theorem single_sub_one_mem_ker_and_not_isNilpotent_int :
    single (Multiplicative.ofAdd (1 : ℤ)) (1 : ZMod 2) - 1 ∈
        RingHom.ker (augmentation (ZMod 2) (Multiplicative ℤ)) ∧
      ¬ IsNilpotent (single (Multiplicative.ofAdd (1 : ℤ)) (1 : ZMod 2) - 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨single_sub_one_mem_ker_augmentation (F := ZMod 2) (Multiplicative.ofAdd (1 : ℤ)),
      fun hnil ↦ ?_⟩
  have hinj := aeval_injective_of_not_isOfFinOrder (F := ZMod 2) not_isOfFinOrder_ofAdd_int_one
  obtain ⟨n, hn⟩ := hnil
  have hpow :
      Polynomial.aeval (R := ZMod 2) (A := MonoidAlgebra (ZMod 2) (Multiplicative ℤ))
          (single (Multiplicative.ofAdd (1 : ℤ)) (1 : ZMod 2))
          ((Polynomial.X - 1 : Polynomial (ZMod 2)) ^ n) =
        Polynomial.aeval (R := ZMod 2) (A := MonoidAlgebra (ZMod 2) (Multiplicative ℤ))
          (single (Multiplicative.ofAdd (1 : ℤ)) (1 : ZMod 2)) 0 := by
    rw [map_pow, aeval_X_sub_one, hn, map_zero]
  exact pow_ne_zero n (Polynomial.X_sub_C_ne_zero (1 : ZMod 2)) (hinj hpow)

/-- Sharpness witness: dropping nilness of the augmentation ideal allows non-locally-finite groups;
specifically, $\mathbb{Z}$ (`Multiplicative ℤ`) is not locally finite while $\ker(\varepsilon)$
contains a non-nilpotent element (explicitly $g - 1$ for a generator $g$, via
`PaperLib.MonoidAlgebra.single_sub_one_mem_ker_and_not_isNilpotent_int`). -/
theorem not_isLocallyFinite_multiplicative_int :
    ¬ TauCeti.Group.IsLocallyFinite (Multiplicative ℤ) ∧
      ∃ α ∈ RingHom.ker (augmentation (ZMod 2) (Multiplicative ℤ)),
        ¬ IsNilpotent α := by
  refine ⟨fun hloc ↦ not_isOfFinOrder_ofAdd_int_one (hloc.isMulTorsion _),
    single (Multiplicative.ofAdd (1 : ℤ)) (1 : ZMod 2) - 1,
    single_sub_one_mem_ker_and_not_isNilpotent_int⟩

/-- On $\mathbb{F}_3[C_2]$ (where $\mathrm{char}(\mathbb{F}_3) = 3 \nmid 2$), the non-identity
element $g \in C_2$ produces $g - 1 \in \ker(\varepsilon)$ satisfying $(g - 1)^2 = g - 1$ and
$g - 1 \neq 0$, so $g - 1$ is not nilpotent. -/
theorem single_sub_one_sq_and_not_isNilpotent_zmod_three :
    single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ZMod 3) - 1 ∈
        RingHom.ker (augmentation (ZMod 3) (Multiplicative (ZMod 2))) ∧
      (single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ZMod 3) - 1) ^ 2 =
        single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ZMod 3) - 1 ∧
      single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ZMod 3) - 1 ≠ 0 ∧
      ¬ IsNilpotent (single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ZMod 3) - 1) := by
  have hm1_eq : (-1 : ZMod 3) = 1 + 1 := by decide
  have h1_eq : (1 : ZMod 3) = -1 + -1 := by decide
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  let x : MonoidAlgebra (ZMod 3) (Multiplicative (ZMod 2)) := single g (1 : ZMod 3) - 1
  have h1ne : (1 : Multiplicative (ZMod 2)) ≠ g := one_ne_ofAdd_one_zmod_two
  have hg2 : single g (1 : ZMod 3) * single g 1 = 1 := by
    rw [single_mul_single, mul_one, one_def]
    congr 1
    change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0
    congr 1
  have hx2 : x ^ 2 = x := by
    have hsq : x ^ 2 = (1 + 1 : MonoidAlgebra (ZMod 3) (Multiplicative (ZMod 2))) -
        (single g 1 + single g 1) := by
      calc x ^ 2 = (single g 1 - 1) * (single g 1 - 1) := pow_two x
        _ = single g 1 * single g 1 - single g 1 * 1 - (1 * single g 1 - 1 * 1) := by
            rw [sub_mul, mul_sub, mul_sub]
        _ = (1 + 1) - (single g 1 + single g 1) := by
            rw [one_mul, mul_one, mul_one, hg2]; abel
    have hself : x = (1 + 1 : MonoidAlgebra (ZMod 3) (Multiplicative (ZMod 2))) -
        (single g 1 + single g 1) := by
      apply MonoidAlgebra.ext
      apply Finsupp.ext
      intro y
      rcases eq_one_or_ofAdd_one_zmod_two y with rfl | rfl
      · simp only [one_def, coeff_sub, coeff_single, Finsupp.coe_sub, Pi.sub_apply, ne_eq,
          h1ne.symm, not_false_eq_true, Finsupp.single_eq_of_ne', Finsupp.single_eq_same, zero_sub,
          coeff_add, Finsupp.coe_add, Pi.add_apply, add_zero, sub_zero, x]
        exact hm1_eq
      · simp only [one_def, coeff_sub, coeff_single, Finsupp.coe_sub, Pi.sub_apply,
          Finsupp.single_eq_same, ne_eq, h1ne, not_false_eq_true, Finsupp.single_eq_of_ne',
          sub_zero, coeff_add, Finsupp.coe_add, Pi.add_apply, add_zero, zero_sub, neg_add_rev, x,
          g]
        exact h1_eq
    rw [hsq, ← hself]
  have hx_ne : x ≠ 0 := by
    intro hx0
    have hcoeff := congrArg
      (fun f : MonoidAlgebra (ZMod 3) (Multiplicative (ZMod 2)) ↦ f.coeff 1) hx0
    simp [x, coeff_sub, coeff_zero, one_def, coeff_single, h1ne.symm] at hcoeff
  have hx_pow : ∀ n : ℕ, x ^ (n + 1) = x := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, ← pow_two, hx2]
  refine ⟨single_sub_one_mem_ker_augmentation (F := ZMod 3) g, hx2, hx_ne, ?_⟩
  rintro ⟨n, hn⟩
  have h1 : x ^ (n + 1) = 0 := by
    rw [pow_succ x n, hn, zero_mul]
  rw [hx_pow n] at h1
  exact hx_ne h1

/-- Sharpness witness: on $\mathbb{F}_3[C_2]$ (where $\mathrm{char}(\mathbb{F}_3) = 3 \nmid 2$),
$C_2$ is locally finite yet $\ker(\varepsilon)$ contains a non-nilpotent element (specifically
$g - 1$, via `PaperLib.MonoidAlgebra.single_sub_one_sq_and_not_isNilpotent_zmod_three`). -/
theorem not_isNilpotent_single_sub_one_zmod_three :
    TauCeti.Group.IsLocallyFinite (Multiplicative (ZMod 2)) ∧
      ∃ α ∈ RingHom.ker (augmentation (ZMod 3) (Multiplicative (ZMod 2))),
        ¬ IsNilpotent α := by
  obtain ⟨hmem, _, _, hnot⟩ := single_sub_one_sq_and_not_isNilpotent_zmod_three
  exact ⟨TauCeti.Group.IsLocallyFinite.of_finite, _, hmem, hnot⟩

end WitnessesAndSharpness

end PaperLib.MonoidAlgebra
