/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import PaperLib.GroupTheory.Semigroup.StrongSemilattice

import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Archimedean Congruence, Semilattice Orders on Bands, and Finite Semigroup Structure

This module develops the Archimedean decomposition of commutative semigroups, the equivalence
between commutative bands and meet-semilattices, the structure of single-idempotent finite
commutative semigroups as ideal extensions of groups by nilpotent semigroups, the structural
classification of finite nonempty commutative semigroups, and the central-idempotent and nilpotent
layer structure of finite ideal extensions of groups by nilpotent semigroups. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `Semigroup.IdempotentSubsemigroup`: the band subsemigroup $E(S) = \{e \in S \mid e^2 = e\}$ of a
  commutative semigroup $S$.
* `Semigroup.IsBand.toSemilatticeInf`, `Semigroup.IsBand.botOfFinite`,
  `Semigroup.IsBand.mulEquivInfSemigroup`, `Semigroup.IsBand.mulEquivInfSemigroupOf`,
  `Semigroup.IsBand.orderIsoEquivMulEquiv`, `Semigroup.infSemigroupOrderIso`: canonical
  meet-semilattice order $s \le t \iff s t = s$ on a commutative band and its equivalence with
  `Semigroup.InfSemigroup`.
* `Semigroup.archimedeanRel`, `Semigroup.archimedeanCon`, `Semigroup.archimedeanIdemHom`,
  `Semigroup.archimedeanQuotientMulEquiv`: the Archimedean congruence $\eta$ on a commutative
  semigroup and, in the finite case, the idempotent epimorphism $S \to_{\mathrm{n}*} E(S)$ and
  isomorphism $S / \eta \simeq^* E(S)$.
* `Semigroup.idealSubsemigroup`, `Semigroup.IsExactNilpotentOfClass`,
  `Semigroup.IsIdealExtension`, `Semigroup.uniqueIdempotent`, `Semigroup.minimalIdealGroup`:
  subsemigroup of a two-sided ideal, exact nilpotency class, ideal extensions, and the minimal
  ideal group $e S$ of a commutative semigroup with a unique idempotent $e$.

## Main results

* `Semigroup.isBand_idempotentSubsemigroup`, `Semigroup.isBand_infSemigroup`,
  `Semigroup.IsBand.isZeroElem_botOfFinite`,
  `Semigroup.IsBand.exists_minimal_nonzero_of_nontrivial`: band and finite-order properties of
  idempotent subsemigroups and commutative bands.
* `Semigroup.isBand_archimedeanQuotient`, `Semigroup.archimedeanCon_le_of_isBand`,
  `Semigroup.eq_of_archimedeanCon_of_isIdempotentElem`,
  `Semigroup.existsUnique_isIdempotentElem_archimedeanCon`,
  `Semigroup.archimedeanIdemHom_surjective`,
  `Semigroup.archimedeanIdemHom_eq_iff_archimedeanCon`,
  `Semigroup.exists_ppow_eq_archimedeanIdemHom`: least band congruence property of $\eta$,
  idempotent separation, and finite Archimedean decomposition.
* `Semigroup.IsNilpotentSemigroup.existsUnique_isExactNilpotentOfClass`,
  `Semigroup.isNilpotentOfClass_one_iff`,
  `Semigroup.isNullSemigroup_and_nontrivial_iff_isExactNilpotentOfClass_two`,
  `Semigroup.isNilpotentSemigroup_reesQuotient_of_finite_of_forall_isIdempotentElem_mem`,
  `Semigroup.isSubgroupSet_minimalIdealGroup`,
  `Semigroup.minimalIdealGroup_subset_of_isTwoSidedIdeal`,
  `Semigroup.isNilpotentSemigroup_reesQuotient_minimalIdealGroup`: exact nilpotency class and
  minimal ideal group properties.
* `Semigroup.finite_commSemigroup_classification`,
  `Semigroup.ideal_extension_group_nilpotent_structure`,
  `Semigroup.IsIdealExtension.finite_group_nilpotent_structure`: five-way structural classification
  of finite nonempty commutative semigroups and central-idempotent/layer structure of finite ideal
  extensions of groups by nontrivial nilpotent semigroups.

## References

* A. H. Clifford, *Extensions of Semigroups*, Trans. Amer. Math. Soc. **68** (1950), 165–173,
  `doi:10.1090/s0002-9947-1950-0033836-2`.
* P. A. Grillet, *Semigroups: An Introduction to the Structure Theory*, Marcel Dekker, 1995,
  Section IV.2.
* P. A. Grillet, *Commutative Semigroups*, Kluwer Academic Publishers, Dordrecht, 2001,
  `doi:10.1007/978-1-4757-3389-1`, ISBN 978-1-4757-3389-1.
* J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press, 1995,
  `doi:10.1093/oso/9780198511946.001.0001`, ISBN 0-19-851194-9.
* L. Rédei, *The Theory of Finitely Generated Commutative Semigroups*, Pergamon Press, Oxford,
  1965, `doi:10.1016/c2013-0-01797-5`, ISBN 978-0-08-010520-8.
* T. Tamura and N. Kimura, *On decompositions of a commutative semigroup*, Kodai Math. Sem. Rep.
  **6** (1954), 109–112, `doi:10.2996/kmj/1138843534`.
-/

public section

namespace Semigroup

/-! ### 1. Idempotent Subsemigroup and Semilattice Order on Commutative Bands -/

section IdempotentSubsemigroupSection

/-- The subsemigroup $E(S) = \{e \in S \mid e^2 = e\}$ of idempotents of a `CommSemigroup S`. -/
@[expose] def IdempotentSubsemigroup (S : Type*) [CommSemigroup S] : Subsemigroup S :=
  ⟨{ e : S | IsIdempotentElem e },
    fun ha hb ↦ IsIdempotentElem.mul_of_commute (Commute.all _ _) ha hb⟩

/-- Definitional carrier of `Semigroup.IdempotentSubsemigroup`. -/
lemma idempotentSubsemigroup_def (S : Type*) [CommSemigroup S] :
    (IdempotentSubsemigroup S : Set S) = { e : S | IsIdempotentElem e } := rfl

/-- The underlying set of `Semigroup.IdempotentSubsemigroup S` is the set of idempotents of `S`. -/
@[simp, grind =] theorem coe_idempotentSubsemigroup (S : Type*) [CommSemigroup S] :
    (IdempotentSubsemigroup S : Set S) = { e : S | IsIdempotentElem e } := rfl

/-- Membership in `Semigroup.IdempotentSubsemigroup S` is equivalent to being idempotent. -/
@[simp, grind =] theorem mem_idempotentSubsemigroup_iff {S : Type*} [CommSemigroup S] {e : S} :
    e ∈ IdempotentSubsemigroup S ↔ IsIdempotentElem e := Iff.rfl

/-- The idempotent subsemigroup `Semigroup.IdempotentSubsemigroup S` is a band. -/
theorem isBand_idempotentSubsemigroup (S : Type*) [CommSemigroup S] :
    IsBand (IdempotentSubsemigroup S) := isBand_iff.mpr fun e ↦ Subtype.ext e.2.eq

end IdempotentSubsemigroupSection

namespace IsBand

section CommBandOrder

variable {S : Type*} [CommSemigroup S]

/-- Meet-semilattice structure on a commutative band $S$ ($s \le t \iff s t = s$). -/
@[expose, instance_reducible]
def toSemilatticeInf (hS : IsBand S) : SemilatticeInf S where
  le s t := s * t = s
  le_refl s := isBand_iff.mp hS s
  le_trans _ _ _ hst htu := by rw [← hst, mul_assoc, htu]
  le_antisymm s t hst hts := hst.symm.trans (mul_comm s t ▸ hts)
  inf := (· * ·)
  inf_le_left s t := by rw [mul_assoc, mul_comm t s, ← mul_assoc, isBand_iff.mp hS s]
  inf_le_right s t := by rw [mul_assoc, isBand_iff.mp hS t]
  le_inf _ _ _ hst hsu := by rw [← mul_assoc, hst, hsu]

/-- The order relation in `toSemilatticeInf` is $s \le t \iff s t = s$. -/
@[simp, grind =] theorem toSemilatticeInf_le_iff (hS : IsBand S) {s t : S} :
    @LE.le S hS.toSemilatticeInf.toLE s t ↔ s * t = s := Iff.rfl

/-- The meet operation in `toSemilatticeInf` is semigroup multiplication. -/
@[simp, grind =] theorem toSemilatticeInf_inf_eq (hS : IsBand S) (s t : S) :
    @Min.min S hS.toSemilatticeInf.toMin s t = s * t := rfl

/-- The bottom element of a finite nonempty commutative band under `toSemilatticeInf`. -/
@[expose] noncomputable def botOfFinite [Finite S] [Nonempty S] (hS : IsBand S) : S :=
  let _ : Fintype S := Fintype.ofFinite S
  let _ : SemilatticeInf S := hS.toSemilatticeInf
  Finset.univ.inf' Finset.univ_nonempty id

/-- `botOfFinite` lies below every element of $S$ in `toSemilatticeInf`. -/
theorem botOfFinite_le [Finite S] [Nonempty S] (hS : IsBand S) (s : S) :
    @LE.le S hS.toSemilatticeInf.toLE hS.botOfFinite s := by
  let _ : Fintype S := Fintype.ofFinite S
  let _ : SemilatticeInf S := hS.toSemilatticeInf
  exact Finset.inf'_le id (Finset.mem_univ s)

/-- `botOfFinite` is a left absorbing zero element of `S`. -/
@[simp, grind =] theorem botOfFinite_mul [Finite S] [Nonempty S] (hS : IsBand S) (s : S) :
    hS.botOfFinite * s = hS.botOfFinite := (hS.toSemilatticeInf_le_iff).mp (hS.botOfFinite_le s)

/-- `botOfFinite` is a right absorbing zero element of `S`. -/
@[simp, grind =] theorem mul_botOfFinite [Finite S] [Nonempty S] (hS : IsBand S) (s : S) :
    s * hS.botOfFinite = hS.botOfFinite := by rw [mul_comm, hS.botOfFinite_mul s]

/-- `botOfFinite` is a two-sided absorbing zero element of $S$. -/
theorem isZeroElem_botOfFinite [Finite S] [Nonempty S] (hS : IsBand S) :
    IsZeroElem hS.botOfFinite :=
  isZeroElem_iff.mpr fun s ↦ ⟨hS.botOfFinite_mul s, hS.mul_botOfFinite s⟩

/-- Every finite nontrivial commutative band has a minimal nonzero element above `botOfFinite`. -/
theorem exists_minimal_nonzero_of_nontrivial [Finite S] [Nontrivial S] (hS : IsBand S) :
    ∃ e : S, e ≠ hS.botOfFinite ∧ ∀ x : S, x ≠ hS.botOfFinite → x * e = x → x = e := by
  let _ : SemilatticeInf S := hS.toSemilatticeInf
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  have hex : ∃ x : S, x ≠ hS.botOfFinite := by
    by_cases ha : a = hS.botOfFinite
    exacts [⟨b, fun hb ↦ hab (ha.trans hb.symm)⟩, ⟨a, ha⟩]
  obtain ⟨e, he_ne, he_min⟩ := exists_minimal_of_wellFoundedLT (· ≠ hS.botOfFinite) hex
  exact ⟨e, he_ne, fun x hx hxe ↦ le_antisymm ((hS.toSemilatticeInf_le_iff).mpr hxe)
    (he_min hx ((hS.toSemilatticeInf_le_iff).mpr hxe))⟩

/-- Canonical `MulEquiv` from a commutative band $S$ to `InfSemigroup S` over `toSemilatticeInf`. -/
@[expose] def mulEquivInfSemigroup (hS : IsBand S) :
    @MulEquiv S (InfSemigroup S) _
      (@Semigroup.toMul _
        (@CommSemigroup.toSemigroup _ (@InfSemigroup.instCommSemigroup S hS.toSemilatticeInf))) :=
  let _ : SemilatticeInf S := hS.toSemilatticeInf
  ⟨⟨fun s ↦ ⟨s⟩, fun x ↦ x.val, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Underlying value of `mulEquivInfSemigroup`. -/
@[simp, grind =] theorem mulEquivInfSemigroup_apply_val (hS : IsBand S) (s : S) :
    ((let _ : SemilatticeInf S := hS.toSemilatticeInf; hS.mulEquivInfSemigroup s).val) = s := rfl

/-- Inverse evaluation of `mulEquivInfSemigroup`. -/
@[simp, grind =] theorem mulEquivInfSemigroup_symm_apply (hS : IsBand S) (x : InfSemigroup S) :
    (let _ : SemilatticeInf S := hS.toSemilatticeInf; hS.mulEquivInfSemigroup.symm x) = x.val :=
  rfl

/-- `S ≃* InfSemigroup S` when `[SemilatticeInf S]` satisfies $a \le b \iff a b = a$. -/
@[expose] def mulEquivInfSemigroupOf [SemilatticeInf S] (hS : IsBand S)
    (hle : ∀ a b : S, a ≤ b ↔ a * b = a) : S ≃* InfSemigroup S :=
  ⟨⟨fun s ↦ ⟨s⟩, fun x ↦ x.val, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun a b ↦ InfSemigroup.ext <|
    le_antisymm
      (le_inf
        ((hle (a * b) a).mpr (by rw [mul_assoc, mul_comm b a, ← mul_assoc, isBand_iff.mp hS a]))
        ((hle (a * b) b).mpr (by rw [mul_assoc, isBand_iff.mp hS b])))
      ((hle (a ⊓ b) (a * b)).mpr
        (by rw [← mul_assoc, (hle _ _).mp inf_le_left, (hle _ _).mp inf_le_right]))⟩

/-- Order isomorphisms `(S, hS.toSemilatticeInf) ≃o Y` match `S ≃* InfSemigroup Y`. -/
@[expose] def orderIsoEquivMulEquiv {Y : Type*} [SemilatticeInf Y] (hS : IsBand S) :
    (@OrderIso S Y hS.toSemilatticeInf.toLE inferInstance) ≃ (S ≃* InfSemigroup Y) :=
  let _ : SemilatticeInf S := hS.toSemilatticeInf
  { toFun := fun e ↦ ⟨⟨fun s ↦ ⟨e s⟩, fun y ↦ e.symm y.val, e.left_inv,
        fun ⟨y⟩ ↦ congrArg InfSemigroup.mk (e.apply_symm_apply y)⟩,
        fun a b ↦ InfSemigroup.ext (e.map_inf a b)⟩
    invFun := fun f ↦ ⟨⟨fun s ↦ (f s).val, fun y ↦ f.symm ⟨y⟩, f.symm_apply_apply,
        fun y ↦ congrArg InfSemigroup.val (f.apply_symm_apply ⟨y⟩)⟩, fun {a b} ↦ by
          change (f a).val ≤ (f b).val ↔ a * b = a
          rw [← inf_eq_left, ← InfSemigroup.mul_val, ← map_mul,
            ← InfSemigroup.ext_iff, f.apply_eq_iff_eq]⟩
    left_inv := fun _ ↦ by ext _; rfl
    right_inv := fun _ ↦ by ext _; rfl }

/-- Underlying value of `orderIsoEquivMulEquiv`. -/
@[simp, grind =] theorem orderIsoEquivMulEquiv_apply_val {Y : Type*} [SemilatticeInf Y]
    (hS : IsBand S) (e : @OrderIso S Y hS.toSemilatticeInf.toLE inferInstance) (s : S) :
    (hS.orderIsoEquivMulEquiv e s).val =
      (let _ : SemilatticeInf S := hS.toSemilatticeInf; e s) := rfl

/-- Inverse evaluation of `orderIsoEquivMulEquiv`. -/
@[simp, grind =] theorem orderIsoEquivMulEquiv_symm_apply {Y : Type*} [SemilatticeInf Y]
    (hS : IsBand S) (f : S ≃* InfSemigroup Y) (s : S) :
    (let _ : SemilatticeInf S := hS.toSemilatticeInf; hS.orderIsoEquivMulEquiv.symm f s) =
      (f s).val := rfl

end CommBandOrder

end IsBand

/-- Every meet-semilattice semigroup `InfSemigroup Y` is a band. -/
theorem isBand_infSemigroup (Y : Type*) [SemilatticeInf Y] : IsBand (InfSemigroup Y) :=
  isBand_iff.mpr fun a ↦ InfSemigroup.isIdempotentElem a

/-- Canonical order isomorphism `(InfSemigroup Y, toSemilatticeInf) ≃o Y`. -/
@[expose] def infSemigroupOrderIso (Y : Type*) [SemilatticeInf Y] :
    @OrderIso (InfSemigroup Y) Y (isBand_infSemigroup Y).toSemilatticeInf.toLE inferInstance :=
  ⟨⟨fun a ↦ a.val, fun y ↦ ⟨y⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun {a b} ↦ show a.val ≤ b.val ↔ a * b = a from InfSemigroup.mul_eq_left_iff.symm⟩

/-! ### 2. The Archimedean Congruence `η` on a Commutative Semigroup -/

section ArchimedeanCongruenceDefs

/-- The Archimedean relation $\eta$ on a commutative semigroup $S$. -/
@[expose] def archimedeanRel (S : Type*) [CommSemigroup S] (s t : S) : Prop :=
  (∃ (k : ℕ+) (u : WithOne S), WithOne.coe (ppow s k) = (t : WithOne S) * u) ∧
    (∃ (l : ℕ+) (v : WithOne S), WithOne.coe (ppow t l) = (s : WithOne S) * v)

/-- Definitional unfolding of `Semigroup.archimedeanRel`. -/
lemma archimedeanRel_def (S : Type*) [CommSemigroup S] (s t : S) :
    archimedeanRel S s t =
      ((∃ (k : ℕ+) (u : WithOne S), WithOne.coe (ppow s k) = (t : WithOne S) * u) ∧
        (∃ (l : ℕ+) (v : WithOne S), WithOne.coe (ppow t l) = (s : WithOne S) * v)) := rfl

/-- Characterization of `Semigroup.archimedeanRel` via mutual divisibility of positive powers
in `WithOne S`. -/
@[simp, grind =] theorem archimedeanRel_iff {S : Type*} [CommSemigroup S] {s t : S} :
    archimedeanRel S s t ↔
      (∃ (k : ℕ+) (u : WithOne S), WithOne.coe (ppow s k) = (t : WithOne S) * u) ∧
        (∃ (l : ℕ+) (v : WithOne S), WithOne.coe (ppow t l) = (s : WithOne S) * v) := Iff.rfl

private lemma coe_ppow_withOne {S : Type*} [CommSemigroup S] (s : S) (n : ℕ+) :
    WithOne.coe (ppow s n) = (s : WithOne S) ^ (n : ℕ) :=
  PNat.recOn n (by simp) fun _ ih ↦ by
    rw [ppow_succ, WithOne.coe_mul, ih, PNat.add_coe, PNat.one_coe, pow_succ]

private lemma coe_pow_pnat_withOne {S : Type*} [CommSemigroup S] (x : S) (n : ℕ+) :
    (x : WithOne S) ^ (n : ℕ) = (x : WithOne S) * (x : WithOne S) ^ ((n : ℕ) - 1) := by
  have hn := n.pos
  conv_lhs => rw [show (n : ℕ) = 1 + ((n : ℕ) - 1) by omega, pow_add, pow_one]

private lemma archimedean_one_sided_trans {S : Type*} [CommSemigroup S] {a b c : S}
    (h₁ : ∃ (k : ℕ+) (u : WithOne S), WithOne.coe (ppow a k) = (b : WithOne S) * u)
    (h₂ : ∃ (l : ℕ+) (v : WithOne S), WithOne.coe (ppow b l) = (c : WithOne S) * v) :
    ∃ (m : ℕ+) (w : WithOne S), WithOne.coe (ppow a m) = (c : WithOne S) * w := by
  obtain ⟨k, u, hk⟩ := h₁
  obtain ⟨l, v, hl⟩ := h₂
  exact ⟨k * l, v * u ^ (l : ℕ), by
    rw [coe_ppow_withOne, PNat.mul_coe, pow_mul, ← coe_ppow_withOne, hk, mul_pow,
      ← coe_ppow_withOne, hl, mul_assoc]⟩

private lemma archimedean_one_sided_mul_right {S : Type*} [CommSemigroup S] {a b : S} (c : S)
    (h : ∃ (k : ℕ+) (u : WithOne S), WithOne.coe (ppow a k) = (b : WithOne S) * u) :
    ∃ (k : ℕ+) (u : WithOne S),
      WithOne.coe (ppow (a * c) k) = ((b * c : S) : WithOne S) * u := by
  obtain ⟨k, u, hk⟩ := h
  refine ⟨k, u * (c : WithOne S) ^ ((k : ℕ) - 1), ?_⟩
  rw [coe_ppow_withOne, WithOne.coe_mul, mul_pow, ← coe_ppow_withOne, hk,
    coe_pow_pnat_withOne c k, WithOne.coe_mul]
  ac_rfl

/-- `Semigroup.archimedeanRel S` is an equivalence relation on $S$. -/
theorem archimedeanRel_equivalence (S : Type*) [CommSemigroup S] :
    Equivalence (archimedeanRel S) :=
  ⟨fun s ↦ ⟨⟨1, 1, by rw [ppow_one, mul_one]⟩, ⟨1, 1, by rw [ppow_one, mul_one]⟩⟩,
    fun h ↦ ⟨h.2, h.1⟩,
    fun h₁ h₂ ↦ ⟨archimedean_one_sided_trans h₁.1 h₂.1, archimedean_one_sided_trans h₂.2 h₁.2⟩⟩

/-- The Archimedean congruence $\eta$ on a commutative semigroup $S$. -/
@[expose] def archimedeanCon (S : Type*) [CommSemigroup S] : Con S where
  r := archimedeanRel S
  iseqv := archimedeanRel_equivalence S
  mul' {w x y z} h₁ h₂ := by
    refine (archimedeanRel_equivalence S).trans
      ⟨archimedean_one_sided_mul_right y h₁.1, archimedean_one_sided_mul_right y h₁.2⟩ ?_
    rw [mul_comm x y, mul_comm x z]
    exact ⟨archimedean_one_sided_mul_right x h₂.1, archimedean_one_sided_mul_right x h₂.2⟩

/-- Definitional relation of `Semigroup.archimedeanCon`. -/
lemma archimedeanCon_def (S : Type*) [CommSemigroup S] (s t : S) :
    archimedeanCon S s t = archimedeanRel S s t := rfl

/-- Two elements are related by `Semigroup.archimedeanCon S` iff they satisfy
`Semigroup.archimedeanRel S`. -/
@[simp, grind =] theorem archimedeanCon_iff {S : Type*} [CommSemigroup S] {s t : S} :
    archimedeanCon S s t ↔ archimedeanRel S s t := Iff.rfl

/-- The Archimedean quotient `(archimedeanCon S).Quotient` is a band. -/
theorem isBand_archimedeanQuotient (S : Type*) [CommSemigroup S] :
    IsBand (archimedeanCon S).Quotient := isBand_iff.mpr fun q ↦ Con.induction_on q fun s ↦ by
  change ((s * s : S) : (archimedeanCon S).Quotient) = (s : (archimedeanCon S).Quotient)
  rw [Con.eq, archimedeanCon_iff, archimedeanRel_iff]
  exact ⟨⟨1, (s : WithOne S), by rw [ppow_one, WithOne.coe_mul]⟩,
    ⟨2, 1, by rw [show (2 : ℕ+) = 1 + 1 from rfl, ppow_succ, ppow_one, mul_one, WithOne.coe_mul]⟩⟩

end ArchimedeanCongruenceDefs

section ArchimedeanCongruenceProps

variable {S : Type*} [CommSemigroup S]

private lemma quotient_mul_eq_left_of_ppow_withOne {c : Con S} (hc : IsBand c.Quotient)
    {a b : S} {k : ℕ+} {u : WithOne S}
    (h : WithOne.coe (ppow a k) = (b : WithOne S) * u) :
    (a : c.Quotient) * (b : c.Quotient) = (a : c.Quotient) := by
  have hid : ppow (a : c.Quotient) k = (a : c.Quotient) :=
    IsIdempotentElem.ppow_eq (isBand_iff.mp hc (a : c.Quotient)) k
  have ha : (a : c.Quotient) = (b : c.Quotient) * (a : c.Quotient) := by
    cases u with
    | one =>
      rw [mul_one, WithOne.coe_inj] at h
      have hq := congrArg c.mkMulHom h
      rw [map_ppow c.mkMulHom] at hq
      change ppow (a : c.Quotient) k = (b : c.Quotient) at hq
      rw [hid] at hq
      rw [hq, isBand_iff.mp hc (b : c.Quotient)]
    | coe u₀ =>
      rw [← WithOne.coe_mul, WithOne.coe_inj] at h
      have hq := congrArg c.mkMulHom h
      rw [map_ppow c.mkMulHom] at hq
      change ppow (a : c.Quotient) k = (b : c.Quotient) * (u₀ : c.Quotient) at hq
      rw [hid] at hq
      calc (a : c.Quotient) = (b : c.Quotient) * (u₀ : c.Quotient) := hq
        _ = (b : c.Quotient) * ((b : c.Quotient) * (u₀ : c.Quotient)) := by
            rw [← mul_assoc, isBand_iff.mp hc (b : c.Quotient)]
        _ = (b : c.Quotient) * (a : c.Quotient) := by rw [← hq]
  rw [mul_comm, ← ha]

/-- `Semigroup.archimedeanCon S` is the least band congruence on $S$. -/
theorem archimedeanCon_le_of_isBand {c : Con S} (hc : IsBand c.Quotient) :
    archimedeanCon S ≤ c := fun s t hst ↦ by
  rcases archimedeanCon_iff.mp hst with ⟨⟨_, _, hk⟩, ⟨_, _, hl⟩⟩
  exact c.eq.mp ((quotient_mul_eq_left_of_ppow_withOne hc hk).symm.trans
    (mul_comm (s : c.Quotient) (t : c.Quotient) ▸ quotient_mul_eq_left_of_ppow_withOne hc hl))

/-- Any two idempotents related by `Semigroup.archimedeanCon S` are equal. -/
theorem eq_of_archimedeanCon_of_isIdempotentElem {e f : S} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (h : archimedeanCon S e f) : e = f := by
  rcases archimedeanCon_iff.mp h with ⟨⟨k, u, hk⟩, ⟨l, v, hl⟩⟩
  rw [IsIdempotentElem.ppow_eq he k] at hk
  rw [IsIdempotentElem.ppow_eq hf l] at hl
  have hfe : (e : WithOne S) * (f : WithOne S) = (e : WithOne S) :=
    calc (e : WithOne S) * (f : WithOne S) = ((f : WithOne S) * u) * (f : WithOne S) := by rw [hk]
      _ = ((f : WithOne S) * (f : WithOne S)) * u := by ac_rfl
      _ = (e : WithOne S) := by rw [← WithOne.coe_mul, hf.eq, hk]
  have hef : (e : WithOne S) * (f : WithOne S) = (f : WithOne S) :=
    calc (e : WithOne S) * (f : WithOne S) = (e : WithOne S) * ((e : WithOne S) * v) := by rw [hl]
      _ = ((e : WithOne S) * (e : WithOne S)) * v := by rw [mul_assoc]
      _ = (f : WithOne S) := by rw [← WithOne.coe_mul, he.eq, hl]
  exact WithOne.coe_inj.mp (hfe.symm.trans hef)

end ArchimedeanCongruenceProps

/-! ### 3. Finite Commutative Semigroups and Archimedean Components -/

section FiniteCommSemigroups

private lemma archimedeanCon_ppow {S : Type*} [CommSemigroup S] (s : S) (n : ℕ+) :
    archimedeanCon S s (ppow s n) :=
  archimedeanCon_iff.mpr ⟨⟨n, 1, by rw [mul_one]⟩,
    ⟨1, (s : WithOne S) ^ ((n : ℕ) - 1), by rw [ppow_one, coe_ppow_withOne, coe_pow_pnat_withOne]⟩⟩

/-- Every element $s$ of a finite commutative semigroup $S$ is $\eta$-related to a unique
idempotent. -/
theorem existsUnique_isIdempotentElem_archimedeanCon {S : Type*} [CommSemigroup S] [Finite S]
    (s : S) : ∃! e : S, IsIdempotentElem e ∧ archimedeanCon S s e :=
  let ⟨n, hn⟩ := (IsPeriodic.of_finite S).exists_isIdempotentElem_ppow s
  ⟨ppow s n, ⟨hn, archimedeanCon_ppow s n⟩, fun _ ⟨hf_idem, hsf⟩ ↦
    eq_of_archimedeanCon_of_isIdempotentElem hf_idem hn
      ((archimedeanCon S).trans ((archimedeanCon S).symm hsf) (archimedeanCon_ppow s n))⟩

/-- Epimorphism $\phi : S \to_{\mathrm{n}*} E(S)$ sending $s$ to its Archimedean idempotent. -/
@[expose] noncomputable def archimedeanIdemHom (S : Type*) [CommSemigroup S] [Finite S] :
    S →ₙ* IdempotentSubsemigroup S where
  toFun s := ⟨Classical.choose (existsUnique_isIdempotentElem_archimedeanCon s).exists,
    (Classical.choose_spec (existsUnique_isIdempotentElem_archimedeanCon s).exists).1⟩
  map_mul' s t := Subtype.ext <| by
    have hs := Classical.choose_spec (existsUnique_isIdempotentElem_archimedeanCon s).exists
    have ht := Classical.choose_spec (existsUnique_isIdempotentElem_archimedeanCon t).exists
    have hst := Classical.choose_spec (existsUnique_isIdempotentElem_archimedeanCon (s * t)).exists
    exact (existsUnique_isIdempotentElem_archimedeanCon (s * t)).unique hst
      ⟨IsIdempotentElem.mul_of_commute (Commute.all _ _) hs.1 ht.1,
        (archimedeanCon S).mul hs.2 ht.2⟩

/-- Specification of `Semigroup.archimedeanIdemHom`: the image of `s` is an idempotent
$\eta$-related to `s`. -/
lemma archimedeanIdemHom_spec {S : Type*} [CommSemigroup S] [Finite S] (s : S) :
    IsIdempotentElem (archimedeanIdemHom S s : S) ∧
      archimedeanCon S s (archimedeanIdemHom S s : S) :=
  Classical.choose_spec (existsUnique_isIdempotentElem_archimedeanCon s).exists

/-- Uniqueness characterization of `Semigroup.archimedeanIdemHom`. -/
theorem coe_archimedeanIdemHom_eq_of {S : Type*} [CommSemigroup S] [Finite S] {s e : S}
    (he : IsIdempotentElem e) (h : archimedeanCon S s e) : (archimedeanIdemHom S s : S) = e :=
  (existsUnique_isIdempotentElem_archimedeanCon s).unique (archimedeanIdemHom_spec s) ⟨he, h⟩

/-- `Semigroup.archimedeanIdemHom S` fixes every element of `IdempotentSubsemigroup S`. -/
@[simp, grind =] theorem archimedeanIdemHom_idem (S : Type*) [CommSemigroup S] [Finite S]
    (e : IdempotentSubsemigroup S) : archimedeanIdemHom S e = e :=
  Subtype.ext (coe_archimedeanIdemHom_eq_of e.2 ((archimedeanCon S).refl e))

/-- Every idempotent element $e \in S$ satisfies `(archimedeanIdemHom S e : S) = e`. -/
theorem coe_archimedeanIdemHom_of_isIdempotentElem {S : Type*} [CommSemigroup S] [Finite S]
    {e : S} (he : IsIdempotentElem e) : (archimedeanIdemHom S e : S) = e :=
  coe_archimedeanIdemHom_eq_of he ((archimedeanCon S).refl e)

/-- `Semigroup.archimedeanIdemHom` is surjective onto `IdempotentSubsemigroup S`. -/
theorem archimedeanIdemHom_surjective (S : Type*) [CommSemigroup S] [Finite S] :
    Function.Surjective (archimedeanIdemHom S) := fun e ↦ ⟨e.1, archimedeanIdemHom_idem S e⟩

/-- `archimedeanIdemHom S s = archimedeanIdemHom S t` holds iff `archimedeanCon S s t`. -/
theorem archimedeanIdemHom_eq_iff_archimedeanCon {S : Type*} [CommSemigroup S] [Finite S]
    {s t : S} : archimedeanIdemHom S s = archimedeanIdemHom S t ↔ archimedeanCon S s t := by
  refine ⟨fun h ↦ ?_, fun h ↦ Subtype.ext (coe_archimedeanIdemHom_eq_of
    (archimedeanIdemHom_spec t).1 ((archimedeanCon S).trans h (archimedeanIdemHom_spec t).2))⟩
  have hs := (archimedeanIdemHom_spec s).2
  rw [h] at hs
  exact (archimedeanCon S).trans hs ((archimedeanCon S).symm (archimedeanIdemHom_spec t).2)

/-- Every $s \in S$ has a positive power equal to `(archimedeanIdemHom S s : S)`. -/
theorem exists_ppow_eq_archimedeanIdemHom {S : Type*} [CommSemigroup S] [Finite S] (s : S) :
    ∃ n : ℕ+, ppow s n = (archimedeanIdemHom S s : S) :=
  let ⟨n, hn⟩ := (IsPeriodic.of_finite S).exists_isIdempotentElem_ppow s
  ⟨n, (coe_archimedeanIdemHom_eq_of hn (archimedeanCon_ppow s n)).symm⟩

/-- Canonical isomorphism `(archimedeanCon S).Quotient ≃* IdempotentSubsemigroup S`. -/
@[expose] noncomputable def archimedeanQuotientMulEquiv (S : Type*) [CommSemigroup S] [Finite S] :
    (archimedeanCon S).Quotient ≃* IdempotentSubsemigroup S :=
  MulEquiv.ofBijective
    ({ toFun := fun q ↦ Con.liftOn q (archimedeanIdemHom S) fun _ _ h ↦
        archimedeanIdemHom_eq_iff_archimedeanCon.mpr h
       map_mul' := fun q₁ q₂ ↦ Con.induction_on₂ q₁ q₂ fun s t ↦
        map_mul (archimedeanIdemHom S) s t } :
      (archimedeanCon S).Quotient →ₙ* IdempotentSubsemigroup S)
    ⟨fun q₁ q₂ ↦ Con.induction_on₂ q₁ q₂ fun _ _ hst ↦
        (archimedeanCon S).eq.mpr (archimedeanIdemHom_eq_iff_archimedeanCon.mp hst),
      fun e ↦ ⟨((e : S) : (archimedeanCon S).Quotient), archimedeanIdemHom_idem S e⟩⟩

/-- Action of `Semigroup.archimedeanQuotientMulEquiv` on quotient classes. -/
@[simp, grind =] theorem archimedeanQuotientMulEquiv_mk {S : Type*} [CommSemigroup S] [Finite S]
    (s : S) :
    archimedeanQuotientMulEquiv S (s : (archimedeanCon S).Quotient) = archimedeanIdemHom S s := rfl

end FiniteCommSemigroups

/-! ### 4. Single-Idempotent Finite Semigroups, Ideal Extensions, and Classification -/

section IdealSubsemigroupAndExactNilpotent

/-- The subsemigroup underlying a two-sided ideal $I \subseteq S$. -/
@[expose] def idealSubsemigroup {S : Type*} [Semigroup S] {I : Set S} (hI : IsTwoSidedIdeal I) :
    Subsemigroup S := ⟨I, fun ha _ ↦ hI.mul_right ha _⟩

/-- Definitional carrier of `Semigroup.idealSubsemigroup`. -/
lemma idealSubsemigroup_def {S : Type*} [Semigroup S] {I : Set S} (hI : IsTwoSidedIdeal I) :
    (idealSubsemigroup hI : Set S) = I := rfl

/-- The underlying set of `Semigroup.idealSubsemigroup hI` is `I`. -/
@[simp, grind =] theorem coe_idealSubsemigroup {S : Type*} [Semigroup S] {I : Set S}
    (hI : IsTwoSidedIdeal I) : (idealSubsemigroup hI : Set S) = I := rfl

/-- Membership in `Semigroup.idealSubsemigroup hI` agrees with membership in `I`. -/
@[simp, grind =] theorem mem_idealSubsemigroup_iff {S : Type*} [Semigroup S] {I : Set S}
    (hI : IsTwoSidedIdeal I) {x : S} : x ∈ idealSubsemigroup hI ↔ x ∈ I := Iff.rfl

/-- A semigroup $S$ is *nilpotent of exact class $k$* ($k \in \mathbb{N}_+$). -/
@[expose] def IsExactNilpotentOfClass (S : Type*) [Semigroup S] (k : ℕ+) : Prop :=
  IsNilpotentOfClass S k ∧ ∀ j : ℕ+, j < k → ¬ IsNilpotentOfClass S j

/-- Definitional unfolding of `Semigroup.IsExactNilpotentOfClass`. -/
lemma isExactNilpotentOfClass_def (S : Type*) [Semigroup S] (k : ℕ+) :
    IsExactNilpotentOfClass S k =
      (IsNilpotentOfClass S k ∧ ∀ j : ℕ+, j < k → ¬ IsNilpotentOfClass S j) := rfl

/-- Characterization of `Semigroup.IsExactNilpotentOfClass`. -/
@[simp, grind =] theorem isExactNilpotentOfClass_iff {S : Type*} [Semigroup S] {k : ℕ+} :
    IsExactNilpotentOfClass S k ↔
      IsNilpotentOfClass S k ∧ ∀ j : ℕ+, j < k → ¬ IsNilpotentOfClass S j := Iff.rfl

/-- Uniqueness of the exact nilpotency class of a semigroup. -/
theorem IsExactNilpotentOfClass.unique {S : Type*} [Semigroup S] {k₁ k₂ : ℕ+}
    (h₁ : IsExactNilpotentOfClass S k₁) (h₂ : IsExactNilpotentOfClass S k₂) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  exacts [(h₂.2 k₁ hlt h₁.1).elim, rfl, (h₁.2 k₂ hgt h₂.1).elim]

/-- Every nilpotent semigroup has a unique exact nilpotency class $k \in \mathbb{N}_+$. -/
theorem IsNilpotentSemigroup.existsUnique_isExactNilpotentOfClass {S : Type*} [Semigroup S]
    (hS : IsNilpotentSemigroup S) : ∃! k : ℕ+, IsExactNilpotentOfClass S k := by
  classical
  obtain ⟨k₀, hk₀⟩ := isNilpotentSemigroup_iff.mp hS
  have hex : ∃ n : ℕ, ∃ hn : 0 < n, IsNilpotentOfClass S ⟨n, hn⟩ := ⟨(k₀ : ℕ), k₀.pos, hk₀⟩
  let k : ℕ+ := ⟨Nat.find hex, (Nat.find_spec hex).1⟩
  have hk_exact : IsExactNilpotentOfClass S k := ⟨(Nat.find_spec hex).2, fun j hj hnj ↦
    Nat.find_min hex (show (j : ℕ) < Nat.find hex from hj) ⟨j.pos, hnj⟩⟩
  exact ⟨k, hk_exact, fun _ hk' ↦ hk'.unique hk_exact⟩

/-- A semigroup $S$ is $1$-nilpotent iff $S$ is nonempty and subsingleton. -/
theorem isNilpotentOfClass_one_iff (S : Type*) [Semigroup S] :
    IsNilpotentOfClass S 1 ↔ Nonempty S ∧ Subsingleton S :=
  isNilpotentOfClass_iff.trans
    ⟨fun ⟨z, hz⟩ ↦ ⟨⟨z⟩, ⟨fun a b ↦ (hz a (by rw [setMulPow_one]; trivial)).trans
      (hz b (by rw [setMulPow_one]; trivial)).symm⟩⟩,
     fun ⟨⟨z⟩, hsub⟩ ↦ ⟨z, fun x _ ↦ hsub.elim x z⟩⟩

/-- A semigroup $S$ is a nontrivial null semigroup iff $S$ is nilpotent of exact class $2$. -/
theorem isNullSemigroup_and_nontrivial_iff_isExactNilpotentOfClass_two (S : Type*) [Semigroup S] :
    (IsNullSemigroup S ∧ Nontrivial S) ↔ IsExactNilpotentOfClass S 2 := by
  rw [isExactNilpotentOfClass_iff, ← isNullSemigroup_iff_isNilpotentOfClass_two]
  refine ⟨fun ⟨hNull, hNontriv⟩ ↦ ⟨hNull, fun j hj h1 ↦ ?_⟩, fun ⟨hNull, hMin⟩ ↦ ?_⟩
  · have hj_nat : (j : ℕ) < ((2 : ℕ+) : ℕ) := hj
    rw [PNat.val_ofNat] at hj_nat
    have hj1 : j = 1 := PNat.eq (by have := j.pos; rw [PNat.one_coe]; omega)
    subst hj1
    exact not_subsingleton_iff_nontrivial.mpr hNontriv ((isNilpotentOfClass_one_iff S).mp h1).2
  · obtain ⟨z, _⟩ := isNullSemigroup_iff.mp hNull
    exact ⟨hNull, not_subsingleton_iff_nontrivial.mp fun hSub ↦
      hMin 1 (by decide) ((isNilpotentOfClass_one_iff S).mpr ⟨⟨z⟩, hSub⟩)⟩

/-- $S$ is an *ideal extension* of $U$ by $V$ if $I \simeq^* U$ and $S / I \simeq^* V$. -/
@[expose] def IsIdealExtension (S U V : Type*) [Semigroup S] [Semigroup U] [Semigroup V] : Prop :=
  ∃ (I : Set S) (hI : IsTwoSidedIdeal I),
    I.Nonempty ∧ Nonempty (↥(idealSubsemigroup hI) ≃* U) ∧ Nonempty (ReesQuotient hI ≃* V)

/-- Definitional unfolding of `Semigroup.IsIdealExtension`. -/
lemma isIdealExtension_def (S U V : Type*) [Semigroup S] [Semigroup U] [Semigroup V] :
    IsIdealExtension S U V =
      (∃ (I : Set S) (hI : IsTwoSidedIdeal I),
        I.Nonempty ∧ Nonempty (↥(idealSubsemigroup hI) ≃* U) ∧
          Nonempty (ReesQuotient hI ≃* V)) := rfl

/-- Characterization of `Semigroup.IsIdealExtension`. -/
@[simp, grind =] theorem isIdealExtension_iff {S U V : Type*}
    [Semigroup S] [Semigroup U] [Semigroup V] :
    IsIdealExtension S U V ↔
      ∃ (I : Set S) (hI : IsTwoSidedIdeal I),
        I.Nonempty ∧ Nonempty (↥(idealSubsemigroup hI) ≃* U) ∧
          Nonempty (ReesQuotient hI ≃* V) := Iff.rfl

private lemma ppow_mem_of_isTwoSidedIdeal {S : Type*} [Semigroup S] {I : Set S}
    (hI : IsTwoSidedIdeal I) {a : S} (ha : a ∈ I) (m : ℕ+) : ppow a m ∈ I :=
  PNat.recOn m (by rwa [ppow_one]) fun _ ih ↦ by rw [ppow_succ]; exact hI.mul_right ih a

private lemma mem_setMulPow_map_of_surjective {S T : Type*} [Semigroup S] [Semigroup T]
    (f : S →ₙ* T) (hf : Function.Surjective f) {m : ℕ+} {q : T}
    (hq : q ∈ setMulPow (Set.univ : Set T) m) :
    ∃ x ∈ setMulPow (Set.univ : Set S) m, f x = q := by
  induction m using PNat.recOn generalizing q with
  | one =>
    obtain ⟨x, rfl⟩ := hf q
    exact ⟨x, by rw [setMulPow_one]; trivial, rfl⟩
  | succ _ ih =>
    rcases mem_setMulPow_succ_iff.mp hq with ⟨q₁, hq₁, q₂, _, rfl⟩
    obtain ⟨x₁, hx₁, rfl⟩ := ih hq₁
    obtain ⟨x₂, rfl⟩ := hf q₂
    exact ⟨x₁ * x₂, mem_setMulPow_succ_iff.mpr ⟨x₁, hx₁, x₂, trivial, rfl⟩, map_mul f x₁ x₂⟩

private lemma map_mem_setMulPow {S T : Type*} [Semigroup S] [Semigroup T] (f : S →ₙ* T)
    {m : ℕ+} {x : S} (hx : x ∈ setMulPow (Set.univ : Set S) m) :
    f x ∈ setMulPow (Set.univ : Set T) m := by
  induction m using PNat.recOn generalizing x with
  | one =>
    rw [setMulPow_one]
    exact Set.mem_univ _
  | succ _ ih =>
    rcases mem_setMulPow_succ_iff.mp hx with ⟨a, ha, b, _, rfl⟩
    rw [map_mul]
    exact mem_setMulPow_succ_iff.mpr ⟨f a, ih ha, f b, Set.mem_univ _, rfl⟩

private lemma isNilpotentSemigroup_of_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (hS : IsNilpotentSemigroup S) : IsNilpotentSemigroup T := by
  obtain ⟨k, z, hz⟩ := isNilpotentSemigroup_iff.mp hS
  refine isNilpotentSemigroup_iff.mpr ⟨k, e z, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := mem_setMulPow_map_of_surjective e.toMulHom e.surjective hy
  rw [← hxy]
  exact congrArg e (hz x hx)

private lemma setMulPow_univ_anti {S : Type*} [Semigroup S] {m n : ℕ+} (h : m ≤ n) :
    setMulPow (Set.univ : Set S) n ⊆ setMulPow (Set.univ : Set S) m := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact Set.Subset.rfl
  · have hlt_nat : (m : ℕ) < (n : ℕ) := hlt
    let d : ℕ+ := ⟨(n : ℕ) - (m : ℕ), Nat.sub_pos_of_lt hlt_nat⟩
    have hmd : m + d = n := PNat.eq (by rw [PNat.add_coe, PNat.mk_coe]; omega)
    intro _ hz
    rw [← hmd, setMulPow_add] at hz
    rcases hz with ⟨_, hx, y, _, rfl⟩
    exact (isTwoSidedIdeal_setMulPow_univ m).mul_right hx y

private lemma exists_list_of_mem_setMulPow_univ {S : Type*} [Semigroup S] {m : ℕ+} {x : S}
    (hx : x ∈ setMulPow (Set.univ : Set S) m) :
    ∃ L : List S, L.length = (m : ℕ) ∧ (x : WithOne S) = (L.map WithOne.coe).prod := by
  induction m using PNat.recOn generalizing x with
  | one => exact ⟨[x], by simp⟩
  | succ _ ih =>
    rcases mem_setMulPow_succ_iff.mp hx with ⟨a, ha, b, _, rfl⟩
    obtain ⟨L₀, hlen₀, hprod₀⟩ := ih ha
    exact ⟨L₀ ++ [b], by simp [hlen₀, PNat.add_coe], by simp [← hprod₀, WithOne.coe_mul]⟩

private lemma exists_prefix_chain_of_mem_setMulPow {S : Type*} [Semigroup S] :
    ∀ (m : ℕ+) (x : S), x ∈ setMulPow (Set.univ : Set S) m →
      ∃ f : Fin m → S, f ⟨(m : ℕ) - 1, Nat.sub_lt m.pos Nat.one_pos⟩ = x ∧
        ∀ (i j : Fin m), i < j → ∃ w : S, f j = f i * w := fun m ↦
  PNat.recOn m
    (fun x _ ↦ ⟨fun _ ↦ x, rfl, fun _ j hij ↦ False.elim (Nat.not_lt_zero _
      (lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt))))⟩)
    fun k ih x hx ↦ by
      rcases mem_setMulPow_succ_iff.mp hx with ⟨x₀, hx₀, y, _, rfl⟩
      obtain ⟨f₀, hf₀_last, hf₀_chain⟩ := ih x₀ hx₀
      have hk1 : ((k + 1 : ℕ+) : ℕ) = (k : ℕ) + 1 := PNat.add_coe k 1
      let f : Fin (k + 1 : ℕ+) → S := fun i ↦ if h : i.1 < (k : ℕ) then f₀ ⟨i.1, h⟩ else x₀ * y
      refine ⟨f, by simp [f], fun i j hij ↦ ?_⟩
      have hj_lt : j.1 < (k : ℕ) + 1 := hk1 ▸ j.isLt
      by_cases hj : j.1 < (k : ℕ)
      · have hi : i.1 < (k : ℕ) := lt_trans hij hj
        obtain ⟨w, hw⟩ := hf₀_chain ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij
        exact ⟨w, by simpa [f, hi, hj] using hw⟩
      · have hi : i.1 < (k : ℕ) := by change i.1 < j.1 at hij; omega
        simp only [f, hi, hj, ↓reduceDIte]
        rcases eq_or_lt_of_le (show i.1 ≤ (k : ℕ) - 1 by omega) with hi_last | hi_lt
        · exact ⟨y, by
            rw [show (⟨i.1, hi⟩ : Fin k) = ⟨(k : ℕ) - 1, Nat.sub_lt k.pos Nat.one_pos⟩
              from Fin.ext hi_last, hf₀_last]⟩
        · obtain ⟨w, hw⟩ := hf₀_chain ⟨i.1, hi⟩
            ⟨(k : ℕ) - 1, Nat.sub_lt k.pos Nat.one_pos⟩ hi_lt
          rw [hf₀_last] at hw
          exact ⟨w * y, by rw [hw, mul_assoc]⟩

private lemma setMulPow_univ_card_add_one_subset_of_finite {S : Type*} [Semigroup S] [Finite S]
    {I : Set S} (hI : IsTwoSidedIdeal I) (hIdem : ∀ e : S, IsIdempotentElem e → e ∈ I) :
    setMulPow (Set.univ : Set S) ⟨Nat.card S + 1, Nat.succ_pos _⟩ ⊆ I := by
  let _ : Fintype S := Fintype.ofFinite S
  intro x hx
  -- Step 1: Extract a prefix-product chain of length |S| + 1 ending at x and apply pigeonhole.
  let m : ℕ+ := ⟨Nat.card S + 1, Nat.succ_pos _⟩
  obtain ⟨f, hf_last, hf_chain⟩ := exists_prefix_chain_of_mem_setMulPow m x hx
  have hcard : Fintype.card S < Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    change Fintype.card S < Nat.card S + 1
    rw [Nat.card_eq_fintype_card]
    exact Nat.lt_succ_self _
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  -- Step 2: Obtain a stabilized prefix f i₀ = f i₀ * w and iterate w to an idempotent in I.
  obtain ⟨i₀, w, hi₀w⟩ : ∃ i₀ : Fin m, ∃ w : S, f i₀ = f i₀ * w := by
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · obtain ⟨w, hw⟩ := hf_chain i j hlt
      exact ⟨i, w, hij_eq.trans hw⟩
    · obtain ⟨w, hw⟩ := hf_chain j i hgt
      exact ⟨j, w, hij_eq.symm.trans hw⟩
  have hi₀_ppow : ∀ t : ℕ+, f i₀ = f i₀ * ppow w t := fun t ↦
    PNat.recOn t (by rwa [ppow_one]) fun _ ih ↦ by rw [ppow_succ, ← mul_assoc, ← ih, ← hi₀w]
  obtain ⟨t, ht⟩ := (IsPeriodic.of_finite S).exists_isIdempotentElem_ppow w
  have hi₀_mem : f i₀ ∈ I := by
    rw [hi₀_ppow t]
    exact hI.mul_left (f i₀) (hIdem _ ht)
  -- Step 3: Extend from f i₀ to the final element x = f lastIdx by right ideal absorption.
  let lastIdx : Fin m := ⟨(m : ℕ) - 1, Nat.sub_lt m.pos Nat.one_pos⟩
  have hle_last : i₀ ≤ lastIdx := Fin.le_iff_val_le_val.mpr (by
    have := i₀.isLt
    change i₀.1 ≤ (m : ℕ) - 1
    omega)
  rcases eq_or_lt_of_le hle_last with rfl | hlt
  · rwa [← hf_last]
  · obtain ⟨u, hu⟩ := hf_chain i₀ lastIdx hlt
    rw [← hf_last, hu]
    exact hI.mul_right hi₀_mem u

/-- If $I$ is a nonempty two-sided ideal of a finite semigroup $S$ containing every idempotent of
$S$, then `ReesQuotient hI` is nilpotent. -/
theorem isNilpotentSemigroup_reesQuotient_of_finite_of_forall_isIdempotentElem_mem
    {S : Type*} [Semigroup S] [Finite S] {I : Set S} (hI : IsTwoSidedIdeal I) (hne : I.Nonempty)
    (hIdem : ∀ e : S, IsIdempotentElem e → e ∈ I) :
    IsNilpotentSemigroup (ReesQuotient hI) :=
  isNilpotentSemigroup_iff.mpr ⟨⟨Nat.card S + 1, Nat.succ_pos _⟩,
    isNilpotentOfClass_iff.mpr ⟨reesZero hI hne, fun q hq ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_setMulPow_map_of_surjective (reesMk hI) (reesMk_surjective hI) hq
      exact (reesMk_eq_reesZero_iff hne).mpr
        (setMulPow_univ_card_add_one_subset_of_finite hI hIdem hx)⟩⟩

end IdealSubsemigroupAndExactNilpotent

section UniqueIdempotentMinimalGroup

variable {S : Type*}

/-- The unique idempotent element of a semigroup admitting `∃! e : S, IsIdempotentElem e`. -/
@[expose] noncomputable def uniqueIdempotent [Semigroup S]
    (hUnique : ∃! e : S, IsIdempotentElem e) : S :=
  Classical.choose hUnique.exists

/-- Specification of `Semigroup.uniqueIdempotent`: it is an idempotent element of `S`. -/
lemma uniqueIdempotent_spec [Semigroup S] (hUnique : ∃! e : S, IsIdempotentElem e) :
    IsIdempotentElem (uniqueIdempotent hUnique) := Classical.choose_spec hUnique.exists

/-- Uniqueness characterization of `Semigroup.uniqueIdempotent`: every idempotent equals it. -/
theorem uniqueIdempotent_eq [Semigroup S] (hUnique : ∃! e : S, IsIdempotentElem e) {f : S}
    (hf : IsIdempotentElem f) : f = uniqueIdempotent hUnique :=
  hUnique.unique hf (uniqueIdempotent_spec hUnique)

section CommMinimalIdeal

variable [CommSemigroup S]

/-- The minimal ideal group $G = e S = \{e y \mid y \in S\}$ of a commutative semigroup $S$ with
unique idempotent $e = \mathrm{uniqueIdempotent}\;\mathrm{hUnique}$. -/
@[expose] noncomputable def minimalIdealGroup (hUnique : ∃! e : S, IsIdempotentElem e) : Set S :=
  { x : S | ∃ y : S, x = uniqueIdempotent hUnique * y }

/-- Definitional unfolding of `Semigroup.minimalIdealGroup`. -/
lemma minimalIdealGroup_def (hUnique : ∃! e : S, IsIdempotentElem e) :
    minimalIdealGroup hUnique = { x : S | ∃ y : S, x = uniqueIdempotent hUnique * y } := rfl

/-- Membership in `Semigroup.minimalIdealGroup hUnique`. -/
@[simp, grind =] theorem mem_minimalIdealGroup_iff (hUnique : ∃! e : S, IsIdempotentElem e)
    {x : S} : x ∈ minimalIdealGroup hUnique ↔ ∃ y : S, x = uniqueIdempotent hUnique * y := Iff.rfl

/-- `Semigroup.minimalIdealGroup hUnique` is a two-sided ideal of $S$. -/
theorem isTwoSidedIdeal_minimalIdealGroup (hUnique : ∃! e : S, IsIdempotentElem e) :
    IsTwoSidedIdeal (minimalIdealGroup hUnique) :=
  ⟨fun s _ ⟨y, hy⟩ ↦ ⟨s * y, by rw [hy]; ac_rfl⟩, fun _ s ⟨y, hy⟩ ↦ ⟨y * s, by rw [hy, mul_assoc]⟩⟩

/-- `uniqueIdempotent hUnique` belongs to `minimalIdealGroup hUnique`. -/
theorem uniqueIdempotent_mem_minimalIdealGroup (hUnique : ∃! e : S, IsIdempotentElem e) :
    uniqueIdempotent hUnique ∈ minimalIdealGroup hUnique :=
  ⟨uniqueIdempotent hUnique, (uniqueIdempotent_spec hUnique).eq.symm⟩

/-- `minimalIdealGroup hUnique` is nonempty. -/
theorem minimalIdealGroup_nonempty (hUnique : ∃! e : S, IsIdempotentElem e) :
    (minimalIdealGroup hUnique).Nonempty :=
  ⟨uniqueIdempotent hUnique, uniqueIdempotent_mem_minimalIdealGroup hUnique⟩

/-- `uniqueIdempotent hUnique` acts as the identity on `minimalIdealGroup hUnique`. -/
theorem uniqueIdempotent_mul_of_mem_minimalIdealGroup (hUnique : ∃! e : S, IsIdempotentElem e)
    {x : S} (hx : x ∈ minimalIdealGroup hUnique) : uniqueIdempotent hUnique * x = x := by
  obtain ⟨y, rfl⟩ := hx
  rw [← mul_assoc, (uniqueIdempotent_spec hUnique).eq]

private lemma uniqueIdempotent_mul_ppow_of_mem {hUnique : ∃! e : S, IsIdempotentElem e}
    {x : S} (hx : x ∈ minimalIdealGroup hUnique) (m : ℕ+) :
    uniqueIdempotent hUnique * ppow x m = ppow x m :=
  PNat.recOn m (by rw [ppow_one]; exact uniqueIdempotent_mul_of_mem_minimalIdealGroup hUnique hx)
    fun _ ih ↦ by rw [ppow_succ, ← mul_assoc, ih]

/-- `minimalIdealGroup` is a subgroup set with identity `uniqueIdempotent hUnique`. -/
theorem isSubgroupSet_minimalIdealGroup [Finite S] (hUnique : ∃! e : S, IsIdempotentElem e) :
    IsSubgroupSet (minimalIdealGroup hUnique) := by
  let e := uniqueIdempotent hUnique
  have hid : ∀ g ∈ minimalIdealGroup hUnique, e * g = g ∧ g * e = g := fun g hg ↦
    let h := uniqueIdempotent_mul_of_mem_minimalIdealGroup hUnique hg
    ⟨h, by rw [mul_comm, h]⟩
  refine ⟨e, uniqueIdempotent_mem_minimalIdealGroup hUnique, uniqueIdempotent_spec hUnique, hid,
    fun _ hx y _ ↦ (isTwoSidedIdeal_minimalIdealGroup hUnique).mul_right hx y, fun g hg ↦ ?_⟩
  obtain ⟨n, hn⟩ := (IsPeriodic.of_finite S).exists_isIdempotentElem_ppow g
  have hgn : ppow g n = e := uniqueIdempotent_eq hUnique hn
  rcases eq_or_lt_of_le (show 1 ≤ (n : ℕ) from n.pos) with hn1 | hn_gt
  · have hn_eq : n = 1 := PNat.eq hn1.symm
    have hge : g = e := by rw [← hgn, hn_eq, ppow_one]
    exact ⟨e, uniqueIdempotent_mem_minimalIdealGroup hUnique,
      by rw [hge, (uniqueIdempotent_spec hUnique).eq],
      by rw [hge, (uniqueIdempotent_spec hUnique).eq]⟩
  · let m : ℕ+ := ⟨(n : ℕ) - 1, Nat.sub_pos_of_lt hn_gt⟩
    have hm1 : 1 + m = n := PNat.eq (by rw [PNat.add_coe, PNat.one_coe]; dsimp [m]; omega)
    have hgm : g * ppow g m = e := by
      conv_lhs => lhs; rw [← ppow_one g]
      rw [← ppow_add, hm1, hgn]
    exact ⟨ppow g m, ⟨ppow g m, (uniqueIdempotent_mul_ppow_of_mem hg m).symm⟩, hgm,
      by rw [mul_comm, hgm]⟩

/-- `minimalIdealGroup` is contained in every nonempty two-sided ideal of $S$. -/
theorem minimalIdealGroup_subset_of_isTwoSidedIdeal [Finite S]
    (hUnique : ∃! e : S, IsIdempotentElem e) {I : Set S} (hI : IsTwoSidedIdeal I)
    (hne : I.Nonempty) : minimalIdealGroup hUnique ⊆ I := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨n, hn⟩ := (IsPeriodic.of_finite S).exists_isIdempotentElem_ppow a
  have heI : uniqueIdempotent hUnique ∈ I :=
    (uniqueIdempotent_eq hUnique hn) ▸ ppow_mem_of_isTwoSidedIdeal hI ha n
  rintro _ ⟨y, rfl⟩
  exact hI.mul_right heI y

/-- The Rees quotient modulo `minimalIdealGroup` is nilpotent. -/
theorem isNilpotentSemigroup_reesQuotient_minimalIdealGroup [Finite S]
    (hUnique : ∃! e : S, IsIdempotentElem e) :
    IsNilpotentSemigroup (ReesQuotient (isTwoSidedIdeal_minimalIdealGroup hUnique)) :=
  isNilpotentSemigroup_reesQuotient_of_finite_of_forall_isIdempotentElem_mem
    (isTwoSidedIdeal_minimalIdealGroup hUnique) (minimalIdealGroup_nonempty hUnique)
    fun _ he ↦
      (uniqueIdempotent_eq hUnique he).symm ▸ uniqueIdempotent_mem_minimalIdealGroup hUnique

end CommMinimalIdeal

end UniqueIdempotentMinimalGroup

section ClassificationAndIdealExtension

/-- **Structural classification of finite nonempty commutative semigroups**: every finite
nonempty commutative semigroup either has $\ge 2$ idempotents, is an abelian group, is a null
semigroup, is nilpotent of exact class $k > 2$, or has a nontrivial minimal ideal group $I$ with
nontrivial nilpotent Rees quotient $S / I$. -/
theorem finite_commSemigroup_classification (S : Type*) [CommSemigroup S] [Finite S]
    [Nonempty S] :
    (2 ≤ Nat.card (IdempotentSubsemigroup S)) ∨
      (∃ e : S, IsIdempotentElem e ∧ (∀ x : S, e * x = x) ∧ (∀ x : S, ∃ y : S, x * y = e)) ∨
      (IsNullSemigroup S) ∨ (∃ k : ℕ+, 2 < k ∧ IsExactNilpotentOfClass S k) ∨
      (∃ (I : Set S) (hI : IsTwoSidedIdeal I),
        IsSubgroupSet I ∧ I.Nonempty ∧ Nontrivial (↥(idealSubsemigroup hI)) ∧
          IsNilpotentSemigroup (ReesQuotient hI) ∧ Nontrivial (ReesQuotient hI)) := by
  -- Step 1: Split on whether S has at least two idempotents; otherwise form the minimal ideal G.
  by_cases htwo : 2 ≤ Nat.card (IdempotentSubsemigroup S)
  · exact Or.inl htwo
  · have hSub : Subsingleton (IdempotentSubsemigroup S) :=
      Finite.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨s₀⟩ := ‹Nonempty S›
    obtain ⟨n₀, hn₀⟩ := (IsPeriodic.of_finite S).exists_isIdempotentElem_ppow s₀
    have hUnique : ∃! e : S, IsIdempotentElem e := ⟨ppow s₀ n₀, hn₀, fun f hf ↦
      congrArg Subtype.val (hSub.elim ⟨f, hf⟩ ⟨ppow s₀ n₀, hn₀⟩)⟩
    let G := minimalIdealGroup hUnique
    have hGIdeal := isTwoSidedIdeal_minimalIdealGroup hUnique
    have hGSub := isSubgroupSet_minimalIdealGroup hUnique
    have hGne := minimalIdealGroup_nonempty hUnique
    have hGNil := isNilpotentSemigroup_reesQuotient_minimalIdealGroup hUnique
    -- Step 2: Case split on nontriviality of the Rees quotient S / G and of the group G.
    by_cases hQ : Nontrivial (ReesQuotient hGIdeal)
    · by_cases hGNontriv : Nontrivial (↥(idealSubsemigroup hGIdeal))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨G, hGIdeal, hGSub, hGne, hGNontriv, hGNil, hQ⟩)))
      · -- When G is a singleton, S ≃* S / G is a nontrivial nilpotent semigroup of class k ≥ 2.
        have hGSubsing := not_nontrivial_iff_subsingleton.mp hGNontriv
        have hGeq : ∀ x ∈ G, x = uniqueIdempotent hUnique := fun x hx ↦
          congrArg Subtype.val (hGSubsing.elim ⟨x, hx⟩
            ⟨uniqueIdempotent hUnique, uniqueIdempotent_mem_minimalIdealGroup hUnique⟩)
        have hInj : Function.Injective (reesMk hGIdeal) := fun x y hxy ↦
          (reesMk_eq_iff.mp hxy).elim id fun ⟨hx, hy⟩ ↦ (hGeq x hx).trans (hGeq y hy).symm
        let eqv : ReesQuotient hGIdeal ≃* S :=
          (MulEquiv.ofBijective (reesMk hGIdeal) ⟨hInj, reesMk_surjective hGIdeal⟩).symm
        obtain ⟨k, hkExact, _⟩ :=
          (isNilpotentSemigroup_of_mulEquiv eqv hGNil).existsUnique_isExactNilpotentOfClass
        have hk1 : k ≠ 1 := fun hk1 ↦ not_subsingleton_iff_nontrivial.mpr
          eqv.symm.toEquiv.nontrivial ((isNilpotentOfClass_one_iff S).mp (hk1 ▸ hkExact.1)).2
        by_cases hk2 : k = 2
        · exact Or.inr (Or.inr (Or.inl
            ((isNullSemigroup_and_nontrivial_iff_isExactNilpotentOfClass_two S).mpr
              (hk2 ▸ hkExact)).1))
        · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨k, ?_, hkExact⟩)))
          change ((2 : ℕ+) : ℕ) < (k : ℕ)
          have := k.pos
          have hk1' : (k : ℕ) ≠ 1 := fun h ↦ hk1 (PNat.eq h)
          have hk2' : (k : ℕ) ≠ 2 := fun h ↦ hk2 (PNat.eq (by rw [PNat.val_ofNat]; exact h))
          rw [PNat.val_ofNat]
          omega
    · -- When S / G is subsingleton, S = G is a commutative group.
      have hQSubsing := not_nontrivial_iff_subsingleton.mp hQ
      have hallG : ∀ x : S, x ∈ G := fun x ↦
        (reesMk_eq_reesZero_iff hGne).mp (hQSubsing.elim (reesMk hGIdeal x) (reesZero hGIdeal hGne))
      obtain ⟨e, _, he_idem, hid, _, hinv⟩ := hGSub
      exact Or.inr (Or.inl ⟨e, he_idem, fun x ↦ (hid x (hallG x)).1, fun x ↦
        let ⟨y, _, hxy, _⟩ := hinv x (hallG x)
        ⟨y, hxy⟩⟩)

/-- Structure theorem for finite (not necessarily commutative) ideal extensions of a group `G`
by a nontrivial nilpotent semigroup `V`: `I` is the minimal nonempty two-sided ideal of `S`, `e`
is the unique idempotent and is central in `S`, `ReesQuotient hI` has exact nilpotency class
`k > 1`, and some `(k - 1)`-fold product `x ∉ I` satisfies `∀ s, x * s ∈ I ∧ s * x ∈ I`. -/
theorem ideal_extension_group_nilpotent_structure {S G V : Type*}
    [Semigroup S] [Finite S] [Group G] [Semigroup V] [Nontrivial V]
    {I : Set S} (hI : IsTwoSidedIdeal I) (φ : ↥(idealSubsemigroup hI) ≃* G)
    (ψ : ReesQuotient hI ≃* V) (hV : IsNilpotentSemigroup V) :
    let e : S := (φ.symm 1).1
    I.Nonempty ∧ (∀ J : Set S, IsTwoSidedIdeal J → J.Nonempty → I ⊆ J) ∧
      IsSubgroupSet I ∧ e ∈ I ∧ (∀ a ∈ I, e * a = a ∧ a * e = a) ∧
      IsIdempotentElem e ∧ (∀ f : S, IsIdempotentElem f → f = e) ∧ (∀ s : S, e * s = s * e) ∧
      ∃ k m : ℕ+, m + 1 = k ∧ IsExactNilpotentOfClass (ReesQuotient hI) k ∧
        ∃ x ∈ setMulPow (Set.univ : Set S) m, x ∉ I ∧
          (∃ L : List S, L.length = (m : ℕ) ∧ (x : WithOne S) = (L.map WithOne.coe).prod) ∧
          ∀ s : S, x * s ∈ I ∧ s * x ∈ I := by
  -- Step 1: Transport the group structure of G to I via φ and extract the identity e ∈ I.
  let e₀ : ↥(idealSubsemigroup hI) := φ.symm 1
  let e : S := e₀.1
  have heI : e ∈ I := e₀.2
  have hne : I.Nonempty := ⟨e, heI⟩
  have he_idem : IsIdempotentElem e := congrArg Subtype.val
    (show e₀ * e₀ = e₀ from φ.injective (by rw [map_mul, MulEquiv.apply_symm_apply, mul_one]))
  have hid : ∀ a ∈ I, e * a = a ∧ a * e = a := fun a ha ↦
    let a₀ : ↥(idealSubsemigroup hI) := ⟨a, ha⟩
    ⟨congrArg Subtype.val
        (show e₀ * a₀ = a₀ from φ.injective (by rw [map_mul, MulEquiv.apply_symm_apply, one_mul])),
      congrArg Subtype.val
        (show a₀ * e₀ = a₀ from φ.injective (by rw [map_mul, MulEquiv.apply_symm_apply, mul_one]))⟩
  have hSubgroup : IsSubgroupSet I := by
    refine ⟨e, heI, he_idem, hid, fun _ ha b _ ↦ hI.mul_right ha b, fun a ha ↦ ?_⟩
    let a₀ : ↥(idealSubsemigroup hI) := ⟨a, ha⟩
    let b₀ := φ.symm (φ a₀)⁻¹
    refine ⟨b₀.1, b₀.2, congrArg Subtype.val (show a₀ * b₀ = e₀ from φ.injective ?_),
      congrArg Subtype.val (show b₀ * a₀ = e₀ from φ.injective ?_)⟩ <;>
      rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    exacts [mul_inv_cancel _, inv_mul_cancel _]
  -- Step 2: Show e is the unique idempotent of S, is central in S, and I is minimal.
  have hQNil := isNilpotentSemigroup_of_mulEquiv ψ.symm hV
  have he_unique : ∀ f : S, IsIdempotentElem f → f = e := fun f hf ↦ by
    obtain ⟨k, hk⟩ := isNilpotentSemigroup_iff.mp hQNil
    have hqf_idem : IsIdempotentElem (reesMk hI f) := by rw [IsIdempotentElem, ← map_mul, hf.eq]
    have hfI : f ∈ I := (reesMk_eq_reesZero_iff hne).mp
      ((hk.isIdempotentElem_iff_eq_of_isZeroElem (isZeroElem_reesZero hI hne)).mp hqf_idem)
    let f₀ : ↥(idealSubsemigroup hI) := ⟨f, hfI⟩
    have hφf1 : φ f₀ = 1 := mul_left_cancel
      ((by rw [← map_mul]; exact congrArg φ (Subtype.ext hf.eq) : φ f₀ * φ f₀ = φ f₀).trans
        (mul_one _).symm)
    exact congrArg Subtype.val (φ.injective (hφf1.trans (φ.apply_symm_apply 1).symm))
  have he_central : ∀ s : S, e * s = s * e := fun s ↦
    (hid (e * s) (hI.mul_right heI s)).2.symm.trans
      ((mul_assoc e s e).trans (hid (s * e) (hI.mul_left s heI)).1)
  have hMinimal : ∀ J : Set S, IsTwoSidedIdeal J → J.Nonempty → I ⊆ J := fun J hJ ⟨a, haJ⟩ ↦ by
    obtain ⟨n, hn⟩ := (IsPeriodic.of_finite S).exists_isIdempotentElem_ppow a
    have heJ : e ∈ J := (he_unique (ppow a n) hn) ▸ ppow_mem_of_isTwoSidedIdeal hJ haJ n
    intro b hbI
    rw [← (hid b hbI).1]
    exact hJ.mul_right heJ b
  -- Step 3: Find the exact nilpotency class k > 1 of S / I and lift a nonzero (k - 1)-fold product.
  obtain ⟨k, hkExact, _⟩ := hQNil.existsUnique_isExactNilpotentOfClass
  have hk1 : (1 : ℕ+) < k := by
    have hne1 : k ≠ 1 := fun hk1 ↦ not_subsingleton_iff_nontrivial.mpr ψ.toEquiv.nontrivial
      ((isNilpotentOfClass_one_iff (ReesQuotient hI)).mp (hk1 ▸ hkExact.1)).2
    have := k.pos
    have hne1_nat : (k : ℕ) ≠ 1 := fun h ↦ hne1 (PNat.eq h)
    change ((1 : ℕ+) : ℕ) < (k : ℕ)
    rw [PNat.one_coe]
    omega
  let m : ℕ+ := ⟨(k : ℕ) - 1, Nat.sub_pos_of_lt hk1⟩
  have hm_coe : (m : ℕ) = (k : ℕ) - 1 := rfl
  have hk1_nat : 1 < (k : ℕ) := hk1
  have hmk : m + 1 = k := PNat.eq (by rw [PNat.add_coe, PNat.one_coe, hm_coe]; omega)
  have h1m : 1 + m = k := PNat.eq (by rw [PNat.add_coe, PNat.one_coe, hm_coe]; omega)
  have hm_lt : m < k := by change (m : ℕ) < (k : ℕ); rw [hm_coe]; omega
  obtain ⟨q, hqm, hqne⟩ : ∃ q ∈ setMulPow (Set.univ : Set (ReesQuotient hI)) m,
      q ≠ reesZero hI hne := by
    by_contra hnone
    push Not at hnone
    exact hkExact.2 m hm_lt (isNilpotentOfClass_iff.mpr ⟨reesZero hI hne, hnone⟩)
  obtain ⟨x, hxm, hxq⟩ := mem_setMulPow_map_of_surjective (reesMk hI) (reesMk_surjective hI) hqm
  have hx_not : x ∉ I := fun hxI ↦ hqne (hxq ▸ (reesMk_eq_reesZero_iff hne).mpr hxI)
  obtain ⟨L, hL_len, hL_prod⟩ := exists_list_of_mem_setMulPow_univ hxm
  -- Step 4: Verify that every k-fold product in S / I collapses to reesZero, so x * s, s * x ∈ I.
  have hz_zero : ∀ y ∈ setMulPow (Set.univ : Set (ReesQuotient hI)) k, y = reesZero hI hne := by
    obtain ⟨z, hz⟩ := isNilpotentOfClass_iff.mp hkExact.1
    have hp := ppow_mem_setMulPow (Set.mem_univ z) k
    have hzm : z ∈ setMulPow (Set.univ : Set (ReesQuotient hI)) k := by rwa [hz _ hp] at hp
    have hzz : z = reesZero hI hne := hkExact.1.existsUnique_isZeroElem.unique
      (isZeroElem_iff.mpr fun w ↦ ⟨hz _ ((isTwoSidedIdeal_setMulPow_univ k).mul_right hzm w),
        hz _ ((isTwoSidedIdeal_setMulPow_univ k).mul_left w hzm)⟩) (isZeroElem_reesZero hI hne)
    exact fun y hy ↦ (hz y hy).trans hzz
  have hx_absorb : ∀ s : S, x * s ∈ I ∧ s * x ∈ I := fun s ↦ by
    have hxs : x * s ∈ setMulPow (Set.univ : Set S) k :=
      hmk ▸ mem_setMulPow_succ_iff.mpr ⟨x, hxm, s, trivial, rfl⟩
    have hsx : s * x ∈ setMulPow (Set.univ : Set S) k :=
      h1m ▸ (setMulPow_add (Set.univ : Set S) 1 m).symm ▸ ⟨s, by rw [setMulPow_one]; trivial, x,
        hxm, rfl⟩
    exact ⟨(reesMk_eq_reesZero_iff hne).mp (hz_zero _ (map_mem_setMulPow (reesMk hI) hxs)),
      (reesMk_eq_reesZero_iff hne).mp (hz_zero _ (map_mem_setMulPow (reesMk hI) hsx))⟩
  exact ⟨hne, hMinimal, hSubgroup, heI, hid, he_idem, he_unique, he_central,
    k, m, hmk, hkExact, x, hxm, hx_not, ⟨L, hL_len, hL_prod⟩, hx_absorb⟩

/-- Structure theorem for `Semigroup.IsIdealExtension`: every finite ideal extension of a
nontrivial group `G` by a nontrivial nilpotent semigroup `V` has a unique minimal nonempty
two-sided ideal `I`, a unique central idempotent `e` (identity of `I`), exact nilpotency class
`k > 1` on `S / I`, and a `(k - 1)`-fold product `x ∉ I` with `x * s, s * x ∈ I` for all `s`. -/
theorem IsIdealExtension.finite_group_nilpotent_structure {S G V : Type*}
    [Semigroup S] [Finite S] [Group G] [Nontrivial G] [Semigroup V] [Nontrivial V]
    (hExt : IsIdealExtension S G V) (hV : IsNilpotentSemigroup V) :
    ∃ (I : Set S) (hI : IsTwoSidedIdeal I) (e : S),
      I.Nonempty ∧ (∀ J : Set S, IsTwoSidedIdeal J → J.Nonempty → I ⊆ J) ∧
      IsSubgroupSet I ∧ Nontrivial (↥(idealSubsemigroup hI)) ∧
      e ∈ I ∧ (∀ a ∈ I, e * a = a ∧ a * e = a) ∧
      IsIdempotentElem e ∧ (∀ f : S, IsIdempotentElem f → f = e) ∧ (∀ s : S, e * s = s * e) ∧
      ∃ k m : ℕ+, m + 1 = k ∧ IsExactNilpotentOfClass (ReesQuotient hI) k ∧
        ∃ x ∈ setMulPow (Set.univ : Set S) m, x ∉ I ∧
          (∃ L : List S, L.length = (m : ℕ) ∧ (x : WithOne S) = (L.map WithOne.coe).prod) ∧
          ∀ s : S, x * s ∈ I ∧ s * x ∈ I := by
  obtain ⟨I, hI, _, ⟨φ⟩, ⟨ψ⟩⟩ := isIdealExtension_iff.mp hExt
  obtain ⟨hne, hMin, hSub, heI, hid, heIdem, heUniq, heCent, hRest⟩ :=
    ideal_extension_group_nilpotent_structure hI φ ψ hV
  exact ⟨I, hI, (φ.symm 1).1, hne, hMin, hSub, φ.symm.injective.nontrivial,
    heI, hid, heIdem, heUniq, heCent, hRest⟩

end ClassificationAndIdealExtension

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section NontrivialWitnesses

/-- `[Nontrivial]` witnesses on `InfSemigroup Bool` (2 idempotents) and `Multiplicative (ZMod 2)`
(abelian group, 1 idempotent). -/
theorem exists_nontrivial_archimedean_band_witnesses :
    let B := InfSemigroup Bool; let hB := isBand_infSemigroup Bool
    (Nontrivial B ∧ Nat.card (IdempotentSubsemigroup B) = 2 ∧
        ∃ (_ : Finite B) (_ : Nonempty B),
          hB.botOfFinite = ⟨false⟩ ∧ (⟨true⟩ : B) ≠ hB.botOfFinite) ∧
      (Nontrivial (Multiplicative (ZMod 2)) ∧
        Nat.card (IdempotentSubsemigroup (Multiplicative (ZMod 2))) = 1 ∧
        (∃ e : Multiplicative (ZMod 2), IsIdempotentElem e ∧
          (∀ x : Multiplicative (ZMod 2), e * x = x) ∧
          (∀ x : Multiplicative (ZMod 2), ∃ y, x * y = e)) ∧
        ¬ IsNullSemigroup (Multiplicative (ZMod 2))) := by
  let B := InfSemigroup Bool
  let hB := isBand_infSemigroup Bool
  have hFinB : Finite B :=
    Finite.of_equiv Bool ⟨InfSemigroup.mk, InfSemigroup.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩
  let eqvB : IdempotentSubsemigroup B ≃ Bool :=
    ⟨fun x ↦ x.1.val, fun b ↦ ⟨⟨b⟩, mem_idempotentSubsemigroup_iff.mpr
      (InfSemigroup.isIdempotentElem ⟨b⟩)⟩, fun ⟨⟨_⟩, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  have hbot : hB.botOfFinite = (⟨false⟩ : B) := hB.isZeroElem_botOfFinite.unique
    (isZeroElem_iff.mpr fun ⟨x⟩ ↦ by cases x <;> exact ⟨rfl, rfl⟩)
  let eqvZ : IdempotentSubsemigroup (Multiplicative (ZMod 2)) ≃ Unit :=
    ⟨fun _ ↦ (), fun _ ↦ ⟨1, mem_idempotentSubsemigroup_iff.mpr IsIdempotentElem.one⟩,
      fun ⟨_, he⟩ ↦ Subtype.ext
        ((IsIdempotentElem.iff_eq_one.mp (mem_idempotentSubsemigroup_iff.mp he)).symm),
      fun _ ↦ rfl⟩
  refine ⟨⟨inferInstance, by rw [Nat.card_congr eqvB, Nat.card_eq_fintype_card, Fintype.card_bool],
      hFinB, inferInstance, hbot, fun h ↦ Bool.noConfusion (congrArg InfSemigroup.val
        (h.trans hbot))⟩,
    ⟨inferInstance, by rw [Nat.card_congr eqvZ, Nat.card_unique],
      ⟨1, IsIdempotentElem.one, fun _ ↦ one_mul _, fun x ↦ ⟨x⁻¹, mul_inv_cancel x⟩⟩,
      fun ⟨_, hz⟩ ↦ zero_ne_one (congrArg Multiplicative.toAdd
        (show (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 by
          simpa only [one_mul] using (hz 1 1).trans (hz 1 (Multiplicative.ofAdd 1)).symm))⟩⟩

/-- `[Nontrivial]` witness: `FinMonogenic 3 1` has 1 idempotent and exact nilpotency class $3$. -/
theorem exists_nontrivial_finMonogenic_three_exact_nilpotent :
    Nontrivial (FinMonogenic 3 1) ∧ Nat.card (IdempotentSubsemigroup (FinMonogenic 3 1)) = 1 ∧
      IsExactNilpotentOfClass (FinMonogenic 3 1) 3 ∧ ¬ IsNullSemigroup (FinMonogenic 3 1) := by
  let g : FinMonogenic 3 1 := FinMonogenic.gen
  have hvm : ∀ a b : FinMonogenic 3 1, (a * b).val.1 = min (a.val.1 + b.val.1 + 1) 2 := fun a b ↦ by
    rw [FinMonogenic.val_mul, finMonogenicClamp_def]
    change (if a.val.1 + b.val.1 + 1 < (3 : ℕ) - 1 then a.val.1 + b.val.1 + 1 else
      ((3 : ℕ) - 1) + (a.val.1 + b.val.1 + 1 - ((3 : ℕ) - 1)) % 1) = min (a.val.1 + b.val.1 + 1) 2
    split_ifs with hlt <;> omega
  have hg2 : (g * g).val.1 = 1 := by
    change (FinMonogenic.gen * FinMonogenic.gen : FinMonogenic 3 1).val.1 = 1
    rw [hvm, FinMonogenic.val_gen]
    rfl
  have hg3 : ((g * g) * g).val.1 = 2 := by
    rw [hvm, hg2, FinMonogenic.val_gen]
    rfl
  let z : FinMonogenic 3 1 := ⟨⟨2, by decide⟩⟩
  have hz_idem : IsIdempotentElem z :=
    FinMonogenic.ext (Fin.ext (by rw [hvm]; change min (2 + 2 + 1) 2 = 2; rfl))
  let eqvIdem : IdempotentSubsemigroup (FinMonogenic 3 1) ≃ Unit :=
    ⟨fun _ ↦ (), fun _ ↦ ⟨z, hz_idem⟩, fun ⟨e, he⟩ ↦ Subtype.ext (FinMonogenic.ext (Fin.ext (by
      have hv := congrArg (fun u : FinMonogenic 3 1 ↦ u.val.1) he.eq
      rw [hvm] at hv
      have := e.val.2
      change 2 = e.val.1
      omega))), fun _ ↦ rfl⟩
  have hnot2 : ¬ IsNilpotentOfClass (FinMonogenic 3 1) 2 := fun ⟨w, hw⟩ ↦ by
    have hm2 : g * g ∈ setMulPow (Set.univ : Set (FinMonogenic 3 1)) 2 :=
      (show (2 : ℕ+) = 1 + 1 from rfl) ▸ mem_setMulPow_succ_iff.mpr
        ⟨g, by rw [setMulPow_one]; exact Set.mem_univ _, g, Set.mem_univ _, rfl⟩
    have hm3 : (g * g) * g ∈ setMulPow (Set.univ : Set (FinMonogenic 3 1)) 2 :=
      (show (2 : ℕ+) = 1 + 1 from rfl) ▸ mem_setMulPow_succ_iff.mpr
        ⟨g * g, by rw [setMulPow_one]; exact Set.mem_univ _, g, Set.mem_univ _, rfl⟩
    have heq := congrArg (fun u : FinMonogenic 3 1 ↦ u.val.1) ((hw _ hm2).trans (hw _ hm3).symm)
    rw [hg2, hg3] at heq
    omega
  refine ⟨⟨⟨g, g * g, fun h ↦ by
      have := congrArg (fun u : FinMonogenic 3 1 ↦ u.val.1) h
      rw [FinMonogenic.val_gen, hg2] at this
      omega⟩⟩,
    by rw [Nat.card_congr eqvIdem, Nat.card_unique],
    isExactNilpotentOfClass_iff.mpr ⟨isNilpotentOfClass_finMonogenic_one 3, fun j hj hnj ↦ ?_⟩,
    fun h ↦ hnot2 ((isNullSemigroup_iff_isNilpotentOfClass_two _).mp h)⟩
  have hj_nat : (j : ℕ) < ((3 : ℕ+) : ℕ) := hj
  have hj_le2 : j ≤ 2 := (PNat.coe_le_coe _ _).mp (by
    rw [PNat.val_ofNat] at hj_nat
    change (j : ℕ) ≤ 2
    omega)
  obtain ⟨w, hw⟩ := isNilpotentOfClass_iff.mp hnj
  exact hnot2 ⟨w, fun x hx ↦ hw x (setMulPow_univ_anti hj_le2 hx)⟩

private lemma prod_finMonogenic_two_one_ideal_extension (G : Type) [Group G] [Nontrivial G] :
    ∃ (I : Set (G × FinMonogenic 2 1)) (hI : IsTwoSidedIdeal I),
      IsSubgroupSet I ∧ I.Nonempty ∧ Nontrivial (↥(idealSubsemigroup hI)) ∧
        IsNilpotentSemigroup (ReesQuotient hI) ∧ Nontrivial (ReesQuotient hI) ∧
        IsIdealExtension (G × FinMonogenic 2 1) G (ReesQuotient hI) := by
  have := nontrivial_finMonogenic_two_one
  obtain ⟨z₀, hz₀⟩ := isNullSemigroup_iff.mp isNullSemigroup_finMonogenic_two_one
  let I : Set (G × FinMonogenic 2 1) := { p | p.2 = z₀ }
  have hI : IsTwoSidedIdeal I := ⟨fun s _ _ ↦ hz₀ s.2 _, fun _ s _ ↦ hz₀ _ s.2⟩
  have hIne : I.Nonempty := ⟨(1, z₀), rfl⟩
  let φ : ↥(idealSubsemigroup hI) ≃* G :=
    ⟨⟨fun p ↦ p.1.1, fun g ↦ ⟨(g, z₀), rfl⟩,
      fun ⟨⟨_, _⟩, hy⟩ ↦ Subtype.ext (Prod.ext rfl hy.symm), fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hSubgroup : IsSubgroupSet I :=
    ⟨(1, z₀), rfl, Prod.ext (one_mul 1) (hz₀ z₀ z₀),
      fun x hx ↦ ⟨Prod.ext (one_mul _) (hx ▸ hz₀ z₀ z₀), Prod.ext (mul_one _) (hx ▸ hz₀ z₀ z₀)⟩,
      fun _ ha b _ ↦ hI.mul_right ha b, fun x _ ↦ ⟨(x.1⁻¹, z₀), rfl,
        Prod.ext (mul_inv_cancel x.1) (hz₀ x.2 z₀), Prod.ext (inv_mul_cancel x.1) (hz₀ z₀ x.2)⟩⟩
  have hNilQ : IsNilpotentSemigroup (ReesQuotient hI) :=
    isNilpotentSemigroup_iff.mpr ⟨2, (isNullSemigroup_iff_isNilpotentOfClass_two _).mp
      (isNullSemigroup_iff.mpr ⟨reesZero hI hIne, fun q₁ q₂ ↦ Con.induction_on₂ q₁ q₂ fun a b ↦
        (map_mul (reesMk hI) a b).symm.trans (reesMk_eq_reesZero_of_mem hIne (hz₀ a.2 b.2))⟩)⟩
  have hQNontriv : Nontrivial (ReesQuotient hI) := by
    obtain ⟨u, v, huv⟩ := exists_pair_ne (FinMonogenic 2 1)
    by_cases hu : u = z₀
    · exact ⟨⟨reesMk hI (1, v), reesZero hI hIne, fun h ↦
        huv (hu.trans ((reesMk_eq_reesZero_iff hIne).mp h).symm)⟩⟩
    · exact ⟨⟨reesMk hI (1, u), reesZero hI hIne, fun h ↦
        hu ((reesMk_eq_reesZero_iff hIne).mp h)⟩⟩
  exact ⟨I, hI, hSubgroup, hIne, φ.symm.injective.nontrivial, hNilQ, hQNontriv,
    I, hI, hIne, ⟨φ⟩, ⟨MulEquiv.refl _⟩⟩

/-- `[Nontrivial]` commutative ideal extension witness `Multiplicative (ZMod 2) × FinMonogenic 2 1`.
-/
theorem exists_nontrivial_comm_ideal_extension_witness :
    let S := Multiplicative (ZMod 2) × FinMonogenic 2 1
    Nontrivial S ∧ ∃ (I : Set S) (hI : IsTwoSidedIdeal I),
      IsSubgroupSet I ∧ I.Nonempty ∧ Nontrivial (↥(idealSubsemigroup hI)) ∧
        IsNilpotentSemigroup (ReesQuotient hI) ∧ Nontrivial (ReesQuotient hI) ∧
        IsIdealExtension S (Multiplicative (ZMod 2)) (ReesQuotient hI) := by
  have := nontrivial_finMonogenic_two_one
  exact ⟨inferInstance, prod_finMonogenic_two_one_ideal_extension (Multiplicative (ZMod 2))⟩

/-- `[Nontrivial]` non-commutative ideal extension witness `Equiv.Perm (Fin 3) × FinMonogenic 2 1`.
-/
theorem exists_nontrivial_noncomm_ideal_extension_witness :
    let S := Equiv.Perm (Fin 3) × FinMonogenic 2 1; let G := Equiv.Perm (Fin 3)
    Nontrivial S ∧ (∃ a b : S, a * b ≠ b * a) ∧
      ∃ (V : Type) (_ : Semigroup V) (_ : Nontrivial V),
        IsNilpotentSemigroup V ∧ IsIdealExtension S G V := by
  let G := Equiv.Perm (Fin 3)
  have := nontrivial_finMonogenic_two_one
  obtain ⟨z₀, _⟩ := isNullSemigroup_iff.mp isNullSemigroup_finMonogenic_two_one
  have hnc : (Equiv.swap 0 1 : G) * Equiv.swap 1 2 ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
  obtain ⟨_, hI, _, _, _, hNilQ, hQNontriv, hExt⟩ := prod_finMonogenic_two_one_ideal_extension G
  exact ⟨inferInstance,
    ⟨(Equiv.swap 0 1, z₀), (Equiv.swap 1 2, z₀), fun h ↦ hnc (congrArg Prod.fst h)⟩,
    ReesQuotient hI, inferInstance, hQNontriv, hNilQ, hExt⟩

end NontrivialWitnesses

end Semigroup
