module

public import PaperLib.RepresentationTheory.CharacterTable.Center
public import PaperLib.RepresentationTheory.CharacterTable.LinearDegree
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import TauCeti.RepresentationTheory.CharacterTable.Dixon.Rational.Dihedral.Four
import TauCeti.RepresentationTheory.CharacterTable.Dixon.Rational.QuaternionEight

/-!
# Character-Table Isomorphisms, Structural Invariants, and the $D_4$--$Q_8$ Brauer Pair

Two finite groups `G` and `H` have **isomorphic character tables** over an algebraically closed
field `k` (in which `|G|` and `|H|` are invertible) when there exist a bijection `rowEquiv` of row
indices and a bijection `classEquiv` of conjugacy classes matching all entries of
`TauCeti.characterTable`:
`characterTable k H (rowEquiv i) (classEquiv C) = characterTable k G i C`.

Over `ℂ`, this bare entry-matching identity automatically forces preservation of the identity
conjugacy class, character degrees, group order, class sizes, centralizer orders, class inversion,
real classes, representation kernels, scalar-action centers, derived subgroups, abelianizations,
group centers, abelianity, perfectness, and simplicity — without any auxiliary normalization
hypotheses on `(rowEquiv, classEquiv)`. Yet character-table isomorphism does not determine the
isomorphism type of a finite group: the dihedral group `DihedralGroup 4` of order `8` and the
quaternion group `QuaternionGroup 2` of order `8` form the classical Brauer pair, sharing an
isomorphic complex character table while differing in their element-order distributions.

## Main declarations

* `TauCeti.CharacterTableIso`: bundled isomorphism between `TauCeti.characterTable k G` and
  `TauCeti.characterTable k H`, consisting of `rowEquiv`, `classEquiv`, and the entrywise agreement
  law `characterTable_apply_eq`, together with `submatrix_characterTable` and
  `card_conjClasses_eq`.
* `TauCeti.CharacterTableIso.refl`, `TauCeti.CharacterTableIso.symm`,
  `TauCeti.CharacterTableIso.trans`, and `TauCeti.CharacterTableIso.ofMulEquiv`: equivalence
  operations on character-table isomorphisms and functoriality from group isomorphisms `G ≃* H`.
* `TauCeti.CharacterTableIso.characterDegree_rowEquiv`,
  `TauCeti.CharacterTableIso.classEquiv_mk_one`, and `TauCeti.CharacterTableIso.classEquiv_one`:
  automatic preservation of character degrees and the identity conjugacy class over `ℂ`.
* `TauCeti.CharacterTableIso.card_eq`, `TauCeti.CharacterTableIso.card_carrier_classEquiv`, and
  `TauCeti.CharacterTableIso.card_centralizer_eq`: preservation of group order, conjugacy-class
  sizes, and centralizer orders over `ℂ`.
* `TauCeti.CharacterTableIso.classEquiv_inv` and
  `TauCeti.CharacterTableIso.isRealClass_classEquiv_iff`: preservation of conjugacy-class inversion
  and real conjugacy classes (`TauCeti.IsRealClass`) over `ℂ`.
* `TauCeti.CharacterTableIso.mem_ker_iff`, `TauCeti.CharacterTableIso.mem_scalarCenter_iff`,
  `TauCeti.CharacterTableIso.card_ker_eq`, `TauCeti.CharacterTableIso.card_scalarCenter_eq`,
  `TauCeti.CharacterTableIso.mem_commutator_iff`, `TauCeti.CharacterTableIso.card_commutator_eq`,
  `TauCeti.CharacterTableIso.card_abelianization_eq`, `TauCeti.CharacterTableIso.mem_center_iff`,
  `TauCeti.CharacterTableIso.card_center_eq`, `TauCeti.CharacterTableIso.isMulCommutative_iff`,
  `TauCeti.CharacterTableIso.commutator_eq_top_iff`, and
  `TauCeti.CharacterTableIso.isSimpleGroup_iff`: preservation of representation kernels,
  scalar-action centers, derived subgroups, abelianization orders, centers, commutativity,
  perfectness, and group simplicity over `ℂ`.
* `TauCeti.nonempty_characterTableIso_dihedralGroupFour_quaternionGroupTwo`,
  `TauCeti.isEmpty_characterTableIso_dihedralGroupFour_zmodEight`,
  `TauCeti.card_orderOf_eq_four_dihedralGroupFour`,
  `TauCeti.card_orderOf_eq_four_quaternionGroupTwo`,
  `TauCeti.card_orderOf_eq_two_dihedralGroupFour`,
  `TauCeti.card_orderOf_eq_two_quaternionGroupTwo`,
  `TauCeti.isEmpty_mulEquiv_dihedralGroupFour_quaternionGroupTwo`, and
  `TauCeti.exists_orderOf_ne_of_characterTableIso_dihedralGroupFour_quaternionGroupTwo`: the
  `DihedralGroup 4`--`QuaternionGroup 2` Brauer pair, non-isomorphism with
  `Multiplicative (ZMod 8)`, and non-invariance of element orders across every complex
  character-table isomorphism between `DihedralGroup 4` and `QuaternionGroup 2`.
-/

public section

namespace TauCeti

universe u v w x

/-! ### 1. Definition and Basic Matrix API for Character-Table Isomorphisms -/

section Defs

/-- A **character-table isomorphism** between finite groups `G` and `H` over an algebraically closed
field `k` (in which `|G|` and `|H|` are invertible) consists of a bijection `rowEquiv` of row
indices and a bijection `classEquiv` of conjugacy classes matching all entries of
`TauCeti.characterTable`. -/
@[ext]
structure CharacterTableIso (k : Type u) (G : Type v) (H : Type w) [Field k] [IsAlgClosed k]
    [Group G] [Finite G] [Invertible (Nat.card G : k)]
    [Group H] [Finite H] [Invertible (Nat.card H : k)] where
  /-- The bijection matching irreducible-character row indices of `G` and `H`. -/
  rowEquiv : Fin (Nat.card (ConjClasses G)) ≃ Fin (Nat.card (ConjClasses H))
  /-- The bijection matching conjugacy classes of `G` and `H`. -/
  classEquiv : ConjClasses G ≃ ConjClasses H
  /-- Entrywise compatibility between `TauCeti.characterTable k H` and
  `TauCeti.characterTable k G`. -/
  characterTable_apply_eq :
    ∀ (i : Fin (Nat.card (ConjClasses G))) (C : ConjClasses G),
      characterTable k H (rowEquiv i) (classEquiv C) = characterTable k G i C

end Defs

namespace CharacterTableIso

section BasicAPI

variable {k : Type u} {G : Type v} {H : Type w} [Field k] [IsAlgClosed k]
  [Group G] [Finite G] [Invertible (Nat.card G : k)]
  [Group H] [Finite H] [Invertible (Nat.card H : k)]

/-- Entrywise compatibility of a character-table isomorphism `φ`: evaluating `characterTable k H` at
`(φ.rowEquiv i, φ.classEquiv C)` recovers `characterTable k G i C`. -/
@[simp, grind =]
theorem characterTable_rowEquiv_classEquiv (φ : CharacterTableIso k G H)
    (i : Fin (Nat.card (ConjClasses G))) (C : ConjClasses G) :
    characterTable k H (φ.rowEquiv i) (φ.classEquiv C) = characterTable k G i C :=
  φ.characterTable_apply_eq i C

/-- Inverse entrywise compatibility of a character-table isomorphism `φ`: evaluating
`characterTable k G` at `(φ.rowEquiv.symm j, φ.classEquiv.symm D)` recovers
`characterTable k H j D`. -/
@[simp, grind =]
theorem characterTable_symm (φ : CharacterTableIso k G H)
    (j : Fin (Nat.card (ConjClasses H))) (D : ConjClasses H) :
    characterTable k G (φ.rowEquiv.symm j) (φ.classEquiv.symm D) = characterTable k H j D := by
  have h := φ.characterTable_apply_eq (φ.rowEquiv.symm j) (φ.classEquiv.symm D)
  rw [φ.rowEquiv.apply_symm_apply, φ.classEquiv.apply_symm_apply] at h
  exact h.symm

/-- Reindexing `TauCeti.characterTable k H` along `(φ.rowEquiv, φ.classEquiv)` yields
`TauCeti.characterTable k G`. -/
@[simp, grind =]
theorem submatrix_characterTable (φ : CharacterTableIso k G H) :
    (characterTable k H).submatrix φ.rowEquiv φ.classEquiv = characterTable k G :=
  Matrix.ext fun i C ↦ φ.characterTable_apply_eq i C

/-- Groups with isomorphic character tables have the same number of conjugacy classes. -/
theorem card_conjClasses_eq (φ : CharacterTableIso k G H) :
    Nat.card (ConjClasses G) = Nat.card (ConjClasses H) :=
  Nat.card_congr φ.classEquiv

end BasicAPI

/-! ### 2. Equivalence Operations and Group-Isomorphism Functoriality -/

section Refl

variable (k : Type u) (G : Type v) [Field k] [IsAlgClosed k]
  [Group G] [Finite G] [Invertible (Nat.card G : k)]

/-- The identity character-table isomorphism on `G` over `k`. -/
def refl : CharacterTableIso k G G where
  rowEquiv := Equiv.refl _
  classEquiv := Equiv.refl _
  characterTable_apply_eq _ _ := rfl

/-- The row bijection of `CharacterTableIso.refl k G` is `Equiv.refl`. -/
@[simp, grind =]
theorem refl_rowEquiv : (refl k G).rowEquiv = Equiv.refl _ :=
  (rfl)

/-- The conjugacy-class bijection of `CharacterTableIso.refl k G` is `Equiv.refl`. -/
@[simp, grind =]
theorem refl_classEquiv : (refl k G).classEquiv = Equiv.refl _ :=
  (rfl)

end Refl

section Symm

variable {k : Type u} {G : Type v} {H : Type w} [Field k] [IsAlgClosed k]
  [Group G] [Finite G] [Invertible (Nat.card G : k)]
  [Group H] [Finite H] [Invertible (Nat.card H : k)]

/-- The inverse of a character-table isomorphism `φ : CharacterTableIso k G H`. -/
def symm (φ : CharacterTableIso k G H) : CharacterTableIso k H G where
  rowEquiv := φ.rowEquiv.symm
  classEquiv := φ.classEquiv.symm
  characterTable_apply_eq j D := φ.characterTable_symm j D

/-- The row bijection of `φ.symm` is `φ.rowEquiv.symm`. -/
@[simp, grind =]
theorem symm_rowEquiv (φ : CharacterTableIso k G H) :
    φ.symm.rowEquiv = φ.rowEquiv.symm :=
  (rfl)

/-- The conjugacy-class bijection of `φ.symm` is `φ.classEquiv.symm`. -/
@[simp, grind =]
theorem symm_classEquiv (φ : CharacterTableIso k G H) :
    φ.symm.classEquiv = φ.classEquiv.symm :=
  (rfl)

/-- Taking the inverse of `φ.symm` recovers `φ`. -/
@[simp]
theorem symm_symm (φ : CharacterTableIso k G H) :
    φ.symm.symm = φ :=
  CharacterTableIso.ext rfl rfl

end Symm

section Trans

variable {k : Type u} {G : Type v} {H : Type w} {K : Type x} [Field k] [IsAlgClosed k]
  [Group G] [Finite G] [Invertible (Nat.card G : k)]
  [Group H] [Finite H] [Invertible (Nat.card H : k)]
  [Group K] [Finite K] [Invertible (Nat.card K : k)]

/-- Composition of character-table isomorphisms `G → H` and `H → K`. -/
def trans (φ₁ : CharacterTableIso k G H) (φ₂ : CharacterTableIso k H K) :
    CharacterTableIso k G K where
  rowEquiv := φ₁.rowEquiv.trans φ₂.rowEquiv
  classEquiv := φ₁.classEquiv.trans φ₂.classEquiv
  characterTable_apply_eq i C :=
    (φ₂.characterTable_apply_eq (φ₁.rowEquiv i) (φ₁.classEquiv C)).trans
      (φ₁.characterTable_apply_eq i C)

/-- The row bijection of `φ₁.trans φ₂` is `φ₁.rowEquiv.trans φ₂.rowEquiv`. -/
@[simp, grind =]
theorem trans_rowEquiv (φ₁ : CharacterTableIso k G H) (φ₂ : CharacterTableIso k H K) :
    (φ₁.trans φ₂).rowEquiv = φ₁.rowEquiv.trans φ₂.rowEquiv :=
  (rfl)

/-- The conjugacy-class bijection of `φ₁.trans φ₂` is `φ₁.classEquiv.trans φ₂.classEquiv`. -/
@[simp, grind =]
theorem trans_classEquiv (φ₁ : CharacterTableIso k G H) (φ₂ : CharacterTableIso k H K) :
    (φ₁.trans φ₂).classEquiv = φ₁.classEquiv.trans φ₂.classEquiv :=
  (rfl)

end Trans

section OfMulEquiv

private lemma character_comp_apply {k : Type u} [Field k] {M N V : Type*} [Monoid M] [Monoid N]
    [AddCommGroup V] [Module k V]
    (ρ : Representation k N V) (f : M →* N) (m : M) :
    Representation.character (ρ.comp f) m = ρ.character (f m) := by
  rw [Representation.character, Representation.character, MonoidHom.comp_apply]

section Pullback

variable {k : Type u} {G : Type v} {H : Type w} [Field k] [IsAlgClosed k]
  [Group G] [Finite G] [Invertible (Nat.card G : k)]
  [Group H] [Finite H] [Invertible (Nat.card H : k)]

private noncomputable def ofMulEquivRowFun (e : G ≃* H)
    (i : Fin (Nat.card (ConjClasses G))) : Fin (Nat.card (ConjClasses H)) :=
  let ρH : Representation k H (Fin (characterDegree k i) → k) :=
    (irreducibleRepresentation k i).comp e.symm.toMonoidHom
  have _ : ρH.IsIrreducible :=
    (e.symm.isIrreducible_comp_equiv_iff (irreducibleRepresentation k i)).mpr inferInstance
  (finEquivIrreducibleCharacters k H).symm ⟨ρH.character, character_mem_irreducibleCharacters ρH⟩

omit [Finite G] [Finite H] in
private lemma irreducibleCharacter_ofMulEquivRowFun (e : G ≃* H)
    (i : Fin (Nat.card (ConjClasses G))) (h : H) :
    irreducibleCharacter k (ofMulEquivRowFun (k := k) e i) h =
      irreducibleCharacter k i (e.symm h) := by
  let ρH : Representation k H (Fin (characterDegree k i) → k) :=
    (irreducibleRepresentation k i).comp e.symm.toMonoidHom
  have _ : ρH.IsIrreducible :=
    (e.symm.isIrreducible_comp_equiv_iff (irreducibleRepresentation k i)).mpr inferInstance
  have key := congrFun (congrArg Subtype.val
    ((finEquivIrreducibleCharacters k H).apply_symm_apply
      ⟨ρH.character, character_mem_irreducibleCharacters ρH⟩)) h
  rw [coe_finEquivIrreducibleCharacters_apply] at key
  exact key.trans ((character_comp_apply (irreducibleRepresentation k i)
    e.symm.toMonoidHom h).trans (congrFun (character_irreducibleRepresentation k i) (e.symm h)))

variable (k) in
/-- Every group isomorphism `e : G ≃* H` induces a character-table isomorphism over `k` whose
conjugacy-class bijection is `e.conjClassesEquiv`. -/
noncomputable def ofMulEquiv (e : G ≃* H) : CharacterTableIso k G H where
  rowEquiv :=
    { toFun := ofMulEquivRowFun (k := k) e
      invFun := ofMulEquivRowFun (k := k) e.symm
      left_inv i := irreducibleCharacter_injective k <| funext fun g ↦ by
        rw [irreducibleCharacter_ofMulEquivRowFun, MulEquiv.symm_symm,
          irreducibleCharacter_ofMulEquivRowFun, e.symm_apply_apply]
      right_inv j := irreducibleCharacter_injective k <| funext fun h ↦ by
        rw [irreducibleCharacter_ofMulEquivRowFun, irreducibleCharacter_ofMulEquivRowFun,
          MulEquiv.symm_symm, e.apply_symm_apply] }
  classEquiv := e.conjClassesEquiv
  characterTable_apply_eq i C := by
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    change characterTable k H (ofMulEquivRowFun (k := k) e i)
      (e.conjClassesEquiv (ConjClasses.mk g)) = _
    rw [MulEquiv.conjClassesEquiv_mk, characterTable_apply, characterTable_apply,
      irreducibleCharacter_ofMulEquivRowFun, e.symm_apply_apply]

/-- The conjugacy-class bijection of `ofMulEquiv k e` is `e.conjClassesEquiv`. -/
@[simp, grind =]
theorem ofMulEquiv_classEquiv (e : G ≃* H) :
    (ofMulEquiv k e).classEquiv = e.conjClassesEquiv :=
  (rfl)

/-- Evaluating the matched irreducible character `(ofMulEquiv k e).rowEquiv i` at `e g` recovers
`irreducibleCharacter k i g`. -/
@[simp, grind =]
theorem irreducibleCharacter_ofMulEquiv_rowEquiv (e : G ≃* H)
    (i : Fin (Nat.card (ConjClasses G))) (g : G) :
    irreducibleCharacter k ((ofMulEquiv k e).rowEquiv i) (e g) =
      irreducibleCharacter k i g := by
  change irreducibleCharacter k (ofMulEquivRowFun (k := k) e i) (e g) = _
  rw [irreducibleCharacter_ofMulEquivRowFun, e.symm_apply_apply]

end Pullback

end OfMulEquiv

/-! ### 3. Automatic Preservation of Structural Invariants over `ℂ` -/

section ComplexHelpers

private lemma characterDegree_rowEquiv_le {A : Type u} {B : Type v}
    [Group A] [Finite A] [Group B] [Finite B]
    (ψ : CharacterTableIso ℂ A B) (l : Fin (Nat.card (ConjClasses A))) :
    characterDegree ℂ (ψ.rowEquiv l) ≤ characterDegree ℂ l := by
  obtain ⟨g₀, hg₀⟩ := ConjClasses.exists_rep (ψ.classEquiv.symm (ConjClasses.mk (1 : B)))
  have hval : characterTable ℂ A l (ConjClasses.mk g₀) =
      (characterDegree ℂ (ψ.rowEquiv l) : ℂ) := by
    rw [← ψ.characterTable_apply_eq, hg₀, ψ.classEquiv.apply_symm_apply, characterTable_one]
  have hnorm : (characterDegree ℂ (ψ.rowEquiv l) : ℝ) ≤ (characterDegree ℂ l : ℝ) := by
    have h1 : ‖characterTable ℂ A l (ConjClasses.mk g₀)‖ =
        (characterDegree ℂ (ψ.rowEquiv l) : ℝ) := by
      rw [hval, Complex.norm_natCast]
    have h2 : ‖characterTable ℂ A l (ConjClasses.mk g₀)‖ ≤ (characterDegree ℂ l : ℝ) := by
      rw [characterTable_apply, ← character_irreducibleRepresentation]
      simpa [Module.finrank_fin_fun] using
        Representation.norm_char_le_finrank (irreducibleRepresentation ℂ l)
          (isOfFinOrder_of_finite g₀).orderOf_pos.ne' (pow_orderOf_eq_one g₀)
    linarith
  exact_mod_cast hnorm

private lemma characterTable_col_injective {A : Type u} [Group A] [Finite A]
    {C D : ConjClasses A}
    (hcol : ∀ j : Fin (Nat.card (ConjClasses A)),
      characterTable ℂ A j C = characterTable ℂ A j D) :
    C = D := by
  by_contra hne
  have h0 := sum_characterTable_mul_conj (G := A) C D
  rw [ite_eq_right hne] at h0
  have hself := sum_characterTable_mul_conj (G := A) C C
  rw [ite_eq_left rfl] at hself
  have heq : (∑ j : Fin (Nat.card (ConjClasses A)),
      characterTable ℂ A j C * (starRingEnd ℂ) (characterTable ℂ A j D)) =
    ∑ j : Fin (Nat.card (ConjClasses A)),
      characterTable ℂ A j C * (starRingEnd ℂ) (characterTable ℂ A j C) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hcol j]
  rw [h0, hself] at heq
  have hG : (Nat.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hC : (Nat.card C.carrier : ℂ) ≠ 0 := ConjClasses.card_carrier_cast_ne_zero C hG
  exact div_ne_zero hG hC heq.symm

private lemma card_subgroup_eq_sum_conjClasses {A : Type u} [Group A] [Finite A]
    [Fintype (ConjClasses A)] (N : Subgroup A) (P : ConjClasses A → Prop) [DecidablePred P]
    (hP : ∀ g : A, g ∈ N ↔ P (ConjClasses.mk g)) :
    Nat.card N = ∑ C ∈ (Finset.univ : Finset (ConjClasses A)).filter P, Nat.card C.carrier := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  have hsum := ClassFunction.sum_eq_sum_conjClasses
    (ClassFunction.ofConjClasses (k := ℕ) fun C : ConjClasses A ↦ if P C then 1 else 0)
  simp only [ClassFunction.ofConjClasses_apply, ClassFunction.toConjClasses_ofConjClasses,
    Nat.cast_id] at hsum
  have hlhs : (∑ g : A, if P (ConjClasses.mk g) then (1 : ℕ) else 0) = Nat.card N := by
    simp_rw [← hP]
    rw [Finset.sum_boole, Nat.cast_id, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  rw [hlhs] at hsum
  rw [hsum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  by_cases hC : P C <;> simp [hC]

private lemma isSimpleGroup_iff_characterTable {A : Type u} [Group A] [Finite A] :
    IsSimpleGroup A ↔
      Nontrivial A ∧
        ∀ i : Fin (Nat.card (ConjClasses A)),
          (∃ C : ConjClasses A, characterTable ℂ A i C ≠ (characterDegree ℂ i : ℂ)) →
          ∀ C : ConjClasses A, C ≠ ConjClasses.mk 1 →
            characterTable ℂ A i C ≠ (characterDegree ℂ i : ℂ) := by
  refine ⟨fun hS ↦ ⟨hS.toNontrivial, fun i ⟨C₀, hC₀⟩ C hC1 hCd ↦ ?_⟩, fun ⟨hNontriv, hall⟩ ↦ ?_⟩
  · rcases Subgroup.Normal.eq_bot_or_eq_top (H := (irreducibleRepresentation ℂ i).ker) with
      hbot | htop
    · obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
      have hg_ker : g ∈ (irreducibleRepresentation ℂ i).ker := by
        rw [Representation.mem_ker_iff_char_eq _ (isOfFinOrder_of_finite g),
          character_irreducibleRepresentation, irreducibleCharacter_one, ← characterTable_apply]
        exact hCd
      rw [hbot, Subgroup.mem_bot] at hg_ker
      exact hC1 (congrArg ConjClasses.mk hg_ker)
    · obtain ⟨g₀, rfl⟩ := ConjClasses.exists_rep C₀
      have hg₀ : g₀ ∈ (irreducibleRepresentation ℂ i).ker := htop ▸ Subgroup.mem_top g₀
      rw [Representation.mem_ker_iff_char_eq _ (isOfFinOrder_of_finite g₀),
        character_irreducibleRepresentation, irreducibleCharacter_one,
        ← characterTable_apply] at hg₀
      exact hC₀ hg₀
  · refine { toNontrivial := hNontriv, eq_bot_or_eq_top_of_normal := fun N hN ↦ ?_ }
    by_contra! hboth
    rcases hboth with ⟨hne_bot, hne_top⟩
    have hex_not_mem : ∃ g : A, g ∉ N := by
      by_contra! hallN
      exact hne_top ((Subgroup.eq_top_iff' N).mpr hallN)
    obtain ⟨g_out, hg_out⟩ := hex_not_mem
    have hq1 : (QuotientGroup.mk g_out : A ⧸ N) ≠ 1 :=
      fun h1 ↦ hg_out ((QuotientGroup.eq_one_iff g_out).mp h1)
    obtain ⟨j₀, hj₀⟩ := exists_irreducibleCharacter_eq_one ℂ (A ⧸ N)
    have hcard_ge : 2 ≤ Nat.card (ConjClasses (A ⧸ N)) := by
      have hne_cls : ConjClasses.mk (QuotientGroup.mk g_out : A ⧸ N) ≠
          ConjClasses.mk (1 : A ⧸ N) :=
        fun heq ↦ hq1 (isConj_one_right.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq.symm))
      have _ : Nontrivial (ConjClasses (A ⧸ N)) :=
        ⟨⟨ConjClasses.mk (QuotientGroup.mk g_out), ConjClasses.mk 1, hne_cls⟩⟩
      exact Finite.one_lt_card
    obtain ⟨j, hj_ne⟩ : ∃ j : Fin (Nat.card (ConjClasses (A ⧸ N))), j ≠ j₀ := by
      have _ : Nontrivial (Fin (Nat.card (ConjClasses (A ⧸ N)))) :=
        Fin.nontrivial_iff_two_le.mpr hcard_ge
      exact exists_ne j₀
    obtain ⟨q₁, hq₁⟩ := exists_irreducibleCharacter_ne_characterDegree hj₀ hj_ne
    let π : A →* A ⧸ N := QuotientGroup.mk' N
    have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
    let ρA : Representation ℂ A (Fin (characterDegree ℂ j) → ℂ) :=
      (irreducibleRepresentation ℂ j).comp π
    have _ : ρA.IsIrreducible :=
      (π.isIrreducible_comp_surjective_iff hπ (irreducibleRepresentation ℂ j)).mpr inferInstance
    obtain ⟨i, hi⟩ := exists_irreducibleCharacter_eq ℂ (character_mem_irreducibleCharacters ρA)
    have hchar_i : ∀ x : A, irreducibleCharacter ℂ i x = irreducibleCharacter ℂ j (π x) := fun x ↦
      (congrFun hi x).trans ((character_comp_apply (irreducibleRepresentation ℂ j) π x).trans
        (congrFun (character_irreducibleRepresentation ℂ j) (π x)))
    have hdeg_ij : (characterDegree ℂ i : ℂ) = (characterDegree ℂ j : ℂ) := by
      rw [← irreducibleCharacter_one ℂ i, hchar_i 1, map_one, irreducibleCharacter_one]
    obtain ⟨g₁, rfl⟩ := hπ q₁
    have hnonconst : ∃ C : ConjClasses A, characterTable ℂ A i C ≠ (characterDegree ℂ i : ℂ) := by
      refine ⟨ConjClasses.mk g₁, ?_⟩
      rw [characterTable_apply, hchar_i g₁, hdeg_ij]
      exact hq₁
    obtain ⟨n_sub, hn1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne_bot
    have hn_val_ne : (n_sub : A) ≠ 1 := fun hc ↦ hn1 (Subtype.ext hc)
    have hn_cls_ne : ConjClasses.mk (n_sub : A) ≠ ConjClasses.mk 1 :=
      fun heq ↦ hn_val_ne (isConj_one_right.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq.symm))
    have hval_n : characterTable ℂ A i (ConjClasses.mk (n_sub : A)) =
        (characterDegree ℂ i : ℂ) := by
      rw [characterTable_apply, hchar_i n_sub,
        show π n_sub = 1 from (QuotientGroup.eq_one_iff (n_sub : A)).mpr n_sub.2,
        irreducibleCharacter_one, hdeg_ij]
    exact hall i hnonconst (ConjClasses.mk (n_sub : A)) hn_cls_ne hval_n

end ComplexHelpers

section ComplexInvariants

variable {G : Type u} {H : Type v} [Group G] [Finite G] [Group H] [Finite H]

/-- Over `ℂ`, any character-table isomorphism preserves character degrees row by row, without
assuming compatibility on the identity class. -/
@[simp, grind =]
theorem characterDegree_rowEquiv (φ : CharacterTableIso ℂ G H)
    (i : Fin (Nat.card (ConjClasses G))) :
    characterDegree ℂ (φ.rowEquiv i) = characterDegree ℂ i := by
  refine le_antisymm (characterDegree_rowEquiv_le φ i) ?_
  have hsymm := characterDegree_rowEquiv_le φ.symm (φ.rowEquiv i)
  rwa [symm_rowEquiv, φ.rowEquiv.symm_apply_apply] at hsymm

/-- Over `ℂ`, any character-table isomorphism automatically maps `[1_G]` to `[1_H]`. -/
@[simp, grind =]
theorem classEquiv_mk_one (φ : CharacterTableIso ℂ G H) :
    φ.classEquiv (ConjClasses.mk (1 : G)) = ConjClasses.mk (1 : H) := by
  obtain ⟨g₀, hg₀⟩ := ConjClasses.exists_rep (φ.classEquiv.symm (ConjClasses.mk (1 : H)))
  have hg₀_ker : g₀ ∈ ⨅ i : Fin (Nat.card (ConjClasses G)),
      (irreducibleRepresentation ℂ i).ker := by
    rw [Subgroup.mem_iInf]
    intro i
    rw [Representation.mem_ker_iff_char_eq _ (isOfFinOrder_of_finite g₀),
      character_irreducibleRepresentation, irreducibleCharacter_one,
      ← characterTable_apply, ← φ.characterTable_apply_eq, hg₀,
      φ.classEquiv.apply_symm_apply, characterTable_one, φ.characterDegree_rowEquiv]
  rw [iInf_ker_irreducibleRepresentation ℂ, Subgroup.mem_bot] at hg₀_ker
  subst hg₀_ker
  rw [hg₀, φ.classEquiv.apply_symm_apply]

/-- Over `ℂ`, any character-table isomorphism preserves `1 : ConjClasses _`. -/
@[simp, grind =]
theorem classEquiv_one (φ : CharacterTableIso ℂ G H) :
    φ.classEquiv 1 = 1 := by
  rw [ConjClasses.one_eq_mk_one, ConjClasses.one_eq_mk_one, φ.classEquiv_mk_one]

/-- Over `ℂ`, any character-table isomorphism preserves the group order
`Nat.card G = Nat.card H`. -/
theorem card_eq (φ : CharacterTableIso ℂ G H) :
    Nat.card G = Nat.card H := by
  rw [← sum_characterDegree_sq_eq_card (k := ℂ) (G := G),
    ← sum_characterDegree_sq_eq_card (k := ℂ) (G := H), ← φ.rowEquiv.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [φ.characterDegree_rowEquiv]

/-- Over `ℂ`, any character-table isomorphism preserves conjugacy-class sizes (`Nat.card` form). -/
@[grind =]
theorem card_carrier_classEquiv (φ : CharacterTableIso ℂ G H) (C : ConjClasses G) :
    Nat.card (φ.classEquiv C).carrier = Nat.card C.carrier := by
  have hG := sum_characterTable_mul_conj (G := G) C C
  have hH := sum_characterTable_mul_conj (G := H) (φ.classEquiv C) (φ.classEquiv C)
  rw [ite_eq_left rfl] at hG hH
  have hsum : (∑ j : Fin (Nat.card (ConjClasses H)),
      characterTable ℂ H j (φ.classEquiv C) *
        (starRingEnd ℂ) (characterTable ℂ H j (φ.classEquiv C))) =
    ∑ i : Fin (Nat.card (ConjClasses G)),
      characterTable ℂ G i C * (starRingEnd ℂ) (characterTable ℂ G i C) := by
    rw [← φ.rowEquiv.sum_comp]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [φ.characterTable_apply_eq]
  rw [hG, hH] at hsum
  have hcardG_ne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hcardH_ne : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hC_ne : (Nat.card C.carrier : ℂ) ≠ 0 := ConjClasses.card_carrier_cast_ne_zero C hcardG_ne
  have hφC_ne : (Nat.card (φ.classEquiv C).carrier : ℂ) ≠ 0 :=
    ConjClasses.card_carrier_cast_ne_zero (φ.classEquiv C) hcardH_ne
  have hmul : (Nat.card H : ℂ) * (Nat.card C.carrier : ℂ) =
      (Nat.card G : ℂ) * (Nat.card (φ.classEquiv C).carrier : ℂ) :=
    (div_eq_div_iff hφC_ne hC_ne).mp hsum
  have hcast : (Nat.card H : ℂ) = (Nat.card G : ℂ) := congrArg Nat.cast φ.card_eq.symm
  rw [hcast] at hmul
  exact Nat.cast_injective (R := ℂ) (mul_left_cancel₀ hcardG_ne hmul).symm

/-- Over `ℂ`, any character-table isomorphism preserves conjugacy-class sizes (`Set.ncard` form). -/
@[simp]
theorem ncard_carrier_classEquiv (φ : CharacterTableIso ℂ G H) (C : ConjClasses G) :
    (φ.classEquiv C).carrier.ncard = C.carrier.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, φ.card_carrier_classEquiv]

/-- Over `ℂ`, any character-table isomorphism preserves centralizer orders of matched conjugacy
classes. -/
theorem card_centralizer_eq (φ : CharacterTableIso ℂ G H) {g : G} {h : H}
    (hgh : φ.classEquiv (ConjClasses.mk g) = ConjClasses.mk h) :
    Nat.card (Subgroup.centralizer ({g} : Set G)) =
      Nat.card (Subgroup.centralizer ({h} : Set H)) := by
  have hG := sum_norm_sq_irreducibleCharacter_eq_card_centralizer g
  have hH := sum_norm_sq_irreducibleCharacter_eq_card_centralizer h
  have hsum : (∑ i : Fin (Nat.card (ConjClasses G)), ‖irreducibleCharacter ℂ i g‖ ^ 2) =
      ∑ j : Fin (Nat.card (ConjClasses H)), ‖irreducibleCharacter ℂ j h‖ ^ 2 := by
    rw [← φ.rowEquiv.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hentry := φ.characterTable_apply_eq i (ConjClasses.mk g)
    rw [hgh, characterTable_apply, characterTable_apply] at hentry
    rw [hentry]
  exact Nat.cast_injective (R := ℝ) (hG.symm.trans (hsum.trans hH))

/-- Over `ℂ`, any character-table isomorphism commutes with conjugacy-class inversion. -/
@[simp, grind =]
theorem classEquiv_inv (φ : CharacterTableIso ℂ G H) (C : ConjClasses G) :
    φ.classEquiv C⁻¹ = (φ.classEquiv C)⁻¹ := by
  refine characterTable_col_injective fun j ↦ ?_
  obtain ⟨i, rfl⟩ := φ.rowEquiv.surjective j
  rw [φ.characterTable_apply_eq, ← conj_characterTable, ← φ.characterTable_apply_eq,
    conj_characterTable]

/-- Over `ℂ`, a conjugacy class `C` is real if and only if `φ.classEquiv C` is real. -/
@[grind =]
theorem isRealClass_classEquiv_iff (φ : CharacterTableIso ℂ G H) (C : ConjClasses G) :
    IsRealClass (φ.classEquiv C) ↔ IsRealClass C := by
  rw [isRealClass_iff_inv_eq, isRealClass_iff_inv_eq, ← φ.classEquiv_inv,
    φ.classEquiv.apply_eq_iff_eq]

/-- Over `ℂ`, character-table isomorphisms preserve membership in representation kernels along
matched conjugacy classes. -/
theorem mem_ker_iff (φ : CharacterTableIso ℂ G H)
    (i : Fin (Nat.card (ConjClasses G))) {g : G} {h : H}
    (hgh : φ.classEquiv (ConjClasses.mk g) = ConjClasses.mk h) :
    g ∈ (irreducibleRepresentation ℂ i).ker ↔
      h ∈ (irreducibleRepresentation ℂ (φ.rowEquiv i)).ker := by
  rw [Representation.mem_ker_iff_char_eq _ (isOfFinOrder_of_finite g),
    Representation.mem_ker_iff_char_eq _ (isOfFinOrder_of_finite h),
    character_irreducibleRepresentation, character_irreducibleRepresentation,
    irreducibleCharacter_one, irreducibleCharacter_one,
    ← characterTable_apply, ← characterTable_apply, ← hgh,
    φ.characterTable_apply_eq, φ.characterDegree_rowEquiv]

/-- Over `ℂ`, character-table isomorphisms preserve membership in scalar-action centers along
matched conjugacy classes. -/
theorem mem_scalarCenter_iff (φ : CharacterTableIso ℂ G H)
    (i : Fin (Nat.card (ConjClasses G))) {g : G} {h : H}
    (hgh : φ.classEquiv (ConjClasses.mk g) = ConjClasses.mk h) :
    g ∈ (irreducibleRepresentation ℂ i).scalarCenter ↔
      h ∈ (irreducibleRepresentation ℂ (φ.rowEquiv i)).scalarCenter := by
  rw [(irreducibleRepresentation ℂ i).mem_scalarCenter_iff_norm_char_eq_finrank
      (isOfFinOrder_of_finite g),
    (irreducibleRepresentation ℂ (φ.rowEquiv i)).mem_scalarCenter_iff_norm_char_eq_finrank
      (isOfFinOrder_of_finite h),
    character_irreducibleRepresentation, character_irreducibleRepresentation,
    Module.finrank_fin_fun, Module.finrank_fin_fun,
    ← characterTable_apply, ← characterTable_apply, ← hgh,
    φ.characterTable_apply_eq, φ.characterDegree_rowEquiv]

private lemma card_subgroup_eq_of_classPred_iff (φ : CharacterTableIso ℂ G H)
    (NG : Subgroup G) (NH : Subgroup H)
    (PG : ConjClasses G → Prop) (PH : ConjClasses H → Prop)
    (hG : ∀ g : G, g ∈ NG ↔ PG (ConjClasses.mk g))
    (hH : ∀ h : H, h ∈ NH ↔ PH (ConjClasses.mk h))
    (hiff : ∀ C : ConjClasses G, PG C ↔ PH (φ.classEquiv C)) :
    Nat.card NG = Nat.card NH := by
  classical
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  let _ : Fintype (ConjClasses H) := Fintype.ofFinite (ConjClasses H)
  rw [card_subgroup_eq_sum_conjClasses NG PG hG, card_subgroup_eq_sum_conjClasses NH PH hH]
  refine Finset.sum_bij (fun C _ ↦ φ.classEquiv C)
    (fun C hC ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff C).mp (Finset.mem_filter.mp hC).2⟩)
    (fun _ _ _ _ h ↦ φ.classEquiv.injective h)
    (fun D hD ↦ ⟨φ.classEquiv.symm D, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hiff (φ.classEquiv.symm D)).mpr (by simpa using (Finset.mem_filter.mp hD).2)⟩,
      φ.classEquiv.apply_symm_apply D⟩)
    (fun C _ ↦ (φ.card_carrier_classEquiv C).symm)

/-- Over `ℂ`, matched rows of a character-table isomorphism have equinumerous representation
kernels. -/
theorem card_ker_eq (φ : CharacterTableIso ℂ G H)
    (i : Fin (Nat.card (ConjClasses G))) :
    Nat.card (irreducibleRepresentation ℂ i).ker =
      Nat.card (irreducibleRepresentation ℂ (φ.rowEquiv i)).ker :=
  card_subgroup_eq_of_classPred_iff φ
    (irreducibleRepresentation ℂ i).ker
    (irreducibleRepresentation ℂ (φ.rowEquiv i)).ker
    (fun C ↦ characterTable ℂ G i C = (characterDegree ℂ i : ℂ))
    (fun D ↦ characterTable ℂ H (φ.rowEquiv i) D = (characterDegree ℂ (φ.rowEquiv i) : ℂ))
    (fun g ↦ by
      rw [Representation.mem_ker_iff_char_eq _ (isOfFinOrder_of_finite g),
        character_irreducibleRepresentation, irreducibleCharacter_one, characterTable_apply])
    (fun h ↦ by
      rw [Representation.mem_ker_iff_char_eq _ (isOfFinOrder_of_finite h),
        character_irreducibleRepresentation, irreducibleCharacter_one, characterTable_apply])
    (fun C ↦ by rw [φ.characterTable_apply_eq, φ.characterDegree_rowEquiv])

/-- Over `ℂ`, matched rows of a character-table isomorphism have equinumerous scalar-action
centers. -/
theorem card_scalarCenter_eq (φ : CharacterTableIso ℂ G H)
    (i : Fin (Nat.card (ConjClasses G))) :
    Nat.card (irreducibleRepresentation ℂ i).scalarCenter =
      Nat.card (irreducibleRepresentation ℂ (φ.rowEquiv i)).scalarCenter :=
  card_subgroup_eq_of_classPred_iff φ
    (irreducibleRepresentation ℂ i).scalarCenter
    (irreducibleRepresentation ℂ (φ.rowEquiv i)).scalarCenter
    (fun C ↦ ‖characterTable ℂ G i C‖ = (characterDegree ℂ i : ℝ))
    (fun D ↦ ‖characterTable ℂ H (φ.rowEquiv i) D‖ = (characterDegree ℂ (φ.rowEquiv i) : ℝ))
    (fun g ↦ by
      rw [(irreducibleRepresentation ℂ i).mem_scalarCenter_iff_norm_char_eq_finrank
        (isOfFinOrder_of_finite g), character_irreducibleRepresentation, Module.finrank_fin_fun,
        characterTable_apply])
    (fun h ↦ by
      rw [(irreducibleRepresentation ℂ (φ.rowEquiv i)).mem_scalarCenter_iff_norm_char_eq_finrank
        (isOfFinOrder_of_finite h), character_irreducibleRepresentation, Module.finrank_fin_fun,
        characterTable_apply])
    (fun C ↦ by rw [φ.characterTable_apply_eq, φ.characterDegree_rowEquiv])

/-- Over `ℂ`, `φ.rowEquiv` maps degree-one rows to degree-one rows. -/
@[grind =]
theorem rowEquiv_mem_linearDegreeRows_iff (φ : CharacterTableIso ℂ G H)
    (i : Fin (Nat.card (ConjClasses G))) :
    φ.rowEquiv i ∈ linearDegreeRows ℂ H ↔ i ∈ linearDegreeRows ℂ G := by
  rw [mem_linearDegreeRows_iff, mem_linearDegreeRows_iff, φ.characterDegree_rowEquiv]

/-- Over `ℂ`, character-table isomorphisms preserve membership in the derived subgroup along
matched conjugacy classes. -/
theorem mem_commutator_iff (φ : CharacterTableIso ℂ G H) {g : G} {h : H}
    (hgh : φ.classEquiv (ConjClasses.mk g) = ConjClasses.mk h) :
    g ∈ commutator G ↔ h ∈ commutator H := by
  rw [mem_commutator_iff_forall_characterTable_linearDegreeRows,
    mem_commutator_iff_forall_characterTable_linearDegreeRows]
  refine ⟨fun hg j hj ↦ ?_, fun hh i hi ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := φ.rowEquiv.surjective j
    rw [← hgh, φ.characterTable_apply_eq]
    exact hg i ((φ.rowEquiv_mem_linearDegreeRows_iff i).mp hj)
  · have hj : φ.rowEquiv i ∈ linearDegreeRows ℂ H :=
      (φ.rowEquiv_mem_linearDegreeRows_iff i).mpr hi
    rw [← φ.characterTable_apply_eq, hgh]
    exact hh (φ.rowEquiv i) hj

/-- Over `ℂ`, character-table isomorphisms preserve the order of the derived subgroup
`commutator G`. -/
theorem card_commutator_eq (φ : CharacterTableIso ℂ G H) :
    Nat.card (commutator G) = Nat.card (commutator H) :=
  card_subgroup_eq_of_classPred_iff φ (commutator G) (commutator H)
    (fun C ↦ ∀ i ∈ linearDegreeRows ℂ G, characterTable ℂ G i C = 1)
    (fun D ↦ ∀ j ∈ linearDegreeRows ℂ H, characterTable ℂ H j D = 1)
    (fun _ ↦ mem_commutator_iff_forall_characterTable_linearDegreeRows)
    (fun _ ↦ mem_commutator_iff_forall_characterTable_linearDegreeRows)
    (fun C ↦ ⟨fun hG j hj ↦ by
      obtain ⟨i, rfl⟩ := φ.rowEquiv.surjective j
      rw [φ.characterTable_apply_eq]
      exact hG i ((φ.rowEquiv_mem_linearDegreeRows_iff i).mp hj),
      fun hH i hi ↦ by
        rw [← φ.characterTable_apply_eq]
        exact hH (φ.rowEquiv i) ((φ.rowEquiv_mem_linearDegreeRows_iff i).mpr hi)⟩)

/-- Over `ℂ`, character-table isomorphisms preserve the order of the abelianization
`Abelianization G`. -/
theorem card_abelianization_eq (φ : CharacterTableIso ℂ G H) :
    Nat.card (Group.Abelianization G) = Nat.card (Group.Abelianization H) := by
  rw [← card_linearDegreeRows_eq_card_abelianization (k := ℂ) (G := G),
    ← card_linearDegreeRows_eq_card_abelianization (k := ℂ) (G := H)]
  refine Finset.card_bij (fun i _ ↦ φ.rowEquiv i)
    (fun i hi ↦ (φ.rowEquiv_mem_linearDegreeRows_iff i).mpr hi)
    (fun _ _ _ _ h ↦ φ.rowEquiv.injective h)
    (fun j hj ↦ ⟨φ.rowEquiv.symm j, ?_, φ.rowEquiv.apply_symm_apply j⟩)
  rwa [← φ.rowEquiv_mem_linearDegreeRows_iff, φ.rowEquiv.apply_symm_apply]

/-- Over `ℂ`, character-table isomorphisms preserve membership in the group center along matched
conjugacy classes. -/
theorem mem_center_iff (φ : CharacterTableIso ℂ G H) {g : G} {h : H}
    (hgh : φ.classEquiv (ConjClasses.mk g) = ConjClasses.mk h) :
    g ∈ Subgroup.center G ↔ h ∈ Subgroup.center H := by
  rw [mem_center_iff_forall_norm_characterTable_eq,
    mem_center_iff_forall_norm_characterTable_eq]
  refine ⟨fun hg j ↦ ?_, fun hh i ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := φ.rowEquiv.surjective j
    rw [← hgh, φ.characterTable_apply_eq, φ.characterDegree_rowEquiv]
    exact hg i
  · rw [← φ.characterTable_apply_eq, hgh, ← φ.characterDegree_rowEquiv]
    exact hh (φ.rowEquiv i)

/-- Over `ℂ`, character-table isomorphisms preserve the order of the group center
`Subgroup.center G`. -/
theorem card_center_eq (φ : CharacterTableIso ℂ G H) :
    Nat.card (Subgroup.center G) = Nat.card (Subgroup.center H) :=
  card_subgroup_eq_of_classPred_iff φ (Subgroup.center G) (Subgroup.center H)
    (fun C ↦ ∀ i : Fin (Nat.card (ConjClasses G)),
      ‖characterTable ℂ G i C‖ = (characterDegree ℂ i : ℝ))
    (fun D ↦ ∀ j : Fin (Nat.card (ConjClasses H)),
      ‖characterTable ℂ H j D‖ = (characterDegree ℂ j : ℝ))
    (fun _ ↦ mem_center_iff_forall_norm_characterTable_eq)
    (fun _ ↦ mem_center_iff_forall_norm_characterTable_eq)
    (fun C ↦ ⟨fun hG j ↦ by
      obtain ⟨i, rfl⟩ := φ.rowEquiv.surjective j
      rw [φ.characterTable_apply_eq, φ.characterDegree_rowEquiv]
      exact hG i,
      fun hH i ↦ by
        rw [← φ.characterTable_apply_eq, ← φ.characterDegree_rowEquiv]
        exact hH (φ.rowEquiv i)⟩)

/-- Over `ℂ`, `G` is abelian if and only if `H` is abelian whenever their character tables are
isomorphic. -/
theorem isMulCommutative_iff (φ : CharacterTableIso ℂ G H) :
    IsMulCommutative G ↔ IsMulCommutative H := by
  rw [isMulCommutative_iff_card_conjClasses_eq_card (k := ℂ),
    isMulCommutative_iff_card_conjClasses_eq_card (k := ℂ),
    φ.card_conjClasses_eq, φ.card_eq]

/-- Over `ℂ`, `G` is perfect (`commutator G = ⊤`) if and only if `H` is perfect whenever their
character tables are isomorphic. -/
theorem commutator_eq_top_iff (φ : CharacterTableIso ℂ G H) :
    commutator G = ⊤ ↔ commutator H = ⊤ := by
  rw [commutator_eq_top_iff_card_linearDegreeRows_eq_one (k := ℂ),
    commutator_eq_top_iff_card_linearDegreeRows_eq_one (k := ℂ),
    card_linearDegreeRows_eq_card_abelianization (k := ℂ) (G := G),
    card_linearDegreeRows_eq_card_abelianization (k := ℂ) (G := H), φ.card_abelianization_eq]

private lemma isSimpleGroup_imp (φ : CharacterTableIso ℂ G H) (hG : IsSimpleGroup G) :
    IsSimpleGroup H := by
  rw [isSimpleGroup_iff_characterTable] at hG ⊢
  rcases hG with ⟨hNontrivG, hallG⟩
  have hcardG : 1 < Nat.card G := by
    have _ := hNontrivG
    exact Finite.one_lt_card
  have hNontrivH : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (φ.card_eq ▸ hcardG)
  refine ⟨hNontrivH, fun j ⟨D₀, hD₀⟩ D hD1 ↦ ?_⟩
  obtain ⟨i, rfl⟩ := φ.rowEquiv.surjective j
  obtain ⟨C₀, rfl⟩ := φ.classEquiv.surjective D₀
  obtain ⟨C, rfl⟩ := φ.classEquiv.surjective D
  rw [φ.characterTable_apply_eq, φ.characterDegree_rowEquiv] at hD₀ ⊢
  have hC1 : C ≠ ConjClasses.mk 1 := fun hc ↦ hD1 (hc ▸ φ.classEquiv_mk_one)
  exact hallG i ⟨C₀, hD₀⟩ C hC1

/-- Over `ℂ`, `G` is a simple group if and only if `H` is a simple group whenever their character
tables are isomorphic. -/
theorem isSimpleGroup_iff (φ : CharacterTableIso ℂ G H) :
    IsSimpleGroup G ↔ IsSimpleGroup H :=
  ⟨φ.isSimpleGroup_imp, φ.symm.isSimpleGroup_imp⟩

end ComplexInvariants

end CharacterTableIso

/-! ### 4. The `DihedralGroup 4`--`QuaternionGroup 2` Brauer Pair -/

section BrauerPair

private lemma dihedralGroupFourCharacterTable_eq_quaternionGroupTwoCharacterTable
    (i j : Fin 5) :
    dihedralGroupFourCharacterTable
        (finCongr numClasses_dihedralClassData_four.symm i)
        (finCongr numClasses_dihedralClassData_four.symm j) =
      quaternionGroupTwoCharacterTable
        (finCongr numClasses_quaternionClassData_two.symm i)
        (finCongr numClasses_quaternionClassData_two.symm j) := by
  rw [dihedralGroupFourCharacterTable_apply, quaternionGroupTwoCharacterTable_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- **The `D₄`--`Q₈` Brauer pair**: `DihedralGroup 4` and `QuaternionGroup 2` admit an isomorphism
of complex character tables. -/
theorem nonempty_characterTableIso_dihedralGroupFour_quaternionGroupTwo :
    Nonempty (CharacterTableIso ℂ (DihedralGroup 4) (QuaternionGroup 2)) := by
  obtain ⟨σ₁, hσ₁⟩ := characterTable_unique_rows isCharacterTableSpec_dihedralGroupFour
  obtain ⟨σ₂, hσ₂⟩ := characterTable_unique_rows isCharacterTableSpec_quaternionGroupTwo
  let eD_row : Fin 5 ≃ Fin (Nat.card (ConjClasses (DihedralGroup 4))) :=
    (finCongr numClasses_dihedralClassData_four.symm).trans
      (finCongr (dihedralClassData 4).numClasses_eq_card_conjClasses)
  let eQ_row : Fin 5 ≃ Fin (Nat.card (ConjClasses (QuaternionGroup 2))) :=
    (finCongr numClasses_quaternionClassData_two.symm).trans
      (finCongr (quaternionClassData 2).numClasses_eq_card_conjClasses)
  let eD_col : Fin 5 ≃ ConjClasses (DihedralGroup 4) :=
    (finCongr numClasses_dihedralClassData_four.symm).trans
      (dihedralClassData 4).equivConjClasses
  let eQ_col : Fin 5 ≃ ConjClasses (QuaternionGroup 2) :=
    (finCongr numClasses_quaternionClassData_two.symm).trans
      (quaternionClassData 2).equivConjClasses
  refine ⟨{
    rowEquiv := σ₁.symm.trans (eD_row.symm.trans (eQ_row.trans σ₂))
    classEquiv := eD_col.symm.trans eQ_col
    characterTable_apply_eq := fun i C ↦ ?_ }⟩
  set r : Fin 5 := eD_row.symm (σ₁.symm i)
  set c : Fin 5 := eD_col.symm C
  have hi : i = σ₁ (eD_row r) := by simp [r]
  have hC : C = eD_col c := by simp [c]
  have h1 := congrFun (congrFun hσ₁ (eD_row r)) (eD_col c)
  have h2 := congrFun (congrFun hσ₂ (eQ_row r)) (eQ_col c)
  simp only [Matrix.submatrix_apply, id_eq, ClassData.complexTableOfInteger_apply] at h1 h2
  change characterTable ℂ (QuaternionGroup 2) (σ₂ (eQ_row r)) (eQ_col c) =
    characterTable ℂ (DihedralGroup 4) i C
  rw [hi, hC, ← h1, ← h2]
  simp only [eQ_row, eQ_col, eD_row, eD_col, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact_mod_cast (dihedralGroupFourCharacterTable_eq_quaternionGroupTwoCharacterTable r c).symm

/-- **Negative character-table isomorphism witness**: although `DihedralGroup 4` and the abelian
cyclic group `Multiplicative (ZMod 8)` both have order `8` (and `[Nontrivial]`), their complex
character tables are not isomorphic because `DihedralGroup 4` is non-abelian while
`Multiplicative (ZMod 8)` is abelian. -/
theorem isEmpty_characterTableIso_dihedralGroupFour_zmodEight :
    IsEmpty (CharacterTableIso ℂ (DihedralGroup 4) (Multiplicative (ZMod 8))) := by
  refine ⟨fun φ ↦ ?_⟩
  have hcomm : IsMulCommutative (DihedralGroup 4) :=
    φ.isMulCommutative_iff.mpr inferInstance
  exact (DihedralGroup.not_commutative (n := 4) (by omega) (by omega)) hcomm

private lemma orderOf_dihedralGroupFour_eq_four_iff (g : DihedralGroup 4) :
    orderOf g = 4 ↔ g = DihedralGroup.r 1 ∨ g = DihedralGroup.r 3 := by
  rcases g with i | i
  · rw [DihedralGroup.orderOf_r]
    fin_cases i <;> decide
  · rw [DihedralGroup.orderOf_sr]
    fin_cases i <;> decide

private lemma orderOf_dihedralGroupFour_eq_two_iff (g : DihedralGroup 4) :
    orderOf g = 2 ↔ g ≠ 1 ∧ g ≠ DihedralGroup.r 1 ∧ g ≠ DihedralGroup.r 3 := by
  rcases g with i | i
  · rw [DihedralGroup.orderOf_r]
    fin_cases i <;> decide
  · rw [DihedralGroup.orderOf_sr]
    fin_cases i <;> decide

private lemma orderOf_quaternionGroupTwo_eq_four_iff (h : QuaternionGroup 2) :
    orderOf h = 4 ↔ h ≠ 1 ∧ h ≠ QuaternionGroup.a 2 := by
  rcases h with i | i
  · rw [QuaternionGroup.orderOf_a]
    fin_cases i <;> decide
  · rw [QuaternionGroup.orderOf_xa]
    fin_cases i <;> decide

private lemma orderOf_quaternionGroupTwo_eq_two_iff (h : QuaternionGroup 2) :
    orderOf h = 2 ↔ h = QuaternionGroup.a 2 := by
  rcases h with i | i
  · rw [QuaternionGroup.orderOf_a]
    fin_cases i <;> decide
  · rw [QuaternionGroup.orderOf_xa]
    fin_cases i <;> decide

/-- `DihedralGroup 4` has exactly `2` elements of order `4` (namely `r 1` and `r 3`). -/
theorem card_orderOf_eq_four_dihedralGroupFour :
    Nat.card {g : DihedralGroup 4 // orderOf g = 4} = 2 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight orderOf_dihedralGroupFour_eq_four_iff),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

/-- `QuaternionGroup 2` has exactly `6` elements of order `4` (the six quaternion units). -/
theorem card_orderOf_eq_four_quaternionGroupTwo :
    Nat.card {h : QuaternionGroup 2 // orderOf h = 4} = 6 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight orderOf_quaternionGroupTwo_eq_four_iff),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

/-- `DihedralGroup 4` has exactly `5` elements of order `2` (`r 2` and the four reflections). -/
theorem card_orderOf_eq_two_dihedralGroupFour :
    Nat.card {g : DihedralGroup 4 // orderOf g = 2} = 5 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight orderOf_dihedralGroupFour_eq_two_iff),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

/-- `QuaternionGroup 2` has a unique element of order `2` (namely `a 2`). -/
theorem card_orderOf_eq_two_quaternionGroupTwo :
    Nat.card {h : QuaternionGroup 2 // orderOf h = 2} = 1 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight orderOf_quaternionGroupTwo_eq_two_iff),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

/-- `DihedralGroup 4` and `QuaternionGroup 2` are not isomorphic as groups. -/
theorem isEmpty_mulEquiv_dihedralGroupFour_quaternionGroupTwo :
    IsEmpty (DihedralGroup 4 ≃* QuaternionGroup 2) := by
  refine ⟨fun e ↦ ?_⟩
  have hcard : Nat.card {g : DihedralGroup 4 // orderOf g = 4} =
      Nat.card {h : QuaternionGroup 2 // orderOf h = 4} :=
    Nat.card_congr (e.toEquiv.subtypeEquiv fun g ↦ by
      change orderOf g = 4 ↔ orderOf (e g) = 4
      rw [MulEquiv.orderOf_eq e g])
  rw [card_orderOf_eq_four_dihedralGroupFour, card_orderOf_eq_four_quaternionGroupTwo] at hcard
  omega

private lemma card_carrier_mk_sr_zero_dihedralGroupFour :
    Nat.card (ConjClasses.mk (DihedralGroup.sr 0 : DihedralGroup 4)).carrier = 2 := by
  rw [ConjClasses.card_carrier_mk_eq_card_filter]
  decide

private lemma orderOf_eq_four_of_card_carrier_eq_two_quaternionGroupTwo
    {h : QuaternionGroup 2} (hc : Nat.card (ConjClasses.mk h).carrier = 2) :
    orderOf h = 4 := by
  rw [orderOf_quaternionGroupTwo_eq_four_iff]
  rw [ConjClasses.card_carrier_mk_eq_card_filter] at hc
  rcases h with i | i <;> fin_cases i <;> revert hc <;> decide

/-- **Non-invariance of element orders across complex character-table isomorphisms**: for *every*
character-table isomorphism `φ : CharacterTableIso ℂ (DihedralGroup 4) (QuaternionGroup 2)`, there
exists an element `g : DihedralGroup 4` (for instance `DihedralGroup.sr 0`) whose order differs
from `orderOf h` for every `h : QuaternionGroup 2` in the matched conjugacy class
`φ.classEquiv (ConjClasses.mk g)`. -/
theorem exists_orderOf_ne_of_characterTableIso_dihedralGroupFour_quaternionGroupTwo
    (φ : CharacterTableIso ℂ (DihedralGroup 4) (QuaternionGroup 2)) :
    ∃ g : DihedralGroup 4, ∀ h : QuaternionGroup 2,
      φ.classEquiv (ConjClasses.mk g) = ConjClasses.mk h → orderOf g ≠ orderOf h := by
  refine ⟨DihedralGroup.sr 0, fun h hgh ↦ ?_⟩
  have hcard : Nat.card (ConjClasses.mk h).carrier = 2 := by
    rw [← hgh, φ.card_carrier_classEquiv, card_carrier_mk_sr_zero_dihedralGroupFour]
  rw [DihedralGroup.orderOf_sr, orderOf_eq_four_of_card_carrier_eq_two_quaternionGroupTwo hcard]
  decide

end BrauerPair

end TauCeti
