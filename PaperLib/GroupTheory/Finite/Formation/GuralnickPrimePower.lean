module

public import PaperLib.GroupTheory.Formation.SecondMaximal

import PaperLib.Meta.Megatheorem
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo

/-!
# Guralnick's Two-Prime-Power-Index Simple Group Theorem and Sharpness Witnesses

This module states Guralnick's 1983 classification of finite simple groups admitting maximal
subgroups of two distinct prime-power indices as a canonical `PaperLib` megatheorem, derives
its unconditional `@[megatheorem_corollary]` consequences for `Group.GuralnickTwoPrimePowerIndex`
and minimal normal subgroups of finite groups, and establishes standard Lean axioms positive and
hypothesis-sharpness witnesses on $\mathrm{PSL}(2, 7)$, $\mathrm{Sym}(3)$, and $A_5$.

## Main declarations

All public declarations below live in `namespace PaperLib`:

- **Canonical Guralnick megatheorem**:
  `Group.isMulCommutative_or_nonempty_mulEquiv_psl2_seven_of_two_prime_pow_index`.
- **Unconditional interfaces and minimal-normal bridges**:
  `Group.guralnickTwoPrimePowerIndex`,
  `Group.isMulCommutative_or_nonempty_mulEquiv_psl2_seven_of_ne_top_two_prime_pow_index`,
  `Subgroup.isMulCommutative_or_exists_finPi_psl2_seven_of_isMinimalNormal_of_two_prime_pow`,
  `Subgroup.isMulCommutative_or_exists_finPi_psl2_seven_of_isCoatom_two_prime_pow`.
- **Non-abelian positive witness and sharpness counterexamples (under standard Lean axioms)**:
  `Matrix.ProjectiveSpecialLinearGroup.natCard_fin_two_zmod_seven`,
  `Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_fin_two_zmod_seven`,
  `Matrix.ProjectiveSpecialLinearGroup.not_isMulCommutative_fin_two_zmod_seven`,
  `Matrix.ProjectiveSpecialLinearGroup.exists_isCoatom_index_eight_and_seven_fin_two_zmod_seven`,
  `Equiv.Perm.exists_two_prime_pow_coatoms_and_not_comm_not_psl2_seven_fin_three`,
  `alternatingGroup.exists_distinct_coatoms_prime_pow_five_and_not_comm_not_psl2_seven_fin_five`.
-/

public section

namespace PaperLib

universe u

/-! ### 1. Canonical Guralnick Megatheorem -/

section GuralnickMegatheorem

/-- **Guralnick's Two-Prime-Power-Index Simple Group Classification**: if a finite simple
group $A$ possesses maximal subgroups $B_1, B_2 \lessdot A$ of prime-power indices
$[A : B_1] = q_1^{a_1}$ and $[A : B_2] = q_2^{a_2}$ for distinct primes $q_1 \ne q_2$
($a_1, a_2 \ge 1$), then $A$ is either abelian or isomorphic to $\mathrm{PSL}(2, 7)$.

Reference: R. M. Guralnick, *Subgroups of prime power index in a simple group*, J. Algebra
**81** (1983), 304–311, Corollary 2. -/
megatheorem Group.isMulCommutative_or_nonempty_mulEquiv_psl2_seven_of_two_prime_pow_index
    {A : Type u} [Group A] [Finite A] [IsSimpleGroup A]
    {q₁ q₂ a₁ a₂ : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂)
    (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hB₁ : ∃ B₁ : Subgroup A, IsCoatom B₁ ∧ B₁.index = q₁ ^ a₁)
    (hB₂ : ∃ B₂ : Subgroup A, IsCoatom B₂ ∧ B₂.index = q₂ ^ a₂) :
    IsMulCommutative A ∨
      Nonempty (A ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7))

end GuralnickMegatheorem

/-! ### 2. Unconditional Interfaces and Minimal-Normal Bridges -/

section UnconditionalCorollaries

/-- Every group $A$ unconditionally satisfies `Group.GuralnickTwoPrimePowerIndex`. -/
@[megatheorem_corollary]
theorem Group.guralnickTwoPrimePowerIndex (A : Type u) [Group A] :
    Group.GuralnickTwoPrimePowerIndex A := by
  rw [Group.guralnickTwoPrimePowerIndex_iff]
  intro hFin hSimp q₁ q₂ a₁ a₂ hq₁ hq₂ hne ha₁ ha₂ hB₁ hB₂
  exact Group.isMulCommutative_or_nonempty_mulEquiv_psl2_seven_of_two_prime_pow_index
    hq₁ hq₂ hne ha₁ ha₂ hB₁ hB₂

/-- If a finite simple group $A$ possesses proper subgroups $H_1, H_2 \ne \top$ of prime-power
indices $[A : H_1] = q_1^{a_1}$ and $[A : H_2] = q_2^{a_2}$ for distinct primes $q_1 \ne q_2$,
then $A$ is either abelian or isomorphic to $\mathrm{PSL}(2, 7)$. -/
@[megatheorem_corollary]
theorem Group.isMulCommutative_or_nonempty_mulEquiv_psl2_seven_of_ne_top_two_prime_pow_index
    {A : Type u} [Group A] [Finite A] [IsSimpleGroup A]
    {H₁ H₂ : Subgroup A} (hH₁ : H₁ ≠ ⊤) (hH₂ : H₂ ≠ ⊤)
    {q₁ q₂ a₁ a₂ : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂)
    (hidx₁ : H₁.index = q₁ ^ a₁) (hidx₂ : H₂.index = q₂ ^ a₂) :
    IsMulCommutative A ∨
      Nonempty (A ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) := by
  obtain ⟨B₁, b₁, hB₁, _, hb₁, _, hB₁_idx⟩ :=
    Subgroup.exists_isCoatom_le_and_index_eq_prime_pow_of_index_eq_prime_pow hH₁ hq₁ hidx₁
  obtain ⟨B₂, b₂, hB₂, _, hb₂, _, hB₂_idx⟩ :=
    Subgroup.exists_isCoatom_le_and_index_eq_prime_pow_of_index_eq_prime_pow hH₂ hq₂ hidx₂
  exact Group.isMulCommutative_or_nonempty_mulEquiv_psl2_seven_of_two_prime_pow_index
    hq₁ hq₂ hne hb₁ hb₂ ⟨B₁, hB₁, hB₁_idx⟩ ⟨B₂, hB₂, hB₂_idx⟩

namespace Subgroup

open _root_.Subgroup

/-- If a minimal normal subgroup $L$ of a finite group $G$ admits two proper subgroups
$H_1, H_2 < L$ whose relative indices $[L : H_1] = q_1^{a_1}$ and $[L : H_2] = q_2^{a_2}$ are
powers of distinct primes $q_1 \ne q_2$, then either $L$ is commutative or
$L \simeq \mathrm{PSL}(2, 7)^n$ for some $n > 0$. -/
@[megatheorem_corollary]
theorem isMulCommutative_or_exists_finPi_psl2_seven_of_isMinimalNormal_of_two_prime_pow
    {G : Type u} [Group G] [Finite G] {L H₁ H₂ : Subgroup G}
    (hL : PaperLib.Subgroup.IsMinimalNormal L) (hH₁ : H₁ < L) (hH₂ : H₂ < L)
    {q₁ q₂ a₁ a₂ : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂)
    (hidx₁ : H₁.relIndex L = q₁ ^ a₁) (hidx₂ : H₂.relIndex L = q₂ ^ a₂) :
    IsMulCommutative L ∨
      ∃ n : ℕ, 0 < n ∧
        Nonempty (L ≃* (Fin n → Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7))) :=
  isMulCommutative_or_exists_finPi_psl2_seven_of_isMinimalNormal
    hL hH₁ hH₂ hq₁ hq₂ hne hidx₁ hidx₂ fun A _ ↦ Group.guralnickTwoPrimePowerIndex A

/-- If $L$ is a minimal normal subgroup of a finite group $G$ and $M_1, M_2 \lessdot G$ are
maximal subgroups not containing $L$ of prime-power indices $[G : M_1] = q_1^{a_1}$ and
$[G : M_2] = q_2^{a_2}$ for distinct primes $q_1 \ne q_2$, then either $L$ is commutative or
$L \simeq \mathrm{PSL}(2, 7)^n$ for some $n > 0$. -/
@[megatheorem_corollary]
theorem isMulCommutative_or_exists_finPi_psl2_seven_of_isCoatom_two_prime_pow
    {G : Type u} [Group G] [Finite G] {L M₁ M₂ : Subgroup G}
    (hL : PaperLib.Subgroup.IsMinimalNormal L) (hM₁ : IsCoatom M₁) (hM₂ : IsCoatom M₂)
    (hLM₁ : ¬ L ≤ M₁) (hLM₂ : ¬ L ≤ M₂)
    {q₁ q₂ a₁ a₂ : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂)
    (hidx₁ : M₁.index = q₁ ^ a₁) (hidx₂ : M₂.index = q₂ ^ a₂) :
    IsMulCommutative L ∨
      ∃ n : ℕ, 0 < n ∧
        Nonempty (L ≃* (Fin n → Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7))) := by
  have hLn : L.Normal := hL.normal
  have hlt₁ : L ⊓ M₁ < L := inf_lt_left.mpr hLM₁
  have hlt₂ : L ⊓ M₂ < L := inf_lt_left.mpr hLM₂
  have hrel₁ : (L ⊓ M₁).relIndex L = q₁ ^ a₁ := by
    rw [inf_relIndex_left, relIndex_eq_index_of_isCoatom_of_not_le hM₁ hLM₁, hidx₁]
  have hrel₂ : (L ⊓ M₂).relIndex L = q₂ ^ a₂ := by
    rw [inf_relIndex_left, relIndex_eq_index_of_isCoatom_of_not_le hM₂ hLM₂, hidx₂]
  exact isMulCommutative_or_exists_finPi_psl2_seven_of_isMinimalNormal_of_two_prime_pow
    hL hlt₁ hlt₂ hq₁ hq₂ hne hrel₁ hrel₂

end Subgroup

end UnconditionalCorollaries

/-! ### 3. Base Case (under standard Lean axioms) ($\mathrm{PSL}(2, 7)$) and Sharpness
  Counterexamples -/

section StandardLeanAxiomsWitnesses

private lemma isCoatom_of_prime_index {G : Type*} [Group G] [Finite G] {M : Subgroup G}
    (hp : M.index.Prime) : IsCoatom M := by
  refine ⟨fun htop ↦ hp.ne_one (htop ▸ Subgroup.index_top), fun K hMK ↦ ?_⟩
  rcases hp.eq_one_or_self_of_dvd K.index (Subgroup.index_dvd_of_le hMK.le) with h1 | heq
  · exact Subgroup.index_eq_one.mp h1
  · exfalso
    have hK := Subgroup.card_mul_index K
    have hM := Subgroup.card_mul_index M
    have hlt : Nat.card M < Nat.card K := Subgroup.card_lt_of_lt hMK
    have hpos : 0 < M.index := hp.pos
    rw [heq] at hK
    have hcard_eq : Nat.card K = Nat.card M := Nat.eq_of_mul_eq_mul_right hpos (hK.trans hM.symm)
    omega

/-- Standard Lean axioms cardinality computation: $|\mathrm{PSL}(2, 7)| = 168$. -/
theorem Matrix.ProjectiveSpecialLinearGroup.natCard_fin_two_zmod_seven :
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) = 168 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hSL : Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)) = 336 := by
    rw [Matrix.card_SL_field, ZMod.card 7, Fin.prod_univ_two]
    decide
  have hne : (-1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)) ≠ 1 := by
    intro h
    have h00 := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7) ↦
      (g : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0) h
    revert h00
    decide
  have hZ : Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 7))) = 2 :=
    Matrix.SpecialLinearGroup.card_center_eq_two hne
  have hmul : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) *
      Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 7))) =
      Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)) :=
    (Subgroup.card_eq_card_quotient_mul_card_subgroup
      (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)))).symm
  rw [hZ, hSL] at hmul
  omega

/-- Standard Lean axioms simplicity of $\mathrm{PSL}(2, 7)$. -/
theorem Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_fin_two_zmod_seven :
    IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by rw [Nat.card_zmod]; decide)

section PSL2SevenCoatoms

private def sl2SevenI : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7) :=
  ⟨Matrix.of ![![0, (-1 : ZMod 7)], ![1, 0]], by decide⟩

private def sl2SevenJ : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7) :=
  ⟨Matrix.of ![![2, (3 : ZMod 7)], ![3, -2]], by decide⟩

private def sl2SevenT : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7) :=
  ⟨Matrix.of ![![0, (2 : ZMod 7)], ![3, 1]], by decide⟩

private def psl2SevenA : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7) :=
  QuotientGroup.mk sl2SevenI

private def psl2SevenB : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7) :=
  QuotientGroup.mk sl2SevenJ

private def psl2SevenT : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7) :=
  QuotientGroup.mk sl2SevenT

private lemma psl2Seven_mk_neg_one :
    (QuotientGroup.mk (-1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)) :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) = 1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact (QuotientGroup.eq_one_iff _).mpr
    (Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mpr (Or.inr rfl))

private lemma psl2SevenA_mul_self : psl2SevenA * psl2SevenA = 1 := by
  have h : sl2SevenI * sl2SevenI = -1 := Subtype.ext (by decide)
  rw [psl2SevenA, ← QuotientGroup.mk_mul, h, psl2Seven_mk_neg_one]

private lemma psl2SevenB_mul_self : psl2SevenB * psl2SevenB = 1 := by
  have h : sl2SevenJ * sl2SevenJ = -1 := Subtype.ext (by decide)
  rw [psl2SevenB, ← QuotientGroup.mk_mul, h, psl2Seven_mk_neg_one]

private lemma psl2SevenA_comm_B : psl2SevenA * psl2SevenB = psl2SevenB * psl2SevenA := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [psl2SevenA, psl2SevenB, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff]
  exact Or.inr (Subtype.ext (by decide))

private lemma psl2SevenAB_mul_self :
    (psl2SevenA * psl2SevenB) * (psl2SevenA * psl2SevenB) = 1 := by
  calc
    (psl2SevenA * psl2SevenB) * (psl2SevenA * psl2SevenB)
      = psl2SevenA * (psl2SevenB * psl2SevenA) * psl2SevenB := by group
    _ = psl2SevenA * (psl2SevenA * psl2SevenB) * psl2SevenB := by rw [psl2SevenA_comm_B]
    _ = (psl2SevenA * psl2SevenA) * (psl2SevenB * psl2SevenB) := by group
    _ = 1 := by rw [psl2SevenA_mul_self, psl2SevenB_mul_self, mul_one]

private lemma psl2Seven_mk_ne_one_of_entry_ne_zero
    (M : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7))
    (h01 : (M : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 1 ≠ 0) :
    (QuotientGroup.mk M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) ≠ 1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro h
  rw [← QuotientGroup.mk_one, Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff] at h
  rcases h with h | h
  · exact h01 (by simpa using (congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7) ↦
      (g : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 1) h).symm)
  · have hent := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7) ↦
      (g : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 1) h
    simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.neg_apply] at hent
    exact h01 (by simpa using hent.symm)

private lemma psl2SevenA_ne_one : psl2SevenA ≠ 1 :=
  psl2Seven_mk_ne_one_of_entry_ne_zero sl2SevenI (by decide)

private lemma psl2SevenB_ne_one : psl2SevenB ≠ 1 :=
  psl2Seven_mk_ne_one_of_entry_ne_zero sl2SevenJ (by decide)

private lemma psl2SevenAB_ne_one : psl2SevenA * psl2SevenB ≠ 1 := by
  rw [psl2SevenA, psl2SevenB, ← QuotientGroup.mk_mul]
  exact psl2Seven_mk_ne_one_of_entry_ne_zero (sl2SevenI * sl2SevenJ) (by decide)

private def psl2SevenKleinCarrier :
    Set (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) :=
  {1, psl2SevenA, psl2SevenB, psl2SevenA * psl2SevenB}

private def psl2SevenKlein :
    Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) where
  carrier := psl2SevenKleinCarrier
  one_mem' := by simp [psl2SevenKleinCarrier]
  inv_mem' := by
    rintro x (rfl | rfl | rfl | rfl)
    · simp [psl2SevenKleinCarrier]
    · have hinv : psl2SevenA⁻¹ = psl2SevenA := inv_eq_of_mul_eq_one_right psl2SevenA_mul_self
      simp [psl2SevenKleinCarrier, hinv]
    · have hinv : psl2SevenB⁻¹ = psl2SevenB := inv_eq_of_mul_eq_one_right psl2SevenB_mul_self
      simp [psl2SevenKleinCarrier, hinv]
    · have hinv : (psl2SevenA * psl2SevenB)⁻¹ = psl2SevenA * psl2SevenB :=
        inv_eq_of_mul_eq_one_right psl2SevenAB_mul_self
      simp [psl2SevenKleinCarrier, hinv]
  mul_mem' := by
    have ha2 := psl2SevenA_mul_self
    have hb2 := psl2SevenB_mul_self
    have hab := psl2SevenA_comm_B
    have hab2 := psl2SevenAB_mul_self
    rintro x y (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl)
    · simp [psl2SevenKleinCarrier]
    · simp [psl2SevenKleinCarrier]
    · simp [psl2SevenKleinCarrier]
    · simp [psl2SevenKleinCarrier]
    · simp [psl2SevenKleinCarrier]
    · simp [psl2SevenKleinCarrier, ha2]
    · simp [psl2SevenKleinCarrier]
    · have h : psl2SevenA * (psl2SevenA * psl2SevenB) = psl2SevenB := by
        rw [← mul_assoc, ha2, one_mul]
      simp [psl2SevenKleinCarrier, h]
    · simp [psl2SevenKleinCarrier]
    · simp [psl2SevenKleinCarrier, ← hab]
    · simp [psl2SevenKleinCarrier, hb2]
    · have h : psl2SevenB * (psl2SevenA * psl2SevenB) = psl2SevenA := by
        rw [← mul_assoc, ← hab, mul_assoc, hb2, mul_one]
      simp [psl2SevenKleinCarrier, h]
    · simp [psl2SevenKleinCarrier]
    · have h : psl2SevenA * psl2SevenB * psl2SevenA = psl2SevenB := by
        rw [mul_assoc, ← hab, ← mul_assoc, ha2, one_mul]
      simp [psl2SevenKleinCarrier, h]
    · have h : psl2SevenA * psl2SevenB * psl2SevenB = psl2SevenA := by
        rw [mul_assoc, hb2, mul_one]
      simp [psl2SevenKleinCarrier, h]
    · simp [psl2SevenKleinCarrier, hab2]

private lemma natCard_psl2SevenKlein : Nat.card psl2SevenKlein = 4 := by
  have h1a : (1 : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) ≠ psl2SevenA :=
    psl2SevenA_ne_one.symm
  have h1b : (1 : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) ≠ psl2SevenB :=
    psl2SevenB_ne_one.symm
  have h1ab :
      (1 : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) ≠ psl2SevenA * psl2SevenB :=
    psl2SevenAB_ne_one.symm
  have hab : psl2SevenA ≠ psl2SevenB := fun h ↦
    psl2SevenAB_ne_one (h ▸ psl2SevenB_mul_self)
  have ha_ab : psl2SevenA ≠ psl2SevenA * psl2SevenB := fun h ↦
    psl2SevenB_ne_one (mul_left_cancel (h.symm.trans (mul_one psl2SevenA).symm))
  have hb_ab : psl2SevenB ≠ psl2SevenA * psl2SevenB := fun h ↦
    psl2SevenA_ne_one (mul_right_cancel (h.symm.trans (one_mul psl2SevenB).symm))
  change Nat.card (psl2SevenKleinCarrier : Set _) = 4
  rw [Nat.card_coe_set_eq, psl2SevenKleinCarrier,
    Set.ncard_insert_of_notMem (by simp [h1a, h1b, h1ab]),
    Set.ncard_insert_of_notMem (by simp [hab, ha_ab]),
    Set.ncard_insert_of_notMem (by simp [hb_ab]),
    Set.ncard_singleton]

private lemma psl2SevenT_conj_A :
    psl2SevenT * psl2SevenA * psl2SevenT⁻¹ = psl2SevenB := by
  have h : sl2SevenT * sl2SevenI * sl2SevenT⁻¹ = sl2SevenJ := Subtype.ext (by decide)
  rw [psl2SevenT, psl2SevenA, psl2SevenB, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul, h]

private lemma psl2SevenT_conj_B :
    psl2SevenT * psl2SevenB * psl2SevenT⁻¹ = psl2SevenA * psl2SevenB := by
  have h : sl2SevenT * sl2SevenJ * sl2SevenT⁻¹ = sl2SevenI * sl2SevenJ := Subtype.ext (by decide)
  rw [psl2SevenT, psl2SevenA, psl2SevenB, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, h]

private lemma psl2SevenT_pow_three : psl2SevenT ^ 3 = 1 := by
  have h : sl2SevenT ^ 3 = -1 := Subtype.ext (by decide)
  rw [psl2SevenT, ← QuotientGroup.mk_pow, h, psl2Seven_mk_neg_one]

private lemma psl2SevenT_conj_mem {x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)}
    (hx : x ∈ psl2SevenKlein) : psl2SevenT * x * psl2SevenT⁻¹ ∈ psl2SevenKlein := by
  change x ∈ psl2SevenKleinCarrier at hx
  change psl2SevenT * x * psl2SevenT⁻¹ ∈ psl2SevenKleinCarrier
  rcases hx with rfl | rfl | rfl | rfl
  · simp [psl2SevenKleinCarrier]
  · rw [psl2SevenT_conj_A]
    simp [psl2SevenKleinCarrier]
  · rw [psl2SevenT_conj_B]
    simp [psl2SevenKleinCarrier]
  · have hconj : psl2SevenT * (psl2SevenA * psl2SevenB) * psl2SevenT⁻¹ = psl2SevenA := by
      calc
        psl2SevenT * (psl2SevenA * psl2SevenB) * psl2SevenT⁻¹
          = (psl2SevenT * psl2SevenA * psl2SevenT⁻¹) *
              (psl2SevenT * psl2SevenB * psl2SevenT⁻¹) := by group
        _ = psl2SevenB * (psl2SevenA * psl2SevenB) := by rw [psl2SevenT_conj_A, psl2SevenT_conj_B]
        _ = psl2SevenA := by rw [← mul_assoc, ← psl2SevenA_comm_B, mul_assoc,
            psl2SevenB_mul_self, mul_one]
    rw [hconj]
    simp [psl2SevenKleinCarrier]

private lemma psl2SevenT_mem_normalizer :
    psl2SevenT ∈
      Subgroup.normalizer
        (psl2SevenKlein : Set (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7))) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨psl2SevenT_conj_mem, fun hx ↦ ?_⟩
  have hx1 := psl2SevenT_conj_mem hx
  have hx2 := psl2SevenT_conj_mem hx1
  have h3 : psl2SevenT * (psl2SevenT * (psl2SevenT * x * psl2SevenT⁻¹) * psl2SevenT⁻¹) *
      psl2SevenT⁻¹ = (psl2SevenT ^ 3) * x * (psl2SevenT ^ 3)⁻¹ := by
    simp only [pow_three, mul_inv_rev, mul_assoc]
  rw [h3, psl2SevenT_pow_three, one_mul, inv_one, mul_one] at hx2
  exact hx2

private lemma eight_dvd_natCard_normalizer_psl2SevenKlein :
    8 ∣ Nat.card
      (Subgroup.normalizer
        (psl2SevenKlein : Set (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hVp : IsPGroup 2 psl2SevenKlein :=
    IsPGroup.of_card (show Nat.card psl2SevenKlein = 2 ^ 2 by rw [natCard_psl2SevenKlein]; rfl)
  obtain ⟨P₂, hVP₂⟩ := hVp.exists_le_sylow
  have hP₂_card : Nat.card P₂ = 8 := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P₂.isPGroup
    have h8 : 2 ^ 3 ∣ Nat.card P₂ := P₂.pow_dvd_card_of_pow_dvd_card
      (by rw [Matrix.ProjectiveSpecialLinearGroup.natCard_fin_two_zmod_seven]; decide)
    have hdvd168 : Nat.card P₂ ∣ 168 := by
      rw [← Matrix.ProjectiveSpecialLinearGroup.natCard_fin_two_zmod_seven]
      exact P₂.1.card_subgroup_dvd_card
    rw [hk] at h8 hdvd168 ⊢
    have hk3 : 3 ≤ k := (Nat.pow_dvd_pow_iff_le_right (by decide)).mp h8
    have hkn4 : ¬ 4 ≤ k := fun h4 ↦ by
      have h16 : 2 ^ 4 ∣ 168 := (Nat.pow_dvd_pow 2 h4).trans hdvd168
      revert h16; decide
    have hk_eq : k = 3 := by omega
    rw [hk_eq]
    rfl
  let K : Subgroup P₂.toSubgroup := psl2SevenKlein.subgroupOf P₂.toSubgroup
  have hK_card : Nat.card K = 4 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hVP₂).toEquiv, natCard_psl2SevenKlein]
  have hK_idx : K.index = 2 := by
    have hmul := Subgroup.card_mul_index K
    change Nat.card K * K.index = Nat.card P₂ at hmul
    rw [hK_card, hP₂_card] at hmul
    omega
  have hK_norm : K.Normal := Subgroup.normal_of_index_eq_two hK_idx
  have hP₂_le : P₂.toSubgroup ≤ Subgroup.normalizer (psl2SevenKlein : Set _) := by
    intro p hp
    rw [Subgroup.mem_normalizer_iff]
    intro x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · exact hK_norm.conj_mem ⟨x, hVP₂ hx⟩ hx ⟨p, hp⟩
    · have hc : p⁻¹ * (p * x * p⁻¹) * (p⁻¹)⁻¹ ∈ psl2SevenKlein :=
        hK_norm.conj_mem ⟨p * x * p⁻¹, hVP₂ hx⟩ hx ⟨p, hp⟩⁻¹
      have heq : p⁻¹ * (p * x * p⁻¹) * (p⁻¹)⁻¹ = x := by group
      rwa [heq] at hc
  rw [← hP₂_card]
  exact Subgroup.card_dvd_of_le hP₂_le

private lemma three_dvd_natCard_normalizer_psl2SevenKlein :
    3 ∣ Nat.card
      (Subgroup.normalizer
        (psl2SevenKlein : Set (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)))) := by
  let tN : Subgroup.normalizer
      (psl2SevenKlein : Set (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7))) :=
    ⟨psl2SevenT, psl2SevenT_mem_normalizer⟩
  have htN3 : tN ^ 3 = 1 := Subtype.ext psl2SevenT_pow_three
  have htN_ne : tN ≠ 1 := by
    intro h1
    have ht1 : psl2SevenT = 1 := congrArg Subtype.val h1
    have hconj := psl2SevenT_conj_A
    rw [ht1, one_mul, inv_one, mul_one] at hconj
    exact psl2SevenAB_ne_one (hconj ▸ psl2SevenB_mul_self)
  have hdvd3 : orderOf tN ∣ 3 := orderOf_dvd_of_pow_eq_one htN3
  have hord : orderOf tN = 3 :=
    (Nat.Prime.eq_one_or_self_of_dvd (by decide) _ hdvd3).resolve_left
      (fun h ↦ htN_ne (orderOf_eq_one_iff.mp h))
  rw [← hord]
  exact orderOf_dvd_natCard tN

end PSL2SevenCoatoms

/-- Standard Lean axioms non-commutativity of $\mathrm{PSL}(2, 7)$. -/
theorem Matrix.ProjectiveSpecialLinearGroup.not_isMulCommutative_fin_two_zmod_seven :
    ¬ IsMulCommutative (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) := by
  intro hcomm
  have hc : psl2SevenT * psl2SevenA = psl2SevenA * psl2SevenT := hcomm.is_comm.comm _ _
  have hconj := psl2SevenT_conj_A
  rw [hc, mul_inv_cancel_right] at hconj
  exact psl2SevenAB_ne_one (hconj ▸ psl2SevenB_mul_self)

/-- **Non-abelian positive witness on $\mathrm{PSL}(2, 7)$ (under standard Lean axioms)**: the
  finite non-abelian
simple group $\mathrm{PSL}(2, 7)$ possesses maximal subgroups $B_1, B_2$ of prime-power indices
$[A : B_1] = 2^3 = 8$ and $[A : B_2] = 7^1 = 7$. -/
theorem
    Matrix.ProjectiveSpecialLinearGroup.exists_isCoatom_index_eight_and_seven_fin_two_zmod_seven :
    ∃ B₁ B₂ : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)),
      IsCoatom B₁ ∧ B₁.index = 2 ^ 3 ∧ IsCoatom B₂ ∧ B₂.index = 7 ^ 1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let G := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)
  let P := Projectivization (ZMod 7) (Fin 2 → ZMod 7)
  have hcardP : Nat.card P = 8 := by
    have hfinrank : Module.finrank (ZMod 7) (Fin 2 → ZMod 7) = 2 := by simp
    rw [Projectivization.card_of_finrank_two (ZMod 7) (Fin 2 → ZMod 7) hfinrank, Nat.card_zmod]
  have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hv : (![1, 0] : Fin 2 → ZMod 7) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  let p₀ : P := Projectivization.mk (ZMod 7) ![1, 0] hv
  let B₁ : Subgroup G := MulAction.stabilizer G p₀
  have hB₁_coat : IsCoatom B₁ :=
    MulAction.IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G p₀
  have hB₁_idx : B₁.index = 2 ^ 3 := by
    rw [MulAction.index_stabilizer_of_transitive, hcardP]
    rfl
  let B₂ : Subgroup G := Subgroup.normalizer (psl2SevenKlein : Set G)
  have h24 : 24 ∣ Nat.card B₂ :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 8 3)
      eight_dvd_natCard_normalizer_psl2SevenKlein
      three_dvd_natCard_normalizer_psl2SevenKlein
  have hB₂_ne_top : B₂ ≠ ⊤ := by
    intro htop
    have hsimp := Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_fin_two_zmod_seven
    have hVnorm : psl2SevenKlein.Normal := Subgroup.normalizer_eq_top_iff.mp htop
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal psl2SevenKlein with hbot | hVtop
    · have hc := natCard_psl2SevenKlein
      rw [hbot, Subgroup.card_bot] at hc
      omega
    · have hc := natCard_psl2SevenKlein
      rw [hVtop, Subgroup.card_top,
        Matrix.ProjectiveSpecialLinearGroup.natCard_fin_two_zmod_seven] at hc
      omega
  have hB₂_idx : B₂.index = 7 ^ 1 := by
    have hmul := Subgroup.card_mul_index B₂
    rw [Matrix.ProjectiveSpecialLinearGroup.natCard_fin_two_zmod_seven] at hmul
    rcases h24 with ⟨m, hm⟩
    rw [hm, mul_assoc] at hmul
    have hmB : m * B₂.index = 7 := by omega
    have hgt : 1 < B₂.index := Subgroup.one_lt_index_of_ne_top hB₂_ne_top
    have hdvd7 : B₂.index ∣ 7 := ⟨m, by rw [mul_comm]; exact hmB.symm⟩
    exact (Nat.Prime.eq_one_or_self_of_dvd (by decide) _ hdvd7).resolve_left (by omega)
  have hB₂_coat : IsCoatom B₂ := isCoatom_of_prime_index (by rw [hB₂_idx]; decide)
  exact ⟨B₁, B₂, hB₁_coat, hB₁_idx, hB₂_coat, hB₂_idx⟩

/-- **Sharpness counterexample (under standard Lean axioms) dropping `[IsSimpleGroup A]`**: the
  symmetric group
$\mathrm{Sym}(3)$ is finite and non-simple, possesses maximal subgroups of distinct prime-power
indices $2^1$ and $3^1$, yet is neither commutative nor isomorphic to $\mathrm{PSL}(2, 7)$. -/
theorem Equiv.Perm.exists_two_prime_pow_coatoms_and_not_comm_not_psl2_seven_fin_three :
    Finite (Equiv.Perm (Fin 3)) ∧
      ¬ IsSimpleGroup (Equiv.Perm (Fin 3)) ∧
      (∃ B₁ B₂ : Subgroup (Equiv.Perm (Fin 3)),
        IsCoatom B₁ ∧ B₁.index = 2 ^ 1 ∧ IsCoatom B₂ ∧ B₂.index = 3 ^ 1) ∧
      ¬ IsMulCommutative (Equiv.Perm (Fin 3)) ∧
      IsEmpty (Equiv.Perm (Fin 3) ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) := by
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_fin]; decide
  have hidxA3 : (alternatingGroup (Fin 3)).index = 2 := alternatingGroup.index_eq_two
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · intro hsimp
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (alternatingGroup (Fin 3)) with hbot | htop
    · have hmul := Subgroup.card_mul_index (alternatingGroup (Fin 3))
      rw [hidxA3, hbot, Subgroup.card_bot, hcardS3] at hmul
      omega
    · rw [htop, Subgroup.index_top] at hidxA3
      omega
  · let B₁ : Subgroup (Equiv.Perm (Fin 3)) := alternatingGroup (Fin 3)
    let B₂ : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
    have hB₁_idx : B₁.index = 2 ^ 1 := hidxA3
    have hB₁_coat : IsCoatom B₁ := isCoatom_of_prime_index (by rw [hB₁_idx]; exact Nat.prime_two)
    have hB₂_card : Nat.card B₂ = 2 := by
      have hsq : (Equiv.swap (0 : Fin 3) 1) ^ 2 = 1 := by decide
      have hne : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
      have hdvd : orderOf (Equiv.swap (0 : Fin 3) 1) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
      rw [Nat.card_zpowers]
      exact (Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two _ hdvd).resolve_left
        (fun h ↦ hne (orderOf_eq_one_iff.mp h))
    have hB₂_idx : B₂.index = 3 ^ 1 := by
      have hmul := Subgroup.card_mul_index B₂
      rw [hB₂_card, hcardS3] at hmul
      omega
    have hB₂_coat : IsCoatom B₂ :=
      isCoatom_of_prime_index (by rw [hB₂_idx]; exact Nat.prime_three)
    exact ⟨B₁, B₂, hB₁_coat, hB₁_idx, hB₂_coat, hB₂_idx⟩
  · intro hcomm
    have h : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 =
        Equiv.swap 1 2 * Equiv.swap (0 : Fin 3) 1 := mul_comm' _ _
    revert h
    decide
  · refine ⟨fun e ↦ ?_⟩
    have hc := Nat.card_congr e.toEquiv
    rw [hcardS3, Matrix.ProjectiveSpecialLinearGroup.natCard_fin_two_zmod_seven] at hc
    omega

/-- **Sharpness counterexample (under standard Lean axioms) dropping `q₁ ≠ q₂`**: the alternating
  group $A_5$ is
finite and simple and possesses two distinct maximal subgroups $B_1 \ne B_2$ both of prime-power
index $5^1$, yet is neither commutative nor isomorphic to $\mathrm{PSL}(2, 7)$. -/
theorem
    alternatingGroup.exists_distinct_coatoms_prime_pow_five_and_not_comm_not_psl2_seven_fin_five :
    Finite (alternatingGroup (Fin 5)) ∧
      IsSimpleGroup (alternatingGroup (Fin 5)) ∧
      (∃ B₁ B₂ : Subgroup (alternatingGroup (Fin 5)),
        B₁ ≠ B₂ ∧ IsCoatom B₁ ∧ B₁.index = 5 ^ 1 ∧ IsCoatom B₂ ∧ B₂.index = 5 ^ 1) ∧
      ¬ IsMulCommutative (alternatingGroup (Fin 5)) ∧
      IsEmpty
        (alternatingGroup (Fin 5) ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) := by
  have hsimp : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  have hS5 : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
    rw [Nat.card_perm, Nat.card_fin]; decide
  have hcardA5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    have hmul := Subgroup.card_mul_index (alternatingGroup (Fin 5))
    rw [alternatingGroup.index_eq_two, hS5] at hmul
    omega
  have hprim : MulAction.IsPreprimitive (alternatingGroup (Fin 5)) (Fin 5) :=
    alternatingGroup.isPreprimitive_of_three_le_card (Fin 5) (by simp)
  refine ⟨inferInstance, hsimp, ?_, ?_, ?_⟩
  · let B₁ : Subgroup (alternatingGroup (Fin 5)) :=
      MulAction.stabilizer (alternatingGroup (Fin 5)) (0 : Fin 5)
    let B₂ : Subgroup (alternatingGroup (Fin 5)) :=
      MulAction.stabilizer (alternatingGroup (Fin 5)) (1 : Fin 5)
    have hB₁_coat : IsCoatom B₁ :=
      MulAction.IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive
        (alternatingGroup (Fin 5)) (0 : Fin 5)
    have hB₂_coat : IsCoatom B₂ :=
      MulAction.IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive
        (alternatingGroup (Fin 5)) (1 : Fin 5)
    have hB₁_idx : B₁.index = 5 ^ 1 := by
      rw [MulAction.index_stabilizer_of_transitive, Nat.card_fin]
      rfl
    have hB₂_idx : B₂.index = 5 ^ 1 := by
      rw [MulAction.index_stabilizer_of_transitive, Nat.card_fin]
      rfl
    have hne : B₁ ≠ B₂ := by
      have hσ : Equiv.swap (1 : Fin 5) 2 * Equiv.swap 2 3 ∈ alternatingGroup (Fin 5) :=
        Equiv.Perm.mem_alternatingGroup.mpr (by decide)
      let g : alternatingGroup (Fin 5) := ⟨Equiv.swap 1 2 * Equiv.swap 2 3, hσ⟩
      have hg1 : g ∈ B₁ := by
        rw [MulAction.mem_stabilizer_iff]
        change (Equiv.swap (1 : Fin 5) 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 5)) 0 = 0
        decide
      have hg2 : g ∉ B₂ := by
        rw [MulAction.mem_stabilizer_iff]
        change (Equiv.swap (1 : Fin 5) 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 5)) 1 ≠ 1
        decide
      exact fun heq ↦ hg2 (heq ▸ hg1)
    exact ⟨B₁, B₂, hne, hB₁_coat, hB₁_idx, hB₂_coat, hB₂_idx⟩
  · intro hcomm
    have hp : (Nat.card (alternatingGroup (Fin 5))).Prime :=
      Group.is_simple_iff_prime_card.mp hsimp
    rw [hcardA5] at hp
    exact absurd hp (by decide)
  · refine ⟨fun e ↦ ?_⟩
    have hc := Nat.card_congr e.toEquiv
    rw [hcardA5, Matrix.ProjectiveSpecialLinearGroup.natCard_fin_two_zmod_seven] at hc
    omega

end StandardLeanAxiomsWitnesses

end PaperLib
