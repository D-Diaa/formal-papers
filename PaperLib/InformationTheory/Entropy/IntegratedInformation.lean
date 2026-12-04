/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.IntrinsicDifference

/-!
# Mechanism Integrated Information, Distinctions, Relations, and PhiMax

Formalization of Integrated Information Theory (IIT 4.0) mechanism-level and structure-level
quantities on conditionally independent binary substrates (Albantakis et al., *PLOS Comput.
Biol.* 19(10) (2023), e1011465; Zaeemzadeh & Tononi, *Entropy* 26(10) (2024), 834):

1. **Purview states and stated units**: `InformationTheory.PurviewState` pairs a unit index with a
   binary state, and `InformationTheory.statedUnits` embeds a partial assignment `z : Z → Bool` as a
   finite set of unit-state pairs with uniqueness per unit (`statedUnits_disjoint_opposite`).
2. **Effect and cause repertoires and mechanism integrated information ($\varphi_e, \varphi_c,
   \varphi_d$)**: `InformationTheory.agreeSet` collects network configurations extending a partial
   state (`card_agreeSet`); `InformationTheory.mechUnitEffectTpm` and
   `InformationTheory.mechEffectRep` define causally marginalized effect repertoires;
   `InformationTheory.MechBipartition` models nontrivial product partitions of mechanism-purview
   pairs (`mechPartEffectRep`, `mechPhiEffectPurview`, `mechPhiE`); symmetrically,
   `InformationTheory.mechUnitCauseLik`, `InformationTheory.mechCauseRaw`,
   `InformationTheory.mechCauseRep`, `InformationTheory.mechPartCauseRep`,
   `InformationTheory.mechPhiCausePurview`, and `InformationTheory.mechPhiC` define Bayesian cause
   repertoires and integrated cause information, combining into
   `InformationTheory.mechPhiD`.
3. **Congruence, distinctions, relations, and $\Phi_{\max}$**:
   `InformationTheory.IsConsistentStatedUnits`, `InformationTheory.IsCongruentMaxPair`,
   `InformationTheory.IsDistinctionMech`, `InformationTheory.distinctionMechs`,
   `InformationTheory.distinctionSupport`, `InformationTheory.CongruentSelector`,
   `InformationTheory.relOverlap` (`mem_inf_support_iff_exists_face`), `InformationTheory.relPhi`,
   `InformationTheory.structPhi`, and `InformationTheory.PhiMax`.
4. **Common-stated-unit lower bound and benchmark witness**:
   `InformationTheory.le_phiMax_of_statedUnit_family` proves that any family $F$ of $k$
   distinctions whose congruent purview supports all contain a common stated unit $p$ with
   normalized integrated information at least $c > 0$ yields at least $(2^k - 1 - k) c \le
   \Phi_{\max}$, and `InformationTheory.twoUnit_copy_distinction_witness` instantiates the
   framework on a two-unit deterministic copy loop.

## Main declarations

- **Stated units**: `InformationTheory.PurviewState`, `InformationTheory.statedUnits`,
  `InformationTheory.mem_statedUnits_iff`, `InformationTheory.card_statedUnits`,
  `InformationTheory.statedUnits_disjoint_opposite`.
- **Effect & cause repertoires and mechanism $\varphi$**: `InformationTheory.agreeSet`,
  `InformationTheory.card_agreeSet`, `InformationTheory.mechUnitEffectTpm`,
  `InformationTheory.mechEffectRep`, `InformationTheory.sum_mechEffectRep_eq_one`,
  `InformationTheory.MechBipartition`, `InformationTheory.restrictSub`,
  `InformationTheory.mechPartEffectRep`, `InformationTheory.mechPhiEffectPurview`,
  `InformationTheory.mechPhiE`, `InformationTheory.mechUnitCauseLik`,
  `InformationTheory.mechCauseRaw`, `InformationTheory.mechCauseRep`,
  `InformationTheory.mechPartCauseRep`, `InformationTheory.mechPhiCausePurview`,
  `InformationTheory.mechPhiC`, `InformationTheory.mechPhiD`.
- **Distinctions, relations, and $\Phi_{\max}$**: `InformationTheory.IsConsistentStatedUnits`,
  `InformationTheory.IsCongruentMaxPair`, `InformationTheory.IsSubDistinctionMech`,
  `InformationTheory.distinctionMechs`, `InformationTheory.IsDistinctionMech`,
  `InformationTheory.distinctionSupport`, `InformationTheory.CongruentSelector`,
  `InformationTheory.CongruentSelector.support`, `InformationTheory.relOverlap`,
  `InformationTheory.mem_inf_support_iff_exists_face`, `InformationTheory.relPhi`,
  `InformationTheory.structPhi`, `InformationTheory.bddAbove_range_structPhi`,
  `InformationTheory.PhiMax`, `InformationTheory.structPhi_le_phiMax`.
- **Lower bound & witness**: `InformationTheory.le_phiMax_of_statedUnit_family`,
  `InformationTheory.twoUnit_copy_distinction_witness`.
-/

public section

noncomputable section

open scoped BigOperators
open Finset

namespace InformationTheory

/-! ### 1. Purview States and Stated Units -/

section StatedUnits

/-- A stated unit `(i, b)` pairing a unit index `i : V` with a binary state `b : Bool`. -/
abbrev PurviewState (V : Type*) := V × Bool

/-- The finite set of stated units `{(j, z j) | j ∈ Z}` induced by a partial assignment
`z : Z → Bool` on `Z : Finset V`. -/
@[expose] def statedUnits {V : Type*} [DecidableEq V] (Z : Finset V) (z : Z → Bool) :
    Finset (PurviewState V) :=
  Z.attach.image fun j ↦ (j.1, z j)

/-- Definitional unfolding of `InformationTheory.statedUnits`. -/
lemma statedUnits_def {V : Type*} [DecidableEq V] (Z : Finset V) (z : Z → Bool) :
    statedUnits Z z = Z.attach.image fun j ↦ (j.1, z j) := rfl

/-- Membership characterization for `InformationTheory.statedUnits`. -/
@[simp, grind =]
lemma mem_statedUnits_iff {V : Type*} [DecidableEq V] (Z : Finset V) (z : Z → Bool)
    (p : PurviewState V) : p ∈ statedUnits Z z ↔ ∃ h : p.1 ∈ Z, z ⟨p.1, h⟩ = p.2 := by
  rw [statedUnits_def, Finset.mem_image]
  exact ⟨fun ⟨⟨v, hv⟩, _, hj⟩ ↦ by cases hj; exact ⟨hv, rfl⟩,
    fun ⟨h, hval⟩ ↦ ⟨⟨p.1, h⟩, Finset.mem_attach Z _, Prod.ext rfl hval⟩⟩

/-- Cardinality of `statedUnits Z z` equals `Z.card`. -/
@[simp, grind =]
lemma card_statedUnits {V : Type*} [DecidableEq V] (Z : Finset V) (z : Z → Bool) :
    (statedUnits Z z).card = Z.card := by
  rw [statedUnits_def, Finset.card_image_of_injective, Finset.card_attach]
  exact fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h)

/-- `statedUnits Z z` evaluates to `∅` on the empty set `∅`. -/
@[simp, grind =]
lemma statedUnits_empty {V : Type*} [DecidableEq V] (z : (∅ : Finset V) → Bool) :
    statedUnits ∅ z = ∅ := by simp [statedUnits_def]

/-- A set of stated units induced by `z : Z → Bool` cannot contain both `(i, b)` and `(i, !b)`. -/
lemma statedUnits_disjoint_opposite {V : Type*} [DecidableEq V] (Z : Finset V) (z : Z → Bool)
    (i : V) (b : Bool) (h : (i, b) ∈ statedUnits Z z) : (i, !b) ∉ statedUnits Z z := by
  obtain ⟨_, hval⟩ := (mem_statedUnits_iff Z z (i, b)).1 h
  rw [mem_statedUnits_iff]; rintro ⟨_, hval'⟩
  have heq : (!b) = b := hval'.symm.trans hval; cases b <;> cases heq

end StatedUnits

/-! ### 2. Agreement Sets, Effect Repertoires, and Bipartitions -/

section EffectRepertoire

/-- Set of full network configurations `x : S → Bool` agreeing with `m : M → Bool` on `M`. -/
@[expose] def agreeSet {S : Type*} [Fintype S] [DecidableEq S] (M : Finset S) (m : M → Bool) :
    Finset (S → Bool) :=
  Finset.univ.filter fun x ↦ ∀ i : M, x i.1 = m i

/-- Definitional unfolding of `InformationTheory.agreeSet`. -/
lemma agreeSet_def {S : Type*} [Fintype S] [DecidableEq S] (M : Finset S) (m : M → Bool) :
    agreeSet M m = Finset.univ.filter fun x ↦ ∀ i : M, x i.1 = m i := rfl

/-- Membership characterization for `InformationTheory.agreeSet`. -/
@[simp, grind =]
lemma mem_agreeSet_iff {S : Type*} [Fintype S] [DecidableEq S] (M : Finset S) (m : M → Bool)
    (x : S → Bool) : x ∈ agreeSet M m ↔ ∀ i : M, x i.1 = m i := by simp [agreeSet_def]

/-- Number of full network configurations agreeing with `m : M → Bool` on `M`. -/
theorem card_agreeSet {S : Type*} [Fintype S] [DecidableEq S] (M : Finset S) (m : M → Bool) :
    (agreeSet M m).card = 2 ^ (Fintype.card S - M.card) := by
  let comp : Finset S := Finset.univ \ M
  have hbij : (agreeSet M m).card = (Finset.univ : Finset (comp → Bool)).card := by
    refine Finset.card_bij (fun (x : S → Bool) (_ : x ∈ agreeSet M m) (j : comp) ↦ x j.1)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro x₁ hx₁ x₂ hx₂ h; rw [mem_agreeSet_iff] at hx₁ hx₂; funext i
      by_cases hi : i ∈ M
      · exact (hx₁ ⟨i, hi⟩).trans (hx₂ ⟨i, hi⟩).symm
      · exact congrFun h ⟨i, Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩⟩
    · intro y _
      let x : S → Bool := fun i ↦
        if hi : i ∈ M then m ⟨i, hi⟩ else y ⟨i, Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩⟩
      refine ⟨x, (mem_agreeSet_iff M m x).2 fun i ↦ by simp [x, i.2], ?_⟩
      funext j; simp [x, (Finset.mem_sdiff.1 j.2).2]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ]

/-- `agreeSet M m` is always nonempty. -/
lemma agreeSet_nonempty {S : Type*} [Fintype S] [DecidableEq S] (M : Finset S) (m : M → Bool) :
    (agreeSet M m).Nonempty := by
  rw [← Finset.card_pos, card_agreeSet]; exact pow_pos (by norm_num) _

/-- Causally marginalized single-unit effect activation probability of unit `j : S` given
mechanism `M` in state `m : M → Bool` (noising units outside `M` independently with probability
`1 / 2`). -/
@[expose] def mechUnitEffectTpm {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (j : S) : ℝ :=
  ((1 / 2 : ℝ) ^ (Fintype.card S - M.card)) * ∑ x ∈ agreeSet M m, subS.tpm j x

/-- Definitional unfolding of `InformationTheory.mechUnitEffectTpm`. -/
lemma mechUnitEffectTpm_def {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (j : S) :
    mechUnitEffectTpm subS M m j =
      ((1 / 2 : ℝ) ^ (Fintype.card S - M.card)) * ∑ x ∈ agreeSet M m, subS.tpm j x := rfl

/-- `mechUnitEffectTpm` is nonnegative. -/
lemma mechUnitEffectTpm_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (j : S) :
    0 ≤ mechUnitEffectTpm subS M m j :=
  mul_nonneg (pow_nonneg (by norm_num) _) (Finset.sum_nonneg fun x _ ↦ subS.tpm_nonneg j x)

/-- `mechUnitEffectTpm` is at most `1`. -/
lemma mechUnitEffectTpm_le_one {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (j : S) :
    mechUnitEffectTpm subS M m j ≤ 1 := by
  have hsum : ∑ x ∈ agreeSet M m, subS.tpm j x ≤ (2 : ℝ) ^ (Fintype.card S - M.card) := by
    have h1 := Finset.sum_le_sum (s := agreeSet M m) fun x _ ↦ subS.tpm_le_one j x
    simpa [card_agreeSet] using h1
  calc mechUnitEffectTpm subS M m j
      ≤ ((1 / 2 : ℝ) ^ (Fintype.card S - M.card)) * (2 : ℝ) ^ (Fintype.card S - M.card) :=
        mul_le_mul_of_nonneg_left hsum (pow_nonneg (by norm_num) _)
    _ = 1 := by rw [← mul_pow]; norm_num

/-- Mechanism effect repertoire `π_e(Z = yZ | M = m)` over candidate effect purview `Z`. -/
@[expose] def mechEffectRep {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S) (yZ : Z → Bool) : ℝ :=
  ∏ j : Z, BinarySubstrate.probBit (mechUnitEffectTpm subS M m j.1) (yZ j)

/-- Definitional unfolding of `InformationTheory.mechEffectRep`. -/
lemma mechEffectRep_def {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S) (yZ : Z → Bool) :
    mechEffectRep subS M m Z yZ =
      ∏ j : Z, BinarySubstrate.probBit (mechUnitEffectTpm subS M m j.1) (yZ j) := rfl

/-- `mechEffectRep` is nonnegative. -/
lemma mechEffectRep_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S) (yZ : Z → Bool) :
    0 ≤ mechEffectRep subS M m Z yZ :=
  Finset.prod_nonneg fun j _ ↦ BinarySubstrate.probBit_nonneg
    (mechUnitEffectTpm_nonneg subS M m j.1) (mechUnitEffectTpm_le_one subS M m j.1) (yZ j)

/-- `mechEffectRep` is at most `1`. -/
lemma mechEffectRep_le_one {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S) (yZ : Z → Bool) :
    mechEffectRep subS M m Z yZ ≤ 1 := by
  rw [mechEffectRep_def]
  induction (Finset.univ : Finset Z) using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj]
    have hle := BinarySubstrate.probBit_le_one
      (mechUnitEffectTpm_nonneg subS M m j.1) (mechUnitEffectTpm_le_one subS M m j.1) (yZ j)
    have hnonneg := Finset.prod_nonneg fun k (_ : k ∈ s) ↦ BinarySubstrate.probBit_nonneg
      (mechUnitEffectTpm_nonneg subS M m k.1) (mechUnitEffectTpm_le_one subS M m k.1) (yZ k)
    exact (mul_le_mul_of_nonneg_right hle hnonneg).trans (by simpa using ih)

/-- Normalization of `mechEffectRep` over all purview configurations `yZ : Z → Bool`. -/
theorem sum_mechEffectRep_eq_one {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S) :
    ∑ yZ : Z → Bool, mechEffectRep subS M m Z yZ = 1 := by
  simp only [mechEffectRep_def, ← Fintype.prod_sum]
  exact Finset.prod_eq_one fun j _ ↦ BinarySubstrate.sum_probBit (mechUnitEffectTpm subS M m j.1)

end EffectRepertoire

section Bipartition

/-- A nontrivial bipartition `(M₁ / Z₁) × (M₂ / Z₂)` of a mechanism-purview pair `(M, Z)`. -/
@[ext] structure MechBipartition {S : Type*} [DecidableEq S] (M Z : Finset S) where
  /-- First mechanism part. -/
  M₁ : Finset S
  /-- Second mechanism part. -/
  M₂ : Finset S
  /-- First purview part. -/
  Z₁ : Finset S
  /-- Second purview part. -/
  Z₂ : Finset S
  /-- Disjointness of mechanism parts. -/
  disjoint_M : Disjoint M₁ M₂
  /-- Union of mechanism parts equals `M`. -/
  union_M : M₁ ∪ M₂ = M
  /-- Disjointness of purview parts. -/
  disjoint_Z : Disjoint Z₁ Z₂
  /-- Union of purview parts equals `Z`. -/
  union_Z : Z₁ ∪ Z₂ = Z
  /-- Left part `(M₁, Z₁)` is nonempty. -/
  nonempty_left : M₁.Nonempty ∨ Z₁.Nonempty
  /-- Right part `(M₂, Z₂)` is nonempty. -/
  nonempty_right : M₂.Nonempty ∨ Z₂.Nonempty

namespace MechBipartition

variable {S : Type*} [DecidableEq S] {M Z : Finset S}

/-- Inclusion `π.M₁ ⊆ M`. -/
lemma subset_M_left (π : MechBipartition M Z) : π.M₁ ⊆ M := fun _ h ↦ π.union_M ▸ mem_union_left _ h

/-- Inclusion `π.M₂ ⊆ M`. -/
lemma subset_M_right (π : MechBipartition M Z) : π.M₂ ⊆ M :=
  fun _ h ↦ π.union_M ▸ mem_union_right _ h

/-- Inclusion `π.Z₁ ⊆ Z`. -/
lemma subset_Z_left (π : MechBipartition M Z) : π.Z₁ ⊆ Z := fun _ h ↦ π.union_Z ▸ mem_union_left _ h

/-- Inclusion `π.Z₂ ⊆ Z`. -/
lemma subset_Z_right (π : MechBipartition M Z) : π.Z₂ ⊆ Z :=
  fun _ h ↦ π.union_Z ▸ mem_union_right _ h

/-- Tuple projection of a `MechBipartition` into `Finset S × Finset S × Finset S × Finset S`. -/
def toTuple (π : MechBipartition M Z) : Finset S × Finset S × Finset S × Finset S :=
  (π.M₁, π.M₂, π.Z₁, π.Z₂)

/-- Injectivity of `MechBipartition.toTuple`. -/
lemma toTuple_injective : Function.Injective (@toTuple S _ M Z) := by
  intro π₁ π₂ h; simp only [toTuple, Prod.mk.injEq] at h
  rcases h with ⟨h1, h2, h3, h4⟩; exact MechBipartition.ext h1 h2 h3 h4

instance instDecidableEq : DecidableEq (MechBipartition M Z) := toTuple_injective.decidableEq

/-- Subtype representation of `MechBipartition M Z` inside powersets of `M` and `Z`. -/
def powersetSubtypeEquiv (M Z : Finset S) :
    MechBipartition M Z ≃
      { p : M.powerset × M.powerset × Z.powerset × Z.powerset //
        Disjoint p.1.1 p.2.1.1 ∧ p.1.1 ∪ p.2.1.1 = M ∧
        Disjoint p.2.2.1.1 p.2.2.2.1 ∧ p.2.2.1.1 ∪ p.2.2.2.1 = Z ∧
        (p.1.1.Nonempty ∨ p.2.2.1.1.Nonempty) ∧ (p.2.1.1.Nonempty ∨ p.2.2.2.1.Nonempty) } where
  toFun π := ⟨(⟨π.M₁, mem_powerset.2 π.subset_M_left⟩, ⟨π.M₂, mem_powerset.2 π.subset_M_right⟩,
      ⟨π.Z₁, mem_powerset.2 π.subset_Z_left⟩, ⟨π.Z₂, mem_powerset.2 π.subset_Z_right⟩),
    ⟨π.disjoint_M, π.union_M, π.disjoint_Z, π.union_Z, π.nonempty_left, π.nonempty_right⟩⟩
  invFun q := ⟨q.1.1.1, q.1.2.1.1, q.1.2.2.1.1, q.1.2.2.2.1, q.2.1, q.2.2.1, q.2.2.2.1,
    q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2⟩
  left_inv _ := MechBipartition.ext rfl rfl rfl rfl
  right_inv _ := by ext <;> rfl

instance instFintype : Fintype (MechBipartition M Z) :=
  Fintype.ofEquiv _ (powersetSubtypeEquiv M Z).symm

end MechBipartition

/-- Restriction of a sub-state `f : B → Bool` to a subset `A ⊆ B`. -/
@[expose] def restrictSub {S : Type*} {A B : Finset S} (hsub : A ⊆ B) (f : B → Bool) : A → Bool :=
  fun i ↦ f ⟨i.1, hsub i.2⟩

/-- Definitional unfolding of `InformationTheory.restrictSub`. -/
lemma restrictSub_def {S : Type*} {A B : Finset S} (hsub : A ⊆ B) (f : B → Bool) :
    restrictSub hsub f = fun i ↦ f ⟨i.1, hsub i.2⟩ := rfl

/-- Evaluation of `restrictSub` at an element `i : A`. -/
@[simp, grind =]
lemma restrictSub_apply {S : Type*} {A B : Finset S} (hsub : A ⊆ B) (f : B → Bool) (i : A) :
    restrictSub hsub f i = f ⟨i.1, hsub i.2⟩ := rfl

end Bipartition

/-! ### 3. Integrated Effect and Cause Information ($\varphi_e, \varphi_c, \varphi_d$) -/

section MechanismPhi

/-- Partitioned effect repertoire `π_e^π(Z = yZ | M = m)` under a bipartition `π`. -/
@[expose] def mechPartEffectRep {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool)
    (Z : Finset S) (π : MechBipartition M Z) (yZ : Z → Bool) : ℝ :=
  mechEffectRep subS π.M₁ (restrictSub π.subset_M_left m) π.Z₁ (restrictSub π.subset_Z_left yZ) *
  mechEffectRep subS π.M₂ (restrictSub π.subset_M_right m) π.Z₂ (restrictSub π.subset_Z_right yZ)

/-- Definitional unfolding of `InformationTheory.mechPartEffectRep`. -/
lemma mechPartEffectRep_def {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool)
    (Z : Finset S) (π : MechBipartition M Z) (yZ : Z → Bool) :
    mechPartEffectRep subS M m Z π yZ =
      mechEffectRep subS π.M₁ (restrictSub π.subset_M_left m)
        π.Z₁ (restrictSub π.subset_Z_left yZ) *
      mechEffectRep subS π.M₂ (restrictSub π.subset_M_right m)
        π.Z₂ (restrictSub π.subset_Z_right yZ) := rfl

/-- `mechPartEffectRep` is nonnegative. -/
lemma mechPartEffectRep_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool)
    (Z : Finset S) (π : MechBipartition M Z) (yZ : Z → Bool) :
    0 ≤ mechPartEffectRep subS M m Z π yZ :=
  mul_nonneg (mechEffectRep_nonneg _ _ _ _ _) (mechEffectRep_nonneg _ _ _ _ _)

/-- Integrated effect information `φ_e(M = m, Z)` for a fixed candidate effect purview `Z`. -/
@[expose] def mechPhiEffectPurview {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S) : ℝ :=
  have := Classical.dec (Nonempty (MechBipartition M Z))
  if h : Nonempty (MechBipartition M Z) then
    Finset.univ.inf' (Finset.univ_nonempty_iff.2 h) fun π ↦
      intrinsicDiff (mechEffectRep subS M m Z) (mechPartEffectRep subS M m Z π)
  else 0

/-- Definitional unfolding of `InformationTheory.mechPhiEffectPurview`. -/
lemma mechPhiEffectPurview_def {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S) :
    mechPhiEffectPurview subS M m Z =
      have := Classical.dec (Nonempty (MechBipartition M Z))
      if h : Nonempty (MechBipartition M Z) then
        Finset.univ.inf' (Finset.univ_nonempty_iff.2 h) fun π ↦
          intrinsicDiff (mechEffectRep subS M m Z) (mechPartEffectRep subS M m Z π)
      else 0 := rfl

/-- Upper bound on `mechPhiEffectPurview` from any specific bipartition `π`. -/
lemma mechPhiEffectPurview_le {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S)
    (π : MechBipartition M Z) :
    mechPhiEffectPurview subS M m Z ≤
      intrinsicDiff (mechEffectRep subS M m Z) (mechPartEffectRep subS M m Z π) := by
  rw [mechPhiEffectPurview_def, dite_eq_left ⟨π⟩]; exact Finset.inf'_le _ (Finset.mem_univ π)

/-- Mechanism integrated effect information `φ_e(M = m) = max_{Z ⊆ S} φ_e(M = m, Z)`. -/
@[expose] def mechPhiE {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) : ℝ :=
  (Finset.univ : Finset (Finset S)).sup' Finset.univ_nonempty fun Z ↦
    mechPhiEffectPurview subS M m Z

/-- Definitional unfolding of `InformationTheory.mechPhiE`. -/
lemma mechPhiE_def {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) :
    mechPhiE subS M m =
      (Finset.univ : Finset (Finset S)).sup' Finset.univ_nonempty fun Z ↦
        mechPhiEffectPurview subS M m Z := rfl

/-- Every candidate purview `Z` bounds `mechPhiE` from below. -/
lemma mechPhiEffectPurview_le_mechPhiE {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S) :
    mechPhiEffectPurview subS M m Z ≤ mechPhiE subS M m :=
  Finset.le_sup' (fun W ↦ mechPhiEffectPurview subS M m W) (Finset.mem_univ Z)

/-- Integrated effect information on the empty purview vanishes. -/
@[simp, grind =] lemma mechPhiEffectPurview_empty {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) :
    mechPhiEffectPurview subS M m ∅ = 0 := by
  have heq : ∀ π : MechBipartition M ∅,
      mechEffectRep subS M m ∅ = mechPartEffectRep subS M m ∅ π := by
    intro π; have hZ₁ := Finset.subset_empty.1 π.subset_Z_left
    have hZ₂ := Finset.subset_empty.1 π.subset_Z_right
    funext y; simp only [mechEffectRep_def, mechPartEffectRep_def, Finset.univ_eq_attach]
    rw [Finset.prod_eq_one fun j _ ↦ False.elim (Finset.notMem_empty j.1 j.2),
      Finset.prod_eq_one fun j _ ↦ False.elim (Finset.eq_empty_iff_forall_notMem.1 hZ₁ j.1 j.2),
      Finset.prod_eq_one fun j _ ↦ False.elim (Finset.eq_empty_iff_forall_notMem.1 hZ₂ j.1 j.2),
      one_mul]
  rw [mechPhiEffectPurview_def]; dsimp only; split_ifs with h
  · obtain ⟨π⟩ := h
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ π)).trans
      (by rw [heq π, intrinsicDiff_self]))
      (Finset.le_inf' _ _ fun π' _ ↦ by rw [heq π', intrinsicDiff_self])
  · rfl

/-- `mechPhiE` is always nonnegative. -/
lemma mechPhiE_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) : 0 ≤ mechPhiE subS M m :=
  (mechPhiEffectPurview_empty subS M m) ▸ mechPhiEffectPurview_le_mechPhiE subS M m ∅

/-- Single-unit cause likelihood `P(X'_i = bi | X_Z = xZ)` under uniform causal marginalization
outside `Z`. -/
@[expose] def mechUnitCauseLik {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (i : S) (bi : Bool) (Z : Finset S) (xZ : Z → Bool) : ℝ :=
  ((1 / 2 : ℝ) ^ (Fintype.card S - Z.card)) * ∑ x ∈ agreeSet Z xZ, subS.unitProb i x bi

/-- Definitional unfolding of `InformationTheory.mechUnitCauseLik`. -/
lemma mechUnitCauseLik_def {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (i : S) (bi : Bool) (Z : Finset S) (xZ : Z → Bool) :
    mechUnitCauseLik subS i bi Z xZ =
      ((1 / 2 : ℝ) ^ (Fintype.card S - Z.card)) * ∑ x ∈ agreeSet Z xZ, subS.unitProb i x bi := rfl

/-- `mechUnitCauseLik` is nonnegative. -/
lemma mechUnitCauseLik_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (i : S) (bi : Bool) (Z : Finset S) (xZ : Z → Bool) :
    0 ≤ mechUnitCauseLik subS i bi Z xZ :=
  mul_nonneg (pow_nonneg (by norm_num) _) (Finset.sum_nonneg fun x _ ↦ subS.unitProb_nonneg i x bi)

/-- `mechUnitCauseLik` is at most `1`. -/
lemma mechUnitCauseLik_le_one {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (i : S) (bi : Bool) (Z : Finset S) (xZ : Z → Bool) :
    mechUnitCauseLik subS i bi Z xZ ≤ 1 := by
  have hsum : ∑ x ∈ agreeSet Z xZ, subS.unitProb i x bi ≤ (2 : ℝ) ^ (Fintype.card S - Z.card) := by
    have h1 := Finset.sum_le_sum (s := agreeSet Z xZ) fun x _ ↦ subS.unitProb_le_one i x bi
    simpa [card_agreeSet] using h1
  calc mechUnitCauseLik subS i bi Z xZ
      ≤ ((1 / 2 : ℝ) ^ (Fintype.card S - Z.card)) * (2 : ℝ) ^ (Fintype.card S - Z.card) :=
        mul_le_mul_of_nonneg_left hsum (pow_nonneg (by norm_num) _)
    _ = 1 := by rw [← mul_pow]; norm_num

/-- Unnormalized product cause likelihood `∏ i ∈ M, P(X'_i = m i | X_Z = xZ)`. -/
@[expose] def mechCauseRaw {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S) (xZ : Z → Bool) : ℝ :=
  ∏ i : M, mechUnitCauseLik subS i.1 (m i) Z xZ

/-- Definitional unfolding of `InformationTheory.mechCauseRaw`. -/
lemma mechCauseRaw_def {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S) (xZ : Z → Bool) :
    mechCauseRaw subS M m Z xZ = ∏ i : M, mechUnitCauseLik subS i.1 (m i) Z xZ := rfl

/-- `mechCauseRaw` is nonnegative. -/
lemma mechCauseRaw_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S) (xZ : Z → Bool) :
    0 ≤ mechCauseRaw subS M m Z xZ :=
  Finset.prod_nonneg fun i _ ↦ mechUnitCauseLik_nonneg subS i.1 (m i) Z xZ

/-- Normalized Bayesian cause repertoire `π_c(Z = xZ | M = m)` over candidate cause purview `Z`. -/
@[expose] def mechCauseRep {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S) (xZ : Z → Bool) : ℝ :=
  mechCauseRaw subS M m Z xZ / ∑ xZ' : Z → Bool, mechCauseRaw subS M m Z xZ'

/-- Definitional unfolding of `InformationTheory.mechCauseRep`. -/
lemma mechCauseRep_def {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S) (xZ : Z → Bool) :
    mechCauseRep subS M m Z xZ =
      mechCauseRaw subS M m Z xZ / ∑ xZ' : Z → Bool, mechCauseRaw subS M m Z xZ' := rfl

/-- `mechCauseRep` is nonnegative. -/
lemma mechCauseRep_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S) (xZ : Z → Bool) :
    0 ≤ mechCauseRep subS M m Z xZ :=
  div_nonneg (mechCauseRaw_nonneg subS M m Z xZ)
    (Finset.sum_nonneg fun xZ' _ ↦ mechCauseRaw_nonneg subS M m Z xZ')

/-- Partitioned cause repertoire `π_c^π(Z = xZ | M = m)` under a bipartition `π`. -/
@[expose] def mechPartCauseRep {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool)
    (Z : Finset S) (π : MechBipartition M Z) (xZ : Z → Bool) : ℝ :=
  mechCauseRep subS π.M₁ (restrictSub π.subset_M_left m) π.Z₁ (restrictSub π.subset_Z_left xZ) *
  mechCauseRep subS π.M₂ (restrictSub π.subset_M_right m) π.Z₂ (restrictSub π.subset_Z_right xZ)

/-- Definitional unfolding of `InformationTheory.mechPartCauseRep`. -/
lemma mechPartCauseRep_def {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool)
    (Z : Finset S) (π : MechBipartition M Z) (xZ : Z → Bool) :
    mechPartCauseRep subS M m Z π xZ =
      mechCauseRep subS π.M₁ (restrictSub π.subset_M_left m)
        π.Z₁ (restrictSub π.subset_Z_left xZ) *
      mechCauseRep subS π.M₂ (restrictSub π.subset_M_right m)
        π.Z₂ (restrictSub π.subset_Z_right xZ) := rfl

/-- `mechPartCauseRep` is nonnegative. -/
lemma mechPartCauseRep_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool)
    (Z : Finset S) (π : MechBipartition M Z) (xZ : Z → Bool) :
    0 ≤ mechPartCauseRep subS M m Z π xZ :=
  mul_nonneg (mechCauseRep_nonneg _ _ _ _ _) (mechCauseRep_nonneg _ _ _ _ _)

/-- Integrated cause information `φ_c(M = m, Z)` for a fixed candidate cause purview `Z`. -/
@[expose] def mechPhiCausePurview {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S) : ℝ :=
  have := Classical.dec (Nonempty (MechBipartition M Z))
  if h : Nonempty (MechBipartition M Z) then
    Finset.univ.inf' (Finset.univ_nonempty_iff.2 h) fun π ↦
      intrinsicDiff (mechCauseRep subS M m Z) (mechPartCauseRep subS M m Z π)
  else 0

/-- Definitional unfolding of `InformationTheory.mechPhiCausePurview`. -/
lemma mechPhiCausePurview_def {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S) :
    mechPhiCausePurview subS M m Z =
      have := Classical.dec (Nonempty (MechBipartition M Z))
      if h : Nonempty (MechBipartition M Z) then
        Finset.univ.inf' (Finset.univ_nonempty_iff.2 h) fun π ↦
          intrinsicDiff (mechCauseRep subS M m Z) (mechPartCauseRep subS M m Z π)
      else 0 := rfl

/-- Upper bound on `mechPhiCausePurview` from any specific bipartition `π`. -/
lemma mechPhiCausePurview_le {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S)
    (π : MechBipartition M Z) :
    mechPhiCausePurview subS M m Z ≤
      intrinsicDiff (mechCauseRep subS M m Z) (mechPartCauseRep subS M m Z π) := by
  rw [mechPhiCausePurview_def, dite_eq_left ⟨π⟩]; exact Finset.inf'_le _ (Finset.mem_univ π)

/-- Mechanism integrated cause information `φ_c(M = m) = max_{Z ⊆ S} φ_c(M = m, Z)`. -/
@[expose] def mechPhiC {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) : ℝ :=
  (Finset.univ : Finset (Finset S)).sup' Finset.univ_nonempty fun Z ↦ mechPhiCausePurview subS M m Z

/-- Definitional unfolding of `InformationTheory.mechPhiC`. -/
lemma mechPhiC_def {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) :
    mechPhiC subS M m =
      (Finset.univ : Finset (Finset S)).sup' Finset.univ_nonempty fun Z ↦
        mechPhiCausePurview subS M m Z := rfl

/-- Every candidate purview `Z` bounds `mechPhiC` from below. -/
lemma mechPhiCausePurview_le_mechPhiC {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S) :
    mechPhiCausePurview subS M m Z ≤ mechPhiC subS M m :=
  Finset.le_sup' (fun W ↦ mechPhiCausePurview subS M m W) (Finset.mem_univ Z)

private lemma mechCauseRaw_empty_factor {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) {M : Finset S} (m : M → Bool) (π : MechBipartition M ∅) :
    mechCauseRaw subS M m ∅ default =
      mechCauseRaw subS π.M₁ (restrictSub π.subset_M_left m) ∅ default *
      mechCauseRaw subS π.M₂ (restrictSub π.subset_M_right m) ∅ default := by
  simp only [mechCauseRaw_def, restrictSub_apply]
  let g : S → ℝ := fun x ↦
    mechUnitCauseLik subS x (if h : x ∈ M then m ⟨x, h⟩ else false) ∅ default
  have h1 : ∀ i : π.M₁, mechUnitCauseLik subS i.1 (m ⟨i.1, π.subset_M_left i.2⟩) ∅ default =
      g i.1 := fun i ↦ by dsimp only [g]; rw [dite_eq_left (π.subset_M_left i.2)]
  have h2 : ∀ i : π.M₂, mechUnitCauseLik subS i.1 (m ⟨i.1, π.subset_M_right i.2⟩) ∅ default =
      g i.1 := fun i ↦ by dsimp only [g]; rw [dite_eq_left (π.subset_M_right i.2)]
  have h0 : ∀ i : M, mechUnitCauseLik subS i.1 (m i) ∅ default = g i.1 := fun i ↦ by
    dsimp only [g]; rw [dite_eq_left i.2]
  simp_rw [h1, h2, h0]
  rw [Finset.univ_eq_attach, Finset.prod_attach M g, Finset.univ_eq_attach,
    Finset.prod_attach π.M₁ g, Finset.univ_eq_attach, Finset.prod_attach π.M₂ g]
  conv_lhs => rw [← π.union_M]; exact Finset.prod_union π.disjoint_M

private lemma mechCauseRep_empty_eq_part {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (π : MechBipartition M ∅) :
    mechCauseRep subS M m ∅ = mechPartCauseRep subS M m ∅ π := by
  have hres0 : ∀ (M' : Finset S) (m' : M' → Bool) (A : Finset S) (hA : A = ∅) (hsub : A ⊆ ∅),
      mechCauseRep subS M' m' A (restrictSub hsub default) = mechCauseRep subS M' m' ∅ default := by
    intro M' m' A hA hsub; subst hA; rfl
  funext x; have hx : x = default := funext fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)
  subst hx; simp only [mechPartCauseRep_def]
  rw [hres0 _ _ _ (Finset.subset_empty.1 π.subset_Z_left) π.subset_Z_left,
    hres0 _ _ _ (Finset.subset_empty.1 π.subset_Z_right) π.subset_Z_right]
  have hu : (Finset.univ : Finset ((∅ : Finset S) → Bool)) = {default} := by
    ext w; exact ⟨fun _ ↦ Finset.mem_singleton.2
      (funext fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)), fun _ ↦ Finset.mem_univ w⟩
  simp only [mechCauseRep_def, hu, Finset.sum_singleton]
  have hfac := mechCauseRaw_empty_factor subS m π
  by_cases hraw : mechCauseRaw subS M m ∅ default = 0
  · rw [hraw, zero_div]; rw [hraw] at hfac
    rcases mul_eq_zero.1 hfac.symm with h0 | h0
    · rw [h0, zero_div, zero_mul]
    · rw [h0, zero_div, mul_zero]
  · have hne1 : mechCauseRaw subS π.M₁ (restrictSub π.subset_M_left m) ∅ default ≠ 0 :=
      fun h0 ↦ hraw (by rw [hfac, h0, zero_mul])
    have hne2 : mechCauseRaw subS π.M₂ (restrictSub π.subset_M_right m) ∅ default ≠ 0 :=
      fun h0 ↦ hraw (by rw [hfac, h0, mul_zero])
    rw [div_self hraw, div_self hne1, div_self hne2, one_mul]

/-- Integrated cause information on the empty purview vanishes. -/
@[simp, grind =] lemma mechPhiCausePurview_empty {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) :
    mechPhiCausePurview subS M m ∅ = 0 := by
  rw [mechPhiCausePurview_def]; dsimp only; split_ifs with h
  · obtain ⟨π⟩ := h
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ π)).trans
      (by rw [mechCauseRep_empty_eq_part subS M m π, intrinsicDiff_self]))
      (Finset.le_inf' _ _ fun π' _ ↦ by
        rw [mechCauseRep_empty_eq_part subS M m π', intrinsicDiff_self])
  · rfl

/-- `mechPhiC` is always nonnegative. -/
lemma mechPhiC_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) : 0 ≤ mechPhiC subS M m :=
  (mechPhiCausePurview_empty subS M m) ▸ mechPhiCausePurview_le_mechPhiC subS M m ∅

/-- Mechanism integrated information `φ_d(M = m) = min(φ_e(M = m), φ_c(M = m))`. -/
@[expose] def mechPhiD {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) : ℝ :=
  min (mechPhiE subS M m) (mechPhiC subS M m)

/-- Definitional unfolding of `InformationTheory.mechPhiD`. -/
lemma mechPhiD_def {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) :
    mechPhiD subS M m = min (mechPhiE subS M m) (mechPhiC subS M m) := rfl

/-- `mechPhiD` is nonnegative. -/
lemma mechPhiD_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) : 0 ≤ mechPhiD subS M m :=
  le_min (mechPhiE_nonneg subS M m) (mechPhiC_nonneg subS M m)

/-- `mechPhiD` is bounded above by `mechPhiE`. -/
lemma mechPhiD_le_mechPhiE {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) :
    mechPhiD subS M m ≤ mechPhiE subS M m := min_le_left _ _

/-- `mechPhiD` is bounded above by `mechPhiC`. -/
lemma mechPhiD_le_mechPhiC {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) :
    mechPhiD subS M m ≤ mechPhiC subS M m := min_le_right _ _

end MechanismPhi

/-! ### 4. Congruence, Distinctions, Relations, and PhiMax -/

section DistinctionsAndRelations

/-- Two sets of stated units `A, B : Finset (PurviewState V)` are consistent if they never assign
conflicting Boolean states to the same unit. -/
@[expose] def IsConsistentStatedUnits {V : Type*} (A B : Finset (PurviewState V)) : Prop :=
  ∀ i b₁ b₂, (i, b₁) ∈ A → (i, b₂) ∈ B → b₁ = b₂

/-- Definitional unfolding of `InformationTheory.IsConsistentStatedUnits`. -/
lemma isConsistentStatedUnits_def {V : Type*} (A B : Finset (PurviewState V)) :
    IsConsistentStatedUnits A B ↔ ∀ i b₁ b₂, (i, b₁) ∈ A → (i, b₂) ∈ B → b₁ = b₂ := Iff.rfl

/-- Consistency of stated units is reflexive on any `statedUnits Z z`. -/
lemma isConsistentStatedUnits_statedUnits_self {V : Type*} [DecidableEq V]
    (Z : Finset V) (z : Z → Bool) :
    IsConsistentStatedUnits (statedUnits Z z) (statedUnits Z z) := by
  intro i b₁ b₂ h₁ h₂; rw [mem_statedUnits_iff] at h₁ h₂
  obtain ⟨_, hb₁⟩ := h₁; obtain ⟨_, hb₂⟩ := h₂; exact hb₁.symm.trans hb₂

/-- Consistency of stated units is symmetric. -/
lemma isConsistentStatedUnits_symm {V : Type*} {A B : Finset (PurviewState V)}
    (h : IsConsistentStatedUnits A B) : IsConsistentStatedUnits B A :=
  fun i b₁ b₂ h₁ h₂ ↦ (h i b₂ b₁ h₂ h₁).symm

/-- A state `z : Z → Bool` attains the intrinsic-difference maximum on purview `Z` for some
minimizing bipartition `π` of `(rep, partRep)` with value `phiZ`. -/
@[expose] def IsMaxPurviewState {S : Type*} [Fintype S] [DecidableEq S]
    (M Z : Finset S) (z : Z → Bool) (rep : (Z → Bool) → ℝ)
    (partRep : MechBipartition M Z → (Z → Bool) → ℝ) (phiZ : ℝ) : Prop :=
  ∃ π : MechBipartition M Z, intrinsicDiff rep (partRep π) = phiZ ∧
    (if rep z = 0 then 0 else rep z * Real.logb 2 (rep z / partRep π z)) =
      intrinsicDiff rep (partRep π)

/-- Definitional unfolding of `InformationTheory.IsMaxPurviewState`. -/
lemma isMaxPurviewState_def {S : Type*} [Fintype S] [DecidableEq S]
    (M Z : Finset S) (z : Z → Bool) (rep : (Z → Bool) → ℝ)
    (partRep : MechBipartition M Z → (Z → Bool) → ℝ) (phiZ : ℝ) :
    IsMaxPurviewState M Z z rep partRep phiZ ↔
      ∃ π : MechBipartition M Z, intrinsicDiff rep (partRep π) = phiZ ∧
        (if rep z = 0 then 0 else rep z * Real.logb 2 (rep z / partRep π z)) =
          intrinsicDiff rep (partRep π) := Iff.rfl

/-- A pair of cause and effect purviews/states `(Zc, zc)` and `(Ze, ze)` is a congruent
maximizing pair for mechanism `M` in network state `sS` when `Zc` maximizes `mechPhiCausePurview`,
`Ze` maximizes `mechPhiEffectPurview`, `zc` and `ze` attain the intrinsic-difference maxima for
respective minimizing partitions `πc` and `πe`, and `statedUnits Zc zc`, `statedUnits Ze ze`, and
`statedUnits M (fun i ↦ sS i.1)` are pairwise consistent. -/
@[expose] def IsCongruentMaxPair {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (sS : S → Bool) (M : Finset S)
    (Zc : Finset S) (zc : Zc → Bool) (Ze : Finset S) (ze : Ze → Bool) : Prop :=
  let m : M → Bool := fun i ↦ sS i.1
  mechPhiCausePurview subS M m Zc = mechPhiC subS M m ∧
  mechPhiEffectPurview subS M m Ze = mechPhiE subS M m ∧
  IsMaxPurviewState M Zc zc (mechCauseRep subS M m Zc) (mechPartCauseRep subS M m Zc)
    (mechPhiCausePurview subS M m Zc) ∧
  IsMaxPurviewState M Ze ze (mechEffectRep subS M m Ze) (mechPartEffectRep subS M m Ze)
    (mechPhiEffectPurview subS M m Ze) ∧
  IsConsistentStatedUnits (statedUnits Zc zc) (statedUnits Ze ze) ∧
  IsConsistentStatedUnits (statedUnits Zc zc) (statedUnits M m) ∧
  IsConsistentStatedUnits (statedUnits Ze ze) (statedUnits M m)

/-- Definitional unfolding of `InformationTheory.IsCongruentMaxPair`. -/
lemma isCongruentMaxPair_def {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (sS : S → Bool) (M : Finset S)
    (Zc : Finset S) (zc : Zc → Bool) (Ze : Finset S) (ze : Ze → Bool) :
    IsCongruentMaxPair subS sS M Zc zc Ze ze ↔
      let m : M → Bool := fun i ↦ sS i.1
      mechPhiCausePurview subS M m Zc = mechPhiC subS M m ∧
      mechPhiEffectPurview subS M m Ze = mechPhiE subS M m ∧
      IsMaxPurviewState M Zc zc (mechCauseRep subS M m Zc) (mechPartCauseRep subS M m Zc)
        (mechPhiCausePurview subS M m Zc) ∧
      IsMaxPurviewState M Ze ze (mechEffectRep subS M m Ze) (mechPartEffectRep subS M m Ze)
        (mechPhiEffectPurview subS M m Ze) ∧
      IsConsistentStatedUnits (statedUnits Zc zc) (statedUnits Ze ze) ∧
      IsConsistentStatedUnits (statedUnits Zc zc) (statedUnits M m) ∧
      IsConsistentStatedUnits (statedUnits Ze ze) (statedUnits M m) := Iff.rfl

/-- Predicate expressing that `M : Finset S` is a distinction mechanism inside a substrate `subS`
in state `sS`. -/
@[expose] def IsSubDistinctionMech {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (sS : S → Bool) (M : Finset S) : Prop :=
  M.Nonempty ∧
  0 < mechPhiD subS M (fun i ↦ sS i.1) ∧
  ∃ Zc zc Ze ze, IsCongruentMaxPair subS sS M Zc zc Ze ze

/-- Definitional unfolding of `InformationTheory.IsSubDistinctionMech`. -/
lemma isSubDistinctionMech_def {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (sS : S → Bool) (M : Finset S) :
    IsSubDistinctionMech subS sS M ↔
      M.Nonempty ∧
      0 < mechPhiD subS M (fun i ↦ sS i.1) ∧
      ∃ Zc zc Ze ze, IsCongruentMaxPair subS sS M Zc zc Ze ze := Iff.rfl

/-- The finite set of all distinction mechanisms `M : Finset S` of `(subS, sS)`. -/
@[expose] def distinctionMechs {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (sS : S → Bool) : Finset (Finset S) :=
  have := Classical.decPred (IsSubDistinctionMech subS sS)
  Finset.univ.filter fun M ↦ IsSubDistinctionMech subS sS M

/-- Definitional unfolding of `InformationTheory.distinctionMechs`. -/
lemma distinctionMechs_def {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (sS : S → Bool) :
    distinctionMechs subS sS =
      have := Classical.decPred (IsSubDistinctionMech subS sS)
      Finset.univ.filter fun M ↦ IsSubDistinctionMech subS sS M := rfl

/-- Membership characterization for `InformationTheory.distinctionMechs`. -/
@[simp, grind =]
lemma mem_distinctionMechs_iff {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (sS : S → Bool) (M : Finset S) :
    M ∈ distinctionMechs subS sS ↔ IsSubDistinctionMech subS sS M := by
  simp [distinctionMechs_def]

/-- Predicate expressing that `M : Finset V` is a distinction mechanism within candidate
substrate `U : Finset V` (clamped outside `U` to `u` and evaluated at state `s`). -/
@[expose] def IsDistinctionMech {V : Type*} [DecidableEq V]
    (sub : BinarySubstrate V) (U : Finset V) (u s : V → Bool) (M : Finset V) : Prop :=
  M ⊆ U ∧ M.Nonempty ∧
    let subU := sub.condSubstrate U u
    let sU : U → Bool := fun j ↦ s j.1
    let MU := U.attach.filter (fun i ↦ i.1 ∈ M)
    0 < mechPhiD subU MU (fun i ↦ sU i.1) ∧
    ∃ Zc zc Ze ze, IsCongruentMaxPair subU sU MU Zc zc Ze ze

/-- Definitional unfolding of `InformationTheory.IsDistinctionMech`. -/
lemma isDistinctionMech_def {V : Type*} [DecidableEq V]
    (sub : BinarySubstrate V) (U : Finset V) (u s : V → Bool) (M : Finset V) :
    IsDistinctionMech sub U u s M ↔
      M ⊆ U ∧ M.Nonempty ∧
        let subU := sub.condSubstrate U u
        let sU : U → Bool := fun j ↦ s j.1
        let MU := U.attach.filter (fun i ↦ i.1 ∈ M)
        0 < mechPhiD subU MU (fun i ↦ sU i.1) ∧
        ∃ Zc zc Ze ze, IsCongruentMaxPair subU sU MU Zc zc Ze ze := Iff.rfl

/-- Correspondence between `IsDistinctionMech sub U u s M` and membership of
`U.attach.filter (fun i ↦ i.1 ∈ M)` in `distinctionMechs (sub.condSubstrate U u) (fun j ↦ s j.1)`.
-/
lemma isDistinctionMech_iff_mem_distinctionMechs {V : Type*} [DecidableEq V]
    (sub : BinarySubstrate V) (U : Finset V) (u s : V → Bool) {M : Finset V} (hMU : M ⊆ U) :
    IsDistinctionMech sub U u s M ↔
      U.attach.filter (fun i ↦ i.1 ∈ M) ∈
        distinctionMechs (sub.condSubstrate U u) (fun j ↦ s j.1) := by
  rw [isDistinctionMech_def, mem_distinctionMechs_iff, isSubDistinctionMech_def]
  have hne : (U.attach.filter (fun i ↦ i.1 ∈ M)).Nonempty ↔ M.Nonempty :=
    ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, (Finset.mem_filter.1 hx).2⟩,
     fun ⟨v, hv⟩ ↦ ⟨⟨v, hMU hv⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩⟩
  simp only [hMU, true_and, hne]

/-- Union of stated cause and effect purviews `statedUnits Zc zc ∪ statedUnits Ze ze`. -/
@[expose] def distinctionSupport {U : Type*} [DecidableEq U]
    (Zc : Finset U) (zc : Zc → Bool) (Ze : Finset U) (ze : Ze → Bool) :
    Finset (PurviewState U) :=
  statedUnits Zc zc ∪ statedUnits Ze ze

/-- Definitional unfolding of `InformationTheory.distinctionSupport`. -/
lemma distinctionSupport_def {U : Type*} [DecidableEq U]
    (Zc : Finset U) (zc : Zc → Bool) (Ze : Finset U) (ze : Ze → Bool) :
    distinctionSupport Zc zc Ze ze = statedUnits Zc zc ∪ statedUnits Ze ze := rfl

/-- A congruent selector chooses a congruent maximizing cause-effect purview pair
`(Zc, zc, Ze, ze)` for each distinction mechanism `M : Finset U` of `(sub.condSubstrate U u, sU)`.
-/
structure CongruentSelector {V : Type*} [Fintype V] [DecidableEq V]
    (sub : BinarySubstrate V) (U : Finset V) (u s : V → Bool) where
  /-- Selected cause purview for each distinction mechanism. -/
  Zc : ∀ M : Finset U,
    IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M → Finset U
  /-- Selected cause purview state for each distinction mechanism. -/
  zc : ∀ (M : Finset U)
    (hM : IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M), Zc M hM → Bool
  /-- Selected effect purview for each distinction mechanism. -/
  Ze : ∀ M : Finset U,
    IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M → Finset U
  /-- Selected effect purview state for each distinction mechanism. -/
  ze : ∀ (M : Finset U)
    (hM : IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M), Ze M hM → Bool
  /-- Congruence and maximality certificate for each chosen pair. -/
  congruent : ∀ (M : Finset U)
    (hM : IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M),
    IsCongruentMaxPair (sub.condSubstrate U u) (fun j ↦ s j.1) M
      (Zc M hM) (zc M hM) (Ze M hM) (ze M hM)

namespace CongruentSelector

variable {V : Type*} [Fintype V] [DecidableEq V]
  {sub : BinarySubstrate V} {U : Finset V} {u s : V → Bool}

/-- Every `(sub, U, u, s)` admits at least one `CongruentSelector` by classical choice over the
existential congruence witness of each distinction mechanism. -/
instance instNonempty : Nonempty (CongruentSelector sub U u s) :=
  ⟨⟨fun _ hM ↦ Classical.choose hM.2.2,
    fun _ hM ↦ Classical.choose (Classical.choose_spec hM.2.2),
    fun _ hM ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec hM.2.2)),
    fun _ hM ↦ Classical.choose
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hM.2.2))),
    fun _ hM ↦ Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hM.2.2)))⟩⟩

/-- Purview support `statedUnits Zc zc ∪ statedUnits Ze ze` assigned by `σ` to `M : Finset U`
(equal to `∅` when `M` is not a distinction mechanism). -/
@[expose] def support (σ : CongruentSelector sub U u s) (M : Finset U) : Finset (PurviewState U) :=
  have := Classical.dec (IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M)
  if hM : IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M then
    distinctionSupport (σ.Zc M hM) (σ.zc M hM) (σ.Ze M hM) (σ.ze M hM)
  else ∅

/-- Definitional unfolding of `CongruentSelector.support`. -/
lemma support_def (σ : CongruentSelector sub U u s) (M : Finset U) :
    σ.support M =
      have := Classical.dec (IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M)
      if hM : IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M then
        distinctionSupport (σ.Zc M hM) (σ.zc M hM) (σ.Ze M hM) (σ.ze M hM)
      else ∅ := rfl

/-- Evaluation of `CongruentSelector.support` on a distinction mechanism `M`. -/
@[simp, grind =]
lemma support_of_isSubDistinctionMech (σ : CongruentSelector sub U u s) {M : Finset U}
    (hM : IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M) :
    σ.support M = distinctionSupport (σ.Zc M hM) (σ.zc M hM) (σ.Ze M hM) (σ.ze M hM) := by
  rw [support_def, dite_eq_left hM]

/-- For every distinction mechanism `M`, `σ.support M` is nonempty. -/
lemma support_nonempty (σ : CongruentSelector sub U u s) {M : Finset U}
    (hM : IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M) :
    (σ.support M).Nonempty := by
  let subU := sub.condSubstrate U u
  let sU : U → Bool := fun j ↦ s j.1
  let m : M → Bool := fun i ↦ sU i.1
  have hphiE_pos : 0 < mechPhiE subU M m := lt_of_lt_of_le hM.2.1 (mechPhiD_le_mechPhiE subU M m)
  have hZe_max : mechPhiEffectPurview subU M m (σ.Ze M hM) = mechPhiE subU M m :=
    (σ.congruent M hM).2.1
  have hZe_ne : (σ.Ze M hM).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, mechPhiEffectPurview_empty] at hZe_max; linarith
  obtain ⟨j, hj⟩ := hZe_ne
  rw [support_of_isSubDistinctionMech σ hM, distinctionSupport_def]
  exact ⟨(j, σ.ze M hM ⟨j, hj⟩), Finset.mem_union_right _ ((mem_statedUnits_iff _ _ _).2 ⟨hj, rfl⟩)⟩

/-- For every distinction mechanism `M`, `0 < (σ.support M).card`. -/
lemma card_support_pos (σ : CongruentSelector sub U u s) {M : Finset U}
    (hM : IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M) :
    0 < (σ.support M).card := Finset.card_pos.2 (σ.support_nonempty hM)

end CongruentSelector

section StructurePhi

variable {V : Type*} [Fintype V] [DecidableEq V]
  {sub : BinarySubstrate V} {U : Finset V} {u s : V → Bool}

/-- Common stated-unit overlap `⋂_{M ∈ d} σ.support M` of a relation `d : Finset (Finset U)`. -/
@[expose] def relOverlap (σ : CongruentSelector sub U u s) (d : Finset (Finset U)) :
    Finset (PurviewState U) :=
  d.inf σ.support

/-- Definitional unfolding of `InformationTheory.relOverlap`. -/
lemma relOverlap_def (σ : CongruentSelector sub U u s) (d : Finset (Finset U)) :
    relOverlap σ d = d.inf σ.support := rfl

/-- Membership characterization of `d.inf σ.support` on any face `d` with `2 ≤ d.card`. -/
theorem mem_inf_support_iff_exists_face (σ : CongruentSelector sub U u s)
    {d : Finset (Finset U)} (_ : 2 ≤ d.card) (p : PurviewState U) :
    p ∈ d.inf σ.support ↔ ∀ M ∈ d, p ∈ σ.support M := Finset.mem_inf

/-- Membership characterization of `relOverlap σ d` for nonempty `d`. -/
lemma mem_relOverlap_iff (σ : CongruentSelector sub U u s) {d : Finset (Finset U)} (_ : d.Nonempty)
    (p : PurviewState U) : p ∈ relOverlap σ d ↔ ∀ M ∈ d, p ∈ σ.support M := Finset.mem_inf

/-- Relation integrated information `φ_r(d)` for a subset `d : Finset (Finset U)` of distinctions.
-/
@[expose] def relPhi (σ : CongruentSelector sub U u s) (d : Finset (Finset U)) : ℝ :=
  if h : d.Nonempty then
    let subU := sub.condSubstrate U u
    let sU : U → Bool := fun j ↦ s j.1
    ((relOverlap σ d).card : ℝ) *
      (d.inf' h fun M ↦ mechPhiD subU M (fun i ↦ sU i.1) / ((σ.support M).card : ℝ))
  else 0

/-- Definitional unfolding of `InformationTheory.relPhi`. -/
lemma relPhi_def (σ : CongruentSelector sub U u s) (d : Finset (Finset U)) :
    relPhi σ d =
      if h : d.Nonempty then
        let subU := sub.condSubstrate U u
        let sU : U → Bool := fun j ↦ s j.1
        ((relOverlap σ d).card : ℝ) *
          (d.inf' h fun M ↦ mechPhiD subU M (fun i ↦ sU i.1) / ((σ.support M).card : ℝ))
      else 0 := rfl

/-- `relPhi σ d` is nonnegative for every `d : Finset (Finset U)`. -/
lemma relPhi_nonneg (σ : CongruentSelector sub U u s) (d : Finset (Finset U)) : 0 ≤ relPhi σ d := by
  rw [relPhi_def]; split_ifs with h
  · exact mul_nonneg (Nat.cast_nonneg _) (Finset.le_inf' _ _ fun M _ ↦
      div_nonneg (mechPhiD_nonneg _ _ _) (Nat.cast_nonneg _))
  · exact le_rfl

/-- Total integrated information `Φ(σ)` of a cause-effect structure selected by `σ`. -/
@[expose] def structPhi (σ : CongruentSelector sub U u s) : ℝ :=
  let subU := sub.condSubstrate U u
  let sU : U → Bool := fun j ↦ s j.1
  (∑ M ∈ distinctionMechs subU sU, mechPhiD subU M (fun i ↦ sU i.1)) +
    ∑ d ∈ (distinctionMechs subU sU).powerset.filter Finset.Nonempty, relPhi σ d

/-- Definitional unfolding of `InformationTheory.structPhi`. -/
lemma structPhi_def (σ : CongruentSelector sub U u s) :
    structPhi σ =
      let subU := sub.condSubstrate U u
      let sU : U → Bool := fun j ↦ s j.1
      (∑ M ∈ distinctionMechs subU sU, mechPhiD subU M (fun i ↦ sU i.1)) +
        ∑ d ∈ (distinctionMechs subU sU).powerset.filter Finset.Nonempty, relPhi σ d := rfl

/-- `structPhi σ` is nonnegative for every selector `σ`. -/
lemma structPhi_nonneg (σ : CongruentSelector sub U u s) : 0 ≤ structPhi σ :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ mechPhiD_nonneg _ _ _)
    (Finset.sum_nonneg fun d _ ↦ relPhi_nonneg σ d)

end StructurePhi

/-- The range of `structPhi` across all congruent selectors `σ` is bounded above. -/
theorem bddAbove_range_structPhi {V : Type*} [Fintype V] [DecidableEq V]
    (sub : BinarySubstrate V) (U : Finset V) (u s : V → Bool) :
    BddAbove (Set.range fun σ : CongruentSelector sub U u s ↦ structPhi σ) := by
  let subU := sub.condSubstrate U u; let sU : U → Bool := fun j ↦ s j.1
  let D := distinctionMechs subU sU
  let bound : ℝ :=
    (∑ M ∈ D, mechPhiD subU M (fun i ↦ sU i.1)) +
      ∑ d ∈ D.powerset.filter Finset.Nonempty,
        if h : d.Nonempty then
          (Fintype.card (PurviewState U) : ℝ) * mechPhiD subU h.choose (fun i ↦ sU i.1)
        else 0
  refine ⟨bound, ?_⟩
  rintro _ ⟨σ, rfl⟩; dsimp only; rw [structPhi_def]; dsimp only
  refine add_le_add (le_refl _) (Finset.sum_le_sum fun d hd ↦ ?_)
  have hd_mem : d ⊆ D ∧ d.Nonempty := by simpa [Finset.mem_filter, Finset.mem_powerset] using hd
  rw [relPhi_def, dite_eq_left hd_mem.2, dite_eq_left hd_mem.2]; dsimp only
  have hM0_mem : hd_mem.2.choose ∈ d := hd_mem.2.choose_spec
  have hsupp_ge : (1 : ℝ) ≤ ((σ.support hd_mem.2.choose).card : ℝ) := by
    exact_mod_cast σ.card_support_pos ((mem_distinctionMechs_iff subU sU _).1 (hd_mem.1 hM0_mem))
  exact mul_le_mul (Nat.cast_le.2 (Finset.card_le_univ _))
    ((Finset.inf'_le _ hM0_mem).trans (div_le_self (mechPhiD_nonneg _ _ _) hsupp_ge))
    (Finset.le_inf' _ _ fun M _ ↦ div_nonneg (mechPhiD_nonneg _ _ _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

/-- System-level integrated information `Φ_max` of subsystem `U` with background state `u` and
current state `s`, defined as the supremum of `structPhi σ` over all congruent selectors `σ`. -/
@[expose] def PhiMax {V : Type*} [Fintype V] [DecidableEq V]
    (sub : BinarySubstrate V) (U : Finset V) (u s : V → Bool) : ℝ :=
  sSup (Set.range fun σ : CongruentSelector sub U u s ↦ structPhi σ)

/-- Definitional unfolding of `InformationTheory.PhiMax`. -/
lemma PhiMax_def {V : Type*} [Fintype V] [DecidableEq V]
    (sub : BinarySubstrate V) (U : Finset V) (u s : V → Bool) :
    PhiMax sub U u s = sSup (Set.range fun σ : CongruentSelector sub U u s ↦ structPhi σ) := rfl

/-- Every congruent selector `σ` bounds `PhiMax` from below. -/
theorem structPhi_le_phiMax {V : Type*} [Fintype V] [DecidableEq V]
    {sub : BinarySubstrate V} {U : Finset V} {u s : V → Bool}
    (σ : CongruentSelector sub U u s) : structPhi σ ≤ PhiMax sub U u s :=
  le_csSup (bddAbove_range_structPhi sub U u s) ⟨σ, rfl⟩

/-- `PhiMax` is always nonnegative. -/
lemma phiMax_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (sub : BinarySubstrate V) (U : Finset V) (u s : V → Bool) : 0 ≤ PhiMax sub U u s := by
  obtain ⟨σ⟩ := (inferInstance : Nonempty (CongruentSelector sub U u s))
  exact le_trans (structPhi_nonneg σ) (structPhi_le_phiMax σ)

end DistinctionsAndRelations

/-! ### 5. Common-Stated-Unit Lower Bound on PhiMax -/

section CommonUnitBound

/-- Number of subsets of cardinality at least `2` in a finite set `F` equals
`2 ^ F.card - 1 - F.card`. -/
theorem card_powerset_filter_two_le {α : Type*} (F : Finset α) :
    (F.powerset.filter (fun d ↦ 2 ≤ d.card)).card = 2 ^ F.card - 1 - F.card := by
  classical
  have hsub_small : ({∅} ∪ F.image singleton : Finset (Finset α)) ⊆ F.powerset := by
    intro d hd; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_powerset] at hd ⊢
    rcases hd with rfl | ⟨x, hx, rfl⟩
    · exact Finset.empty_subset F
    · exact Finset.singleton_subset_iff.2 hx
  have hdiff_eq :
      F.powerset.filter (fun d ↦ 2 ≤ d.card) = F.powerset \ ({∅} ∪ F.image singleton) := by
    ext d; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_powerset]
    refine ⟨fun ⟨hsub, hge⟩ ↦ ⟨hsub, by rintro (rfl | ⟨x, _, rfl⟩) <;> simp at hge⟩,
      fun ⟨hsub, hnot⟩ ↦ ⟨hsub, ?_⟩⟩
    by_contra hlt; rcases (by omega : d.card = 0 ∨ d.card = 1) with h0 | h1
    · exact hnot (Or.inl (Finset.card_eq_zero.1 h0))
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1
      exact hnot (Or.inr ⟨x, hsub (Finset.mem_singleton_self x), rfl⟩)
  have hdisj : Disjoint ({∅} : Finset (Finset α)) (F.image singleton) := by
    rw [Finset.disjoint_left]; intro d h0 h1
    simp only [Finset.mem_singleton, Finset.mem_image] at h0 h1
    rcases h1 with ⟨x, _, rfl⟩; exact Finset.singleton_ne_empty x h0
  rw [hdiff_eq, Finset.card_sdiff_of_subset hsub_small, Finset.card_union_of_disjoint hdisj,
    Finset.card_singleton, Finset.card_image_of_injective _ Finset.singleton_injective,
    Finset.card_powerset]; omega

/-- Common-stated-unit lower bound on `PhiMax`: if a family `F` of distinction mechanisms in `U`
all share a stated unit `p : PurviewState U` in every congruent maximizing support with normalized
integrated information at least `c > 0`, then `((2 ^ F.card - 1 - F.card : ℕ) : ℝ) * c ≤ PhiMax`. -/
theorem le_phiMax_of_statedUnit_family {V : Type*} [Fintype V] [DecidableEq V]
    (sub : BinarySubstrate V) (U : Finset V) (u s : V → Bool)
    (F : Finset (Finset U)) (p : PurviewState U) (c : ℝ) (hc : 0 < c)
    (hF_dist : ∀ M ∈ F, M ∈ distinctionMechs (sub.condSubstrate U u) (fun j ↦ s j.1))
    (hF_prop : ∀ M ∈ F, ∀ Zc zc Ze ze,
      IsCongruentMaxPair (sub.condSubstrate U u) (fun j ↦ s j.1) M Zc zc Ze ze →
        p ∈ distinctionSupport Zc zc Ze ze ∧
        c ≤ mechPhiD (sub.condSubstrate U u) M (fun i ↦ s i.1) /
          ((distinctionSupport Zc zc Ze ze).card : ℝ)) :
    ((2 ^ F.card - 1 - F.card : ℕ) : ℝ) * c ≤ PhiMax sub U u s := by
  obtain ⟨σ⟩ := (inferInstance : Nonempty (CongruentSelector sub U u s))
  refine le_trans ?_ (structPhi_le_phiMax σ)
  let subU := sub.condSubstrate U u; let sU : U → Bool := fun j ↦ s j.1
  let D := distinctionMechs subU sU; let F₂ := F.powerset.filter (fun d ↦ 2 ≤ d.card)
  have hF₂_sub : F₂ ⊆ D.powerset.filter Finset.Nonempty := by
    intro d hd; simp only [F₂, Finset.mem_filter, Finset.mem_powerset] at hd ⊢
    exact ⟨fun M hMd ↦ hF_dist M (hd.1 hMd), Finset.card_pos.1 (by omega)⟩
  have hterm_ge : ∀ d ∈ F₂, c ≤ relPhi σ d := by
    intro d hd; simp only [F₂, Finset.mem_filter, Finset.mem_powerset] at hd
    have hd_ne : d.Nonempty := Finset.card_pos.1 (by omega)
    have hM_prop : ∀ M ∈ d, p ∈ σ.support M ∧
        c ≤ mechPhiD subU M (fun i ↦ sU i.1) / ((σ.support M).card : ℝ) := by
      intro M hMd
      have hM_dist : IsSubDistinctionMech subU sU M :=
        (mem_distinctionMechs_iff subU sU M).1 (hF_dist M (hd.1 hMd))
      rw [CongruentSelector.support_of_isSubDistinctionMech σ hM_dist]
      exact hF_prop M (hd.1 hMd) _ _ _ _ (σ.congruent M hM_dist)
    have hov_ge : (1 : ℝ) ≤ ((relOverlap σ d).card : ℝ) := by
      exact_mod_cast Finset.card_pos.2
        ⟨p, (mem_relOverlap_iff σ hd_ne p).2 fun M hM ↦ (hM_prop M hM).1⟩
    have hinf_ge :
        c ≤ d.inf' hd_ne fun M ↦ mechPhiD subU M (fun i ↦ sU i.1) / ((σ.support M).card : ℝ) :=
      Finset.le_inf' _ _ fun M hM ↦ (hM_prop M hM).2
    rw [relPhi_def, dite_eq_left hd_ne]
    calc c = 1 * c := (one_mul c).symm
      _ ≤ ((relOverlap σ d).card : ℝ) *
            (d.inf' hd_ne fun M ↦ mechPhiD subU M (fun i ↦ sU i.1) / ((σ.support M).card : ℝ)) :=
          mul_le_mul hov_ge hinf_ge hc.le (Nat.cast_nonneg _)
  have hsum_F₂ : ((2 ^ F.card - 1 - F.card : ℕ) : ℝ) * c ≤ ∑ d ∈ F₂, relPhi σ d := by
    rw [← card_powerset_filter_two_le F, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hterm_ge
  have hsum_D : ∑ d ∈ F₂, relPhi σ d ≤ ∑ d ∈ D.powerset.filter Finset.Nonempty, relPhi σ d :=
    Finset.sum_le_sum_of_subset_of_nonneg hF₂_sub fun d _ _ ↦ relPhi_nonneg σ d
  rw [structPhi_def]; dsimp only
  linarith [Finset.sum_nonneg (s := D) (f := fun M ↦ mechPhiD subU M (fun i ↦ sU i.1))
    (fun M _ ↦ mechPhiD_nonneg _ _ _)]

end CommonUnitBound

/-! ### 6. Two-Unit Copy-Gate Distinction Witness -/

section Witnesses

private lemma singleton_bipartition_cases {U : Type*} [DecidableEq U] {a b : U}
    (π : MechBipartition ({a} : Finset U) ({b} : Finset U)) :
    π = { M₁ := {a}, M₂ := ∅, Z₁ := ∅, Z₂ := {b},
          disjoint_M := Finset.disjoint_empty_right _, union_M := Finset.union_empty _,
          disjoint_Z := Finset.disjoint_empty_left _, union_Z := Finset.empty_union _,
          nonempty_left := Or.inl (Finset.singleton_nonempty a),
          nonempty_right := Or.inr (Finset.singleton_nonempty b) } ∨
    π = { M₁ := ∅, M₂ := {a}, Z₁ := {b}, Z₂ := ∅,
          disjoint_M := Finset.disjoint_empty_left _, union_M := Finset.empty_union _,
          disjoint_Z := Finset.disjoint_empty_right _, union_Z := Finset.union_empty _,
          nonempty_left := Or.inr (Finset.singleton_nonempty b),
          nonempty_right := Or.inl (Finset.singleton_nonempty a) } := by
  have heq_sing : ∀ {x y : U} {S : Finset U}, y ∈ S → S ⊆ {x} → S = {x} := fun hy hsub ↦
    Finset.eq_singleton_iff_unique_mem.2
      ⟨(Finset.mem_singleton.1 (hsub hy)) ▸ hy, fun z hz ↦ Finset.mem_singleton.1 (hsub hz)⟩
  have hdisj_empty : ∀ {x : U} {A B : Finset U}, Disjoint A B → A = {x} → B ⊆ {x} → B = ∅ :=
    fun hdisj hA hsub ↦ Finset.eq_empty_of_forall_notMem fun z hz ↦ Finset.disjoint_left.1 hdisj
      (by rw [hA, Finset.mem_singleton]; exact Finset.mem_singleton.1 (hsub hz)) hz
  by_cases ha : a ∈ π.M₁
  · left; have hM₁ := heq_sing ha π.subset_M_left
    have hM₂ := hdisj_empty π.disjoint_M hM₁ π.subset_M_right
    obtain ⟨z, hz⟩ : π.Z₂.Nonempty := π.nonempty_right.resolve_left (by simp [hM₂])
    have hZ₂ := heq_sing hz π.subset_Z_right
    exact MechBipartition.ext hM₁ hM₂ (hdisj_empty π.disjoint_Z.symm hZ₂ π.subset_Z_left) hZ₂
  · right; have hM₁ : π.M₁ = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦
      ha (Finset.mem_singleton.1 (π.subset_M_left hx) ▸ hx)
    have hM₂ : π.M₂ = {a} := by
      have hu := π.union_M; rw [hM₁, Finset.empty_union] at hu; exact hu
    obtain ⟨z, hz⟩ : π.Z₁.Nonempty := π.nonempty_left.resolve_left (by simp [hM₁])
    have hZ₁ := heq_sing hz π.subset_Z_left
    exact MechBipartition.ext hM₁ hM₂ hZ₁ (hdisj_empty π.disjoint_Z hZ₁ π.subset_Z_right)

private lemma copy2_unit_distinction
    {U : Finset (Fin 2)} (subU : BinarySubstrate U) (a b : U) (hab : a ≠ b)
    (huniv_U : (Finset.univ : Finset U) = {a, b}) (hcard_U : Fintype.card U = 2)
    (htpm_a : ∀ x : U → Bool, subU.tpm a x = if x b then 1 else 0)
    (htpm_b : ∀ x : U → Bool, subU.tpm b x = if x a then 1 else 0) :
    mechPhiD subU {a} (fun _ ↦ true) = 1 ∧
      IsCongruentMaxPair subU (fun _ ↦ true) {a} {b} (fun _ ↦ true) {b} (fun _ ↦ true) := by
  let sU : U → Bool := fun _ ↦ true
  let eU : (U → Bool) ≃ Bool × Bool :=
    { toFun := fun x ↦ (x a, x b), invFun := fun p j ↦ if j = a then p.1 else p.2,
      left_inv := fun x ↦ by
        funext j; have hj : j ∈ ({a, b} : Finset U) := huniv_U ▸ Finset.mem_univ j
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> simp [hab.symm],
      right_inv := fun p ↦ by ext <;> simp [hab.symm] }
  let eSing : ∀ u : U, (({u} : Finset U) → Bool) ≃ Bool := fun u ↦
    { toFun := fun w ↦ w ⟨u, Finset.mem_singleton_self u⟩, invFun := fun c _ ↦ c,
      left_inv := fun w ↦ by
        funext j; rcases j with ⟨v, hv⟩; rw [Finset.mem_singleton] at hv; subst hv; rfl,
      right_inv := fun _ ↦ rfl }
  let ePair : (({a, b} : Finset U) → Bool) ≃ Bool × Bool :=
    { toFun := fun w ↦ (w ⟨a, Finset.mem_insert_self a {b}⟩,
        w ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩),
      invFun := fun p j ↦ if j.1 = a then p.1 else p.2,
      left_inv := fun w ↦ by
        funext j; rcases j with ⟨v, hv⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp [hab.symm],
      right_inv := fun p ↦ by ext <;> simp [hab.symm] }
  have hall_sing : ∀ (u : U) (p : U → Bool) (c : Bool),
      (∀ i : ({u} : Finset U), p i.1 = c) ↔ p u = c := fun u p c ↦
    ⟨fun h ↦ h ⟨u, Finset.mem_singleton_self u⟩,
     fun h i ↦ by rcases i with ⟨v, hv⟩; rw [Finset.mem_singleton] at hv; subst hv; exact h⟩
  have hsum_sing : ∀ (u : U) (c : Bool) (g : (U → Bool) → ℝ),
      ((1 / 2 : ℝ) ^ (Fintype.card U - ({u} : Finset U).card)) *
        ∑ x ∈ agreeSet ({u} : Finset U) (fun _ ↦ c), g x =
      (1 / 2 : ℝ) * ∑ p₁ : Bool, ∑ p₂ : Bool,
        if (if u = a then p₁ else p₂) = c then g (eU.symm (p₁, p₂)) else 0 := by
    intro u c g; rw [agreeSet_def, Finset.sum_filter]; simp only [Finset.card_singleton, hcard_U]
    rw [← eU.symm.sum_comp (fun x : U → Bool ↦
      if ∀ i : ({u} : Finset U), x i.1 = c then g x else 0)]
    simp_rw [hall_sing]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, eU, Equiv.coe_fn_symm_mk]; norm_num
  have heff_empty : ∀ u : U, (u = a ∨ u = b) →
      mechUnitEffectTpm subU ∅ (fun _ ↦ true) u = 1 / 2 := by
    intro u hu; rw [mechUnitEffectTpm_def]
    have hagg : agreeSet (∅ : Finset U) (fun _ ↦ true) = Finset.univ := by ext x; simp
    rw [hagg, Finset.card_empty, tsub_zero, hcard_U,
      ← eU.symm.sum_comp (fun x : U → Bool ↦ subU.tpm u x)]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, eU, Equiv.coe_fn_symm_mk]
    rcases hu with rfl | rfl
    · simp only [htpm_a, hab.symm, ↓reduceIte]; norm_num
    · simp only [htpm_b, ↓reduceIte]; norm_num
  have heff_a_a : mechUnitEffectTpm subU {a} (fun _ ↦ true) a = 1 / 2 := by
    rw [mechUnitEffectTpm_def, hsum_sing]; simp [htpm_a, eU, hab.symm]
  have heff_a_b : mechUnitEffectTpm subU {a} (fun _ ↦ true) b = 1 := by
    rw [mechUnitEffectTpm_def, hsum_sing]; simp [htpm_b, eU]
  let πab : MechBipartition ({a} : Finset U) ({b} : Finset U) :=
    { M₁ := {a}, M₂ := ∅, Z₁ := ∅, Z₂ := {b}, disjoint_M := Finset.disjoint_empty_right _,
      union_M := Finset.union_empty _, disjoint_Z := Finset.disjoint_empty_left _,
      union_Z := Finset.empty_union _, nonempty_left := Or.inl (Finset.singleton_nonempty a),
      nonempty_right := Or.inr (Finset.singleton_nonempty b) }
  let πaa : MechBipartition ({a} : Finset U) ({a} : Finset U) :=
    { M₁ := {a}, M₂ := ∅, Z₁ := ∅, Z₂ := {a}, disjoint_M := Finset.disjoint_empty_right _,
      union_M := Finset.union_empty _, disjoint_Z := Finset.disjoint_empty_left _,
      union_Z := Finset.empty_union _, nonempty_left := Or.inl (Finset.singleton_nonempty a),
      nonempty_right := Or.inr (Finset.singleton_nonempty a) }
  let πab2 : MechBipartition ({a} : Finset U) ({a, b} : Finset U) :=
    { M₁ := {a}, M₂ := ∅, Z₁ := {b}, Z₂ := {a}, disjoint_M := Finset.disjoint_empty_right _,
      union_M := Finset.union_empty _, disjoint_Z := Finset.disjoint_singleton.2 hab.symm,
      union_Z := Finset.union_comm _ _, nonempty_left := Or.inl (Finset.singleton_nonempty a),
      nonempty_right := Or.inr (Finset.singleton_nonempty a) }
  have hres_true : ∀ (A B : Finset U) (h : B ⊆ A),
      restrictSub h (fun _ : A ↦ true) = fun _ : B ↦ true := fun _ _ _ ↦ rfl
  have hda : ((default : ({a} : Finset U)) : U) = a :=
    Finset.mem_singleton.1 (default : ({a} : Finset U)).2
  have hdb : ((default : ({b} : Finset U)) : U) = b :=
    Finset.mem_singleton.1 (default : ({b} : Finset U)).2
  have hpart_eff_ab : ∀ π : MechBipartition ({a} : Finset U) ({b} : Finset U),
      mechPartEffectRep subU {a} (fun _ ↦ true) {b} π = fun _ ↦ 1 / 2 := by
    intro π; funext y
    have h1 : mechUnitEffectTpm subU ∅ (fun _ ↦ true) (default : ({b} : Finset U)).1 = 1 / 2 := by
      rw [hdb]; exact heff_empty b (Or.inr rfl)
    rcases singleton_bipartition_cases π with rfl | rfl <;>
      · simp only [mechPartEffectRep_def, mechEffectRep_def, hres_true, Fintype.prod_empty,
          Fintype.prod_unique, restrictSub_apply, one_mul, mul_one]; rw [h1]
        cases y default <;> norm_num
  have heff_rep_ab : ∀ y : ({b} : Finset U) → Bool,
      mechEffectRep subU {a} (fun _ ↦ true) {b} y =
        if y ⟨b, Finset.mem_singleton_self b⟩ then 1 else 0 := by
    intro y
    have h1 : mechUnitEffectTpm subU {a} (fun _ ↦ true) (default : ({b} : Finset U)).1 = 1 := by
      rw [hdb]; exact heff_a_b
    simp only [mechEffectRep_def, Fintype.prod_unique]
    rw [h1, show y default = y ⟨b, Finset.mem_singleton_self b⟩ from
      congr_arg y (Subsingleton.elim _ _)]
    cases y ⟨b, Finset.mem_singleton_self b⟩ <;> norm_num
  have hid_dirac_b : ∀ f : (({b} : Finset U) → Bool) → ℝ,
      (∀ w, f w = if w ⟨b, Finset.mem_singleton_self b⟩ then 1 else 0) →
      intrinsicDiff f (fun _ : ({b} : Finset U) → Bool ↦ 1 / 2) = 1 := by
    intro f hf
    have hid1 := intrinsicDiff_dirac_two_pow f (fun _ : ({b} : Finset U) → Bool ↦ 1 / 2)
      (fun _ ↦ true) 1 (by simp [hf]) (fun y hy ↦ ?_) (by norm_num)
    · simpa using hid1
    · have hval : y ⟨b, Finset.mem_singleton_self b⟩ = false := by
        cases hb : y ⟨b, Finset.mem_singleton_self b⟩
        · rfl
        · exfalso; apply hy; funext j; rcases j with ⟨v, hv⟩
          rw [Finset.mem_singleton] at hv; subst hv; exact hb
      simp [hf, hval]
  have hid_eff_ab := hid_dirac_b _ heff_rep_ab
  have hphiE_ab : mechPhiEffectPurview subU {a} (fun _ ↦ true) {b} = 1 := by
    rw [mechPhiEffectPurview_def, dite_eq_left ⟨πab⟩]
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ πab)).trans
        (by rw [hpart_eff_ab πab]; exact hid_eff_ab.le))
      (Finset.le_inf' _ _ fun π _ ↦ by rw [hpart_eff_ab π]; exact hid_eff_ab.ge)
  have hZ_cases : ∀ Z : Finset U, Z = ∅ ∨ Z = {a} ∨ Z = {b} ∨ Z = {a, b} := by
    have hmem : ∀ x : U, x = a ∨ x = b := fun x ↦ by
      have hx : x ∈ ({a, b} : Finset U) := huniv_U ▸ Finset.mem_univ x; simpa using hx
    intro Z; by_cases haZ : a ∈ Z <;> by_cases hbZ : b ∈ Z
    · right; right; right; ext x; rcases hmem x with rfl | rfl <;> simp [haZ, hbZ]
    · right; left; ext x; rcases hmem x with rfl | rfl <;> simp [haZ, hbZ, hab.symm]
    · right; right; left; ext x; rcases hmem x with rfl | rfl <;> simp [haZ, hbZ, hab]
    · left; ext x; rcases hmem x with rfl | rfl <;> simp [haZ, hbZ]
  have hphiE_eq : mechPhiE subU {a} (fun _ ↦ true) = 1 := by
    refine le_antisymm ?_ (hphiE_ab ▸ mechPhiEffectPurview_le_mechPhiE subU {a} _ {b})
    rw [mechPhiE_def]; refine Finset.sup'_le _ _ fun Z _ ↦ ?_
    rcases hZ_cases Z with rfl | rfl | rfl | rfl
    · simp
    · refine le_trans (mechPhiEffectPurview_le subU {a} _ {a} πaa) ?_
      have heq : mechEffectRep subU {a} (fun _ ↦ true) {a} =
          mechPartEffectRep subU {a} (fun _ ↦ true) {a} πaa := by
        funext y; simp [mechEffectRep_def, mechPartEffectRep_def, πaa, hres_true, heff_a_a,
          heff_empty a (Or.inl rfl)]
      rw [heq, intrinsicDiff_self]; norm_num
    · rw [hphiE_ab]
    · refine le_trans (mechPhiEffectPurview_le subU {a} _ {a, b} πab2) ?_
      have heq : mechEffectRep subU {a} (fun _ ↦ true) {a, b} =
          mechPartEffectRep subU {a} (fun _ ↦ true) {a, b} πab2 := by
        funext y
        have h1 : mechUnitEffectTpm subU ∅ (fun _ ↦ true) (default : ({a} : Finset U)).1 = 1 / 2 :=
          hda ▸ heff_empty a (Or.inl rfl)
        have h2 : mechUnitEffectTpm subU {a} (fun _ ↦ true) (default : ({b} : Finset U)).1 = 1 :=
          hdb ▸ heff_a_b
        simp only [mechEffectRep_def, mechPartEffectRep_def, πab2, hres_true, Fintype.prod_unique,
          restrictSub_apply]
        rw [h1, h2, Finset.univ_eq_attach, Finset.attach_insert,
          Finset.prod_insert (by simp [hab.symm]),
          Finset.prod_image (fun x _ z _ h ↦ Subtype.ext (Subtype.mk.inj h)),
          ← Finset.univ_eq_attach, Fintype.prod_unique, h2, heff_a_a]
        cases y ⟨b, Finset.mem_insert_of_mem (default : ({b} : Finset U)).2⟩ <;> norm_num
      rw [heq, intrinsicDiff_self]; norm_num
  have hlik_a_b : ∀ xZ : ({b} : Finset U) → Bool,
      mechUnitCauseLik subU a true {b} xZ =
        if xZ ⟨b, Finset.mem_singleton_self b⟩ then 1 else 0 := by
    intro xZ; rw [mechUnitCauseLik_def, show xZ = fun _ ↦ xZ ⟨b, Finset.mem_singleton_self b⟩ from
      funext fun j ↦ congr_arg xZ (Subsingleton.elim _ _), hsum_sing]
    simp [BinarySubstrate.unitProb_true, htpm_a, eU, hab.symm]
  have hlik_a_a : ∀ xZ : ({a} : Finset U) → Bool, mechUnitCauseLik subU a true {a} xZ = 1 / 2 := by
    intro xZ; rw [mechUnitCauseLik_def, show xZ = fun _ ↦ xZ ⟨a, Finset.mem_singleton_self a⟩ from
      funext fun j ↦ congr_arg xZ (Subsingleton.elim _ _), hsum_sing]
    simp [BinarySubstrate.unitProb_true, htpm_a, eU, hab.symm]
  have hcause_ab : ∀ xZ : ({b} : Finset U) → Bool,
      mechCauseRep subU {a} (fun _ ↦ true) {b} xZ =
        if xZ ⟨b, Finset.mem_singleton_self b⟩ then 1 else 0 := by
    intro xZ; rw [mechCauseRep_def, ← Equiv.sum_comp (eSing b).symm
      (fun w ↦ mechCauseRaw subU {a} (fun _ ↦ true) {b} w)]
    simp [mechCauseRaw_def, hlik_a_b, eSing]
  have hcause_const : ∀ (M : Finset U) (u : U) (c : ℝ), c ≠ 0 →
      (∀ w : ({u} : Finset U) → Bool, mechCauseRaw subU M (fun _ ↦ true) {u} w = c) →
      ∀ xZ : ({u} : Finset U) → Bool, mechCauseRep subU M (fun _ ↦ true) {u} xZ = 1 / 2 := by
    intro M u c hc hraw xZ; rw [mechCauseRep_def]; simp_rw [hraw]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
      Finset.card_singleton, Fintype.card_bool, pow_one, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hc]
  have hcause_empty_b := hcause_const ∅ b 1 one_ne_zero (fun _ ↦ by simp [mechCauseRaw_def])
  have hcause_empty_a := hcause_const ∅ a 1 one_ne_zero (fun _ ↦ by simp [mechCauseRaw_def])
  have hcause_aa :=
    hcause_const {a} a (1 / 2) (by norm_num) (fun w ↦ by simp [mechCauseRaw_def, hlik_a_a])
  have hcause_both : ∀ xZ : ({a, b} : Finset U) → Bool,
      mechCauseRep subU {a} (fun _ ↦ true) {a, b} xZ =
        if xZ ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩ then 1 / 2 else 0 := by
    intro xZ
    have hlik : ∀ w : ({a, b} : Finset U) → Bool, mechUnitCauseLik subU a true {a, b} w =
        if w ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩ then 1 else 0 := by
      intro w; rw [mechUnitCauseLik_def]
      simp only [Finset.card_pair hab, hcard_U, tsub_self, pow_zero, one_mul]
      have hagg_w : agreeSet ({a, b} : Finset U) w =
          {fun j ↦ if hj : j ∈ ({a, b} : Finset U) then w ⟨j, hj⟩ else false} := by
        ext x; simp only [mem_agreeSet_iff, Finset.mem_singleton]
        refine ⟨fun hx ↦ funext fun j ↦ ?_, fun h i ↦ by rw [h]; simp [i.2]⟩
        have hj : j ∈ ({a, b} : Finset U) := huniv_U ▸ Finset.mem_univ j; simp [hj, hx ⟨j, hj⟩]
      rw [hagg_w, Finset.sum_singleton]
      simp [BinarySubstrate.unitProb_def, BinarySubstrate.probBit_def, htpm_a]
    rw [mechCauseRep_def, ← Equiv.sum_comp ePair.symm
      (fun w ↦ mechCauseRaw subU {a} (fun _ ↦ true) {a, b} w)]
    simp_rw [mechCauseRaw_def, Fintype.prod_unique, hda, hlik]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, ePair, Equiv.coe_fn_symm_mk, hab.symm,
      ↓reduceIte]
    cases xZ ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩ <;> norm_num
  have hcause_null : ∀ (M : Finset U) (xZ : (∅ : Finset U) → Bool),
      mechCauseRep subU M (fun _ ↦ true) ∅ xZ = 1 := by
    intro M xZ; rw [mechCauseRep_def]
    have hraw0 : ∀ w : (∅ : Finset U) → Bool, mechCauseRaw subU M (fun _ ↦ true) ∅ w ≠ 0 := by
      intro w; simp only [mechCauseRaw_def, ne_eq, Finset.prod_eq_zero_iff, Finset.mem_univ,
        true_and, not_exists]; intro i; rw [mechUnitCauseLik_def]
      have hagg0 : agreeSet (∅ : Finset U) w = Finset.univ := by ext x; simp
      rw [hagg0, Finset.card_empty, tsub_zero, hcard_U,
        ← eU.symm.sum_comp (fun x : U → Bool ↦ subU.unitProb i.1 x true)]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, BinarySubstrate.unitProb_true,
        eU, Equiv.coe_fn_symm_mk]
      have hi : i.1 ∈ ({a, b} : Finset U) := huniv_U ▸ Finset.mem_univ i.1
      rcases Finset.mem_insert.1 hi with hia | hib
      · rw [hia]; simp only [htpm_a, hab.symm, ↓reduceIte]; norm_num
      · rw [Finset.mem_singleton.1 hib]; simp only [htpm_b, ↓reduceIte]; norm_num
    have hsum : (∑ w : (∅ : Finset U) → Bool, mechCauseRaw subU M (fun _ ↦ true) ∅ w) =
        mechCauseRaw subU M (fun _ ↦ true) ∅ xZ := by
      rw [← Finset.sum_singleton (f := fun w ↦ mechCauseRaw subU M (fun _ ↦ true) ∅ w) xZ]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext w; exact ⟨fun _ ↦ Finset.mem_singleton.2
        (funext fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)), fun _ ↦ Finset.mem_univ w⟩
    rw [hsum, div_self (hraw0 xZ)]
  have hpart_cause_ab : ∀ π : MechBipartition ({a} : Finset U) ({b} : Finset U),
      mechPartCauseRep subU {a} (fun _ ↦ true) {b} π = fun _ ↦ 1 / 2 := by
    intro π; funext xZ; rcases singleton_bipartition_cases π with rfl | rfl <;>
      simp [mechPartCauseRep_def, hres_true, hcause_null, hcause_empty_b]
  have hid_cause_ab := hid_dirac_b _ hcause_ab
  have hphiC_ab : mechPhiCausePurview subU {a} (fun _ ↦ true) {b} = 1 := by
    rw [mechPhiCausePurview_def, dite_eq_left ⟨πab⟩]
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ πab)).trans
        (by rw [hpart_cause_ab πab]; exact hid_cause_ab.le))
      (Finset.le_inf' _ _ fun π _ ↦ by rw [hpart_cause_ab π]; exact hid_cause_ab.ge)
  have hphiC_eq : mechPhiC subU {a} (fun _ ↦ true) = 1 := by
    refine le_antisymm ?_ (hphiC_ab ▸ mechPhiCausePurview_le_mechPhiC subU {a} _ {b})
    rw [mechPhiC_def]; refine Finset.sup'_le _ _ fun Z _ ↦ ?_
    rcases hZ_cases Z with rfl | rfl | rfl | rfl
    · simp
    · refine (mechPhiCausePurview_le subU {a} _ {a} πaa).trans ?_
      have heq : mechCauseRep subU {a} (fun _ ↦ true) {a} =
          mechPartCauseRep subU {a} (fun _ ↦ true) {a} πaa := by
        funext xZ; rw [mechPartCauseRep_def, hres_true, hres_true, hcause_aa xZ,
          hcause_empty_a _, hcause_null, one_mul]
      rw [heq, intrinsicDiff_self]; norm_num
    · rw [hphiC_ab]
    · refine (mechPhiCausePurview_le subU {a} _ {a, b} πab2).trans ?_
      have heq : mechCauseRep subU {a} (fun _ ↦ true) {a, b} =
          mechPartCauseRep subU {a} (fun _ ↦ true) {a, b} πab2 := by
        funext xZ; rw [mechPartCauseRep_def, hres_true, hres_true, hcause_both xZ,
          hcause_ab _, hcause_empty_a _]
        by_cases hb : xZ ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩ = true <;>
          simp [restrictSub_apply, hb]
      rw [heq, intrinsicDiff_self]; norm_num
  have hphiD : mechPhiD subU {a} (fun _ ↦ true) = 1 := by
    rw [mechPhiD_def, hphiE_eq, hphiC_eq, min_self]
  refine ⟨hphiD, hphiC_ab.trans hphiC_eq.symm, hphiE_ab.trans hphiE_eq.symm,
    ⟨πab, by rw [hpart_cause_ab πab]; exact hid_cause_ab.trans hphiC_ab.symm, ?_⟩,
    ⟨πab, by rw [hpart_eff_ab πab]; exact hid_eff_ab.trans hphiE_ab.symm, ?_⟩, ?_, ?_, ?_⟩
  · rw [hpart_cause_ab πab, hid_cause_ab,
      show mechCauseRep subU {a} (fun _ ↦ true) {b} (fun _ ↦ true) = 1 by simp [hcause_ab],
      ite_eq_right one_ne_zero]; norm_num
  · rw [hpart_eff_ab πab, hid_eff_ab,
      show mechEffectRep subU {a} (fun _ ↦ true) {b} (fun _ ↦ true) = 1 by simp [heff_rep_ab],
      ite_eq_right one_ne_zero]; norm_num
  · intro i b₁ b₂ h₁ h₂; simp only [mem_statedUnits_iff] at h₁ h₂; exact h₁.2.symm.trans h₂.2
  · intro i b₁ b₂ h₁ h₂; simp only [mem_statedUnits_iff] at h₁ h₂; exact h₁.2.symm.trans h₂.2
  · intro i b₁ b₂ h₁ h₂; simp only [mem_statedUnits_iff] at h₁ h₂; exact h₁.2.symm.trans h₂.2

/-- Non-vacuous two-unit copy-gate witness: in a symmetric deterministic copy loop
`F s i = s (i + 1)` on `Fin 2` in the all-`true` state, both singleton mechanisms `{0}` and
`{1}` are distinction mechanisms with `φ_d = 1` and congruent purview `{1}` (resp. `{0}`), and
`2 ≤ PhiMax`. -/
theorem twoUnit_copy_distinction_witness :
    let F : (Fin 2 → Bool) → (Fin 2 → Bool) := fun s i ↦ s (i + 1)
    let sub := BinarySubstrate.ofDeterministic F
    let U : Finset (Fin 2) := Finset.univ
    let u : Fin 2 → Bool := fun _ ↦ true; let s : Fin 2 → Bool := fun _ ↦ true
    let u₀ : U := ⟨0, Finset.mem_univ 0⟩; let u₁ : U := ⟨1, Finset.mem_univ 1⟩
    IsDistinctionMech sub U u s {0} ∧ IsDistinctionMech sub U u s {1} ∧
      mechPhiD (sub.condSubstrate U u) {u₀} (fun _ ↦ true) = 1 ∧
      mechPhiD (sub.condSubstrate U u) {u₁} (fun _ ↦ true) = 1 ∧
      IsCongruentMaxPair (sub.condSubstrate U u) (fun _ ↦ true) {u₀}
        {u₁} (fun _ ↦ true) {u₁} (fun _ ↦ true) ∧
      2 ≤ PhiMax sub U u s := by
  intro F sub U u s u₀ u₁
  let subU := sub.condSubstrate U u; let sU : U → Bool := fun _ ↦ true
  have hu₀_ne_u₁ : u₀ ≠ u₁ := by decide
  have huniv_U₀ : (Finset.univ : Finset U) = {u₀, u₁} := by
    ext ⟨v, _⟩; fin_cases v <;> simp [u₀, u₁]
  have huniv_U₁ : (Finset.univ : Finset U) = {u₁, u₀} := huniv_U₀.trans (Finset.pair_comm _ _)
  have hcard_U : Fintype.card U = 2 := by simp [U]
  have htpm_u₀ : ∀ x : U → Bool, subU.tpm u₀ x = if x u₁ then 1 else 0 := fun x ↦ by
    simp [subU, sub, F, u₀, u₁, U]
  have htpm_u₁ : ∀ x : U → Bool, subU.tpm u₁ x = if x u₀ then 1 else 0 := fun x ↦ by
    simp [subU, sub, F, u₀, u₁, U]
  obtain ⟨hphiD_u₀, hcong_u₀⟩ :=
    copy2_unit_distinction subU u₀ u₁ hu₀_ne_u₁ huniv_U₀ hcard_U htpm_u₀ htpm_u₁
  obtain ⟨hphiD_u₁, hcong_u₁⟩ :=
    copy2_unit_distinction subU u₁ u₀ hu₀_ne_u₁.symm huniv_U₁ hcard_U htpm_u₁ htpm_u₀
  have hu₀_sub : IsSubDistinctionMech subU sU {u₀} :=
    ⟨Finset.singleton_nonempty u₀, by linarith, ⟨{u₁}, fun _ ↦ true, {u₁}, fun _ ↦ true, hcong_u₀⟩⟩
  have hu₁_sub : IsSubDistinctionMech subU sU {u₁} :=
    ⟨Finset.singleton_nonempty u₁, by linarith, ⟨{u₀}, fun _ ↦ true, {u₀}, fun _ ↦ true, hcong_u₁⟩⟩
  have hdist0 : IsDistinctionMech sub U u s {0} := by
    rw [isDistinctionMech_iff_mem_distinctionMechs sub U u s (Finset.subset_univ _),
      show U.attach.filter (fun i ↦ i.1 ∈ ({0} : Finset (Fin 2))) = {u₀} by
        ext ⟨v, _⟩; fin_cases v <;> simp [u₀], mem_distinctionMechs_iff]; exact hu₀_sub
  have hdist1 : IsDistinctionMech sub U u s {1} := by
    rw [isDistinctionMech_iff_mem_distinctionMechs sub U u s (Finset.subset_univ _),
      show U.attach.filter (fun i ↦ i.1 ∈ ({1} : Finset (Fin 2))) = {u₁} by
        ext ⟨v, _⟩; fin_cases v <;> simp [u₁], mem_distinctionMechs_iff]; exact hu₁_sub
  have hphimax_ge : 2 ≤ PhiMax sub U u s := by
    obtain ⟨σ⟩ := (inferInstance : Nonempty (CongruentSelector sub U u s))
    refine le_trans ?_ (structPhi_le_phiMax σ); rw [structPhi_def]; dsimp only
    let D := distinctionMechs subU sU
    have hpair_sub : ({({u₀} : Finset U), {u₁}} : Finset (Finset U)) ⊆ D := by
      intro M hM; rcases Finset.mem_insert.1 hM with rfl | hM'
      · exact (mem_distinctionMechs_iff _ _ _).2 hu₀_sub
      · rw [Finset.mem_singleton.1 hM']; exact (mem_distinctionMechs_iff _ _ _).2 hu₁_sub
    have hsum1 : (2 : ℝ) ≤ ∑ M ∈ D, mechPhiD subU M (fun i ↦ sU i.1) := by
      calc (2 : ℝ) = mechPhiD subU {u₀} (fun _ ↦ true) + mechPhiD subU {u₁} (fun _ ↦ true) := by
            rw [hphiD_u₀, hphiD_u₁]; norm_num
        _ = ∑ M ∈ ({({u₀} : Finset U), {u₁}} : Finset (Finset U)),
              mechPhiD subU M (fun i ↦ sU i.1) := by
            rw [Finset.sum_insert (by simp [hu₀_ne_u₁]), Finset.sum_singleton]
        _ ≤ ∑ M ∈ D, mechPhiD subU M (fun i ↦ sU i.1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun _ _ _ ↦ mechPhiD_nonneg _ _ _
    linarith [Finset.sum_nonneg (s := D.powerset.filter Finset.Nonempty) (f := relPhi σ)
      (fun d _ ↦ relPhi_nonneg σ d)]
  exact ⟨hdist0, hdist1, hphiD_u₀, hphiD_u₁, hcong_u₀, hphimax_ge⟩

end Witnesses

end InformationTheory
