module

public import PaperLib.Algebra.Universal.Clone.Basic
public import PaperLib.Algebra.Universal.Clone.FinitelyRelated

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases

/-!
# Słupecki's Criterion for Finite Function Clones

This module formalizes Słupecki's criterion (Słupecki 1939; Lau 2006, *Function Algebras on Finite
Sets*, Lemma 4.1) characterizing the polymorphism clone of the Słupecki relation on a finite
carrier `A` with at least three elements:

1. **The Słupecki relation and clone**: the `|A|`-ary relation `PaperLib.Clone.slupeckiRel A` of
   non-injective (equivalently, non-surjective or image-cardinality-deficient) tuples
   `Fin (Fintype.card A) → A`, together with its finitely related polymorphism clone
   `PaperLib.Clone.slupeckiClone A = PaperLib.Clone.polRel (PaperLib.Clone.slupeckiRel A)`.
2. **Proper-cylinder characterization**:
   `PaperLib.Clone.opPreservesRel_slupeckiRel_iff_forall_proper` characterizes preservation of
   `PaperLib.Clone.slupeckiRel A` as the condition that no Cartesian product of proper coordinate
   subsets `S i ≠ Set.univ` is mapped surjectively onto `A`.
3. **Słupecki's criterion**: every non-surjective or essentially unary operation preserves
   `PaperLib.Clone.slupeckiRel A`, and whenever `3 ≤ Fintype.card A`, every surjective operation
   preserving `PaperLib.Clone.slupeckiRel A` is essentially unary
   (`PaperLib.Clone.isEssentiallyUnaryOp_of_opPreservesRel_slupeckiRel`,
   `PaperLib.Clone.opPreservesRel_slupeckiRel_iff`,
   `PaperLib.Clone.mem_slupeckiClone_ops_iff_of_three_le`).
4. **Sharpness and non-vacuity benchmarks**: on `Bool` (`|Bool| = 2`),
   `PaperLib.Clone.slupeckiClone Bool` collapses to `⊤` and binary conjunction is surjective and
   preserves `PaperLib.Clone.slupeckiRel Bool` without being essentially unary; on `ZMod 3`
   (`|ZMod 3| = 3`), binary addition fails to preserve `PaperLib.Clone.slupeckiRel (ZMod 3)` and
   `PaperLib.Clone.slupeckiClone (ZMod 3) < ⊤`. All results hold under standard Lean axioms.

## Main declarations

- `PaperLib.Clone.slupeckiRel`, `PaperLib.Clone.slupeckiRel_def`,
  `PaperLib.Clone.mem_slupeckiRel_iff`, `PaperLib.Clone.mem_slupeckiRel_iff_not_surjective`,
  `PaperLib.Clone.mem_slupeckiRel_iff_card_image_lt`.
- `PaperLib.Clone.slupeckiClone`, `PaperLib.Clone.slupeckiClone_def`,
  `PaperLib.Clone.mem_slupeckiClone_ops_iff`, `PaperLib.Clone.isFinitelyRelated_slupeckiClone`.
- `PaperLib.Clone.opPreservesRel_slupeckiRel_iff_forall_proper`,
  `PaperLib.Clone.opPreservesRel_slupeckiRel_of_not_surjective`,
  `PaperLib.Clone.opPreservesRel_slupeckiRel_of_isEssentiallyUnaryOp`.
- `PaperLib.Clone.isEssentiallyUnaryOp_of_opPreservesRel_slupeckiRel`,
  `PaperLib.Clone.opPreservesRel_slupeckiRel_iff`,
  `PaperLib.Clone.mem_slupeckiClone_ops_iff_of_three_le`.
- `PaperLib.Clone.slupeckiRel_bool_iff`, `PaperLib.Clone.slupeckiClone_bool_eq_top`,
  `PaperLib.Clone.opPreservesRel_slupeckiRel_bool_and`, `PaperLib.Clone.surjective_bool_and`,
  `PaperLib.Clone.not_isEssentiallyUnaryOp_bool_and`,
  `PaperLib.Clone.not_opPreservesRel_slupeckiRel_zmod_three_add`,
  `PaperLib.Clone.slupeckiClone_lt_top_zmod_three`.
-/

public section

universe u

namespace PaperLib

namespace Clone

section SlupeckiRelation

/-- The Słupecki relation on a finite type `A` is the `|A|`-ary relation consisting of all
non-injective tuples `Fin (Fintype.card A) → A`. -/
def slupeckiRel (A : Type u) [Fintype A] : Set (Fin (Fintype.card A) → A) :=
  {a | ¬ Function.Injective a}

/-- Definitional unfolding of `PaperLib.Clone.slupeckiRel`. -/
lemma slupeckiRel_def (A : Type u) [Fintype A] :
    slupeckiRel A = {a : Fin (Fintype.card A) → A | ¬ Function.Injective a} := by
  rfl

/-- The Słupecki clone on a finite type `A` is the polymorphism clone of
`PaperLib.Clone.slupeckiRel A`. -/
def slupeckiClone (A : Type u) [Fintype A] : Clone A :=
  polRel (slupeckiRel A)

/-- Definitional unfolding of `PaperLib.Clone.slupeckiClone`. -/
lemma slupeckiClone_def (A : Type u) [Fintype A] :
    slupeckiClone A = polRel (slupeckiRel A) := by
  rfl

/-- The Słupecki clone on any finite type is finitely related. -/
theorem isFinitelyRelated_slupeckiClone (A : Type u) [Fintype A] :
    (slupeckiClone A).IsFinitelyRelated := by
  rw [slupeckiClone_def]
  exact isFinitelyRelated_polRel (slupeckiRel A)

section SlupeckiRelationMem

variable {A : Type u} [Fintype A]

/-- Membership in `PaperLib.Clone.slupeckiRel A` holds precisely for non-injective tuples. -/
@[simp, grind =]
lemma mem_slupeckiRel_iff {a : Fin (Fintype.card A) → A} :
    a ∈ slupeckiRel A ↔ ¬ Function.Injective a := by
  rfl

/-- Since `Fin (Fintype.card A)` and `A` have the same finite cardinality, a tuple lies in
`PaperLib.Clone.slupeckiRel A` if and only if it is not surjective. -/
theorem mem_slupeckiRel_iff_not_surjective {a : Fin (Fintype.card A) → A} :
    a ∈ slupeckiRel A ↔ ¬ Function.Surjective a := by
  rw [mem_slupeckiRel_iff, not_iff_not]
  have hcard : Fintype.card (Fin (Fintype.card A)) = Fintype.card A := Fintype.card_fin _
  exact ⟨fun hinj ↦ ((Fintype.bijective_iff_injective_and_card a).mpr ⟨hinj, hcard⟩).2,
    fun hsurj ↦ ((Fintype.bijective_iff_surjective_and_card a).mpr ⟨hsurj, hcard⟩).1⟩

/-- A tuple lies in `PaperLib.Clone.slupeckiRel A` if and only if its image has strictly fewer than
`Fintype.card A` elements. -/
theorem mem_slupeckiRel_iff_card_image_lt [DecidableEq A] {a : Fin (Fintype.card A) → A} :
    a ∈ slupeckiRel A ↔ (Finset.univ.image a).card < Fintype.card A := by
  rw [mem_slupeckiRel_iff]
  constructor
  · intro hni
    have hlt_or_eq : (Finset.univ.image a).card ≤ Fintype.card A := by
      simpa using Finset.card_le_univ (Finset.univ.image a)
    rcases lt_or_eq_of_le hlt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      apply hni
      have hcard :
          (Finset.univ.image a).card = (Finset.univ : Finset (Fin (Fintype.card A))).card := by
        simpa using heq
      have hinj : Set.InjOn a ↑(Finset.univ : Finset (Fin (Fintype.card A))) :=
        Finset.injOn_of_card_image_eq hcard
      intro x y hxy
      exact hinj (Finset.mem_coe.mpr (Finset.mem_univ x))
        (Finset.mem_coe.mpr (Finset.mem_univ y)) hxy
  · intro hlt hinj
    have hcard : (Finset.univ.image a).card = Fintype.card A := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    omega

/-- Membership in the `n`-ary operations of `PaperLib.Clone.slupeckiClone A`. -/
@[simp, grind =]
lemma mem_slupeckiClone_ops_iff {n : ℕ} {f : (Fin n → A) → A} :
    f ∈ (slupeckiClone A).ops n ↔ 0 < n ∧ OpPreservesRel f (slupeckiRel A) := by
  rw [slupeckiClone_def, mem_polRel_ops_iff]

end SlupeckiRelationMem

end SlupeckiRelation

section ProperCylinders

variable {A : Type u} [Fintype A]

/-- An operation `f : (Fin k → A) → A` preserves `PaperLib.Clone.slupeckiRel A` if and only if no
product of proper coordinate subsets `S i ≠ Set.univ` is mapped surjectively onto `A` by `f`. -/
theorem opPreservesRel_slupeckiRel_iff_forall_proper {k : ℕ} {f : (Fin k → A) → A} :
    OpPreservesRel f (slupeckiRel A) ↔
      ∀ S : Fin k → Set A, (∀ i, S i ≠ Set.univ) →
        ¬ ∀ y : A, ∃ x : Fin k → A, (∀ i, x i ∈ S i) ∧ f x = y := by
  rw [opPreservesRel_iff]
  constructor
  · intro hpres S hS hsurj
    classical
    let e : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
    let x : Fin (Fintype.card A) → Fin k → A := fun j ↦ Classical.choose (hsurj (e.symm j))
    have hx_mem : ∀ j i, x j i ∈ S i := fun j ↦ (Classical.choose_spec (hsurj (e.symm j))).1
    have hx_eq : ∀ j, f (x j) = e.symm j := fun j ↦ (Classical.choose_spec (hsurj (e.symm j))).2
    have hM : ∀ i : Fin k, (fun j ↦ x j i) ∈ slupeckiRel A := by
      intro i
      rw [mem_slupeckiRel_iff_not_surjective]
      intro hsurj_i
      have hne : (S i)ᶜ.Nonempty := Set.nonempty_compl.mpr (hS i)
      obtain ⟨a, ha⟩ := hne
      obtain ⟨j, hj⟩ := hsurj_i a
      exact ha (hj ▸ hx_mem j i)
    have hres : (fun j ↦ f (fun i ↦ x j i)) ∈ slupeckiRel A := hpres (fun i j ↦ x j i) hM
    rw [mem_slupeckiRel_iff] at hres
    apply hres
    have hfun : (fun j ↦ f (fun i ↦ x j i)) = e.symm := funext hx_eq
    rw [hfun]
    exact e.symm.injective
  · intro hprop M hM
    rw [mem_slupeckiRel_iff_not_surjective]
    intro hsurj
    refine hprop (fun i ↦ Set.range (M i)) ?_ ?_
    · intro i heq
      have hMi := (mem_slupeckiRel_iff_not_surjective.mp (hM i))
      exact hMi (Set.range_eq_univ.mp heq)
    · intro y
      obtain ⟨j, hj⟩ := hsurj y
      exact ⟨fun i ↦ M i j, fun i ↦ ⟨j, rfl⟩, hj⟩

/-- Every non-surjective operation on a finite type preserves `PaperLib.Clone.slupeckiRel A`. -/
theorem opPreservesRel_slupeckiRel_of_not_surjective {k : ℕ} {f : (Fin k → A) → A}
    (hf : ¬ Function.Surjective f) : OpPreservesRel f (slupeckiRel A) := by
  rw [opPreservesRel_iff]
  intro M _
  rw [mem_slupeckiRel_iff_not_surjective]
  intro hsurj
  apply hf
  intro y
  obtain ⟨j, hj⟩ := hsurj y
  exact ⟨fun i ↦ M i j, hj⟩

/-- Every essentially unary operation on a finite type preserves `PaperLib.Clone.slupeckiRel A`. -/
theorem opPreservesRel_slupeckiRel_of_isEssentiallyUnaryOp {k : ℕ} {f : (Fin k → A) → A}
    (hf : IsEssentiallyUnaryOp f) : OpPreservesRel f (slupeckiRel A) := by
  rw [isEssentiallyUnaryOp_iff, opEssentialArity_def] at hf
  obtain ⟨hsub, ⟨⟨j, hj⟩⟩⟩ := Nat.card_eq_one_iff_unique.mp hf
  rw [opPreservesRel_iff]
  intro M hM
  rw [mem_slupeckiRel_iff]
  have hMj : ¬ Function.Injective (M j) := mem_slupeckiRel_iff.mp (hM j)
  intro hinj
  apply hMj
  intro t₁ t₂ ht
  apply hinj
  apply eq_of_forall_eq_of_opDependsOn
  intro i hi
  have hij : i = j := congrArg Subtype.val (hsub.elim ⟨i, hi⟩ ⟨j, hj⟩)
  rw [hij, ht]

end ProperCylinders

section SlupeckiCriterion

variable {A : Type u} [Fintype A]

private lemma exists_ne_two (hA : 3 ≤ Fintype.card A) (u₁ u₂ : A) :
    ∃ c : A, c ≠ u₁ ∧ c ≠ u₂ := by
  classical
  have hcard : ({u₁, u₂} : Finset A).card < (Finset.univ : Finset A).card := by
    have hle : ({u₁, u₂} : Finset A).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ]
    omega
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  exact ⟨c, hc.1, hc.2⟩

private def SurjRestrictable {k : ℕ} (f : (Fin k → A) → A) (I : Finset (Fin k)) : Prop :=
  ∃ S : Fin k → Set A, (∀ i ∈ I, S i ≠ Set.univ) ∧
    ∀ y : A, ∃ x : Fin k → A, (∀ i ∈ I, x i ∈ S i) ∧ f x = y

/-- **Słupecki's criterion** (Słupecki 1939; Lau 2006, Lemma 4.1): on a finite carrier `A` with
`3 ≤ Fintype.card A`, every surjective operation preserving `PaperLib.Clone.slupeckiRel A` is
essentially unary. -/
theorem isEssentiallyUnaryOp_of_opPreservesRel_slupeckiRel {k : ℕ} {f : (Fin k → A) → A}
    (hA : 3 ≤ Fintype.card A) (hsurj : Function.Surjective f)
    (hpres : OpPreservesRel f (slupeckiRel A)) : IsEssentiallyUnaryOp f := by
  classical
  have hprop := opPreservesRel_slupeckiRel_iff_forall_proper.mp hpres
  have hempty : SurjRestrictable f ∅ := by
    refine ⟨fun _ ↦ Set.univ, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi), fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨x, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi), hx⟩
  have huniv : ¬ SurjRestrictable f Finset.univ := by
    rintro ⟨S, hS, hSsurj⟩
    exact hprop S (fun i ↦ hS i (Finset.mem_univ i)) (fun y ↦
      let ⟨x, hx, hfx⟩ := hSsurj y
      ⟨x, fun i ↦ hx i (Finset.mem_univ i), hfx⟩)
  let ℱ : Finset (Finset (Fin k)) := Finset.univ.filter (fun I ↦ SurjRestrictable f I)
  have hℱne : ℱ.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hempty⟩⟩
  obtain ⟨I, hIℱ, hImax⟩ := Finset.exists_max_image ℱ Finset.card hℱne
  have hIsurj : SurjRestrictable f I := (Finset.mem_filter.mp hIℱ).2
  obtain ⟨S, hSne, hSsurj⟩ := hIsurj
  have hIne : I ≠ Finset.univ := by
    intro heq
    rw [heq] at hSne hSsurj
    exact huniv ⟨S, hSne, hSsurj⟩
  have hcompl : (Finset.univ \ I).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hIne (Finset.eq_univ_of_forall fun i ↦ hsub (Finset.mem_univ i))
  obtain ⟨j, hj_mem⟩ := hcompl
  have hj : j ∉ I := (Finset.mem_sdiff.mp hj_mem).2
  have hexists_v : ∀ b : A,
      ∃ y : A, ∀ x : Fin k → A, (∀ i ∈ I, x i ∈ S i) → x j ≠ b → f x ≠ y := by
    intro b
    have hnot : ¬ SurjRestrictable f (insert j I) := by
      intro hres
      have hmem : insert j I ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hres⟩
      have hle := hImax (insert j I) hmem
      rw [Finset.card_insert_of_notMem hj] at hle
      omega
    let S' : Fin k → Set A := Function.update S j ({b} : Set A)ᶜ
    have hS'ne : ∀ i ∈ insert j I, S' i ≠ Set.univ := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiI
      · simp only [S', Function.update_self]
        intro heq
        have hb : b ∈ ({b} : Set A)ᶜ := heq ▸ Set.mem_univ b
        exact hb rfl
      · have hij : i ≠ j := fun h ↦ hj (h ▸ hiI)
        simp only [S', Function.update_of_ne hij]
        exact hSne i hiI
    have hnot_surj : ¬ ∀ y : A, ∃ x : Fin k → A, (∀ i ∈ insert j I, x i ∈ S' i) ∧ f x = y :=
      fun hs ↦ hnot ⟨S', hS'ne, hs⟩
    push Not at hnot_surj
    obtain ⟨y, hy⟩ := hnot_surj
    refine ⟨y, fun x hxI hxj ↦ hy x ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hiI
    · simp only [S', Function.update_self, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact hxj
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hiI)
      simp only [S', Function.update_of_ne hij]
      exact hxI i hiI
  let v : A → A := fun b ↦ Classical.choose (hexists_v b)
  have hv : ∀ b x, (∀ i ∈ I, x i ∈ S i) → x j ≠ b → f x ≠ v b :=
    fun b ↦ Classical.choose_spec (hexists_v b)
  have hv_inj : Function.Injective v := by
    intro b₁ b₂ hvb
    obtain ⟨x, hxI, hfx⟩ := hSsurj (v b₂)
    have hxj2 : x j = b₂ := by
      by_contra hne
      exact hv b₂ x hxI hne hfx
    have hxj1 : x j = b₁ := by
      by_contra hne
      exact hv b₁ x hxI hne (hfx.trans hvb.symm)
    exact hxj1.symm.trans hxj2
  have hv_surj : Function.Surjective v := (Finite.injective_iff_bijective.mp hv_inj).2
  have hI_eq : ∀ x : Fin k → A, (∀ i ∈ I, x i ∈ S i) → f x = v (x j) := by
    intro x hxI
    obtain ⟨b, hb⟩ := hv_surj (f x)
    have hxj : x j = b := by
      by_contra hne
      exact hv b x hxI hne hb.symm
    rw [hxj, hb]
  have hneA : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨s, hs, -⟩ := hSsurj (Classical.arbitrary A)
  have hstep : ∀ J : Finset (Fin k), j ∉ J →
      (∀ x : Fin k → A, (∀ i ∈ J, x i = s i) → f x = v (x j)) →
      ∀ i₀ ∈ J, ∀ x : Fin k → A, (∀ i ∈ J.erase i₀, x i = s i) → f x = v (x j) := by
    intro J hjJ hJ i₀ hi₀ x hx
    by_contra hfx
    have hi₀j : i₀ ≠ j := fun h ↦ hjJ (h ▸ hi₀)
    obtain ⟨b, hb⟩ := hv_surj (f x)
    have hxj : x j ≠ b := by
      intro heq
      exact hfx (hb.symm.trans (congrArg v heq.symm))
    let c : Fin k → A := fun r ↦ Classical.choose (exists_ne_two hA (x r) (x r))
    have hc : ∀ r : Fin k, c r ≠ x r :=
      fun r ↦ (Classical.choose_spec (exists_ne_two hA (x r) (x r))).1
    let T : Fin k → Set A := fun r ↦
      if r = j then ({b} : Set A)ᶜ
      else if r = i₀ then ({s i₀, x i₀} : Set A)
      else if r ∈ J.erase i₀ then ({s r} : Set A)
      else ({c r} : Set A)ᶜ
    have hTne : ∀ r : Fin k, T r ≠ Set.univ := by
      intro r
      by_cases hrj : r = j
      · simp only [T, hrj, ↓reduceIte]
        intro heq
        exact (heq ▸ Set.mem_univ b : b ∈ ({b} : Set A)ᶜ) rfl
      · by_cases hri : r = i₀
        · simp only [T, hri, hi₀j, ↓reduceIte]
          obtain ⟨d, hd1, hd2⟩ := exists_ne_two hA (s i₀) (x i₀)
          intro heq
          have hd : d ∈ ({s i₀, x i₀} : Set A) := heq ▸ Set.mem_univ d
          rcases hd with rfl | rfl
          · exact hd1 rfl
          · exact hd2 rfl
        · by_cases hrJ : r ∈ J.erase i₀
          · simp only [T, hrj, hri, hrJ, ↓reduceIte]
            obtain ⟨d, hd, -⟩ := exists_ne_two hA (s r) (s r)
            intro heq
            exact hd (heq ▸ Set.mem_univ d : d ∈ ({s r} : Set A))
          · simp only [T, hrj, hri, hrJ, ↓reduceIte]
            intro heq
            exact (heq ▸ Set.mem_univ (c r) : c r ∈ ({c r} : Set A)ᶜ) rfl
    refine hprop T hTne fun y ↦ ?_
    obtain ⟨a, ha⟩ := hv_surj y
    by_cases hab : a = b
    · refine ⟨x, fun r ↦ ?_, by rw [← hb, ← hab, ha]⟩
      by_cases hrj : r = j
      · subst hrj
        simpa [T] using hxj
      · by_cases hri : r = i₀
        · subst hri
          simp [T, hrj]
        · by_cases hrJ : r ∈ J.erase i₀
          · simp only [T, hrj, hri, hrJ, ↓reduceIte, Set.mem_singleton_iff]
            exact hx r hrJ
          · simp only [T, hrj, hri, hrJ, ↓reduceIte, Set.mem_compl_iff, Set.mem_singleton_iff]
            exact (hc r).symm
    · let z : Fin k → A := Function.update (Function.update x i₀ (s i₀)) j a
      have hzj : z j = a := by simp [z]
      have hzi : z i₀ = s i₀ := by simp [z, hi₀j]
      have hz_other : ∀ r, r ≠ j → r ≠ i₀ → z r = x r := fun r hrj hri ↦ by
        simp [z, hrj, hri]
      refine ⟨z, fun r ↦ ?_, ?_⟩
      · by_cases hrj : r = j
        · subst hrj
          simpa [T, hzj] using hab
        · by_cases hri : r = i₀
          · subst hri
            simp [T, hrj, hzi]
          · by_cases hrJ : r ∈ J.erase i₀
            · simp only [T, hrj, hri, hrJ, ↓reduceIte, Set.mem_singleton_iff]
              rw [hz_other r hrj hri]
              exact hx r hrJ
            · simp only [T, hrj, hri, hrJ, ↓reduceIte, Set.mem_compl_iff, Set.mem_singleton_iff]
              rw [hz_other r hrj hri]
              exact (hc r).symm
      · have hzJ : ∀ i ∈ J, z i = s i := by
          intro i hi
          have hij : i ≠ j := fun h ↦ hjJ (h ▸ hi)
          by_cases hii₀ : i = i₀
          · exact hii₀ ▸ hzi
          · rw [hz_other i hij hii₀]
            exact hx i (Finset.mem_erase.mpr ⟨hii₀, hi⟩)
        rw [hJ z hzJ, hzj, ha]
  have hdown : ∀ n : ℕ, ∀ J : Finset (Fin k), J.card = n → j ∉ J →
      (∀ x : Fin k → A, (∀ i ∈ J, x i = s i) → f x = v (x j)) →
      ∀ x : Fin k → A, f x = v (x j) := by
    intro n
    induction n with
    | zero =>
      intro J hcard _ hJ x
      have hJempty : J = ∅ := Finset.card_eq_zero.mp hcard
      exact hJ x (fun _ hi ↦ False.elim (by rw [hJempty] at hi; exact Finset.notMem_empty _ hi))
    | succ m ih =>
      intro J hcard hjJ hJ
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
      refine ih (J.erase i₀) ?_ (fun h ↦ hjJ (Finset.mem_of_mem_erase h)) (hstep J hjJ hJ i₀ hi₀)
      rw [Finset.card_erase_of_mem hi₀, hcard]
      omega
  have hall : ∀ x : Fin k → A, f x = v (x j) :=
    hdown I.card I rfl hj (fun x hx ↦ hI_eq x (fun i hi ↦ hx i hi ▸ hs i hi))
  have hdep_j : OpDependsOn f j := by
    rw [opDependsOn_iff]
    let a₀ : A := Classical.arbitrary A
    obtain ⟨a₁, ha₁, -⟩ := exists_ne_two hA a₀ a₀
    refine ⟨fun _ ↦ a₀, a₁, ?_⟩
    rw [hall, hall, Function.update_self]
    exact fun h ↦ ha₁ (hv_inj h).symm
  have hdep_eq : ∀ i : Fin k, OpDependsOn f i → i = j := by
    intro i hi
    by_contra hij
    rw [opDependsOn_iff] at hi
    obtain ⟨a, b, hab⟩ := hi
    apply hab
    rw [hall, hall, Function.update_of_ne (Ne.symm hij)]
  rw [isEssentiallyUnaryOp_iff, opEssentialArity_def, Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ ↦ Subtype.ext ((hdep_eq i₁ hi₁).trans (hdep_eq i₂ hi₂).symm)⟩,
    ⟨⟨j, hdep_j⟩⟩⟩

/-- **Słupecki's criterion** (equivalence form): for `3 ≤ Fintype.card A`, an operation preserves
`PaperLib.Clone.slupeckiRel A` if and only if it is either essentially unary or non-surjective. -/
theorem opPreservesRel_slupeckiRel_iff {k : ℕ} {f : (Fin k → A) → A}
    (hA : 3 ≤ Fintype.card A) :
    OpPreservesRel f (slupeckiRel A) ↔ IsEssentiallyUnaryOp f ∨ ¬ Function.Surjective f := by
  constructor
  · intro hpres
    by_cases hsurj : Function.Surjective f
    · exact Or.inl (isEssentiallyUnaryOp_of_opPreservesRel_slupeckiRel hA hsurj hpres)
    · exact Or.inr hsurj
  · rintro (hunary | hnsurj)
    · exact opPreservesRel_slupeckiRel_of_isEssentiallyUnaryOp hunary
    · exact opPreservesRel_slupeckiRel_of_not_surjective hnsurj

/-- Characterization of operations in `PaperLib.Clone.slupeckiClone A` when `3 ≤ Fintype.card A`. -/
theorem mem_slupeckiClone_ops_iff_of_three_le {k : ℕ} {f : (Fin k → A) → A}
    (hA : 3 ≤ Fintype.card A) :
    f ∈ (slupeckiClone A).ops k ↔
      0 < k ∧ (IsEssentiallyUnaryOp f ∨ ¬ Function.Surjective f) := by
  rw [mem_slupeckiClone_ops_iff, opPreservesRel_slupeckiRel_iff hA]

end SlupeckiCriterion

section Benchmarks

/-- On `Bool`, a binary tuple lies in `PaperLib.Clone.slupeckiRel Bool` if and only if its two
entries coincide. -/
theorem slupeckiRel_bool_iff (a : Fin (Fintype.card Bool) → Bool) :
    a ∈ slupeckiRel Bool ↔ a ⟨0, by decide⟩ = a ⟨1, by decide⟩ := by
  rw [mem_slupeckiRel_iff]
  constructor
  · intro hni
    by_contra hne
    apply hni
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro heq hinj
    have h01 : (⟨0, by decide⟩ : Fin (Fintype.card Bool)) = ⟨1, by decide⟩ := hinj heq
    exact absurd (congrArg Fin.val h01) (by decide)

/-- On `Bool` (`|Bool| = 2`), the Słupecki clone collapses to the full clone `⊤`, showing that
the hypothesis `3 ≤ Fintype.card A` in Słupecki's criterion is sharp. -/
theorem slupeckiClone_bool_eq_top : slupeckiClone Bool = ⊤ := by
  ext n f
  rw [mem_slupeckiClone_ops_iff, mem_top_ops_iff]
  constructor
  · exact fun h ↦ h.1
  · intro hn
    refine ⟨hn, ?_⟩
    rw [opPreservesRel_iff]
    intro M hM
    rw [slupeckiRel_bool_iff]
    have hcol : (fun i ↦ M i ⟨0, by decide⟩) = (fun i ↦ M i ⟨1, by decide⟩) := by
      funext i
      exact (slupeckiRel_bool_iff (M i)).mp (hM i)
    exact congrArg f hcol

/-- Binary Boolean conjunction preserves `PaperLib.Clone.slupeckiRel Bool`. -/
theorem opPreservesRel_slupeckiRel_bool_and :
    OpPreservesRel (fun x : Fin 2 → Bool ↦ x 0 && x 1) (slupeckiRel Bool) := by
  have hmem : (fun x : Fin 2 → Bool ↦ x 0 && x 1) ∈ (slupeckiClone Bool).ops 2 := by
    rw [slupeckiClone_bool_eq_top, mem_top_ops_iff]
    decide
  exact (mem_slupeckiClone_ops_iff.mp hmem).2

/-- Binary Boolean conjunction is surjective onto `Bool`. -/
theorem surjective_bool_and :
    Function.Surjective (fun x : Fin 2 → Bool ↦ x 0 && x 1) := by
  intro b
  refine ⟨fun _ ↦ b, ?_⟩
  cases b <;> rfl

/-- Binary Boolean conjunction is not essentially unary. -/
theorem not_isEssentiallyUnaryOp_bool_and :
    ¬ IsEssentiallyUnaryOp (fun x : Fin 2 → Bool ↦ x 0 && x 1) := by
  intro hunary
  rw [isEssentiallyUnaryOp_iff, opEssentialArity_def, Nat.card_eq_one_iff_unique] at hunary
  obtain ⟨hsub, -⟩ := hunary
  have h0 : OpDependsOn (fun x : Fin 2 → Bool ↦ x 0 && x 1) 0 := by
    rw [opDependsOn_iff]
    refine ⟨![true, true], false, ?_⟩
    decide
  have h1 : OpDependsOn (fun x : Fin 2 → Bool ↦ x 0 && x 1) 1 := by
    rw [opDependsOn_iff]
    refine ⟨![true, true], false, ?_⟩
    decide
  have h01 : (0 : Fin 2) = 1 :=
    congrArg Subtype.val (hsub.elim ⟨0, h0⟩ ⟨1, h1⟩)
  exact absurd h01 (by decide)

/-- Binary addition on `ZMod 3` does not preserve `PaperLib.Clone.slupeckiRel (ZMod 3)`. -/
theorem not_opPreservesRel_slupeckiRel_zmod_three_add :
    ¬ OpPreservesRel (fun x : Fin 2 → ZMod 3 ↦ x 0 + x 1) (slupeckiRel (ZMod 3)) := by
  rw [opPreservesRel_iff]
  intro hpres
  let M : Fin 2 → Fin (Fintype.card (ZMod 3)) → ZMod 3 :=
    fun i j ↦ match i.1, j.1 with
      | 0, 0 => 0
      | 0, 1 => 0
      | 0, _ => 1
      | _, 0 => 0
      | _, 1 => 1
      | _, _ => 1
  have hM : ∀ i : Fin 2, M i ∈ slupeckiRel (ZMod 3) := by
    intro i
    rw [mem_slupeckiRel_iff]
    fin_cases i
    · intro hinj
      have h01 : (⟨0, by decide⟩ : Fin (Fintype.card (ZMod 3))) = ⟨1, by decide⟩ :=
        hinj (by decide)
      exact absurd (congrArg Fin.val h01) (by decide)
    · intro hinj
      have h12 : (⟨1, by decide⟩ : Fin (Fintype.card (ZMod 3))) = ⟨2, by decide⟩ :=
        hinj (by decide)
      exact absurd (congrArg Fin.val h12) (by decide)
  have hres := mem_slupeckiRel_iff.mp (hpres M hM)
  apply hres
  intro j₁ j₂ hj
  fin_cases j₁ <;> fin_cases j₂
  · rfl
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · rfl
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · rfl

/-- On `ZMod 3` (`|ZMod 3| = 3`), the Słupecki clone is a proper subclone of `⊤`. -/
theorem slupeckiClone_lt_top_zmod_three : slupeckiClone (ZMod 3) < ⊤ := by
  refine lt_of_le_of_ne le_top ?_
  intro heq
  have hmem : (fun x : Fin 2 → ZMod 3 ↦ x 0 + x 1) ∈ (slupeckiClone (ZMod 3)).ops 2 := by
    rw [heq, mem_top_ops_iff]
    decide
  exact not_opPreservesRel_slupeckiRel_zmod_three_add (mem_slupeckiClone_ops_iff.mp hmem).2

end Benchmarks

end Clone

end PaperLib
