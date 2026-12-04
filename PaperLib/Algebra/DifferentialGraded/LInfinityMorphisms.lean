module

public import PaperLib.Algebra.DifferentialGraded.LInfinityAlgebra
public import PaperLib.Algebra.DifferentialGraded.ShiftedLInfinity
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Order.Partition.Finpartition
public import TauCeti.Algebra.Homology.SquareZero.Graded

import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.Abel
import TauCeti.Algebra.Module.GradedModule.Multilinear.Basic
import TauCeti.Algebra.Ring.NegOnePow

/-!
# Shifted $L_\infty$-Morphisms, Cohomology Brackets, and Maurer--Cartan Theory

All-arity and strict morphisms of shifted $L_\infty$-algebras (`ShiftedLInfinityHom`), induced
cohomology maps (`cohomologyMap`) and graded Lie brackets (`cohomologyBracket`), Maurer--Cartan
curvature (`mcCurvature`) and Maurer--Cartan elements (`IsLInfinityMC`) over `ℚ`-algebras,
embeddings of skeletal and string Lie 2-algebras, and concrete strict and non-strict examples.
-/

public section

namespace DifferentialGraded

open scoped BigOperators
open TauCeti

/-! ### 1. Partition composition (`partitionEval`) -/

section PartitionEval

private def partMins {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter fun a : Fin n ↦ ∀ b ∈ P.part a, a ≤ b

private theorem card_partMins {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (partMins P).card = P.parts.card := by
  refine Finset.card_bij (fun a _ ↦ P.part a) (fun a _ ↦ P.part_mem.mpr (Finset.mem_univ a))
    (fun a₁ ha₁ a₂ ha₂ h ↦ ?_) (fun B hB ↦ ?_)
  · simp only [partMins, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
    exact le_antisymm (ha₁ a₂ (h ▸ P.mem_part (Finset.mem_univ a₂)))
      (ha₂ a₁ (h ▸ P.mem_part (Finset.mem_univ a₁)))
  · have hne := P.nonempty_of_mem_parts hB
    refine ⟨B.min' hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb ↦ ?_⟩,
      P.part_eq_of_mem hB (Finset.min'_mem B hne)⟩
    rw [P.part_eq_of_mem hB (Finset.min'_mem B hne)] at hb; exact Finset.min'_le B b hb

/-- The `r`-th block of `P` on `Finset.univ : Finset (Fin n)`, ordered by block minimum. -/
def partitionBlock {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (r : Fin P.parts.card) : Finset (Fin n) :=
  P.part ((partMins P).orderIsoOfFin (card_partMins P) r).1

private theorem partitionBlock_mem {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (r : Fin P.parts.card) : partitionBlock P r ∈ P.parts := P.part_mem.mpr (Finset.mem_univ _)

private theorem partitionBlock_injective {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Function.Injective (partitionBlock P) := by
  intro r₁ r₂ h
  set m₁ := (partMins P).orderIsoOfFin (card_partMins P) r₁
  set m₂ := (partMins P).orderIsoOfFin (card_partMins P) r₂
  have hm₁ : m₁.1 ∈ P.part m₂.1 := by
    change m₁.1 ∈ partitionBlock P r₂; rw [← h]; exact P.mem_part (Finset.mem_univ m₁.1)
  have hm₂ : m₂.1 ∈ P.part m₁.1 := by
    change m₂.1 ∈ partitionBlock P r₁; rw [h]; exact P.mem_part (Finset.mem_univ m₂.1)
  exact ((partMins P).orderIsoOfFin (card_partMins P)).injective (Subtype.ext (le_antisymm
    ((Finset.mem_filter.mp m₁.2).2 m₂.1 hm₂) ((Finset.mem_filter.mp m₂.2).2 m₁.1 hm₁)))

private theorem image_partitionBlock {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Finset.univ.image (partitionBlock P) = P.parts :=
  Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun r _ ↦ partitionBlock_mem P r)
    (by rw [Finset.card_image_of_injective _ (partitionBlock_injective P), Finset.card_univ,
      Fintype.card_fin])

private theorem sum_card_partitionBlock {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (∑ r : Fin P.parts.card, (partitionBlock P r).card) = n := by
  have hsum : (∑ r : Fin P.parts.card, (partitionBlock P r).card) = ∑ B ∈ P.parts, B.card := by
    conv_rhs => rw [← image_partitionBlock P]
    exact (Finset.sum_image fun r₁ _ r₂ _ h ↦ partitionBlock_injective P h).symm
  rw [hsum, P.sum_card_parts, Finset.card_univ, Fintype.card_fin]

/-- The `j`-th element (in increasing order) of the `r`-th block `partitionBlock P r`. -/
def partitionBlockElem {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (r : Fin P.parts.card) (j : Fin (partitionBlock P r).card) : Fin n :=
  ((partitionBlock P r).orderIsoOfFin rfl j).1

/-- The permutation of `Fin n` induced by concatenating the blocks of `P`. -/
noncomputable def partitionPerm {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Equiv.Perm (Fin n) :=
  let eSigma := finSigmaFinEquiv.trans (finCongr (sum_card_partitionBlock P))
  let fBlock : (Σ r : Fin P.parts.card, Fin (partitionBlock P r).card) → Fin n :=
    fun p ↦ partitionBlockElem P p.1 p.2
  have hinj : Function.Injective fBlock := by
    rintro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ h
    have hm₁ := ((partitionBlock P r₁).orderIsoOfFin rfl j₁).2
    have hm₂ : partitionBlockElem P r₁ j₁ ∈ partitionBlock P r₂ := by
      change fBlock ⟨r₁, j₁⟩ ∈ partitionBlock P r₂
      rw [h]; exact ((partitionBlock P r₂).orderIsoOfFin rfl j₂).2
    have hr := partitionBlock_injective P
      (P.eq_of_mem_parts (partitionBlock_mem P r₁) (partitionBlock_mem P r₂) hm₁ hm₂)
    subst hr; exact Sigma.ext rfl
      (heq_of_eq (((partitionBlock P r₁).orderIsoOfFin rfl).injective (Subtype.ext h)))
  eSigma.symm.trans (Equiv.ofBijective fBlock
    ((Fintype.bijective_iff_injective_and_card fBlock).mpr ⟨hinj, Fintype.card_congr eSigma⟩))

private theorem partitionPerm_eq_one_of {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (h : ∀ r j, (partitionBlockElem P r j).1 =
      ((finSigmaFinEquiv.trans (finCongr (sum_card_partitionBlock P))) ⟨r, j⟩).1) :
    partitionPerm P = 1 := by
  ext z; set eSigma := finSigmaFinEquiv.trans (finCongr (sum_card_partitionBlock P))
  obtain ⟨⟨r, j⟩, rfl⟩ := eSigma.surjective z
  rw [partitionPerm, Equiv.trans_apply, Equiv.symm_apply_apply eSigma ⟨r, j⟩,
    Equiv.ofBijective_apply, Equiv.Perm.one_apply]; exact h r j

private theorem strictMono_perm_eq_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : StrictMono σ) :
    σ = 1 := by
  have hinv : StrictMono σ.symm := fun a b hab ↦ by
    by_contra hnot; have := h.monotone (le_of_not_gt hnot)
    simp only [Equiv.apply_symm_apply] at this; exact not_lt_of_ge this hab
  ext i; exact le_antisymm (by simpa using h.monotone (hinv.id_le i)) (h.id_le i)

private theorem orderIsoOfFin_val_of_card {n m : ℕ} (S : Finset (Fin n)) (hm : m = n)
    (hS : S.card = m) (j : Fin m) : (S.orderIsoOfFin hS j).1 = ⟨j.1, hm ▸ j.2⟩ := by
  let e := finCongr hm
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective (fun i ↦ (S.orderIsoOfFin hS (e.symm i)).1)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h ↦ e.symm.injective
      ((S.orderIsoOfFin hS).injective (Subtype.ext h)), by simp⟩)
  exact Fin.ext (congrArg Fin.val (Equiv.congr_fun (strictMono_perm_eq_one σ fun a b h ↦
    (S.orderIsoOfFin hS).strictMono (show e.symm a < e.symm b from h)) (e j)))

private theorem partitionBlock_bot {n : ℕ}
    (r : Fin (⊥ : Finpartition (Finset.univ : Finset (Fin n))).parts.card) :
    ∃ a : Fin n, a.1 = r.1 ∧
      partitionBlock (⊥ : Finpartition (Finset.univ : Finset (Fin n))) r = {a} := by
  have hpart : ∀ a : Fin n, (⊥ : Finpartition (Finset.univ : Finset (Fin n))).part a = {a} :=
    fun a ↦ Finpartition.part_eq_of_mem _
      (Finpartition.mem_bot_iff.mpr ⟨a, Finset.mem_univ a, rfl⟩) (Finset.mem_singleton_self a)
  have hcard : (⊥ : Finpartition (Finset.univ : Finset (Fin n))).parts.card = n := by
    rw [Finpartition.card_bot, Finset.card_univ, Fintype.card_fin]
  exact ⟨((partMins ⊥).orderIsoOfFin (card_partMins ⊥) r).1,
    congrArg Fin.val (orderIsoOfFin_val_of_card (partMins ⊥) hcard (card_partMins ⊥) r),
    by rw [partitionBlock, hpart]⟩

private theorem multilinear_cast {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (F : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ A) B)
    {m₁ m₂ : ℕ} (hm : m₁ = m₂) (u : Fin m₁ → A) (v : Fin m₂ → A)
    (huv : ∀ (k : ℕ) (hk₁ : k < m₁) (hk₂ : k < m₂), u ⟨k, hk₁⟩ = v ⟨k, hk₂⟩) :
    F m₁ u = F m₂ v := by subst hm; exact congrArg (F m₁) (funext fun k ↦ huv k.1 k.2 k.2)

private theorem partitionEval_bot_term {R V W U : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U]
    (g : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ W) U)
    (f : ∀ m : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ V) W)
    {n : ℕ} (d : Fin n → ℤ) (x : Fin n → V) :
    koszulSign d (partitionPerm (⊥ : Finpartition (Finset.univ : Finset (Fin n)))) •
      g (⊥ : Finpartition (Finset.univ : Finset (Fin n))).parts.card
        (fun r ↦ f (partitionBlock (⊥ : Finpartition (Finset.univ : Finset (Fin n))) r).card
          fun j ↦ x (partitionBlockElem (⊥ : Finpartition (Finset.univ : Finset (Fin n))) r j)) =
      g n fun i ↦ f 1 ![x i] := by
  set Pbot : Finpartition (Finset.univ : Finset (Fin n)) := ⊥
  have hcard1 : ∀ r : Fin Pbot.parts.card, (partitionBlock Pbot r).card = 1 := fun r ↦ by
    obtain ⟨_, _, hr⟩ := partitionBlock_bot r; rw [hr, Finset.card_singleton]
  have hperm : partitionPerm Pbot = 1 := partitionPerm_eq_one_of Pbot fun r j ↦ by
    have hj0 : j = ⟨0, by rw [hcard1 r]; exact Nat.zero_lt_one⟩ :=
      @Subsingleton.elim _ (Fin.subsingleton_iff_le_one.mpr (by rw [hcard1 r])) j _
    obtain ⟨a, har, hbl⟩ := partitionBlock_bot r
    have hm : partitionBlockElem Pbot r j ∈ ({a} : Finset (Fin n)) :=
      hbl ▸ ((partitionBlock Pbot r).orderIsoOfFin rfl j).2
    rw [Finset.mem_singleton] at hm
    exact (congrArg Fin.val hm).trans (har.trans (by simp [finSigmaFinEquiv_apply, hj0, hcard1]))
  change koszulSign d (partitionPerm Pbot) • _ = _; rw [hperm, koszulSign_one, one_smul]
  refine multilinear_cast g (by rw [Finpartition.card_bot, Finset.card_univ, Fintype.card_fin])
    _ _ fun k hk1 hk2 ↦ ?_
  set r : Fin Pbot.parts.card := ⟨k, hk1⟩; obtain ⟨a, har, hbl⟩ := partitionBlock_bot r
  refine multilinear_cast f (hcard1 r) _ _ fun t ht1 _ ↦ ?_
  have hm : partitionBlockElem Pbot r ⟨t, ht1⟩ ∈ ({a} : Finset (Fin n)) :=
    hbl ▸ ((partitionBlock Pbot r).orderIsoOfFin rfl ⟨t, ht1⟩).2
  rw [Finset.mem_singleton] at hm; have ht0 : t = 0 := by omega
  subst ht0; rw [hm, Fin.ext har (b := ⟨k, hk2⟩)]; rfl

private theorem partitionEval_indiscrete_term {R V W U : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U]
    (g : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ W) U)
    (f : ∀ m : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ V) W)
    {n : ℕ} (hne : (Finset.univ : Finset (Fin n)).Nonempty) (d : Fin n → ℤ) (x : Fin n → V) :
    koszulSign d (partitionPerm (Finpartition.indiscrete hne.ne_empty)) •
      g (Finpartition.indiscrete hne.ne_empty).parts.card
        (fun r ↦ f (partitionBlock (Finpartition.indiscrete hne.ne_empty) r).card
          fun j ↦ x (partitionBlockElem (Finpartition.indiscrete hne.ne_empty) r j)) =
      g 1 ![f n x] := by
  set Ptop := Finpartition.indiscrete hne.ne_empty
  have hcard1 : Ptop.parts.card = 1 := by rw [Finpartition.indiscrete_parts, Finset.card_singleton]
  have hblock : ∀ r : Fin Ptop.parts.card, partitionBlock Ptop r = Finset.univ := fun r ↦ by
    have hm := partitionBlock_mem Ptop r; rwa [Finpartition.indiscrete_parts,
      Finset.mem_singleton] at hm
  have hbe : ∀ (r : Fin Ptop.parts.card) (j : Fin (partitionBlock Ptop r).card),
      (partitionBlockElem Ptop r j).1 = j.1 := fun r j ↦
    congrArg Fin.val
      (orderIsoOfFin_val_of_card (partitionBlock Ptop r) (by rw [hblock r]; simp) rfl j)
  have hperm : partitionPerm Ptop = 1 := partitionPerm_eq_one_of Ptop fun r j ↦ by
    have hr0 : r = ⟨0, by omega⟩ :=
      @Subsingleton.elim _ (Fin.subsingleton_iff_le_one.mpr (by omega)) r _
    subst hr0; exact (hbe ⟨0, by omega⟩ j).trans (by simp [finSigmaFinEquiv_apply])
  change koszulSign d (partitionPerm Ptop) • _ = _; rw [hperm, koszulSign_one, one_smul]
  refine multilinear_cast g hcard1 _ _ fun k hk1 _ ↦ ?_
  have hk0 : k = 0 := by omega
  subst hk0; set r : Fin Ptop.parts.card := ⟨0, hk1⟩
  change f (partitionBlock Ptop r).card (fun j ↦ x (partitionBlockElem Ptop r j)) = f n x
  refine multilinear_cast f (by rw [hblock r]; simp) _ _ fun t ht1 ht2 ↦ ?_
  rw [Fin.ext (hbe r ⟨t, ht1⟩) (b := ⟨t, ht2⟩)]

private theorem eq_bot_of_forall_card_eq_one {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n)))
    (h : ∀ r : Fin P.parts.card, (partitionBlock P r).card = 1) : P = ⊥ := by
  refine le_antisymm (fun B hB ↦ ⟨B, ?_, le_rfl⟩) bot_le
  rw [← image_partitionBlock P, Finset.mem_image] at hB; obtain ⟨r, _, rfl⟩ := hB
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (h r)
  exact Finpartition.mem_bot_iff.mpr ⟨a, Finset.mem_univ a, ha.symm⟩

private theorem exists_card_ge_two_of_ne_bot {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (hP : P ≠ ⊥) :
    ∃ r : Fin P.parts.card, 2 ≤ (partitionBlock P r).card := by
  by_contra hnot; push Not at hnot
  exact hP (eq_bot_of_forall_card_eq_one P fun r ↦
    by have h1 := (P.nonempty_of_mem_parts (partitionBlock_mem P r)).card_pos; have h2 :=
      hnot r; omega)

private theorem eq_indiscrete_of_card_eq_one {n : ℕ}
    (hne : (Finset.univ : Finset (Fin n)).Nonempty)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (hP : P.parts.card = 1) :
    P = Finpartition.indiscrete hne.ne_empty := by
  obtain ⟨B, hB⟩ := Finset.card_eq_one.mp hP
  have huniv : B = Finset.univ := by
    have hbi := P.biUnion_parts; rwa [hB, Finset.singleton_biUnion] at hbi
  subst huniv; cases P with | mk parts sup_parts bot_notMem => simp only at hB; subst hB; rfl

variable {R V W U : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U]

/-- The Koszul-signed partition composition sum over partitions of `Fin n`. -/
noncomputable def partitionEval (g : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ W) U)
    (f : ∀ m : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ V) W)
    {n : ℕ} (d : Fin n → ℤ) (x : Fin n → V) : U :=
  ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
    koszulSign d (partitionPerm P) • g P.parts.card fun r : Fin P.parts.card ↦
      f (partitionBlock P r).card fun j : Fin (partitionBlock P r).card ↦
        x (partitionBlockElem P r j)

/-- Definitional equation for `partitionEval`. -/
theorem partitionEval_def (g : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ W) U)
    (f : ∀ m : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ V) W)
    {n : ℕ} (d : Fin n → ℤ) (x : Fin n → V) :
    partitionEval g f d x = ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
      koszulSign d (partitionPerm P) • g P.parts.card fun r : Fin P.parts.card ↦
        f (partitionBlock P r).card fun j : Fin (partitionBlock P r).card ↦
          x (partitionBlockElem P r j) := by rfl

/-- When `f` vanishes in arities `≥ 2`, `partitionEval g f d x = g n (fun i ↦ f 1 ![x i])`. -/
theorem partitionEval_of_strict_right
    (g : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ W) U)
    (f : ∀ m : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ V) W)
    (hf : ∀ m : ℕ, 2 ≤ m → f m = 0) {n : ℕ} (d : Fin n → ℤ) (x : Fin n → V) :
    partitionEval g f d x = g n fun i ↦ f 1 ![x i] := by
  rw [partitionEval_def, Finset.sum_eq_single (⊥ : Finpartition (Finset.univ : Finset (Fin n)))]
  · exact partitionEval_bot_term g f d x
  · intro P _ hP; obtain ⟨r, hr⟩ := exists_card_ge_two_of_ne_bot P hP
    rw [(g P.parts.card).map_coord_zero r (by simp [hf _ hr]), smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Partition evaluation at arity `1`. -/
theorem partitionEval_one (g : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ W) U)
    (f : ∀ m : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ V) W) (p : ℤ) (x : V) :
    partitionEval g f ![p] ![x] = g 1 ![f 1 ![x]] := by
  have huniv : (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 1)))) = {⊥} := by
    ext P; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    refine eq_bot_of_forall_card_eq_one P fun r ↦ ?_
    have h1 := (P.nonempty_of_mem_parts (partitionBlock_mem P r)).card_pos
    have hle : (partitionBlock P r).card ≤ 1 := by
      simpa using Finset.card_le_univ (partitionBlock P r)
    omega
  rw [partitionEval_def, huniv, Finset.sum_singleton, partitionEval_bot_term g f ![p] ![x]]
  congr 1; ext i; fin_cases i; rfl

/-- Partition evaluation at arity `2`. -/
theorem partitionEval_two (g : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ W) U)
    (f : ∀ m : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ V) W) (p q : ℤ) (x y : V) :
    partitionEval g f ![p, q] ![x, y] = g 1 ![f 2 ![x, y]] + g 2 ![f 1 ![x], f 1 ![y]] := by
  have hne : (Finset.univ : Finset (Fin 2)).Nonempty := Finset.univ_nonempty
  set Ptop := Finpartition.indiscrete hne.ne_empty
  set Pbot : Finpartition (Finset.univ : Finset (Fin 2)) := ⊥
  have hne_tb : Ptop ≠ Pbot := fun h ↦ by
    have hc := congrArg (fun P : Finpartition (Finset.univ : Finset (Fin 2)) ↦ P.parts.card) h
    have h1 : Ptop.parts.card = 1 := by rw [Finpartition.indiscrete_parts, Finset.card_singleton]
    have h2 : Pbot.parts.card = 2 := by
      rw [Finpartition.card_bot, Finset.card_univ, Fintype.card_fin]
    omega
  have huniv :
      (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 2)))) = {Ptop, Pbot} := by
    ext P; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hle : P.parts.card ≤ 2 := by simpa using P.card_parts_le_card
    have hne0 : P.parts.card ≠ 0 := fun h0 ↦
      hne.ne_empty (Finpartition.parts_eq_empty_iff.mp (Finset.card_eq_zero.mp h0))
    rcases (by omega : P.parts.card = 1 ∨ P.parts.card = 2) with h1 | h2
    · exact Or.inl (eq_indiscrete_of_card_eq_one hne P h1)
    · refine Or.inr (eq_bot_of_forall_card_eq_one P fun r ↦ ?_)
      by_contra hne1
      have hge2 : 2 ≤ (partitionBlock P r).card := by
        have := (P.nonempty_of_mem_parts (partitionBlock_mem P r)).card_pos; omega
      have hsum := sum_card_partitionBlock P
      have hsplit := (Finset.add_sum_erase Finset.univ (fun s ↦ (partitionBlock P s).card)
        (Finset.mem_univ r)).symm
      obtain ⟨s, hs⟩ := Finset.card_eq_one.mp (show (Finset.univ.erase r).card = 1 by
        rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin, h2])
      have hs1 := (P.nonempty_of_mem_parts (partitionBlock_mem P s)).card_pos
      rw [hs, Finset.sum_singleton] at hsplit; omega
  rw [partitionEval_def, huniv, Finset.sum_pair hne_tb,
    partitionEval_indiscrete_term g f hne ![p, q] ![x, y],
    partitionEval_bot_term g f ![p, q] ![x, y]]
  congr 1; congr 1; ext i; fin_cases i <;> rfl

end PartitionEval

/-! ### 2. All-arity and strict shifted $L_\infty$-morphisms -/

/-- An **all-arity shifted $L_\infty$-morphism** `f : L₁ → L₂` between shifted
$L_\infty$-algebras. -/
@[ext]
structure ShiftedLInfinityHom {R V W : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (L₁ : ShiftedLInfinityAlgebra R V) (L₂ : ShiftedLInfinityAlgebra R W) where
  /-- The `n`-ary multilinear component `f_n : V^⊗n → W` of the shifted $L_\infty$-morphism. -/
  f : ∀ n : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) W
  f_zero : f 0 = 0
  f_degree : ∀ n : ℕ, 0 < n →
    TauCeti.MultilinearMap.IsHomogeneous (f n) (fun _ ↦ L₁.grading.piece) L₂.grading.piece 0
  f_symm : ∀ n : ℕ, IsGradedSymmetric L₁.grading (f n)
  hom_rel : ∀ (n : ℕ), 0 < n → ∀ (d : Fin n → ℤ) (x : Fin n → V),
    (∀ i, x i ∈ L₁.grading.piece (d i)) → unshuffleEval f L₁.b d x = partitionEval L₂.b f d x

namespace ShiftedLInfinityHom

section Operations

private lemma update_singleton {V : Type*} (a b : V) : Function.update ![a] 0 b = ![b] := by
  ext i; fin_cases i; rfl

variable {R V W U : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U]
  {L₁ : ShiftedLInfinityAlgebra R V} {L₂ : ShiftedLInfinityAlgebra R W}
  {L₃ : ShiftedLInfinityAlgebra R U}

/-- The underlying linear chain map `f_1 : V →ₗ[R] W` of a shifted $L_\infty$-morphism. -/
def linearMap (f : ShiftedLInfinityHom L₁ L₂) : V →ₗ[R] W where
  toFun x := f.f 1 ![x]
  map_add' x y := by
    have h := (f.f 1).map_update_add ![x] 0 x y
    rwa [update_singleton, update_singleton, update_singleton] at h
  map_smul' r x := by
    have h := (f.f 1).map_update_smul ![x] 0 r x
    rwa [update_singleton, update_singleton] at h

/-- Evaluation of `linearMap`. -/
@[simp]
theorem linearMap_apply (f : ShiftedLInfinityHom L₁ L₂) (x : V) : f.linearMap x = f.f 1 ![x] := by
  rfl

/-- The linear component `f.linearMap` is homogeneous of degree `0`. -/
theorem isHomogeneous_linearMap (f : ShiftedLInfinityHom L₁ L₂) :
    TauCeti.LinearMap.IsHomogeneous f.linearMap L₁.grading.piece L₂.grading.piece 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]; intro p x hx
  simpa using (f.f_degree 1 (by decide)).map_mem ![p] ![x] (fun i ↦ by fin_cases i; exact hx)

/-- The linear component `f.linearMap` is a chain map (`f_1 ∘ b_1 = b_1 ∘ f_1`). -/
theorem linearMap_comp_differential (f : ShiftedLInfinityHom L₁ L₂) :
    f.linearMap ∘ₗ L₁.differential = L₂.differential ∘ₗ f.linearMap := by
  refine L₁.grading.linearMap_ext fun p x hx ↦ ?_
  have h1 := f.hom_rel 1 (by decide) ![p] ![x] (fun i ↦ by fin_cases i; exact hx)
  rw [unshuffleEval_one, partitionEval_one] at h1
  simpa [linearMap_apply, ShiftedLInfinityAlgebra.differential_apply] using h1

/-- A shifted $L_\infty$-morphism is **strict** if all higher components `f n` (`n ≥ 2`) vanish. -/
def IsStrict (f : ShiftedLInfinityHom L₁ L₂) : Prop := ∀ n : ℕ, 2 ≤ n → f.f n = 0

/-- Characterization of strict shifted $L_\infty$-morphisms. -/
theorem isStrict_iff (f : ShiftedLInfinityHom L₁ L₂) :
    f.IsStrict ↔ ∀ n : ℕ, 2 ≤ n → f.f n = 0 := Iff.rfl

private theorem unshuffles_of_eq_zero {p q : ℕ} (hq : q = 0) :
    unshuffles p q = {(1 : Equiv.Perm (Fin (p + q)))} := by subst hq; exact unshuffles_zero_right p

private theorem unshuffleTerm_self
    (f : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ V) W)
    (g : ∀ k : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ V) V)
    {n : ℕ} (hnn : n ≤ n) (d : Fin n → ℤ) (x : Fin n → V) :
    unshuffleTerm f g (d ∘ finCongr (Nat.add_sub_of_le hnn))
      (x ∘ finCongr (Nat.add_sub_of_le hnn)) = f 1 ![g n x] := by
  rw [unshuffleTerm_def, unshuffles_of_eq_zero (Nat.sub_self n), Finset.sum_singleton,
    koszulSign_one, one_smul]
  refine multilinear_cast f (by omega : n - n + 1 = 1) _ _ fun k hk1 _ ↦ ?_
  have hk0 : k = 0 := by omega
  subst hk0; rfl

/-- A strict shifted $L_\infty$-morphism commutes strictly with all positive-arity brackets. -/
theorem IsStrict.map_b {f : ShiftedLInfinityHom L₁ L₂} (hf : f.IsStrict)
    {n : ℕ} (hn : 0 < n) (x : Fin n → V) :
    f.linearMap (L₁.b n x) = L₂.b n (f.linearMap ∘ x) := by
  refine MultilinearMap.congr_fun
    (InternalGrading.multilinearMap_ext
      (f := f.linearMap.compMultilinearMap (L₁.b n))
      (g := (L₂.b n).compLinearMap fun _ ↦ f.linearMap)
      (fun _ : Fin n ↦ L₁.grading) fun d y hy ↦ ?_) x
  have hlhs : unshuffleEval f.f L₁.b d y = f.linearMap (L₁.b n y) := by
    rw [unshuffleEval_def, Finset.sum_eq_single n]
    · simp only [le_refl, ↓reduceDIte]; exact unshuffleTerm_self f.f L₁.b (le_refl n) d y
    · intro p hp hpn; obtain ⟨_, hple⟩ := Finset.mem_Icc.mp hp
      simp only [hple, ↓reduceDIte, unshuffleTerm_def]
      exact Finset.sum_eq_zero fun σ _ ↦ by rw [hf (n - p + 1) (by omega), zero_apply, smul_zero]
    · intro h; exact absurd (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) h
  change f.linearMap (L₁.b n y) = L₂.b n fun i ↦ f.f 1 ![y i]
  rw [← hlhs, ← partitionEval_of_strict_right L₂.b f.f hf d y, f.hom_rel n hn d y hy]

private def strictMultilinear (φ : V →ₗ[R] W) :
    ∀ n : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ V) W
  | 1 => { toFun := fun x ↦ φ (x 0)
           map_update_add' := fun _ i _ _ ↦ by fin_cases i; simp
           map_update_smul' := fun _ i _ _ ↦ by fin_cases i; simp }
  | _ => 0

/-- Construct a strict shifted $L_\infty$-morphism from a degree-`0` bracket-preserving linear
map. -/
def ofStrict (φ : V →ₗ[R] W)
    (hdeg : TauCeti.LinearMap.IsHomogeneous φ L₁.grading.piece L₂.grading.piece 0)
    (hcomm : ∀ (n : ℕ), 0 < n → ∀ x : Fin n → V, φ (L₁.b n x) = L₂.b n (φ ∘ x)) :
    ShiftedLInfinityHom L₁ L₂ where
  f := strictMultilinear φ
  f_zero := rfl
  f_degree n hn := by
    match n with
    | 0 => omega
    | 1 => rw [TauCeti.MultilinearMap.isHomogeneous_def]; intro d x hx
           simpa [strictMultilinear, Fin.sum_univ_one] using hdeg.map_mem (hx 0)
    | _ + 2 => exact TauCeti.MultilinearMap.isHomogeneous_zero _ _ _
  f_symm n := by
    match n with
    | 0 => exact isGradedSymmetric_zero _ 0
    | 1 => exact isGradedSymmetric_of_fin_one _ _
    | n + 2 => exact isGradedSymmetric_zero _ (n + 2)
  hom_rel n hn d x _ := by
    have hstrict : ∀ m : ℕ, 2 ≤ m → strictMultilinear φ m = 0 := fun m hm ↦ by
      match m with | 0 | 1 => omega | _ + 2 => rfl
    rw [partitionEval_of_strict_right L₂.b _ hstrict d x, unshuffleEval_def, Finset.sum_eq_single n]
    · simp only [le_refl, ↓reduceDIte]
      rw [unshuffleTerm_self (strictMultilinear φ) L₁.b (le_refl n) d x]; exact hcomm n hn x
    · intro p hp hpn; obtain ⟨_, hple⟩ := Finset.mem_Icc.mp hp
      simp only [hple, ↓reduceDIte, unshuffleTerm_def]
      exact Finset.sum_eq_zero fun σ _ ↦ by
        rw [hstrict (n - p + 1) (by omega), zero_apply, smul_zero]
    · intro h; exact absurd (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) h

/-- `ofStrict` is always strict. -/
theorem ofStrict_isStrict (φ : V →ₗ[R] W)
    (hdeg : TauCeti.LinearMap.IsHomogeneous φ L₁.grading.piece L₂.grading.piece 0)
    (hcomm : ∀ (n : ℕ), 0 < n → ∀ x : Fin n → V, φ (L₁.b n x) = L₂.b n (φ ∘ x)) :
    (ofStrict φ hdeg hcomm).IsStrict := fun n hn ↦ by
  match n with | 0 | 1 => omega | _ + 2 => rfl

/-- The linear component of `ofStrict φ` is `φ`. -/
@[simp]
theorem ofStrict_linearMap (φ : V →ₗ[R] W)
    (hdeg : TauCeti.LinearMap.IsHomogeneous φ L₁.grading.piece L₂.grading.piece 0)
    (hcomm : ∀ (n : ℕ), 0 < n → ∀ x : Fin n → V, φ (L₁.b n x) = L₂.b n (φ ∘ x)) :
    (ofStrict φ hdeg hcomm).linearMap = φ := by ext x; rfl

/-- The identity shifted $L_\infty$-morphism on `L`. -/
def id (L : ShiftedLInfinityAlgebra R V) : ShiftedLInfinityHom L L :=
  ofStrict LinearMap.id
    (by rw [TauCeti.LinearMap.isHomogeneous_def]; intro p x hx; simpa using hx) (fun _ _ _ ↦ rfl)

/-- The identity morphism is strict. -/
theorem id_isStrict (L : ShiftedLInfinityAlgebra R V) : (id L).IsStrict := ofStrict_isStrict _ _ _

/-- The linear component of `id L` is `LinearMap.id`. -/
@[simp]
theorem id_linearMap (L : ShiftedLInfinityAlgebra R V) : (id L).linearMap = LinearMap.id := by
  ext x; rfl

/-- Post-compose `f : L₁ → L₂` with a strict morphism `g : L₂ → L₃`. -/
noncomputable def compOfStrictRight (g : ShiftedLInfinityHom L₂ L₃) (hg : g.IsStrict)
    (f : ShiftedLInfinityHom L₁ L₂) : ShiftedLInfinityHom L₁ L₃ where
  f n := g.linearMap.compMultilinearMap (f.f n)
  f_zero := by ext x; simp [f.f_zero]
  f_degree n hn := by
    rw [TauCeti.MultilinearMap.isHomogeneous_def]; intro d x hx
    simpa using g.isHomogeneous_linearMap.map_mem ((f.f_degree n hn).map_mem d x hx)
  f_symm n := by
    rw [isGradedSymmetric_iff]; intro σ d x hx
    change g.linearMap (f.f n (x ∘ σ)) = koszulSign d σ • g.linearMap (f.f n x)
    rw [(isGradedSymmetric_iff _ _).mp (f.f_symm n) σ d x hx,
      Units.smul_def, _root_.map_zsmul, ← Units.smul_def]
  hom_rel n hn d x hx := by
    have hrel := congrArg g.linearMap (f.hom_rel n hn d x hx)
    have hlhs : unshuffleEval (fun k ↦ g.linearMap.compMultilinearMap (f.f k)) L₁.b d x =
        g.linearMap (unshuffleEval f.f L₁.b d x) := by
      simp only [unshuffleEval_def, map_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [(Finset.mem_Icc.mp hp).2, ↓reduceDIte, unshuffleTerm_def, map_sum]
      exact Finset.sum_congr rfl fun σ _ ↦ by
        rw [Units.smul_def, Units.smul_def, _root_.map_zsmul]; rfl
    have hrhs : partitionEval L₃.b (fun k ↦ g.linearMap.compMultilinearMap (f.f k)) d x =
        g.linearMap (partitionEval L₂.b f.f d x) := by
      simp only [partitionEval_def, map_sum]; refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [Units.smul_def, Units.smul_def, _root_.map_zsmul]; congr 1
      have hne : P.parts.card ≠ 0 := fun h0 ↦ by
        have hem := Finpartition.parts_eq_empty_iff.mp (Finset.card_eq_zero.mp h0)
        have hm := Finset.mem_univ (⟨0, hn⟩ : Fin n)
        rw [hem] at hm; exact Finset.notMem_empty _ hm
      exact (hg.map_b (Nat.pos_of_ne_zero hne) _).symm
    rw [hlhs, hrhs, hrel]

/-- The linear component of `compOfStrictRight g hg f` is `g.linearMap ∘ₗ f.linearMap`. -/
@[simp]
theorem compOfStrictRight_linearMap (g : ShiftedLInfinityHom L₂ L₃) (hg : g.IsStrict)
    (f : ShiftedLInfinityHom L₁ L₂) :
    (compOfStrictRight g hg f).linearMap = g.linearMap ∘ₗ f.linearMap := by ext x; rfl

/-- Any homogeneous DG Lie algebra homomorphism induces a strict shifted $L_\infty$-morphism. -/
noncomputable def ofDGLieHom (G₁ : InternalGrading R V ℤ) (G₂ : InternalGrading R W ℤ) (s : ℤ)
    (br₁ : V →ₗ[R] V →ₗ[R] V) (d₁ : V →ₗ[R] V) (br₂ : W →ₗ[R] W →ₗ[R] W) (d₂ : W →ₗ[R] W)
    [IsDGLieAlgebra G₁.piece s br₁ d₁] [IsDGLieAlgebra G₂.piece s br₂ d₂]
    (φ : V →ₗ[R] W) (hdeg : TauCeti.LinearMap.IsHomogeneous φ G₁.piece G₂.piece 0)
    (hd : φ ∘ₗ d₁ = d₂ ∘ₗ φ) (hbr : ∀ x y : V, φ (br₁ x y) = br₂ (φ x) (φ y)) :
    ShiftedLInfinityHom
      (ShiftedLInfinityAlgebra.ofDGLie G₁ s br₁ d₁)
      (ShiftedLInfinityAlgebra.ofDGLie G₂ s br₂ d₂) :=
  ofStrict φ
    (by rw [TauCeti.LinearMap.isHomogeneous_def]; intro p x hx
        rw [ShiftedLInfinityAlgebra.ofDGLie_grading, InternalGrading.shift_piece] at hx ⊢
        simpa using hdeg.map_mem hx)
    (fun n hn x ↦ by
      match n with
      | 0 => omega
      | 1 => simpa using LinearMap.congr_fun hd (x 0)
      | 2 =>
        let L₁' := ShiftedLInfinityAlgebra.ofDGLie G₁ s br₁ d₁
        let L₂' := ShiftedLInfinityAlgebra.ofDGLie G₂ s br₂ d₂
        refine MultilinearMap.congr_fun
          (InternalGrading.multilinearMap_ext
            (f := φ.compMultilinearMap (L₁'.b 2))
            (g := (L₂'.b 2).compLinearMap fun _ ↦ φ)
            (fun _ : Fin 2 ↦ G₁.shift (1 - s)) fun deg y hy ↦ ?_) x
        have hy0 : y = ![y 0, y 1] := by ext i; fin_cases i <;> rfl
        have hφ0 : φ (y 0) ∈ (G₂.shift (1 - s)).piece (deg 0) := by
          have h0 := hy 0; rw [InternalGrading.shift_piece] at h0 ⊢; simpa using hdeg.map_mem h0
        change φ ((ShiftedLInfinityAlgebra.ofDGLie G₁ s br₁ d₁).b 2 y) =
          (ShiftedLInfinityAlgebra.ofDGLie G₂ s br₂ d₂).b 2 (fun i ↦ φ (y i))
        rw [hy0, ShiftedLInfinityAlgebra.ofDGLie_b_two_of_mem G₁ s br₁ d₁ (hy 0),
          show (fun i : Fin 2 ↦ φ (![y 0, y 1] i)) = ![φ (y 0), φ (y 1)] from by
            ext i; fin_cases i <;> rfl,
          ShiftedLInfinityAlgebra.ofDGLie_b_two_of_mem G₂ s br₂ d₂ hφ0,
          Units.smul_def, _root_.map_zsmul, ← Units.smul_def, hbr]
      | _ + 3 => simp)

end Operations

end ShiftedLInfinityHom

/-! ### 3. Induced cohomology map and graded Lie bracket -/

section Cohomology

private lemma update_pair_zero {V : Type*} (a b c : V) : Function.update ![a, b] 0 c = ![c, b] := by
  ext i; fin_cases i <;> rfl

private lemma update_pair_one {V : Type*} (a b c : V) : Function.update ![a, b] 1 c = ![a, c] := by
  ext i; fin_cases i <;> rfl

variable {R V W : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- The linear map on degree-`i` cohomology `H^i(b_1)` induced by `f : L₁ → L₂`. -/
def ShiftedLInfinityHom.cohomologyMap
    {L₁ : ShiftedLInfinityAlgebra R V} {L₂ : ShiftedLInfinityAlgebra R W}
    (f : ShiftedLInfinityHom L₁ L₂) (i : ℤ) :
    L₁.differential.cohomology L₁.grading.piece i →ₗ[R]
      L₂.differential.cohomology L₂.grading.piece i :=
  LinearMap.cohomologyMap
    (hdeg := fun ha ↦ by simpa using f.isHomogeneous_linearMap.map_mem ha)
    (hD := fun _ ↦ (LinearMap.congr_fun f.linearMap_comp_differential _).symm) f.linearMap i

/-- Evaluation of `cohomologyMap` on a cocycle class. -/
@[simp]
theorem ShiftedLInfinityHom.cohomologyMap_mk
    {L₁ : ShiftedLInfinityAlgebra R V} {L₂ : ShiftedLInfinityAlgebra R W}
    (f : ShiftedLInfinityHom L₁ L₂) (i : ℤ) (a : L₁.differential.cocycles L₁.grading.piece i) :
    f.cohomologyMap i (Submodule.Quotient.mk a) = Submodule.Quotient.mk
      ⟨f.linearMap a, LinearMap.apply_mem_cocycles_of_mem_cocycles f.linearMap
        (fun ha ↦ by simpa using f.isHomogeneous_linearMap.map_mem ha)
        (fun _ ↦ (LinearMap.congr_fun f.linearMap_comp_differential _).symm) a.2⟩ :=
  LinearMap.cohomologyMap_mk f.linearMap
    (fun ha ↦ by simpa using f.isHomogeneous_linearMap.map_mem ha)
    (fun _ ↦ (LinearMap.congr_fun f.linearMap_comp_differential _).symm) a

/-- The identity shifted $L_\infty$-morphism induces the identity on cohomology. -/
@[simp]
theorem ShiftedLInfinityHom.cohomologyMap_id (L : ShiftedLInfinityAlgebra R V) (i : ℤ) :
    (ShiftedLInfinityHom.id L).cohomologyMap i = LinearMap.id := by
  refine LinearMap.ext fun a ↦ ?_
  induction a using Submodule.Quotient.induction_on with | H x =>
  simp [ShiftedLInfinityHom.cohomologyMap_mk]

private def bTwoBilinear (L : ShiftedLInfinityAlgebra R V) : V →ₗ[R] V →ₗ[R] V where
  toFun x :=
    { toFun := fun y ↦ L.b 2 ![x, y]
      map_add' := fun y₁ y₂ ↦ by
        have h := (L.b 2).map_update_add ![x, y₁] 1 y₁ y₂
        rwa [update_pair_one, update_pair_one, update_pair_one] at h
      map_smul' := fun r y ↦ by
        have h := (L.b 2).map_update_smul ![x, y] 1 r y
        rwa [update_pair_one, update_pair_one] at h }
  map_add' x₁ x₂ := by
    ext y; have h := (L.b 2).map_update_add ![x₁, y] 0 x₁ x₂
    rwa [update_pair_zero, update_pair_zero, update_pair_zero] at h
  map_smul' r x := by
    ext y; have h := (L.b 2).map_update_smul ![x, y] 0 r x
    rwa [update_pair_zero, update_pair_zero] at h

private theorem bTwoBilinear_mem (L : ShiftedLInfinityAlgebra R V) {i j : ℤ} {a b : V}
    (ha : a ∈ L.grading.piece i) (hb : b ∈ L.grading.piece j) :
    bTwoBilinear L a b ∈ L.grading.piece (i + j + 1) := by
  simpa [bTwoBilinear, Fin.sum_univ_two] using
    (L.b_degree 2 (by decide)).map_mem ![i, j] ![a, b] (fun k ↦ by fin_cases k <;> assumption)

/-- The binary bracket `L.b 2 ![a, b]` of two cocycles is a cocycle. -/
theorem ShiftedLInfinityAlgebra.b_two_mem_cocycles (L : ShiftedLInfinityAlgebra R V) {i j : ℤ}
    {a b : V} (ha : a ∈ L.differential.cocycles L.grading.piece i)
    (hb : b ∈ L.differential.cocycles L.grading.piece j) :
    L.b 2 ![a, b] ∈ L.differential.cocycles L.grading.piece (i + j + 1) := by
  rw [LinearMap.mem_cocycles_iff] at ha hb ⊢; refine ⟨?_, bTwoBilinear_mem L ha.2 hb.2⟩
  have hleib := L.graded_leibniz ha.2 hb.2
  simp only [ShiftedLInfinityAlgebra.differential_apply] at ha hb ⊢
  have h0 : L.b 2 ![0, b] = 0 := (L.b 2).map_coord_zero 0 rfl
  have h1 : L.b 2 ![a, 0] = 0 := (L.b 2).map_coord_zero 1 rfl
  rw [ha.1, hb.1, h0, h1, smul_zero, add_zero, add_zero] at hleib; exact hleib

/-- The degree-`+1` graded Lie bracket on cohomology `H^*(b_1)` induced by `L.b 2`. -/
def ShiftedLInfinityAlgebra.cohomologyBracket (L : ShiftedLInfinityAlgebra R V) (i j : ℤ) :
    L.differential.cohomology L.grading.piece i →ₗ[R]
      L.differential.cohomology L.grading.piece j →ₗ[R]
        L.differential.cohomology L.grading.piece (i + j + 1) :=
  LinearMap.liftQ₂ _ _
    ((LinearMap.mk₂ R
      (fun (a : L.differential.cocycles L.grading.piece i)
           (b : L.differential.cocycles L.grading.piece j) ↦
        (⟨bTwoBilinear L a b, L.b_two_mem_cocycles a.2 b.2⟩ :
          L.differential.cocycles L.grading.piece (i + j + 1)))
      (fun _ _ _ ↦ Subtype.ext ((bTwoBilinear L).map_add₂ _ _ _))
      (fun _ _ _ ↦ Subtype.ext ((bTwoBilinear L).map_smul₂ _ _ _))
      (fun _ _ _ ↦ Subtype.ext ((bTwoBilinear L _).map_add _ _))
      (fun _ _ _ ↦ Subtype.ext ((bTwoBilinear L _).map_smul _ _))).compr₂ (Submodule.mkQ _))
    (fun a ha ↦ LinearMap.ext fun b ↦ (Submodule.Quotient.mk_eq_zero _).2 <| by
      obtain ⟨x, hx, hxa⟩ := (LinearMap.mem_coboundaries_iff).1 ha
      change L.differential x = a.1 at hxa; have hb := (LinearMap.mem_cocycles_iff).1 b.2
      refine (LinearMap.mem_coboundaries_iff).2 ⟨-L.b 2 ![x, b.1],
        Submodule.neg_mem _ ((by ring : i - 1 + j + 1 = i + j + 1 - 1) ▸
          bTwoBilinear_mem L hx hb.2), ?_⟩
      have hleib := L.graded_leibniz hx hb.2
      simp only [ShiftedLInfinityAlgebra.differential_apply] at hb ⊢
      have h1 : L.b 2 ![x, 0] = 0 := (L.b 2).map_coord_zero 1 rfl
      rw [hb.1, h1, smul_zero, add_zero] at hleib
      change L.b 1 ![-L.b 2 ![x, b.1]] = L.b 2 ![a.1, b.1]
      have hneg : L.b 1 ![-L.b 2 ![x, b.1]] = -L.b 1 ![L.b 2 ![x, b.1]] := by
        simpa using L.differential.map_neg (L.b 2 ![x, b.1])
      rw [← hxa, ShiftedLInfinityAlgebra.differential_apply, hneg]
      exact neg_eq_iff_add_eq_zero.mpr (by simpa [add_comm] using hleib))
    (fun b hb ↦ LinearMap.ext fun a ↦ (Submodule.Quotient.mk_eq_zero _).2 <| by
      obtain ⟨y, hy, hyb⟩ := (LinearMap.mem_coboundaries_iff).1 hb
      change L.differential y = b.1 at hyb; have ha := (LinearMap.mem_cocycles_iff).1 a.2
      have hmem : L.b 2 ![a.1, y] ∈ L.grading.piece (i + j + 1 - 1) :=
        (by ring : i + (j - 1) + 1 = i + j + 1 - 1) ▸ bTwoBilinear_mem L ha.2 hy
      refine (LinearMap.mem_coboundaries_iff).2 ⟨(-i.negOnePow : ℤ) • L.b 2 ![a.1, y],
        zsmul_mem hmem (-i.negOnePow : ℤ), ?_⟩
      have hleib := L.graded_leibniz ha.2 hy
      simp only [ShiftedLInfinityAlgebra.differential_apply] at ha ⊢
      have h0 : L.b 2 ![0, y] = 0 := (L.b 2).map_coord_zero 0 rfl
      rw [ha.1, h0, add_zero] at hleib
      change L.b 1 ![(-i.negOnePow : ℤ) • L.b 2 ![a.1, y]] = L.b 2 ![a.1, b.1]
      have hsm : L.b 1 ![(-i.negOnePow : ℤ) • L.b 2 ![a.1, y]] =
          (-i.negOnePow : ℤ) • L.b 1 ![L.b 2 ![a.1, y]] := by
        simpa using _root_.map_zsmul L.differential (-i.negOnePow : ℤ) (L.b 2 ![a.1, y])
      rw [← hyb, ShiftedLInfinityAlgebra.differential_apply, hsm]
      rcases Int.units_eq_one_or i.negOnePow with hi | hi
      · simp only [hi, Units.val_one, neg_smul, one_smul] at hleib ⊢
        exact neg_eq_iff_add_eq_zero.mpr (by simpa [add_comm] using hleib)
      · rw [hi, Units.neg_smul, one_smul] at hleib
        rw [hi, show (-↑(-1 : ℤˣ) : ℤ) • L.b 1 ![L.b 2 ![a.1, y]] =
          L.b 1 ![L.b 2 ![a.1, y]] by simp]
        exact add_neg_eq_zero.mp hleib)

/-- Evaluation of `cohomologyBracket` on cocycle classes. -/
@[simp]
theorem ShiftedLInfinityAlgebra.cohomologyBracket_mk (L : ShiftedLInfinityAlgebra R V) (i j : ℤ)
    (a : L.differential.cocycles L.grading.piece i)
    (b : L.differential.cocycles L.grading.piece j) :
    L.cohomologyBracket i j (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk ⟨L.b 2 ![a, b], L.b_two_mem_cocycles a.2 b.2⟩ := by
  simp [ShiftedLInfinityAlgebra.cohomologyBracket, bTwoBilinear]

/-- Every shifted $L_\infty$-morphism `f : L₁ → L₂` intertwines the induced brackets on
`H^*(b_1)`. -/
theorem ShiftedLInfinityHom.cohomologyMap_cohomologyBracket
    {L₁ : ShiftedLInfinityAlgebra R V} {L₂ : ShiftedLInfinityAlgebra R W}
    (f : ShiftedLInfinityHom L₁ L₂) (i j : ℤ)
    (x : L₁.differential.cohomology L₁.grading.piece i)
    (y : L₁.differential.cohomology L₁.grading.piece j) :
    f.cohomologyMap (i + j + 1) (L₁.cohomologyBracket i j x y) =
      L₂.cohomologyBracket i j (f.cohomologyMap i x) (f.cohomologyMap j y) := by
  induction x using Submodule.Quotient.induction_on with | H a =>
  induction y using Submodule.Quotient.induction_on with | H b =>
  rw [ShiftedLInfinityAlgebra.cohomologyBracket_mk, ShiftedLInfinityHom.cohomologyMap_mk,
    ShiftedLInfinityHom.cohomologyMap_mk, ShiftedLInfinityHom.cohomologyMap_mk,
    ShiftedLInfinityAlgebra.cohomologyBracket_mk, LinearMap.cohomology_mk_eq_mk_iff]
  have ha := (LinearMap.mem_cocycles_iff).1 a.2; have hb := (LinearMap.mem_cocycles_iff).1 b.2
  have hab : ∀ k : Fin 2, (![a.1, b.1] k) ∈ L₁.grading.piece (![i, j] k) := fun k ↦ by
    fin_cases k <;> [exact ha.2; exact hb.2]
  refine (LinearMap.mem_coboundaries_iff).2 ⟨f.f 2 ![a.1, b.1], ?_, ?_⟩
  · simpa [Fin.sum_univ_two] using (f.f_degree 2 (by decide)).map_mem ![i, j] ![a.1, b.1] hab
  · have h2 := f.hom_rel 2 (by decide) ![i, j] ![a.1, b.1] hab
    rw [unshuffleEval_two, partitionEval_two] at h2
    simp only [ShiftedLInfinityAlgebra.differential_apply] at ha hb
    have hf0 : f.f 2 ![0, b.1] = 0 := (f.f 2).map_coord_zero 0 rfl
    have hf1 : f.f 2 ![0, a.1] = 0 := (f.f 2).map_coord_zero 0 rfl
    rw [ha.1, hb.1, hf0, hf1, smul_zero, zero_add, zero_add] at h2
    simp only [ShiftedLInfinityAlgebra.differential_apply, ShiftedLInfinityHom.linearMap_apply]
    exact eq_sub_of_add_eq h2.symm

end Cohomology

/-! ### 4. Maurer--Cartan curvature and Maurer--Cartan elements -/

section MaurerCartan

variable {R V W : Type*} [CommRing R] [Algebra ℚ R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- The arity-`N` truncated Maurer--Cartan curvature of `x : V` over a `ℚ`-algebra `R`. -/
def ShiftedLInfinityAlgebra.mcCurvature (L : ShiftedLInfinityAlgebra R V) (N : ℕ) (x : V) : V :=
  ∑ n ∈ Finset.Icc 1 N, (algebraMap ℚ R (n.factorial : ℚ)⁻¹) • L.b n (fun _ ↦ x)

/-- Definitional equation for `mcCurvature`. -/
theorem ShiftedLInfinityAlgebra.mcCurvature_def (L : ShiftedLInfinityAlgebra R V) (N : ℕ) (x : V) :
    L.mcCurvature N x =
      ∑ n ∈ Finset.Icc 1 N, (algebraMap ℚ R (n.factorial : ℚ)⁻¹) • L.b n (fun _ ↦ x) := by rfl

/-- The arity-`0` truncated Maurer--Cartan curvature is `0`. -/
@[simp]
theorem ShiftedLInfinityAlgebra.mcCurvature_zero_arity (L : ShiftedLInfinityAlgebra R V) (x : V) :
    L.mcCurvature 0 x = 0 := by simp [ShiftedLInfinityAlgebra.mcCurvature_def]

/-- The arity-`1` truncated Maurer--Cartan curvature is `L.b 1 ![x]`. -/
@[simp]
theorem ShiftedLInfinityAlgebra.mcCurvature_one (L : ShiftedLInfinityAlgebra R V) (x : V) :
    L.mcCurvature 1 x = L.b 1 ![x] := by
  rw [ShiftedLInfinityAlgebra.mcCurvature_def, Finset.Icc_self, Finset.sum_singleton]
  have h1 : (algebraMap ℚ R ((Nat.factorial 1 : ℚ)⁻¹)) = 1 := by simp
  rw [h1, one_smul]; congr 1; ext i; fin_cases i; rfl

/-- The arity-`2` truncated Maurer--Cartan curvature is `L.b 1 ![x] + (1/2) • L.b 2 ![x, x]`. -/
theorem ShiftedLInfinityAlgebra.mcCurvature_two (L : ShiftedLInfinityAlgebra R V) (x : V) :
    L.mcCurvature 2 x = L.b 1 ![x] + (algebraMap ℚ R (2 : ℚ)⁻¹) • L.b 2 ![x, x] := by
  rw [ShiftedLInfinityAlgebra.mcCurvature_def,
    show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide)]
  have h1 : (algebraMap ℚ R ((Nat.factorial 1 : ℚ)⁻¹)) = 1 := by simp
  have h2 : (algebraMap ℚ R ((Nat.factorial 2 : ℚ)⁻¹)) = algebraMap ℚ R (2 : ℚ)⁻¹ := by norm_num
  rw [h1, one_smul, h2]; congr 1; · congr 1; ext i; fin_cases i; rfl
  · congr 2; ext i; fin_cases i <;> rfl

/-- The Maurer--Cartan curvature of `0` vanishes in every truncation arity `N`. -/
@[simp]
theorem ShiftedLInfinityAlgebra.mcCurvature_zero_elem (L : ShiftedLInfinityAlgebra R V) (N : ℕ) :
    L.mcCurvature N 0 = 0 := by
  rw [ShiftedLInfinityAlgebra.mcCurvature_def]
  exact Finset.sum_eq_zero fun n hn ↦ by
    rw [(L.b n).map_coord_zero ⟨0, (Finset.mem_Icc.mp hn).1⟩ rfl, smul_zero]

/-- For `x ∈ L.grading.piece 0`, `L.mcCurvature N x` lies in `L.grading.piece 1`. -/
theorem ShiftedLInfinityAlgebra.mcCurvature_mem_one (L : ShiftedLInfinityAlgebra R V) (N : ℕ)
    {x : V} (hx : x ∈ L.grading.piece 0) : L.mcCurvature N x ∈ L.grading.piece 1 := by
  rw [ShiftedLInfinityAlgebra.mcCurvature_def]
  refine Submodule.sum_mem _ fun n hn ↦ (L.grading.piece 1).smul_mem _ ?_
  simpa using (L.b_degree n (Finset.mem_Icc.mp hn).1).map_mem (fun _ ↦ 0) (fun _ ↦ x) (fun _ ↦ hx)

/-- If `L.b n (fun _ ↦ x) = 0` for `n > N`, then `L.mcCurvature M x = L.mcCurvature N x`. -/
theorem ShiftedLInfinityAlgebra.mcCurvature_eq_of_b_eq_zero (L : ShiftedLInfinityAlgebra R V)
    {N M : ℕ} (hNM : N ≤ M) {x : V} (hx : ∀ n : ℕ, N < n → L.b n (fun _ ↦ x) = 0) :
    L.mcCurvature M x = L.mcCurvature N x := by
  rw [ShiftedLInfinityAlgebra.mcCurvature_def, ShiftedLInfinityAlgebra.mcCurvature_def]
  symm; refine Finset.sum_subset (Finset.Icc_subset_Icc_right hNM) fun n hn hnot ↦ ?_
  obtain ⟨h1, _⟩ := Finset.mem_Icc.mp hn
  rw [hx n (by by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨h1, not_lt.mp hle⟩)), smul_zero]

/-- In a strict shifted $L_\infty$-algebra, `mcCurvature N x = mcCurvature 2 x` for `N ≥ 2`. -/
theorem ShiftedLInfinityAlgebra.mcCurvature_eq_two_of_isStrict
    {L : ShiftedLInfinityAlgebra R V} (hL : L.IsStrict) {N : ℕ} (hN : 2 ≤ N) (x : V) :
    L.mcCurvature N x = L.mcCurvature 2 x :=
  L.mcCurvature_eq_of_b_eq_zero hN fun n hn ↦ by
    rw [(ShiftedLInfinityAlgebra.isStrict_iff L).mp hL n hn, zero_apply]

/-- An element `x : V` is a **Maurer--Cartan element** of `L` (`IsLInfinityMC L x`). -/
def ShiftedLInfinityAlgebra.IsLInfinityMC (L : ShiftedLInfinityAlgebra R V) (x : V) : Prop :=
  x ∈ L.grading.piece 0 ∧
    ∃ N : ℕ, (∀ n : ℕ, N < n → L.b n (fun _ ↦ x) = 0) ∧ L.mcCurvature N x = 0

/-- Characterization of `IsLInfinityMC`. -/
theorem ShiftedLInfinityAlgebra.isLInfinityMC_iff (L : ShiftedLInfinityAlgebra R V) (x : V) :
    L.IsLInfinityMC x ↔
      x ∈ L.grading.piece 0 ∧
        ∃ N : ℕ, (∀ n : ℕ, N < n → L.b n (fun _ ↦ x) = 0) ∧ L.mcCurvature N x = 0 := Iff.rfl

/-- Zero is always a Maurer--Cartan element. -/
theorem ShiftedLInfinityAlgebra.isLInfinityMC_zero (L : ShiftedLInfinityAlgebra R V) :
    L.IsLInfinityMC 0 :=
  ⟨(L.grading.piece 0).zero_mem, 0,
    fun n hn ↦ (L.b n).map_coord_zero ⟨0, hn⟩ rfl, L.mcCurvature_zero_elem 0⟩

/-- In a strict shifted $L_\infty$-algebra, `x` is Maurer--Cartan iff `x ∈ L.grading.piece 0` and
`L.b 1 ![x] + (1/2) • L.b 2 ![x, x] = 0`. -/
theorem ShiftedLInfinityAlgebra.isLInfinityMC_iff_of_isStrict
    {L : ShiftedLInfinityAlgebra R V} (hL : L.IsStrict) (x : V) :
    L.IsLInfinityMC x ↔
      x ∈ L.grading.piece 0 ∧ L.b 1 ![x] + (algebraMap ℚ R (2 : ℚ)⁻¹) • L.b 2 ![x, x] = 0 := by
  rw [ShiftedLInfinityAlgebra.isLInfinityMC_iff, ← L.mcCurvature_two x]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦
    ⟨2, fun n hn ↦ by rw [(ShiftedLInfinityAlgebra.isStrict_iff L).mp hL n hn]; rfl, h⟩⟩
  rintro ⟨N, hN, hmc⟩
  rcases le_total N 2 with hle | hge
  · rw [L.mcCurvature_eq_of_b_eq_zero hle hN, hmc]
  · rw [← L.mcCurvature_eq_two_of_isStrict hL hge x, hmc]

/-- In `ofDGLie G 0 bracket d`, `x` is Maurer--Cartan iff `x ∈ G.piece 1` and
`d x + (1/2) • bracket x x = 0`. -/
theorem ShiftedLInfinityAlgebra.isLInfinityMC_ofDGLie_iff
    (G : InternalGrading R V ℤ) (bracket : V →ₗ[R] V →ₗ[R] V) (d : V →ₗ[R] V)
    [IsDGLieAlgebra G.piece 0 bracket d] (x : V) :
    (ShiftedLInfinityAlgebra.ofDGLie G 0 bracket d).IsLInfinityMC x ↔
      x ∈ G.piece 1 ∧ d x + (algebraMap ℚ R (2 : ℚ)⁻¹) • bracket x x = 0 := by
  rw [ShiftedLInfinityAlgebra.isLInfinityMC_iff_of_isStrict
    (ShiftedLInfinityAlgebra.ofDGLie_isStrict G 0 bracket d) x]
  simp only [ShiftedLInfinityAlgebra.ofDGLie_grading, InternalGrading.shift_piece, sub_zero,
    zero_add, ShiftedLInfinityAlgebra.ofDGLie_b_one, Matrix.cons_val_zero]
  refine and_congr_right fun hx ↦ ?_
  have hx' : x ∈ (G.shift (1 - 0)).piece 0 := by simpa [InternalGrading.shift_piece] using hx
  rw [ShiftedLInfinityAlgebra.ofDGLie_b_two_of_mem G 0 bracket d hx' x, Int.negOnePow_zero,
    one_smul]

/-- A strict shifted $L_\infty$-morphism preserves truncated Maurer--Cartan curvature. -/
theorem ShiftedLInfinityHom.IsStrict.map_mcCurvature
    {L₁ : ShiftedLInfinityAlgebra R V} {L₂ : ShiftedLInfinityAlgebra R W}
    {f : ShiftedLInfinityHom L₁ L₂} (hf : f.IsStrict) (N : ℕ) (x : V) :
    f.linearMap (L₁.mcCurvature N x) = L₂.mcCurvature N (f.linearMap x) := by
  simp only [ShiftedLInfinityAlgebra.mcCurvature_def, map_sum, map_smul]
  exact Finset.sum_congr rfl fun n hn ↦
    congrArg _ (hf.map_b (Finset.mem_Icc.mp hn).1 (fun _ ↦ x))

/-- A strict shifted $L_\infty$-morphism preserves Maurer--Cartan elements. -/
theorem ShiftedLInfinityHom.IsStrict.isLInfinityMC_map
    {L₁ : ShiftedLInfinityAlgebra R V} {L₂ : ShiftedLInfinityAlgebra R W}
    {f : ShiftedLInfinityHom L₁ L₂} (hf : f.IsStrict) {x : V} (hx : L₁.IsLInfinityMC x) :
    L₂.IsLInfinityMC (f.linearMap x) := by
  rcases hx with ⟨hx0, N, hN, hmc⟩
  refine ⟨by simpa using f.isHomogeneous_linearMap.map_mem hx0, N, fun n hn ↦ ?_, ?_⟩
  · have hmap := hf.map_b (by omega : 0 < n) (fun _ ↦ x)
    change f.linearMap (L₁.b n fun _ ↦ x) = L₂.b n (fun _ ↦ f.linearMap x) at hmap
    rw [← hmap, hN n hn, map_zero]
  · rw [← hf.map_mcCurvature N x, hmc, map_zero]

end MaurerCartan

/-! ### 5. Embedding skeletal and string Lie 2-algebras -/

section LieTwoEmbedding

private def lieTwoPiece (R L₀ L₁ : Type*) [CommRing R]
    [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁] : ℤ → Submodule R (L₀ × L₁)
  | -1 => LinearMap.ker (LinearMap.snd R L₀ L₁)
  | -2 => LinearMap.ker (LinearMap.fst R L₀ L₁)
  | _ => ⊥

private theorem mem_lieTwoPiece_ne {R L₀ L₁ : Type*} [CommRing R]
    [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁]
    {p : ℤ} (hp1 : p ≠ -1) (hp2 : p ≠ -2) (v : L₀ × L₁) :
    v ∈ lieTwoPiece R L₀ L₁ p ↔ v = 0 := by
  have hp : lieTwoPiece R L₀ L₁ p = ⊥ := by
    match p with
    | Int.ofNat _ | Int.negSucc (_ + 2) => rfl
    | Int.negSucc 0 => exact absurd rfl hp1
    | Int.negSucc 1 => exact absurd rfl hp2
  rw [hp, Submodule.mem_bot]

/-- The shifted `ℤ`-grading on `L₀ × L₁` placing `L₀` in degree `-1` and `L₁` in degree `-2`. -/
noncomputable def lieTwoGrading (R L₀ L₁ : Type*) [CommRing R]
    [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁] :
    InternalGrading R (L₀ × L₁) ℤ :=
  let ℳ := lieTwoPiece R L₀ L₁
  let p₁ : (L₀ × L₁) →ₗ[R] ↥(ℳ (-1)) :=
    { toFun := fun v ↦ ⟨(v.1, 0), rfl⟩
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (add_zero 0).symm)
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (smul_zero _).symm) }
  let p₂ : (L₀ × L₁) →ₗ[R] ↥(ℳ (-2)) :=
    { toFun := fun v ↦ ⟨(0, v.2), rfl⟩
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (add_zero 0).symm rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext (smul_zero _).symm rfl) }
  let instDec : DirectSum.Decomposition ℳ :=
    { decompose' := fun v ↦
        DirectSum.of (fun i ↦ ↥(ℳ i)) (-1) (p₁ v) + DirectSum.of (fun i ↦ ↥(ℳ i)) (-2) (p₂ v)
      left_inv := fun v ↦ by simp [p₁, p₂]
      right_inv := fun s ↦ by
        induction s using DirectSum.induction_on with
        | zero => simp
        | @of p x =>
          rcases eq_or_ne p (-1) with rfl | hp1
          · have h2 : x.1.2 = 0 := x.2
            simp [show p₁ x.1 = x from Subtype.ext (Prod.ext rfl h2.symm),
              show p₂ x.1 = 0 from Subtype.ext (Prod.ext rfl h2)]
          · rcases eq_or_ne p (-2) with rfl | hp2
            · have h1 : x.1.1 = 0 := x.2
              simp [show p₁ x.1 = 0 from Subtype.ext (Prod.ext h1 rfl),
                show p₂ x.1 = x from Subtype.ext (Prod.ext h1.symm rfl)]
            · have hx' : x = 0 := Subtype.ext ((mem_lieTwoPiece_ne hp1 hp2 x.1).mp x.2)
              subst hx'; simp
        | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [add_add_add_comm, ha, hb] }
  InternalGrading.ofDecomposition ℳ

private theorem mem_lieTwoGrading_iff {R L₀ L₁ : Type*} [CommRing R]
    [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁] (p : ℤ) (v : L₀ × L₁) :
    v ∈ (lieTwoGrading R L₀ L₁).piece p ↔ v ∈ lieTwoPiece R L₀ L₁ p := by
  rw [lieTwoGrading, InternalGrading.ofDecomposition_piece]

/-- Degree-`-1` membership in `lieTwoGrading R L₀ L₁`. -/
@[simp]
theorem mem_lieTwoGrading_neg_one {R L₀ L₁ : Type*} [CommRing R]
    [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁] (v : L₀ × L₁) :
    v ∈ (lieTwoGrading R L₀ L₁).piece (-1) ↔ v.2 = 0 := by rw [mem_lieTwoGrading_iff]; rfl

/-- Degree-`-2` membership in `lieTwoGrading R L₀ L₁`. -/
@[simp]
theorem mem_lieTwoGrading_neg_two {R L₀ L₁ : Type*} [CommRing R]
    [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁] (v : L₀ × L₁) :
    v ∈ (lieTwoGrading R L₀ L₁).piece (-2) ↔ v.1 = 0 := by rw [mem_lieTwoGrading_iff]; rfl

section SkeletalHelpers

variable {R L₀ L₁ : Type*} [CommRing R]
  [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁]

private theorem fst_eq_zero_of_mem_lieTwo_ne {p : ℤ} (hp : p ≠ -1) {v : L₀ × L₁}
    (hv : v ∈ (lieTwoGrading R L₀ L₁).piece p) : v.1 = 0 := by
  rcases eq_or_ne p (-2) with rfl | hp2
  · exact (mem_lieTwoGrading_neg_two v).mp hv
  · exact congrArg Prod.fst ((mem_lieTwoPiece_ne hp hp2 v).mp ((mem_lieTwoGrading_iff p v).mp hv))

private def skeletalBracket (A : LieTwoAlgebra R L₀ L₁) :
    ∀ n : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L₀ × L₁) (L₀ × L₁)
  | 2 => (LinearMap.inl R L₀ L₁).compMultilinearMap
      ((A.l₂.toMultilinearMap).compLinearMap (fun _ ↦ LinearMap.fst R L₀ L₁))
  | 3 => (LinearMap.inr R L₀ L₁).compMultilinearMap
      ((A.l₃.toMultilinearMap).compLinearMap (fun _ ↦ LinearMap.fst R L₀ L₁))
  | _ => 0

private theorem skeletalBracket_two_apply (A : LieTwoAlgebra R L₀ L₁) (v : Fin 2 → L₀ × L₁) :
    skeletalBracket A 2 v = (A.l₂ ![(v 0).1, (v 1).1], 0) := by
  change (A.l₂ (fun i ↦ (v i).1), 0) = _; congr 2; ext k; fin_cases k <;> rfl

private theorem skeletalBracket_three_apply (A : LieTwoAlgebra R L₀ L₁) (v : Fin 3 → L₀ × L₁) :
    skeletalBracket A 3 v = (0, A.l₃ ![(v 0).1, (v 1).1, (v 2).1]) := by
  change (0, A.l₃ (fun i ↦ (v i).1)) = _; congr 2; ext k; fin_cases k <;> rfl

private lemma l₂_eq_zero_of (A : LieTwoAlgebra R L₀ L₁) {x y : L₀} (h : x = 0 ∨ y = 0) :
    A.l₂ ![x, y] = 0 :=
  h.elim (A.l₂.map_coord_zero (m := ![x, y]) 0) (A.l₂.map_coord_zero (m := ![x, y]) 1)

private lemma l₃_eq_zero_of (A : LieTwoAlgebra R L₀ L₁) {x y z : L₀}
    (h : x = 0 ∨ y = 0 ∨ z = 0) : A.l₃ ![x, y, z] = 0 :=
  h.elim (A.l₃.map_coord_zero (m := ![x, y, z]) 0) fun h' ↦
    h'.elim (A.l₃.map_coord_zero (m := ![x, y, z]) 1) (A.l₃.map_coord_zero (m := ![x, y, z]) 2)

private lemma skeletalBracket_two_eq_zero_of_ne (A : LieTwoAlgebra R L₀ L₁) {deg : Fin 2 → ℤ}
    {v : Fin 2 → L₀ × L₁} (hv : ∀ i, v i ∈ (lieTwoGrading R L₀ L₁).piece (deg i))
    (h : ¬(deg 0 = -1 ∧ deg 1 = -1)) : skeletalBracket A 2 v = 0 := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 2, deg k ≠ -1 := by
    by_contra hnot; push Not at hnot; exact h ⟨hnot 0, hnot 1⟩
  change (A.l₂ (fun i ↦ (v i).1), (0 : L₁)) = 0
  rw [A.l₂.map_coord_zero k (fst_eq_zero_of_mem_lieTwo_ne hk (hv k))]; rfl

private lemma skeletalBracket_three_eq_zero_of_ne (A : LieTwoAlgebra R L₀ L₁) {deg : Fin 3 → ℤ}
    {v : Fin 3 → L₀ × L₁} (hv : ∀ i, v i ∈ (lieTwoGrading R L₀ L₁).piece (deg i))
    (h : ¬(deg 0 = -1 ∧ deg 1 = -1 ∧ deg 2 = -1)) : skeletalBracket A 3 v = 0 := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, deg k ≠ -1 := by
    by_contra hnot; push Not at hnot; exact h ⟨hnot 0, hnot 1, hnot 2⟩
  change ((0 : L₀), A.l₃ (fun i ↦ (v i).1)) = 0
  rw [A.l₃.map_coord_zero k (fst_eq_zero_of_mem_lieTwo_ne hk (hv k))]; rfl

private lemma skeletalBracket_fst_eq_zero_of_ne_two (A : LieTwoAlgebra R L₀ L₁) {p : ℕ}
    (hp2 : p ≠ 2) (u : Fin p → L₀ × L₁) : (skeletalBracket A p u).1 = 0 := by
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 3 ∨ 4 ≤ p) with rfl | rfl | rfl | hp4
  · rfl
  · rfl
  · rw [skeletalBracket_three_apply]
  · obtain ⟨k, hk⟩ : ∃ k, p = k + 4 := ⟨p - 4, by omega⟩
    rw [show ∀ y, skeletalBracket A p y = 0 from by rw [hk]; intro _; rfl]; rfl

private lemma skeletal_nested_eq_zero (A : LieTwoAlgebra R L₀ L₁) {p q : ℕ}
    (hpq : ¬(p = 2 ∧ (q = 1 ∨ q = 2))) (u : Fin p → L₀ × L₁) (w : Fin q → L₀ × L₁) :
    skeletalBracket A (q + 1) (Fin.cons (skeletalBracket A p u) w) = 0 := by
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ 3 ≤ q) with rfl | rfl | rfl | hq
  · rfl
  · rw [skeletalBracket_two_apply, Fin.cons_zero, show (Fin.cons _ w : Fin 2 → _) 1 = w 0 from rfl,
      l₂_eq_zero_of A (Or.inl (skeletalBracket_fst_eq_zero_of_ne_two A
        (fun h ↦ hpq ⟨h, Or.inl rfl⟩) u))]; rfl
  · rw [skeletalBracket_three_apply, Fin.cons_zero,
      show (Fin.cons _ w : Fin 3 → _) 1 = w 0 from rfl,
      show (Fin.cons _ w : Fin 3 → _) 2 = w 1 from rfl,
      l₃_eq_zero_of A (Or.inl (skeletalBracket_fst_eq_zero_of_ne_two A
        (fun h ↦ hpq ⟨h, Or.inr rfl⟩) u))]; rfl
  · obtain ⟨k, hk⟩ : ∃ k, q + 1 = k + 4 := ⟨q - 3, by omega⟩
    rw [show ∀ y, skeletalBracket A (q + 1) y = 0 from by rw [hk]; intro _; rfl]

private lemma skeletal_unshuffleTerm_eq_zero (A : LieTwoAlgebra R L₀ L₁) {p q : ℕ}
    (hpq : ¬(p = 2 ∧ (q = 1 ∨ q = 2))) (d : Fin (p + q) → ℤ) (v : Fin (p + q) → L₀ × L₁) :
    unshuffleTerm (skeletalBracket A) (skeletalBracket A) d v = 0 := by
  rw [unshuffleTerm_def]
  exact Finset.sum_eq_zero fun σ _ ↦ by rw [skeletal_nested_eq_zero A hpq, smul_zero]

private lemma skeletal_unshuffleTerm_two_eq_zero (A : LieTwoAlgebra R L₀ L₁) {q : ℕ}
    (hq : q = 1 ∨ q = 2) (d : Fin (2 + q) → ℤ) (v : Fin (2 + q) → L₀ × L₁)
    (hv0 : ∃ k : Fin (2 + q), (v k).1 = 0) :
    unshuffleTerm (skeletalBracket A) (skeletalBracket A) d v = 0 := by
  obtain ⟨k, hk⟩ := hv0; rw [unshuffleTerm_def]; refine Finset.sum_eq_zero fun σ _ ↦ ?_
  obtain ⟨i, hi⟩ := σ.surjective k; have hki : (v (σ i)).1 = 0 := by rw [hi, hk]
  rcases hq with rfl | rfl
  · have hl2 : skeletalBracket A 2 (Fin.cons (skeletalBracket A 2 fun a : Fin 2 ↦
        v (σ (Fin.castAdd 1 a))) (fun j ↦ v (σ (Fin.natAdd 2 j)))) = 0 := by
      rw [skeletalBracket_two_apply, skeletalBracket_two_apply, Fin.cons_zero]
      change (A.l₂ ![A.l₂ ![(v (σ 0)).1, (v (σ 1)).1], (v (σ 2)).1], 0) = 0
      fin_cases i
      · exact Prod.ext (l₂_eq_zero_of A (Or.inl (l₂_eq_zero_of A (Or.inl hki)))) rfl
      · exact Prod.ext (l₂_eq_zero_of A (Or.inl (l₂_eq_zero_of A (Or.inr hki)))) rfl
      · exact Prod.ext (l₂_eq_zero_of A (Or.inr hki)) rfl
    rw [hl2, smul_zero]
  · have hl3 : skeletalBracket A 3 (Fin.cons (skeletalBracket A 2 fun a : Fin 2 ↦
        v (σ (Fin.castAdd 2 a))) (fun j ↦ v (σ (Fin.natAdd 2 j)))) = 0 := by
      rw [skeletalBracket_three_apply, skeletalBracket_two_apply, Fin.cons_zero]
      change (0, A.l₃ ![A.l₂ ![(v (σ 0)).1, (v (σ 1)).1], (v (σ 2)).1, (v (σ 3)).1]) = 0
      fin_cases i
      · exact Prod.ext rfl (l₃_eq_zero_of A (Or.inl (l₂_eq_zero_of A (Or.inl hki))))
      · exact Prod.ext rfl (l₃_eq_zero_of A (Or.inl (l₂_eq_zero_of A (Or.inr hki))))
      · exact Prod.ext rfl (l₃_eq_zero_of A (Or.inr (Or.inl hki)))
      · exact Prod.ext rfl (l₃_eq_zero_of A (Or.inr (Or.inr hki)))
    rw [hl3, smul_zero]

private theorem unshuffles_two_two :
    unshuffles 2 2 =
      {(1 : Equiv.Perm (Fin (2 + 2))), Equiv.swap 1 2, Equiv.swap 2 3 * Equiv.swap 1 2,
        Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 1 2,
        Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 0 1 * Equiv.swap 1 2} := by
  ext σ; simp only [mem_unshuffles, isUnshuffle_iff, Finset.mem_insert, Finset.mem_singleton]
  revert σ; decide

private theorem koszulSign_neg_one_fin2 (σ : Equiv.Perm (Fin 2)) :
    koszulSign (fun _ : Fin 2 ↦ (-1 : ℤ)) σ = Equiv.Perm.sign σ := by
  rw [koszulSign_def, koszulExp_def]; revert σ; decide

private theorem koszulSign_neg_one_fin3 (σ : Equiv.Perm (Fin 3)) :
    koszulSign (fun _ : Fin 3 ↦ (-1 : ℤ)) σ = Equiv.Perm.sign σ := by
  rw [koszulSign_def, koszulExp_def]; revert σ; decide

private theorem isGradedSymmetric_comp_fst {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ}
    (hks : ∀ σ : Equiv.Perm (Fin n), koszulSign (fun _ : Fin n ↦ (-1 : ℤ)) σ = Equiv.Perm.sign σ)
    (g : M →ₗ[R] L₀ × L₁) (f : L₀ [⋀^Fin n]→ₗ[R] M) :
    IsGradedSymmetric (lieTwoGrading R L₀ L₁) (g.compMultilinearMap
      ((f.toMultilinearMap).compLinearMap (fun _ ↦ LinearMap.fst R L₀ L₁))) := by
  rw [isGradedSymmetric_iff]; intro σ deg v hv
  by_cases hneg : ∀ i : Fin n, deg i = -1
  · have hdeg : deg = fun _ ↦ -1 := funext hneg; subst hdeg; rw [hks σ]
    change g (f ((fun i ↦ (v i).1) ∘ σ)) = Equiv.Perm.sign σ • g (f fun i ↦ (v i).1)
    rw [f.map_perm, Units.smul_def, _root_.map_zsmul, ← Units.smul_def]
  · push Not at hneg; obtain ⟨k, hk⟩ := hneg
    have hvk1 : (v k).1 = 0 := fst_eq_zero_of_mem_lieTwo_ne hk (hv k)
    obtain ⟨j, hj⟩ := σ.surjective k
    change g (f fun i ↦ (v (σ i)).1) = koszulSign deg σ • g (f fun i ↦ (v i).1)
    rw [f.map_coord_zero j (by simpa [hj] using hvk1), f.map_coord_zero k hvk1, map_zero, smul_zero]

private theorem skeletal_gen_jacobi_three (A : LieTwoAlgebra R L₀ L₁) (hA : A.IsSkeletal)
    (deg : Fin 3 → ℤ) (v : Fin 3 → L₀ × L₁)
    (hv : ∀ i, v i ∈ (lieTwoGrading R L₀ L₁).piece (deg i)) :
    unshuffleEval (skeletalBracket A) (skeletalBracket A) deg v = 0 := by
  by_cases h012 : deg 0 = -1 ∧ deg 1 = -1 ∧ deg 2 = -1
  · have hdeg : deg = ![-1, -1, -1] := funext fun i ↦ by fin_cases i <;> simp [h012]
    have hv' : v = ![v 0, v 1, v 2] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hdeg, hv', unshuffleEval_three]
    have hz1 : ∀ u, skeletalBracket A 1 u = 0 := fun _ ↦ rfl
    have hz3 : ∀ a b : L₀ × L₁, skeletalBracket A 3 ![0, a, b] = 0 := fun a b ↦ by
      rw [skeletalBracket_three_apply]
      exact Prod.ext rfl (A.l₃.map_coord_zero (m := ![0, a.1, b.1]) 0 rfl)
    rw [hz1, hz1, hz1, hz1, hz3, hz3, hz3, smul_zero, smul_zero, zero_add]
    have hs1 : (((-1 : ℤ) * -1)).negOnePow = -1 := by decide
    have hs2 : (((-1 : ℤ) * (-1 + -1))).negOnePow = 1 := by decide
    simp only [skeletalBracket_two_apply, hs1, hs2, one_smul, Units.neg_smul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hj := A.jacobi_l₀ (v 0).1 (v 1).1 (v 2).1
    rw [(LieTwoAlgebra.isSkeletal_iff A).mp hA, LinearMap.zero_apply,
      A.l₂_swap (v 0).1 (v 2).1] at hj
    have hneg : ∀ a b : L₀, A.l₂ ![-a, b] = -A.l₂ ![a, b] := fun a b ↦ by
      have hu := A.l₂.map_update_smul ![a, b] 0 (-1 : R) a
      simpa [update_pair_zero] using hu
    rw [hneg] at hj; ext
    · simp only [Prod.fst_add, Prod.fst_neg]; abel_nf at hj ⊢
      simp only [Prod.fst_zero, smul_zero, add_zero]; exact hj
    · simp
  · obtain ⟨k, hk⟩ : ∃ k : Fin 3, deg k ≠ -1 := by
      by_contra hnot; push Not at hnot; exact h012 ⟨hnot 0, hnot 1, hnot 2⟩
    have hvk1 := fst_eq_zero_of_mem_lieTwo_ne hk (hv k)
    rw [unshuffleEval_def, show Finset.Icc 1 3 = {1, 2, 3} from by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    split_ifs with h1 h2 h3 <;> try omega
    rw [skeletal_unshuffleTerm_eq_zero A (p := 1) (q := 3 - 1) (by omega),
      skeletal_unshuffleTerm_eq_zero A (p := 3) (q := 3 - 3) (by omega),
      skeletal_unshuffleTerm_two_eq_zero A (Or.inl rfl) _ _
        ⟨(finCongr (Nat.add_sub_of_le h2)).symm k, by simpa using hvk1⟩, zero_add, add_zero]

private theorem skeletal_gen_jacobi_four (A : LieTwoAlgebra R L₀ L₁) (hmix : A.l₂Mixed = 0)
    (deg : Fin 4 → ℤ) (v : Fin 4 → L₀ × L₁)
    (hv : ∀ i, v i ∈ (lieTwoGrading R L₀ L₁).piece (deg i)) :
    unshuffleEval (skeletalBracket A) (skeletalBracket A) deg v = 0 := by
  by_cases hneg1 : ∀ i : Fin 4, deg i = -1
  · have hdeg : deg = fun _ ↦ -1 := funext hneg1; subst hdeg
    rw [unshuffleEval_def, show Finset.Icc 1 4 = {1, 2, 3, 4} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    split_ifs with h1 h2 h3 h4 <;> try omega
    rw [skeletal_unshuffleTerm_eq_zero A (p := 1) (q := 4 - 1) (by omega),
      skeletal_unshuffleTerm_eq_zero A (p := 3) (q := 4 - 3) (by omega),
      skeletal_unshuffleTerm_eq_zero A (p := 4) (q := 4 - 4) (by omega),
      zero_add, add_zero, add_zero, unshuffleTerm_def, unshuffles_two_two,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have hs : koszulSign (fun _ : Fin 4 ↦ (-1 : ℤ)) (Equiv.swap 1 2) = -1 ∧
        koszulSign (fun _ : Fin 4 ↦ (-1 : ℤ)) (Equiv.swap 2 3 * Equiv.swap 1 2) = 1 ∧
        koszulSign (fun _ : Fin 4 ↦ (-1 : ℤ)) (Equiv.swap 0 1 * Equiv.swap 1 2) = 1 ∧
        koszulSign (fun _ : Fin 4 ↦ (-1 : ℤ))
          (Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 1 2) = -1 ∧
        koszulSign (fun _ : Fin 4 ↦ (-1 : ℤ))
          (Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 0 1 * Equiv.swap 1 2) = 1 := by
      simp only [koszulSign_def, koszulExp_def]; decide
    have hdeg' : ((fun _ : Fin 4 ↦ (-1 : ℤ)) ∘ finCongr (Nat.add_sub_of_le h2)) =
        fun _ : Fin 4 ↦ (-1 : ℤ) := rfl
    rw [hdeg', koszulSign_one, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2]
    have hterm : ∀ (σ : Equiv.Perm (Fin 4)) (a b c e : Fin 4),
        σ 0 = a → σ 1 = b → σ 2 = c → σ 3 = e →
        skeletalBracket A 3 (Fin.cons (skeletalBracket A 2 fun i ↦
            (v ∘ finCongr (Nat.add_sub_of_le h2)) (σ (Fin.castAdd 2 i)))
          (fun j ↦ (v ∘ finCongr (Nat.add_sub_of_le h2)) (σ (Fin.natAdd 2 j)))) =
        (0, A.l₃ ![A.l₂ ![(v a).1, (v b).1], (v c).1, (v e).1]) := fun σ a b c e ha hb hc he ↦ by
      rw [skeletalBracket_three_apply, skeletalBracket_two_apply]
      simp only [Fin.cons_zero, Function.comp_apply, finCongr_apply]; congr 2; ext k; fin_cases k
      · dsimp; rw [ha, hb]
      · exact congrArg (fun z : Fin 4 ↦ (v z).1) hc
      · exact congrArg (fun z : Fin 4 ↦ (v z).1) he
    rw [hterm 1 0 1 2 3 rfl rfl rfl rfl,
      hterm _ 0 2 1 3 (by decide) (by decide) (by decide) (by decide),
      hterm _ 0 3 1 2 (by decide) (by decide) (by decide) (by decide),
      hterm _ 1 2 0 3 (by decide) (by decide) (by decide) (by decide),
      hterm _ 1 3 0 2 (by decide) (by decide) (by decide) (by decide),
      hterm _ 2 3 0 1 (by decide) (by decide) (by decide) (by decide)]
    have hjac4 := A.jacobiator_four (v 0).1 (v 1).1 (v 2).1 (v 3).1
    simp only [hmix, LinearMap.zero_apply, sub_zero, zero_sub, zero_add] at hjac4
    have hneg := congrArg Neg.neg hjac4; rw [neg_zero] at hneg
    ext
    · simp
    · simp only [Prod.snd_add, Units.neg_smul, one_smul, Prod.snd_neg, Prod.snd_zero]
      abel_nf at hneg ⊢; exact hneg
  · push Not at hneg1; obtain ⟨k, hk⟩ := hneg1
    have hvk1 := fst_eq_zero_of_mem_lieTwo_ne hk (hv k)
    rw [unshuffleEval_def]; refine Finset.sum_eq_zero fun p hp ↦ ?_
    obtain ⟨_, hpn⟩ := Finset.mem_Icc.mp hp; simp only [hpn, ↓reduceDIte]
    rcases (by omega : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4) with rfl | rfl | rfl | rfl
    · exact skeletal_unshuffleTerm_eq_zero A (by omega) _ _
    · exact skeletal_unshuffleTerm_two_eq_zero A (Or.inr rfl) _ _
        ⟨(finCongr (Nat.add_sub_of_le hpn)).symm k, by simpa using hvk1⟩
    · exact skeletal_unshuffleTerm_eq_zero A (by omega) _ _
    · exact skeletal_unshuffleTerm_eq_zero A (by omega) _ _

end SkeletalHelpers

/-- Embed any skeletal Lie `2`-algebra `A : LieTwoAlgebra R L₀ L₁` with `A.l₂Mixed = 0` into an
all-arity shifted $L_\infty$-algebra on `L₀ × L₁`. -/
noncomputable def ShiftedLInfinityAlgebra.ofSkeletalLieTwoAlgebra {R L₀ L₁ : Type*} [CommRing R]
    [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁]
    (A : LieTwoAlgebra R L₀ L₁) (hA : A.IsSkeletal) (hmix : A.l₂Mixed = 0) :
    ShiftedLInfinityAlgebra R (L₀ × L₁) where
  grading := lieTwoGrading R L₀ L₁
  b := skeletalBracket A
  b_zero := rfl
  b_degree n hn := by
    match n with
    | 0 => omega
    | 1 | _ + 4 => exact TauCeti.MultilinearMap.isHomogeneous_zero _ _ _
    | 2 =>
      rw [TauCeti.MultilinearMap.isHomogeneous_def]; intro deg v hv; rw [Fin.sum_univ_two]
      by_cases h01 : deg 0 = -1 ∧ deg 1 = -1
      · rw [skeletalBracket_two_apply, h01.1, h01.2,
          show (-1 : ℤ) + -1 + 1 = -1 by ring, mem_lieTwoGrading_neg_one]
      · rw [skeletalBracket_two_eq_zero_of_ne A hv h01]
        exact (lieTwoGrading R L₀ L₁).piece _ |>.zero_mem
    | 3 =>
      rw [TauCeti.MultilinearMap.isHomogeneous_def]; intro deg v hv; rw [Fin.sum_univ_three]
      by_cases h012 : deg 0 = -1 ∧ deg 1 = -1 ∧ deg 2 = -1
      · rw [skeletalBracket_three_apply, h012.1, h012.2.1, h012.2.2,
          show (-1 : ℤ) + -1 + -1 + 1 = -2 by ring, mem_lieTwoGrading_neg_two]
      · rw [skeletalBracket_three_eq_zero_of_ne A hv h012]
        exact (lieTwoGrading R L₀ L₁).piece _ |>.zero_mem
  b_symm n := by
    match n with
    | 0 => exact isGradedSymmetric_zero _ 0
    | 1 => exact isGradedSymmetric_of_fin_one _ _
    | 2 => exact isGradedSymmetric_comp_fst koszulSign_neg_one_fin2 (LinearMap.inl R L₀ L₁) A.l₂
    | 3 => exact isGradedSymmetric_comp_fst koszulSign_neg_one_fin3 (LinearMap.inr R L₀ L₁) A.l₃
    | n + 4 => exact isGradedSymmetric_zero _ (n + 4)
  gen_jacobi n hn deg v hv := by
    match n with
    | 0 => omega
    | 1 =>
      rw [unshuffleEval_def, Finset.Icc_self, Finset.sum_singleton]
      simp only [le_refl, ↓reduceDIte]; exact skeletal_unshuffleTerm_eq_zero A (by omega) _ _
    | 2 =>
      rw [unshuffleEval_def, show Finset.Icc 1 2 = {1, 2} from by decide,
        Finset.sum_pair (by decide)]
      split_ifs with h1 h2 <;> try omega
      rw [skeletal_unshuffleTerm_eq_zero A (by omega),
        skeletal_unshuffleTerm_eq_zero A (by omega), add_zero]
    | 3 => exact skeletal_gen_jacobi_three A hA deg v hv
    | 4 => exact skeletal_gen_jacobi_four A hmix deg v hv
    | n + 5 =>
      rw [unshuffleEval_def]
      exact Finset.sum_eq_zero fun p hp ↦ by
        simp only [(Finset.mem_Icc.mp hp).2, ↓reduceDIte]
        exact skeletal_unshuffleTerm_eq_zero A (by omega) _ _

/-- Evaluation of the binary bracket of `ofSkeletalLieTwoAlgebra A hA hmix`. -/
@[simp]
theorem ShiftedLInfinityAlgebra.ofSkeletalLieTwoAlgebra_b_two {R L₀ L₁ : Type*} [CommRing R]
    [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁]
    (A : LieTwoAlgebra R L₀ L₁) (hA : A.IsSkeletal) (hmix : A.l₂Mixed = 0) (u v : L₀ × L₁) :
    (ShiftedLInfinityAlgebra.ofSkeletalLieTwoAlgebra A hA hmix).b 2 ![u, v] =
      (A.l₂ ![u.1, v.1], 0) :=
  skeletalBracket_two_apply A ![u, v]

/-- Evaluation of the ternary bracket of `ofSkeletalLieTwoAlgebra A hA hmix`. -/
@[simp]
theorem ShiftedLInfinityAlgebra.ofSkeletalLieTwoAlgebra_b_three {R L₀ L₁ : Type*} [CommRing R]
    [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁]
    (A : LieTwoAlgebra R L₀ L₁) (hA : A.IsSkeletal) (hmix : A.l₂Mixed = 0) (u v w : L₀ × L₁) :
    (ShiftedLInfinityAlgebra.ofSkeletalLieTwoAlgebra A hA hmix).b 3 ![u, v, w] =
      (0, A.l₃ ![u.1, v.1, w.1]) :=
  skeletalBracket_three_apply A ![u, v, w]

/-- Embed the string Lie `2`-algebra associated with `(L₀, k)` into an all-arity shifted
$L_\infty$-algebra on `L₀ × R`. -/
noncomputable def ShiftedLInfinityAlgebra.ofStringLieTwoAlgebra {R L₀ : Type*} [CommRing R]
    [LieRing L₀] [LieAlgebra R L₀] (k : L₀ →ₗ[R] L₀ →ₗ[R] R)
    (hk : IsInvariantSymmBilinear k) : ShiftedLInfinityAlgebra R (L₀ × R) :=
  ShiftedLInfinityAlgebra.ofSkeletalLieTwoAlgebra
    { d₁ := 0, l₂ := lieBracketAlt R L₀, l₂Mixed := 0, l₃ := cartanThreeForm k hk
      d₁_mixed := fun _ _ ↦ by simp, mixed_d₁ := fun _ _ ↦ by simp
      jacobi_l₀ := fun x y z ↦ by
        simp only [lieBracketAlt_apply, LinearMap.zero_apply]
        have h1 : ⁅⁅y, z⁆, x⁆ = -⁅x, ⁅y, z⁆⁆ := by rw [← lie_skew x ⁅y, z⁆, neg_neg]
        have h2 : ⁅⁅z, x⁆, y⁆ = ⁅y, ⁅x, z⁆⁆ := by rw [← lie_skew z x, neg_lie, lie_skew y ⁅x, z⁆]
        rw [h1, h2, leibniz_lie x y z]; abel
      jacobi_mixed := fun _ _ _ ↦ by
        simp only [LinearMap.zero_apply, sub_zero, add_zero]
        exact ((cartanThreeForm k hk).map_coord_zero 2 rfl).symm
      jacobiator_four := fun w x y z ↦ by
        simp only [lieBracketAlt_apply, LinearMap.zero_apply]
        have h := cartanThreeForm_jacobiator_four k hk w x y z; abel_nf at h ⊢; exact h }
    (by rw [LieTwoAlgebra.isSkeletal_iff]) rfl

end LieTwoEmbedding

/-! ### 6. Non-degenerate strict and non-strict witnesses -/

section Witnesses

private noncomputable def twoDimGrading (R : Type*) [CommRing R] :
    InternalGrading R (R × R) ℤ :=
  (lieTwoGrading R R R).shift (-3)

private theorem twoDim_snd_eq_zero {R : Type*} [CommRing R] {p : ℤ} (hp : p ≠ 1) {v : R × R}
    (hv : v ∈ (twoDimGrading R).piece p) : v.2 = 0 := by
  rw [twoDimGrading, InternalGrading.shift_piece] at hv
  rcases eq_or_ne p 2 with rfl | hp2
  · exact (mem_lieTwoGrading_neg_one v).mp hv
  · exact congrArg Prod.snd
      ((mem_lieTwoPiece_ne (by omega) (by omega) v).mp ((mem_lieTwoGrading_iff _ v).mp hv))

private def twoDimDiff (R : Type*) [CommRing R] : (R × R) →ₗ[R] (R × R) where
  toFun v := (v.2, 0)
  map_add' _ _ := Prod.ext rfl (add_zero 0).symm
  map_smul' _ _ := Prod.ext rfl (smul_zero _).symm

private def twoDimBracket (R : Type*) [CommRing R] : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) where
  toFun v₁ :=
    { toFun := fun v₂ ↦ (-(2 : R) * (v₁.2 * v₂.2), 0)
      map_add' := fun _ _ ↦ Prod.ext (by dsimp; ring) (add_zero 0).symm
      map_smul' := fun _ _ ↦ Prod.ext (by dsimp; ring) (smul_zero _).symm }
  map_add' _ _ := LinearMap.ext fun _ ↦ Prod.ext (by dsimp; ring) (add_zero 0).symm
  map_smul' _ _ := LinearMap.ext fun _ ↦ Prod.ext (by dsimp; ring) (smul_zero _).symm

private theorem isDGLieAlgebra_twoDim (R : Type*) [CommRing R] :
    IsDGLieAlgebra (twoDimGrading R).piece 0 (twoDimBracket R) (twoDimDiff R) := by
  have hz : ∀ u v : R × R, u.2 = 0 ∨ v.2 = 0 → twoDimBracket R u v = 0 := by
    rintro u v (h | h) <;> exact Prod.ext (by simp [twoDimBracket, h]) rfl
  refine
    { bracket_mem := ?_, skew := ?_, jacobi := ?_, map_mem := ?_, sq_zero := ?_, leibniz := ?_ }
  · intro p q x y hx hy; by_cases hpq : p = 1 ∧ q = 1
    · rw [hpq.1, hpq.2, twoDimGrading, InternalGrading.shift_piece,
        show (1 : ℤ) + 1 + 0 + -3 = -1 by ring, mem_lieTwoGrading_neg_one]; rfl
    · rw [hz x y ((not_and_or.mp hpq).imp (fun h ↦ twoDim_snd_eq_zero h hx)
        (fun h ↦ twoDim_snd_eq_zero h hy))]; exact (twoDimGrading R).piece _ |>.zero_mem
  · intro p q x y hx hy; by_cases hpq : p = 1 ∧ q = 1
    · rw [hpq.1, hpq.2, add_zero, show ((1 : ℤ) * 1).negOnePow = -1 by decide, Units.neg_smul,
        one_smul, neg_neg]; exact Prod.ext (by simp [twoDimBracket, mul_comm]) rfl
    · rcases not_and_or.mp hpq with hp | hq
      · have h := twoDim_snd_eq_zero hp hx
        rw [hz x y (Or.inl h), hz y x (Or.inr h), smul_zero, neg_zero]
      · have h := twoDim_snd_eq_zero hq hy
        rw [hz x y (Or.inr h), hz y x (Or.inl h), smul_zero, neg_zero]
  · intro _ _ _ x y z _ _ _
    rw [hz x _ (Or.inr rfl), hz _ z (Or.inl rfl), hz y _ (Or.inr rfl), smul_zero, add_zero]
  · intro p x hx; by_cases hp : p = 1
    · rw [hp, twoDimGrading, InternalGrading.shift_piece,
        show (1 : ℤ) + 1 + -3 = -1 by ring, mem_lieTwoGrading_neg_one]; rfl
    · have h0 : twoDimDiff R x = 0 :=
        Prod.ext (by simp [twoDimDiff, twoDim_snd_eq_zero hp hx]) rfl
      rw [h0]; exact (twoDimGrading R).piece _ |>.zero_mem
  · intro _; rfl
  · intro _ x _ y; rw [show twoDimDiff R (twoDimBracket R x y) = 0 from rfl,
      hz (twoDimDiff R x) y (Or.inl rfl), hz x (twoDimDiff R y) (Or.inr rfl), smul_zero, add_zero]

/-- **Strict DG Lie & Maurer--Cartan witness** (standard Lean axioms only): over any nontrivial
`ℚ`-algebra `R`, the `2`-dimensional graded DG Lie algebra on `R × R` yields a strict shifted
$L_\infty$-algebra with nontrivial differential and binary bracket, a nonzero Maurer--Cartan
element `(0, 1)`, and a degree-`0` non-Maurer--Cartan element `(0, -1)`. -/
theorem witness_strictDGLie_maurerCartan (R : Type*) [CommRing R] [Algebra ℚ R] [Nontrivial R] :
    ∃ L : ShiftedLInfinityAlgebra R (R × R),
      L.IsStrict ∧ L.differential ≠ 0 ∧ L.b 2 ≠ 0 ∧
        (∃ x : R × R, x ≠ 0 ∧ L.b 1 ![x] ≠ 0 ∧ L.b 2 ![x, x] ≠ 0 ∧ L.IsLInfinityMC x) ∧
        (∃ y ∈ L.grading.piece 0, ¬ L.IsLInfinityMC y) := by
  let _instDG := isDGLieAlgebra_twoDim R
  let L := ShiftedLInfinityAlgebra.ofDGLie (twoDimGrading R) 0 (twoDimBracket R) (twoDimDiff R)
  have h10 : (1 : R) ≠ 0 := one_ne_zero
  have h20 : (2 : R) ≠ 0 := fun h ↦ (by norm_num : (2 : ℚ) ≠ 0)
    ((RingHom.injective (algebraMap ℚ R)) (by rw [map_ofNat, map_zero]; exact h))
  let x : R × R := (0, 1); let y : R × R := (0, -1)
  have hx_mem : x ∈ (twoDimGrading R).piece 1 := by
    rw [twoDimGrading, InternalGrading.shift_piece, show (1 : ℤ) + -3 =
      -2 by ring, mem_lieTwoGrading_neg_two]
  have hy_mem : y ∈ (twoDimGrading R).piece 1 := by
    rw [twoDimGrading, InternalGrading.shift_piece, show (1 : ℤ) + -3 =
      -2 by ring, mem_lieTwoGrading_neg_two]
  have hhalf : (algebraMap ℚ R (2 : ℚ)⁻¹) * (2 : R) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have hdx : twoDimDiff R x = (1, 0) := rfl
  have hb2xx : L.b 2 ![x, x] = (-(2 : R), 0) := by
    have hx' : x ∈ ((twoDimGrading R).shift (1 - 0)).piece 0 := by
      simpa [InternalGrading.shift_piece] using hx_mem
    change (ShiftedLInfinityAlgebra.ofDGLie (twoDimGrading R) 0
      (twoDimBracket R) (twoDimDiff R)).b 2 ![x, x] = _
    rw [ShiftedLInfinityAlgebra.ofDGLie_b_two_of_mem (twoDimGrading R) 0
      (twoDimBracket R) (twoDimDiff R) hx' x, Int.negOnePow_zero, one_smul]
    exact Prod.ext (by simp [twoDimBracket, x]) rfl
  have hmcx : twoDimDiff R x + (algebraMap ℚ R (2 : ℚ)⁻¹) • twoDimBracket R x x = 0 := by
    have hbxx : twoDimBracket R x x = (-(2 : R), 0) := Prod.ext (by simp [twoDimBracket, x]) rfl
    rw [hdx, hbxx]; ext
    · change (1 : R) + (algebraMap ℚ R (2 : ℚ)⁻¹) * -(2 : R) = 0
      rw [mul_neg, hhalf, add_neg_cancel]
    · simp
  refine ⟨L, ⟨ShiftedLInfinityAlgebra.ofDGLie_isStrict _ _ _ _, ?_, ?_,
    ⟨x, fun h ↦ h10 (congrArg Prod.snd h), ?_, ?_,
      (ShiftedLInfinityAlgebra.isLInfinityMC_ofDGLie_iff _ _ _ _).mpr ⟨hx_mem, hmcx⟩⟩,
    ⟨y, by simpa [L, ShiftedLInfinityAlgebra.ofDGLie_grading,
      InternalGrading.shift_piece] using hy_mem, ?_⟩⟩⟩
  · intro hd0; have h1 := LinearMap.congr_fun hd0 x
    rw [ShiftedLInfinityAlgebra.ofDGLie_differential, LinearMap.zero_apply, hdx] at h1
    exact h10 (congrArg Prod.fst h1)
  · intro hb0; have h1 := congrArg Prod.fst (MultilinearMap.congr_fun hb0 ![x, x])
    rw [hb2xx, zero_apply, Prod.fst_zero] at h1; exact h20 (neg_eq_zero.mp h1)
  · rw [ShiftedLInfinityAlgebra.ofDGLie_b_one]; exact fun h ↦ h10 (congrArg Prod.fst h)
  · rw [hb2xx]; exact fun h ↦ h20 (neg_eq_zero.mp (congrArg Prod.fst h))
  · rw [ShiftedLInfinityAlgebra.isLInfinityMC_ofDGLie_iff]; rintro ⟨_, hmc⟩
    have hfst := congrArg Prod.fst hmc
    change (-1 : R) + (algebraMap ℚ R (2 : ℚ)⁻¹) * (-(2 : R) * (-1 * -1)) = 0 at hfst
    have hone : (-1 : R) * -1 = 1 := by ring
    rw [hone, mul_one, mul_neg, hhalf] at hfst; exact h20 (neg_eq_zero.mp (by rw [← hfst]; ring))

private def crossDotBilinear (R : Type*) [CommRing R] : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] R where
  toFun u :=
    { toFun := fun v ↦ u ⬝ᵥ v, map_add' := dotProduct_add u
      map_smul' := fun r v ↦ by simp [dotProduct_smul, smul_eq_mul] }
  map_add' u₁ u₂ := LinearMap.ext (add_dotProduct u₁ u₂)
  map_smul' r u := LinearMap.ext (smul_dotProduct r u)

private theorem isInvariantSymmBilinear_crossDot (R : Type*) [CommRing R] :
    let _instLR := Cross.lieRing (R := R)
    let _instLA : LieAlgebra R (Fin 3 → R) :=
      { lie_smul := fun r u v ↦ (crossProduct u).map_smul r v }
    IsInvariantSymmBilinear (crossDotBilinear R) := by
  let _instLR := Cross.lieRing (R := R)
  let _instLA : LieAlgebra R (Fin 3 → R) :=
    { lie_smul := fun r u v ↦ (crossProduct u).map_smul r v }
  rw [isInvariantSymmBilinear_iff]
  refine ⟨dotProduct_comm, fun u v w ↦ ?_, fun u v ↦ ?_⟩
  · change crossProduct u v ⬝ᵥ w + v ⬝ᵥ crossProduct u w = 0
    simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
  · change crossProduct u v ⬝ᵥ v = 0
    simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring

/-- **Non-strict $L_\infty$-algebra witness** (standard Lean axioms only): over any nontrivial
commutative ring `R`, the skeletal string Lie `2`-algebra of `(Fin 3 → R, ×₃)` with its Cartan
`3`-form yields a genuine shifted $L_\infty$-algebra with nontrivial binary bracket `b 2`,
nontrivial ternary bracket `b 3`, and `¬ L.IsStrict`. -/
theorem witness_nonStrict_stringLieTwoAlgebra (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ L : ShiftedLInfinityAlgebra R ((Fin 3 → R) × R), L.b 2 ≠ 0 ∧ L.b 3 ≠ 0 ∧ ¬ L.IsStrict := by
  let _instLR := Cross.lieRing (R := R)
  let _instLA : LieAlgebra R (Fin 3 → R) :=
    { lie_smul := fun r u v ↦ (crossProduct u).map_smul r v }
  let L := ShiftedLInfinityAlgebra.ofStringLieTwoAlgebra
    (crossDotBilinear R) (isInvariantSymmBilinear_crossDot R)
  let e₀ : (Fin 3 → R) × R := (![1, 0, 0], 0); let e₁ : (Fin 3 → R) × R := (![0, 1, 0], 0)
  let e₂ : (Fin 3 → R) × R := (![0, 0, 1], 0)
  have hb2 : (L.b 2 ![e₀, e₁]).1 2 = 1 := by
    dsimp only [L, ShiftedLInfinityAlgebra.ofStringLieTwoAlgebra]
    rw [ShiftedLInfinityAlgebra.ofSkeletalLieTwoAlgebra_b_two, lieBracketAlt_apply]
    change (crossProduct e₀.1 e₁.1) 2 = 1; simp [cross_apply, e₀, e₁]
  have hb3 : (L.b 3 ![e₀, e₁, e₂]).2 = 1 := by
    dsimp only [L, ShiftedLInfinityAlgebra.ofStringLieTwoAlgebra]
    rw [ShiftedLInfinityAlgebra.ofSkeletalLieTwoAlgebra_b_three, cartanThreeForm_apply]
    change crossProduct e₀.1 e₁.1 ⬝ᵥ e₂.1 = 1
    simp [cross_apply, dotProduct, Fin.sum_univ_three, e₀, e₁, e₂]
  refine ⟨L, fun h2 ↦ ?_, fun h3 ↦ ?_, fun hs ↦ ?_⟩
  · have h0 := congrFun (congrArg Prod.fst (MultilinearMap.congr_fun h2 ![e₀, e₁])) 2
    rw [hb2] at h0; exact (one_ne_zero : (1 : R) ≠ 0) h0
  · have h0 := congrArg Prod.snd (MultilinearMap.congr_fun h3 ![e₀, e₁, e₂])
    rw [hb3] at h0; exact (one_ne_zero : (1 : R) ≠ 0) h0
  · have h0 := congrArg Prod.snd (MultilinearMap.congr_fun
      ((ShiftedLInfinityAlgebra.isStrict_iff L).mp hs 3 le_rfl) ![e₀, e₁, e₂])
    rw [hb3] at h0; exact (one_ne_zero : (1 : R) ≠ 0) h0

end Witnesses

end DifferentialGraded
