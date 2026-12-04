/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.SequentialTheory.FirstOrderZFC
public import PaperLib.SetTheory.CumulativeHierarchy.Reflection
public import PaperLib.SetTheory.FineStructureDeterminacy.JensenHierarchy
public import PaperLib.SetTheory.InnerModel.Basic
public import PaperLib.SetTheory.InnerModel.LevyReflection

import PaperLib.SetTheory.InnerModel.MostowskiCollapse
import PaperLib.SetTheory.InnerModel.MostowskiRigidity
import PaperLib.SetTheory.IteratedProperForcing.ModelDefinability
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.DirSupClosed

/-!
# Lévy–Montague Reflection, Mostowski–Shepherdson Rigidity, and Scott's Trick

Develops four central principles of Zermelo–Fraenkel set theory on `ZFSet.{u}` and `ZFClass.{u}`
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Lévy hierarchy API (`FirstOrder.Language.BoundedFormula.IsLevySigma`, `IsLevyPi`)**:
   level-0 coincidence $\Delta_0 = \Sigma_0 = \Pi_0$, syntactic closure under `castLE` and
   `liftAt`, negation duality, $\Delta_0$/$\Sigma_1$/$\Pi_1$ absoluteness, and separation results.
2. **Lévy–Montague club reflection (`PaperLib.SetTheory.ZFC.limitReflectingStages`)**:
   clubness (`IsClub`), bounded `sSup` closure, cofinality, parameter reflection, bridge to
   `Language.setTheory` via `FirstOrder.SetTheory.setToSetTheory`, and $V_1$ non-reflection.
3. **Mostowski–Shepherdson rigidity and Zermelo characterization**:
   set/class collapse uniqueness, transitive rigidity, and end-extension $\Delta_0$/$\Sigma_1$/
   $\Pi_1$-absoluteness along $V_\alpha$.
4. **Dana Scott's trick (`PaperLib.SetTheory.ZFC.scottClass`, `scottClassIn`)**:
   minimal-rank representatives without Choice, internal existence in any `ZFClass.IsZFModel`,
   and preorder counterexamples.

## Main definitions

* `PaperLib.SetTheory.ZFC.stageClassEquivSubstructure`: canonical bijection identifying
  `(ZFSet.vonNeumann α : ZFClass.{u})` with `ZFSet.stageSubstructure α`.
* `PaperLib.SetTheory.ZFC.limitReflectingStages`: the set of limit ordinals `α` whose von Neumann
  stage `ZFSet.vonNeumann α` hereditarily reflects a finite list `Γ` of bounded
  $\mathcal{L}_\in$-formulas.
* `PaperLib.SetTheory.ZFC.scottMinStage`, `PaperLib.SetTheory.ZFC.scottClass`: the minimal
  cumulative stage and bounded-rank equivalence-class representative `{y ∈ V_{α₀} | r x y}` in $V$.
* `PaperLib.SetTheory.ZFC.scottMinStageIn`, `PaperLib.SetTheory.ZFC.scottClassIn`: the internal
  minimal stage and rank-slice representative in a class `M : ZFClass.{u}`.

## Main results

* `PaperLib.SetTheory.ZFC.isLevySigma_liftAt_of_le`,
  `PaperLib.SetTheory.ZFC.isLevyPi_liftAt_of_le`,
  `PaperLib.SetTheory.ZFC.exists_isLevyPi_equiv_not`,
  `PaperLib.SetTheory.ZFC.exists_isLevySigma_equiv_not`: variable-shifting closure and negation
  duality across the full Lévy hierarchy.
* `PaperLib.SetTheory.ZFC.deltaZeroFormula_transitiveAbsoluteness`,
  `PaperLib.SetTheory.ZFC.sigmaOneFormula_upwardAbsoluteness`,
  `PaperLib.SetTheory.ZFC.piOneFormula_downwardAbsoluteness`: $\Delta_0$, $\Sigma_1$, and $\Pi_1$
  absoluteness across transitive classes and transitive sets.
* `PaperLib.SetTheory.ZFC.limitReflectingStages_isClub`,
  `PaperLib.SetTheory.ZFC.levyMontague_clubReflection_cumulHierarchy`: clubness and the
  Lévy–Montague reflection principle for $V_\alpha$ with parameters and elementary stages.
* `PaperLib.SetTheory.ZFC.mostowskiShepherdson_classCollapse_unique`,
  `PaperLib.SetTheory.ZFC.mostowskiShepherdson_setCollapse_unique`,
  `PaperLib.SetTheory.ZFC.mostowskiShepherdson_transitiveRigidity`,
  `PaperLib.SetTheory.ZFC.zermelo_cumulStage_endExtension_characterization`: Mostowski–Shepherdson
  collapse uniqueness, transitive rigidity, and Zermelo's cumulative-stage characterization.
* `PaperLib.SetTheory.ZFC.scottTrick_boundedRank_equivRepresentative`,
  `PaperLib.SetTheory.ZFC.scottClassIn_mem`: Dana Scott's bounded-rank representative theorem
  and Choice-free internal existence inside any `ZFClass.IsZFModel`.

## References

* K. Kunen, *Set Theory: An Introduction to Independence Proofs* (1980), North-Holland, Amsterdam,
  Ch. III--IV (Foundation, Absoluteness, Reflection, and Mostowski Collapse),
  ISBN 978-0-444-85401-8.
* T. Jech, *Set Theory* (2003), 3rd millennium ed., Springer-Verlag, Berlin, Ch. 6 (Rank & Scott's
  Trick), Ch. 12 (Models of Set Theory & Reflection), and Ch. 13 (Constructibility & Lévy
  Hierarchy), ISBN 978-3-540-44085-7.

## Tags

set theory, ZFC, Levy hierarchy, Levy-Montague reflection, Mostowski collapse, Scott's trick
-/

public section

universe u v w u' v'

namespace PaperLib.SetTheory.ZFC

open FirstOrder FirstOrder.Language Order

/-! ### Section 1: Lévy Hierarchy Closure, Duality, and Absoluteness -/

section LevyHierarchy

/-- At level `0`, `BoundedFormula.IsLevySigma 0` and `BoundedFormula.IsLevyPi 0` coincide
($\Delta_0 = \Sigma_0 = \Pi_0$). -/
theorem isLevySigma_zero_iff_isLevyPi_zero {α : Type u'} {k : ℕ}
    {φ : Language.set.BoundedFormula α k} : φ.IsLevySigma 0 ↔ φ.IsLevyPi 0 := by
  rw [BoundedFormula.isLevySigma_zero_iff, BoundedFormula.isLevyPi_zero_iff]

/-- Falsum `⊥` belongs to `IsLevySigma n` for every `n : ℕ`. -/
@[simp] theorem isLevySigma_bot {n : ℕ} {α : Type u'} {k : ℕ} :
    (⊥ : Language.set.BoundedFormula α k).IsLevySigma n :=
  BoundedFormula.isDelta0_bot.isLevySigma n

/-- Verum `⊤` belongs to `IsLevySigma n` for every `n : ℕ`. -/
@[simp] theorem isLevySigma_top {n : ℕ} {α : Type u'} {k : ℕ} :
    (⊤ : Language.set.BoundedFormula α k).IsLevySigma n :=
  BoundedFormula.isDelta0_top.isLevySigma n

/-- Falsum `⊥` belongs to `IsLevyPi n` for every `n : ℕ`. -/
@[simp] theorem isLevyPi_bot {n : ℕ} {α : Type u'} {k : ℕ} :
    (⊥ : Language.set.BoundedFormula α k).IsLevyPi n :=
  BoundedFormula.isDelta0_bot.isLevyPi n

/-- Verum `⊤` belongs to `IsLevyPi n` for every `n : ℕ`. -/
@[simp] theorem isLevyPi_top {n : ℕ} {α : Type u'} {k : ℕ} :
    (⊤ : Language.set.BoundedFormula α k).IsLevyPi n :=
  BoundedFormula.isDelta0_top.isLevyPi n

private lemma mapTermRel_bdMem {α : Type u'} {β : Type v'} {k : ℕ} {g : ℕ → ℕ}
    (ft : ∀ n, Language.set.Term (α ⊕ Fin n) → Language.set.Term (β ⊕ Fin (g n)))
    (h : ∀ n, Language.set.BoundedFormula β (g (n + 1)) → Language.set.BoundedFormula β (g n + 1))
    (t₁ t₂ : Language.set.Term (α ⊕ Fin k)) :
    (t₁.bdMem t₂).mapTermRel ft (fun _ ↦ id) h = (ft k t₁).bdMem (ft k t₂) := by
  simp only [Term.bdMem_def, Relations.boundedFormula₂, Relations.boundedFormula,
    BoundedFormula.mapTermRel, id_eq]
  exact congrArg (BoundedFormula.rel memSymb) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))

private lemma castLE_bdMem_eq {α : Type u'} {m k : ℕ} (h : m ≤ k)
    (t₁ t₂ : Language.set.Term (α ⊕ Fin m)) :
    (t₁.bdMem t₂).castLE h =
      (t₁.relabel (Sum.map id (Fin.castLE h))).bdMem (t₂.relabel (Sum.map id (Fin.castLE h))) := by
  simp only [Term.bdMem_def, Relations.boundedFormula₂, Relations.boundedFormula,
    BoundedFormula.castLE]
  exact congrArg (BoundedFormula.rel memSymb) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))

private lemma liftAt_one_liftAt {α : Type u'} {k n' m : ℕ}
    (b : Language.set.Term (α ⊕ Fin k)) (heq : k + 1 + n' ≤ k + n' + 1) :
    (((b.liftAt 1 k).liftAt n' m).relabel (Sum.map id (Fin.castLE heq))) =
      (b.liftAt n' m).liftAt 1 (k + n') := by
  simp only [Term.liftAt, Term.relabel_relabel]
  refine congrArg b.relabel (funext fun x ↦ ?_)
  rcases x with _ | j
  · rfl
  · simp only [Function.comp_apply, Sum.map_inr, j.is_lt, ↓reduceIte, Sum.inr.injEq, Fin.ext_iff,
      Fin.val_castLE, Fin.val_castAdd]
    by_cases hjm : (j : ℕ) < m <;> simp [hjm, j.is_lt.trans_le (Nat.le_add_right k n')]

private lemma liftAt_last_var_aux {α : Type u'} {k n' m : ℕ} (hm : m ≤ k)
    (heq : k + 1 + n' ≤ k + n' + 1) :
    (((&(Fin.last k) : Language.set.Term (α ⊕ Fin (k + 1))).liftAt n' m).relabel
      (Sum.map id (Fin.castLE heq))) = &(Fin.last (k + n')) := by
  simp [Term.liftAt, Nat.not_lt.mpr hm, Fin.ext_iff]

private lemma liftAt_bdAll_eq {α : Type u'} {k n' m : ℕ} (hm : m ≤ k)
    (b : Language.set.Term (α ⊕ Fin k)) (ψ : Language.set.BoundedFormula α (k + 1)) :
    (BoundedFormula.bdAll b ψ).liftAt n' m = BoundedFormula.bdAll (b.liftAt n' m)
      ((ψ.liftAt n' m).castLE (by rw [add_assoc, add_comm 1, add_assoc])) := by
  have heq : k + 1 + n' ≤ k + n' + 1 := by omega
  simp only [BoundedFormula.bdAll_def, BoundedFormula.liftAt, BoundedFormula.mapTermRel,
    mapTermRel_bdMem, BoundedFormula.castLE, castLE_bdMem_eq, liftAt_one_liftAt b heq,
    liftAt_last_var_aux hm heq]

private lemma liftAt_bdEx_eq {α : Type u'} {k n' m : ℕ} (hm : m ≤ k)
    (b : Language.set.Term (α ⊕ Fin k)) (ψ : Language.set.BoundedFormula α (k + 1)) :
    (BoundedFormula.bdEx b ψ).liftAt n' m = BoundedFormula.bdEx (b.liftAt n' m)
      ((ψ.liftAt n' m).castLE (by rw [add_assoc, add_comm 1, add_assoc])) := by
  have heq : k + 1 + n' ≤ k + n' + 1 := by omega
  simp only [BoundedFormula.bdEx_def, BoundedFormula.ex, BoundedFormula.not, Min.min, Bot.bot,
    BoundedFormula.liftAt, BoundedFormula.mapTermRel, mapTermRel_bdMem, BoundedFormula.castLE,
    castLE_bdMem_eq, liftAt_one_liftAt b heq, liftAt_last_var_aux hm heq]

/-- `BoundedFormula.IsLevySigma n` is preserved under `BoundedFormula.castLE` along equal
arities. -/
theorem isLevySigma_castLE_of_eq {n m k : ℕ} {α : Type u'}
    {φ : Language.set.BoundedFormula α m} (hφ : φ.IsLevySigma n) (h : m = k) (h' : m ≤ k) :
    (φ.castLE h').IsLevySigma n := by subst h; simpa only [BoundedFormula.castLE_rfl] using hφ

/-- `BoundedFormula.IsLevyPi n` is preserved under `BoundedFormula.castLE` along equal arities. -/
theorem isLevyPi_castLE_of_eq {n m k : ℕ} {α : Type u'}
    {φ : Language.set.BoundedFormula α m} (hφ : φ.IsLevyPi n) (h : m = k) (h' : m ≤ k) :
    (φ.castLE h').IsLevyPi n := by subst h; simpa only [BoundedFormula.castLE_rfl] using hφ

private lemma isLevySigma_and_pi_liftAt {α : Type u'} :
    ∀ (n : ℕ),
      (∀ {k : ℕ} {φ : Language.set.BoundedFormula α k},
        φ.IsLevySigma n → ∀ {n' m : ℕ}, m ≤ k → (φ.liftAt n' m).IsLevySigma n) ∧
      (∀ {k : ℕ} {φ : Language.set.BoundedFormula α k},
        φ.IsLevyPi n → ∀ {n' m : ℕ}, m ≤ k → (φ.liftAt n' m).IsLevyPi n)
  | 0 => ⟨fun h0 _ _ hm ↦ h0.liftAt_of_le hm, fun h0 _ _ hm ↦ h0.liftAt_of_le hm⟩
  | n + 1 =>
    let ⟨ihS, ihP⟩ := isLevySigma_and_pi_liftAt (α := α) n
    ⟨fun h ↦ by
      rw [BoundedFormula.isLevySigma_succ_iff] at h
      induction h with
      | of_base hp => exact fun hm ↦ (ihP hp hm).isLevySigma_succ
      | @inf _ φ₁ φ₂ _ _ ih₁ ih₂ =>
        intro n' m hm
        change (φ₁.liftAt n' m ⊓ φ₂.liftAt n' m).IsLevySigma (n + 1)
        exact (ih₁ hm).inf (ih₂ hm)
      | @sup _ φ₁ φ₂ _ _ ih₁ ih₂ =>
        intro n' m hm
        change (φ₁.liftAt n' m ⊔ φ₂.liftAt n' m).IsLevySigma (n + 1)
        exact (ih₁ hm).sup (ih₂ hm)
      | @bdAll k b ψ _ ih =>
        intro n' m hm
        rw [liftAt_bdAll_eq hm b ψ]
        have heq : k + 1 + n' = k + n' + 1 := by omega
        exact BoundedFormula.IsLevySigma.bdAll _
          (isLevySigma_castLE_of_eq (ih (hm.trans k.le_succ)) heq heq.le)
      | @bdEx k b ψ _ ih =>
        intro n' m hm
        rw [liftAt_bdEx_eq hm b ψ]
        have heq : k + 1 + n' = k + n' + 1 := by omega
        exact BoundedFormula.IsLevySigma.bdEx _
          (isLevySigma_castLE_of_eq (ih (hm.trans k.le_succ)) heq heq.le)
      | @ex k ψ _ ih =>
        intro n' m hm
        have heq : k + 1 + n' = k + n' + 1 := by omega
        change ((ψ.liftAt n' m).castLE heq.le).ex.IsLevySigma (n + 1)
        exact (isLevySigma_castLE_of_eq (ih (hm.trans k.le_succ)) heq heq.le).ex,
     fun h ↦ by
      rw [BoundedFormula.isLevyPi_succ_iff] at h
      induction h with
      | of_base hs => exact fun hm ↦ (ihS hs hm).isLevyPi_succ
      | @inf _ φ₁ φ₂ _ _ ih₁ ih₂ =>
        intro n' m hm
        change (φ₁.liftAt n' m ⊓ φ₂.liftAt n' m).IsLevyPi (n + 1)
        exact (ih₁ hm).inf (ih₂ hm)
      | @sup _ φ₁ φ₂ _ _ ih₁ ih₂ =>
        intro n' m hm
        change (φ₁.liftAt n' m ⊔ φ₂.liftAt n' m).IsLevyPi (n + 1)
        exact (ih₁ hm).sup (ih₂ hm)
      | @bdAll k b ψ _ ih =>
        intro n' m hm
        rw [liftAt_bdAll_eq hm b ψ]
        have heq : k + 1 + n' = k + n' + 1 := by omega
        exact BoundedFormula.IsLevyPi.bdAll _
          (isLevyPi_castLE_of_eq (ih (hm.trans k.le_succ)) heq heq.le)
      | @bdEx k b ψ _ ih =>
        intro n' m hm
        rw [liftAt_bdEx_eq hm b ψ]
        have heq : k + 1 + n' = k + n' + 1 := by omega
        exact BoundedFormula.IsLevyPi.bdEx _
          (isLevyPi_castLE_of_eq (ih (hm.trans k.le_succ)) heq heq.le)
      | @all k ψ _ ih =>
        intro n' m hm
        have heq : k + 1 + n' = k + n' + 1 := by omega
        change ((ψ.liftAt n' m).castLE heq.le).all.IsLevyPi (n + 1)
        exact (isLevyPi_castLE_of_eq (ih (hm.trans k.le_succ)) heq heq.le).all⟩

/-- `BoundedFormula.IsLevySigma n` is closed under `BoundedFormula.liftAt n' m` (`m ≤ k`). -/
theorem isLevySigma_liftAt_of_le {n k n' m : ℕ} {α : Type u'}
    {φ : Language.set.BoundedFormula α k} (hφ : φ.IsLevySigma n) (hm : m ≤ k) :
    (φ.liftAt n' m).IsLevySigma n := (isLevySigma_and_pi_liftAt n).1 hφ hm

/-- `BoundedFormula.IsLevyPi n` is closed under `BoundedFormula.liftAt n' m` (`m ≤ k`). -/
theorem isLevyPi_liftAt_of_le {n k n' m : ℕ} {α : Type u'}
    {φ : Language.set.BoundedFormula α k} (hφ : φ.IsLevyPi n) (hm : m ≤ k) :
    (φ.liftAt n' m).IsLevyPi n := (isLevySigma_and_pi_liftAt n).2 hφ hm

private lemma isLevySigma_and_pi_not {α : Type u'} :
    ∀ (n : ℕ),
      (∀ {k : ℕ} {φ : Language.set.BoundedFormula α k}, φ.IsLevySigma n →
        ∃ ψ : Language.set.BoundedFormula α k, ψ.IsLevyPi n ∧
          ∀ {M : Type w} [Language.set.Structure M] (v : α → M) (xs : Fin k → M),
            ψ.Realize v xs ↔ ¬ φ.Realize v xs) ∧
      (∀ {k : ℕ} {φ : Language.set.BoundedFormula α k}, φ.IsLevyPi n →
        ∃ ψ : Language.set.BoundedFormula α k, ψ.IsLevySigma n ∧
          ∀ {M : Type w} [Language.set.Structure M] (v : α → M) (xs : Fin k → M),
            ψ.Realize v xs ↔ ¬ φ.Realize v xs)
  | 0 =>
    ⟨fun h0 ↦ ⟨_, h0.not, fun _ _ ↦ BoundedFormula.realize_not⟩,
     fun h0 ↦ ⟨_, h0.not, fun _ _ ↦ BoundedFormula.realize_not⟩⟩
  | n + 1 =>
    let ⟨ihS, ihP⟩ := isLevySigma_and_pi_not (α := α) n
    ⟨fun h ↦ by
      rw [BoundedFormula.isLevySigma_succ_iff] at h
      induction h with
      | of_base hp =>
        obtain ⟨ψ, hψ, e⟩ := ihP hp
        exact ⟨ψ, hψ.isLevyPi_succ, e⟩
      | inf _ _ ih₁ ih₂ =>
        obtain ⟨ψ₁, h₁, e₁⟩ := ih₁; obtain ⟨ψ₂, h₂, e₂⟩ := ih₂
        exact ⟨ψ₁ ⊔ ψ₂, h₁.sup h₂, fun _ _ ↦ by
          simp only [BoundedFormula.realize_sup, BoundedFormula.realize_inf, e₁, e₂, not_and_or]⟩
      | sup _ _ ih₁ ih₂ =>
        obtain ⟨ψ₁, h₁, e₁⟩ := ih₁; obtain ⟨ψ₂, h₂, e₂⟩ := ih₂
        exact ⟨ψ₁ ⊓ ψ₂, h₁.inf h₂, fun _ _ ↦ by
          simp only [BoundedFormula.realize_inf, BoundedFormula.realize_sup, e₁, e₂, not_or]⟩
      | bdAll b _ ih =>
        obtain ⟨ψ, h', e⟩ := ih
        exact ⟨BoundedFormula.bdEx b ψ, h'.bdEx b, fun _ _ ↦ by
          simp only [BoundedFormula.realize_bdEx, BoundedFormula.realize_bdAll, e,
            not_forall, exists_prop]⟩
      | bdEx b _ ih =>
        obtain ⟨ψ, h', e⟩ := ih
        exact ⟨BoundedFormula.bdAll b ψ, h'.bdAll b, fun _ _ ↦ by
          simp only [BoundedFormula.realize_bdAll, BoundedFormula.realize_bdEx, e,
            not_exists, not_and]⟩
      | ex _ ih =>
        obtain ⟨ψ, h', e⟩ := ih
        exact ⟨ψ.all, h'.all, fun _ _ ↦ by
          simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, e, not_exists]⟩,
     fun h ↦ by
      rw [BoundedFormula.isLevyPi_succ_iff] at h
      induction h with
      | of_base hs =>
        obtain ⟨ψ, hψ, e⟩ := ihS hs
        exact ⟨ψ, hψ.isLevySigma_succ, e⟩
      | inf _ _ ih₁ ih₂ =>
        obtain ⟨ψ₁, h₁, e₁⟩ := ih₁; obtain ⟨ψ₂, h₂, e₂⟩ := ih₂
        exact ⟨ψ₁ ⊔ ψ₂, h₁.sup h₂, fun _ _ ↦ by
          simp only [BoundedFormula.realize_sup, BoundedFormula.realize_inf, e₁, e₂, not_and_or]⟩
      | sup _ _ ih₁ ih₂ =>
        obtain ⟨ψ₁, h₁, e₁⟩ := ih₁; obtain ⟨ψ₂, h₂, e₂⟩ := ih₂
        exact ⟨ψ₁ ⊓ ψ₂, h₁.inf h₂, fun _ _ ↦ by
          simp only [BoundedFormula.realize_inf, BoundedFormula.realize_sup, e₁, e₂, not_or]⟩
      | bdAll b _ ih =>
        obtain ⟨ψ, h', e⟩ := ih
        exact ⟨BoundedFormula.bdEx b ψ, h'.bdEx b, fun _ _ ↦ by
          simp only [BoundedFormula.realize_bdEx, BoundedFormula.realize_bdAll, e,
            not_forall, exists_prop]⟩
      | bdEx b _ ih =>
        obtain ⟨ψ, h', e⟩ := ih
        exact ⟨BoundedFormula.bdAll b ψ, h'.bdAll b, fun _ _ ↦ by
          simp only [BoundedFormula.realize_bdAll, BoundedFormula.realize_bdEx, e,
            not_exists, not_and]⟩
      | all _ ih =>
        obtain ⟨ψ, h', e⟩ := ih
        exact ⟨ψ.ex, h'.ex, fun _ _ ↦ by
          simp only [BoundedFormula.realize_ex, BoundedFormula.realize_all, e, not_forall]⟩⟩

/-- **Negation duality ($\Sigma_n \to \Pi_n$)**: negation of any $\Sigma_n$ formula is
semantically equivalent in every $\mathcal{L}_{\in}$-structure to a $\Pi_n$ formula. -/
theorem exists_isLevyPi_equiv_not {n : ℕ} {α : Type u'} {k : ℕ}
    {φ : Language.set.BoundedFormula α k} (hφ : φ.IsLevySigma n) :
    ∃ ψ : Language.set.BoundedFormula α k, ψ.IsLevyPi n ∧
      ∀ {M : Type w} [Language.set.Structure M] (v : α → M) (xs : Fin k → M),
        ψ.Realize v xs ↔ ¬ φ.Realize v xs :=
  (isLevySigma_and_pi_not n).1 hφ

/-- **Negation duality ($\Pi_n \to \Sigma_n$)**: negation of any $\Pi_n$ formula is
semantically equivalent in every $\mathcal{L}_{\in}$-structure to a $\Sigma_n$ formula. -/
theorem exists_isLevySigma_equiv_not {n : ℕ} {α : Type u'} {k : ℕ}
    {φ : Language.set.BoundedFormula α k} (hφ : φ.IsLevyPi n) :
    ∃ ψ : Language.set.BoundedFormula α k, ψ.IsLevySigma n ∧
      ∀ {M : Type w} [Language.set.Structure M] (v : α → M) (xs : Fin k → M),
        ψ.Realize v xs ↔ ¬ φ.Realize v xs :=
  (isLevySigma_and_pi_not n).2 hφ

/-- **Lévy $\Delta_0$-absoluteness across transitive sets and transitive classes**. -/
theorem deltaZeroFormula_transitiveAbsoluteness {α : Type v} {k : ℕ}
    {φ : Language.set.BoundedFormula α k} (hφ : φ.IsDelta0) :
    (∀ {M N : ZFClass.{u}}, M.IsTransitiveClass → ∀ (hMN : M ⊆ N), ZFClass.IsAbsolute φ hMN) ∧
    (∀ {M : ZFClass.{u}}, M.IsTransitiveClass →
      ∀ (v : α → M) (xs : Fin k → M),
        φ.Realize (Subtype.val ∘ v) (Subtype.val ∘ xs) ↔ φ.Realize v xs) ∧
    (∀ {T : ZFSet.{u}}, T.IsTransitive →
      ∀ (v : α → (T : ZFClass.{u})) (xs : Fin k → (T : ZFClass.{u})),
        φ.Realize (Subtype.val ∘ v) (Subtype.val ∘ xs) ↔ φ.Realize v xs) ∧
    (∀ {T S : ZFSet.{u}}, T.IsTransitive → ∀ (hTS : T ⊆ S),
      ZFClass.IsAbsolute φ (ZFSet.coe_subset_coe.mpr hTS)) :=
  ⟨fun hM hMN ↦ hφ.isAbsolute_of_isTransitiveClass hM hMN,
   fun hM v xs ↦ hφ.realize_subtype_iff hM v xs,
   fun hT v xs ↦ hφ.realize_subtype_iff (ZFClass.isTransitiveClass_coe_iff.mpr hT) v xs,
   fun hT hTS ↦ hφ.isAbsolute_of_isTransitiveClass
     (ZFClass.isTransitiveClass_coe_iff.mpr hT) (ZFSet.coe_subset_coe.mpr hTS)⟩

/-- **Lévy $\Sigma_1$ upward absoluteness** for transitive classes and transitive sets. -/
theorem sigmaOneFormula_upwardAbsoluteness {α : Type v} {k : ℕ}
    {φ : Language.set.BoundedFormula α k} (hφ : φ.IsLevySigma 1) :
    (∀ {M N : ZFClass.{u}}, M.IsTransitiveClass →
      ∀ (hMN : M ⊆ N), ZFClass.IsUpwardAbsolute φ hMN) ∧
    (∀ {M : ZFClass.{u}}, M.IsTransitiveClass →
      ∀ (v : α → M) (xs : Fin k → M),
        φ.Realize v xs → φ.Realize (Subtype.val ∘ v) (Subtype.val ∘ xs)) ∧
    (∀ {T : ZFSet.{u}}, T.IsTransitive →
      ∀ (v : α → (T : ZFClass.{u})) (xs : Fin k → (T : ZFClass.{u})),
        φ.Realize v xs → φ.Realize (Subtype.val ∘ v) (Subtype.val ∘ xs)) ∧
    (∀ {T S : ZFSet.{u}}, T.IsTransitive → ∀ (hTS : T ⊆ S),
      ZFClass.IsUpwardAbsolute φ (ZFSet.coe_subset_coe.mpr hTS)) := by
  have h1 : φ.IsSigma1 := BoundedFormula.isLevySigma_one_iff.mp hφ
  exact ⟨fun hM hMN ↦ h1.isUpwardAbsolute_of_isTransitiveClass hM hMN,
    fun hM _ _ h ↦ h1.realize_subtype_of_realize hM h,
    fun hT _ _ h ↦ h1.realize_subtype_of_realize (ZFClass.isTransitiveClass_coe_iff.mpr hT) h,
    fun hT hTS ↦ h1.isUpwardAbsolute_of_isTransitiveClass
      (ZFClass.isTransitiveClass_coe_iff.mpr hT) (ZFSet.coe_subset_coe.mpr hTS)⟩

/-- **Lévy $\Pi_1$ downward absoluteness** for transitive classes and transitive sets. -/
theorem piOneFormula_downwardAbsoluteness {α : Type v} {k : ℕ}
    {φ : Language.set.BoundedFormula α k} (hφ : φ.IsLevyPi 1) :
    (∀ {M N : ZFClass.{u}}, M.IsTransitiveClass →
      ∀ (hMN : M ⊆ N), ZFClass.IsDownwardAbsolute φ hMN) ∧
    (∀ {M : ZFClass.{u}}, M.IsTransitiveClass →
      ∀ (v : α → M) (xs : Fin k → M),
        φ.Realize (Subtype.val ∘ v) (Subtype.val ∘ xs) → φ.Realize v xs) ∧
    (∀ {T : ZFSet.{u}}, T.IsTransitive →
      ∀ (v : α → (T : ZFClass.{u})) (xs : Fin k → (T : ZFClass.{u})),
        φ.Realize (Subtype.val ∘ v) (Subtype.val ∘ xs) → φ.Realize v xs) ∧
    (∀ {T S : ZFSet.{u}}, T.IsTransitive → ∀ (hTS : T ⊆ S),
      ZFClass.IsDownwardAbsolute φ (ZFSet.coe_subset_coe.mpr hTS)) := by
  have h1 : φ.IsPi1 := BoundedFormula.isLevyPi_one_iff.mp hφ
  exact ⟨fun hM hMN ↦ h1.isDownwardAbsolute_of_isTransitiveClass hM hMN,
    fun hM _ _ h ↦ h1.realize_of_realize_subtype hM h,
    fun hT _ _ h ↦ h1.realize_of_realize_subtype (ZFClass.isTransitiveClass_coe_iff.mpr hT) h,
    fun hT hTS ↦ h1.isDownwardAbsolute_of_isTransitiveClass
      (ZFClass.isTransitiveClass_coe_iff.mpr hT) (ZFSet.coe_subset_coe.mpr hTS)⟩

/-- **Sharpness witness**: $\Sigma_1$ formulas need not be downward absolute even between
transitive sets $M' = \{\emptyset\} \subseteq N' = \{\emptyset, \{\emptyset\}\}$. -/
theorem exists_sigmaOne_not_downwardAbsolute :
    let M' : ZFSet.{u} := {∅}
    let N' : ZFSet.{u} := {∅, {∅}}
    let ψ : Language.set.Formula Unit := ((Term.var (Sum.inl ())).bdMem (&0)).ex
    ∃ (hMN : (M' : ZFClass.{u}) ⊆ N') (a : (M' : ZFClass.{u})),
      M'.IsTransitive ∧ N'.IsTransitive ∧ ψ.IsLevySigma 1 ∧
        Formula.Realize ψ (fun _ ↦ Set.inclusion hMN a) ∧ ¬ Formula.Realize ψ (fun _ ↦ a) ∧
        ¬ ZFClass.IsDownwardAbsolute ψ hMN := by
  obtain ⟨hMN, a, hM, hN, hS1, htrue, hfalse, hnot⟩ :=
    ZFClass.exists_sigma1_not_isDownwardAbsolute_of_isTransitive.{u}
  exact ⟨hMN, a, hM, hN, BoundedFormula.isLevySigma_one_iff.mpr hS1, htrue, hfalse, hnot⟩

/-- **Sharpness witness**: $\Delta_0$ absoluteness can fail without transitivity (or the
end-extension property), as shown by $M = \{\{\emptyset\}\} \subseteq N = \{\emptyset,
\{\emptyset\}\}$. -/
theorem exists_deltaZero_not_absolute_nonTransitive :
    let M : ZFClass.{u} := ({({∅} : ZFSet.{u})} : Set ZFSet.{u})
    let N : ZFClass.{u} := ({∅, ({∅} : ZFSet.{u})} : Set ZFSet.{u})
    let φ : Language.set.Formula Unit := BoundedFormula.bdAll (Term.var (Sum.inl ())) ⊥
    ∃ (hMN : M ⊆ N) (a : M),
      ¬ ZFClass.IsTransitiveClass M ∧ ¬ ZFClass.IsEndExtension M N ∧
        φ.IsLevySigma 0 ∧ Formula.Realize φ (fun _ ↦ a) ∧
        ¬ Formula.Realize φ (fun _ ↦ Set.inclusion hMN a) ∧ ¬ ZFClass.IsAbsolute φ hMN := by
  obtain ⟨hMN, a, hnotend, hd0, hM, hN, hnotabs⟩ := ZFClass.exists_delta0_not_isAbsolute.{u}
  exact ⟨hMN, a, fun htr ↦ hnotend (htr.isEndExtension hMN), hnotend,
    BoundedFormula.isLevySigma_zero_iff.mpr hd0, hM, hN, hnotabs⟩

-- Strict hierarchy separation between Δ₀, Σ₁, Π₁, Σ₂, and Π₂ syntactic levels.
private theorem levyHierarchy_strictSeparation {α : Type u'} {k : ℕ} :
    let φExTop : Language.set.BoundedFormula α k := (⊤ : Language.set.BoundedFormula α (k + 1)).ex
    let φAllBot : Language.set.BoundedFormula α k :=
      (⊥ : Language.set.BoundedFormula α (k + 1)).all
    φExTop.IsLevySigma 1 ∧ ¬ φExTop.IsLevyPi 1 ∧
      φAllBot.IsLevyPi 1 ∧ ¬ φAllBot.IsLevySigma 1 ∧
      (φAllBot.liftAt 1 k).ex.IsLevySigma 2 ∧ (φExTop.liftAt 1 k).all.IsLevyPi 2 := by
  intro φExTop φAllBot
  refine ⟨BoundedFormula.IsLevySigma.ex isLevySigma_top, ?_,
    BoundedFormula.IsLevyPi.all isLevyPi_bot, ?_, ?_, ?_⟩
  · rw [BoundedFormula.isLevyPi_one_iff]; exact BoundedFormula.not_isPi1_ex_top
  · rw [BoundedFormula.isLevySigma_one_iff]; exact BoundedFormula.not_isSigma1_all_bot
  · exact BoundedFormula.IsLevySigma.ex
      ((isLevyPi_liftAt_of_le (BoundedFormula.IsLevyPi.all isLevyPi_bot) le_rfl).isLevySigma_succ)
  · exact BoundedFormula.IsLevyPi.all
      ((isLevySigma_liftAt_of_le (BoundedFormula.IsLevySigma.ex isLevySigma_top)
        le_rfl).isLevyPi_succ)

example {α : Type u'} {k : ℕ} :
    let φExTop : Language.set.BoundedFormula α k := (⊤ : Language.set.BoundedFormula α (k + 1)).ex
    let φAllBot : Language.set.BoundedFormula α k :=
      (⊥ : Language.set.BoundedFormula α (k + 1)).all
    φExTop.IsLevySigma 1 ∧ ¬ φExTop.IsLevyPi 1 ∧
      φAllBot.IsLevyPi 1 ∧ ¬ φAllBot.IsLevySigma 1 ∧
      (φAllBot.liftAt 1 k).ex.IsLevySigma 2 ∧ (φExTop.liftAt 1 k).all.IsLevyPi 2 :=
  levyHierarchy_strictSeparation

end LevyHierarchy

/-! ### Section 2: Lévy–Montague Club Reflection Principle -/

section LevyMontagueReflection

/-- Canonical bijection identifying `(ZFSet.vonNeumann α : ZFClass.{u})` with
`ZFSet.stageSubstructure α`. -/
@[expose]
def stageClassEquivSubstructure (α : Ordinal.{u}) :
    (ZFSet.vonNeumann α : ZFClass.{u}) ≃ ZFSet.stageSubstructure α where
  toFun x := ⟨x.1, x.2⟩
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Coercion of `stageClassEquivSubstructure α x` back to `ZFSet.{u}` equals `x.1`. -/
theorem stageClassEquivSubstructure_apply_coe (α : Ordinal.{u})
    (x : (ZFSet.vonNeumann α : ZFClass.{u})) :
    ((stageClassEquivSubstructure α x : ZFSet.stageSubstructure α) : ZFSet.{u}) = x.1 := rfl

/-- Coercion of `(stageClassEquivSubstructure α).symm y` back to `ZFSet.{u}` equals `y.1`. -/
theorem stageClassEquivSubstructure_symm_apply_coe (α : Ordinal.{u})
    (y : ZFSet.stageSubstructure α) :
    ((stageClassEquivSubstructure α).symm y : ZFSet.{u}) = y.1 := rfl

private lemma realize_onBoundedFormula_stage_iff {α : Ordinal.{u}} {β : Type w} {n : ℕ}
    (φ : Language.set.BoundedFormula β n) (v : β → (ZFSet.vonNeumann α : ZFClass.{u}))
    (xs : Fin n → (ZFSet.vonNeumann α : ZFClass.{u})) :
    (FirstOrder.SetTheory.setToSetTheory.onBoundedFormula φ).Realize
        (stageClassEquivSubstructure α ∘ v) (stageClassEquivSubstructure α ∘ xs) ↔
      φ.Realize v xs :=
  FirstOrder.SetTheory.realize_onBoundedFormula_setToSetTheory_classSubstructure
    (ZFSet.vonNeumann α : ZFClass.{u}) φ v xs

/-- Translation between `Language.set` and `Language.setTheory` preserves realization on both
`(ZFSet.vonNeumann α, ∈)` and ambient `ZFSet.{u}`. -/
theorem realize_setToSetTheory_onBoundedFormula_iff {α : Ordinal.{u}} {β : Type w} {n : ℕ}
    (φ : Language.set.BoundedFormula β n) (v : β → (ZFSet.vonNeumann α : ZFClass.{u}))
    (xs : Fin n → (ZFSet.vonNeumann α : ZFClass.{u})) :
    ((FirstOrder.SetTheory.setToSetTheory.onBoundedFormula φ).Realize
        (stageClassEquivSubstructure α ∘ v) (stageClassEquivSubstructure α ∘ xs) ↔
      φ.Realize v xs) ∧
    ((FirstOrder.SetTheory.setToSetTheory.onBoundedFormula φ).Realize
        (Subtype.val ∘ stageClassEquivSubstructure α ∘ v)
        (Subtype.val ∘ stageClassEquivSubstructure α ∘ xs) ↔
      φ.Realize (Subtype.val ∘ v) (Subtype.val ∘ xs)) :=
  ⟨realize_onBoundedFormula_stage_iff φ v xs,
   FirstOrder.SetTheory.realize_onBoundedFormula_setToSetTheory φ _ _⟩

/-- The set of limit ordinals `α` whose von Neumann stage `ZFSet.vonNeumann α` hereditarily
reflects every formula in the finite list `Γ`. -/
def limitReflectingStages
    (Γ : List (Σ k : ℕ, Language.set.BoundedFormula Empty k)) : Set Ordinal.{u} :=
  {α : Ordinal.{u} | Order.IsSuccLimit α ∧
    ZFClass.ReflectsFormulas Γ (ZFClass.isCumulativeFiltration_vonNeumann.coe_subset α)}

/-- Membership characterization for `limitReflectingStages`. -/
@[grind =] theorem mem_limitReflectingStages_iff
    {Γ : List (Σ k : ℕ, Language.set.BoundedFormula Empty k)} {α : Ordinal.{u}} :
    α ∈ limitReflectingStages.{u} Γ ↔ Order.IsSuccLimit α ∧
      ZFClass.ReflectsFormulas Γ (ZFClass.isCumulativeFiltration_vonNeumann.coe_subset α) := by
  dsimp only [limitReflectingStages]
  rfl

/-- Every `α ∈ limitReflectingStages Γ` satisfies `Order.IsSuccLimit α`. -/
theorem isSuccLimit_of_mem_limitReflectingStages
    {Γ : List (Σ k : ℕ, Language.set.BoundedFormula Empty k)} {α : Ordinal.{u}}
    (hα : α ∈ limitReflectingStages.{u} Γ) : Order.IsSuccLimit α :=
  (mem_limitReflectingStages_iff.mp hα).1

/-- Every `α ∈ limitReflectingStages Γ` hereditarily reflects all formulas in `Γ` at `V_ α`. -/
theorem reflectsFormulas_of_mem_limitReflectingStages
    {Γ : List (Σ k : ℕ, Language.set.BoundedFormula Empty k)} {α : Ordinal.{u}}
    (hα : α ∈ limitReflectingStages.{u} Γ) :
    ZFClass.ReflectsFormulas Γ (ZFClass.isCumulativeFiltration_vonNeumann.coe_subset α) :=
  (mem_limitReflectingStages_iff.mp hα).2

/-- Every formula in `Γ` is reflected at any stage `α ∈ limitReflectingStages Γ`. -/
theorem realize_iff_of_mem_limitReflectingStages
    {Γ : List (Σ k : ℕ, Language.set.BoundedFormula Empty k)} {α : Ordinal.{u}}
    (hα : α ∈ limitReflectingStages.{u} Γ) {k : ℕ} {φ : Language.set.BoundedFormula Empty k}
    (hφ : ⟨k, φ⟩ ∈ Γ) (xs : Fin k → (ZFSet.vonNeumann α : ZFClass.{u})) :
    φ.Realize default xs ↔
      φ.Realize default
        (Set.inclusion (ZFClass.isCumulativeFiltration_vonNeumann.coe_subset α) ∘ xs) :=
  ((reflectsFormulas_of_mem_limitReflectingStages hα) ⟨k, φ⟩ hφ).reflectsFormula xs

/-- Monotonicity of `limitReflectingStages` under list inclusion (`Γ₁ ⊆ Γ₂`). -/
theorem limitReflectingStages_subset_of_subset
    {Γ₁ Γ₂ : List (Σ k : ℕ, Language.set.BoundedFormula Empty k)} (hsub : Γ₁ ⊆ Γ₂) :
    limitReflectingStages.{u} Γ₂ ⊆ limitReflectingStages.{u} Γ₁ := fun _ h ↦
  let ⟨hlim, href⟩ := mem_limitReflectingStages_iff.mp h
  mem_limitReflectingStages_iff.mpr ⟨hlim, fun p hp ↦ href p (hsub hp)⟩

/-- `limitReflectingStages` turns list concatenation into set intersection. -/
theorem limitReflectingStages_append
    (Γ₁ Γ₂ : List (Σ k : ℕ, Language.set.BoundedFormula Empty k)) :
    limitReflectingStages.{u} (Γ₁ ++ Γ₂) =
      limitReflectingStages.{u} Γ₁ ∩ limitReflectingStages.{u} Γ₂ := by
  ext α; simp only [mem_limitReflectingStages_iff, ZFClass.reflectsFormulas_append,
    Set.mem_inter_iff]; tauto

private lemma isClosed_isSuccLimit_ordinal : IsClosed {α : Ordinal.{u} | Order.IsSuccLimit α} := by
  refine Ordinal.isClosed_iff_dirSupClosed.mpr fun d hd hd_ne _ a ha ↦ ?_
  rw [← ha.csSup_eq hd_ne]
  by_cases hmem : sSup d ∈ d
  · exact hd hmem
  · change Order.IsSuccLimit (sSup d)
    rw [Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_forall_lt_nonempty_Ioo]
    refine ⟨fun h0 ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨x, hx⟩ := hd_ne
      exact (hd hx).ne_zero (le_antisymm ((le_csSup ⟨a, ha.1⟩ hx).trans_eq h0) zero_le)
    · obtain ⟨x, hx, hbx⟩ := (lt_csSup_iff ⟨a, ha.1⟩ hd_ne).mp hb
      exact ⟨x, hbx, (le_csSup ⟨a, ha.1⟩ hx).lt_of_ne fun heq ↦ hmem (heq ▸ hx)⟩

/-- **Clubness of limit reflecting stages**: `limitReflectingStages Γ` is a club in `Ordinal.{u}`.
-/
theorem limitReflectingStages_isClub (Γ : List (Σ k : ℕ, Language.set.BoundedFormula Empty k)) :
    IsClub (limitReflectingStages.{u} Γ) := by
  have hset : limitReflectingStages.{u} Γ = {α : Ordinal.{u} | Order.IsSuccLimit α} ∩
      {α : Ordinal.{u} |
        ZFClass.ReflectsFormulas Γ (ZFClass.isCumulativeFiltration_vonNeumann.coe_subset α)} :=
    Set.ext fun _ ↦ mem_limitReflectingStages_iff
  rw [hset, Ordinal.isClub_iff_isClosed_and_not_bddAbove]
  refine ⟨isClosed_isSuccLimit_ordinal.inter
      (ZFClass.isCumulativeFiltration_vonNeumann.isClosed_reflectsFormulas Γ), fun ⟨β, hβ⟩ ↦ ?_⟩
  obtain ⟨α, hβα, hlim, href⟩ := ZFClass.exists_isSuccLimit_gt_reflectsFormulas_vonNeumann Γ β
  exact hβα.not_ge (hβ ⟨hlim, href⟩)

/-- Bounded nonempty supremum closure of `limitReflectingStages Γ`. -/
theorem sSup_mem_limitReflectingStages
    {Γ : List (Σ k : ℕ, Language.set.BoundedFormula Empty k)}
    {T : Set Ordinal.{u}} (hT : T ⊆ limitReflectingStages.{u} Γ)
    (hT_ne : T.Nonempty) (hT_bdd : BddAbove T) : sSup T ∈ limitReflectingStages.{u} Γ :=
  (limitReflectingStages_isClub Γ).csSup_mem hT hT_ne hT_bdd

/-- Cofinality: above every ordinal `β`, there exists `α > β` in `limitReflectingStages Γ`. -/
theorem exists_gt_mem_limitReflectingStages
    (Γ : List (Σ k : ℕ, Language.set.BoundedFormula Empty k)) (β : Ordinal.{u}) :
    ∃ α ∈ limitReflectingStages.{u} Γ, β < α := by
  obtain ⟨α, hβα, hlim, href⟩ := ZFClass.exists_isSuccLimit_gt_reflectsFormulas_vonNeumann Γ β
  exact ⟨α, mem_limitReflectingStages_iff.mpr ⟨hlim, href⟩, hβα⟩

private lemma hereditarilyReflects_of_isElementary {α : Ordinal.{u}}
    (hα : α ∈ ZFSet.elementaryReflectingStages.{u}) :
    ∀ {k : ℕ} (φ : Language.set.BoundedFormula Empty k),
      ZFClass.HereditarilyReflects φ (ZFClass.isCumulativeFiltration_vonNeumann.coe_subset α) := by
  intro k φ
  induction φ with
  | falsum | equal _ _ | rel _ _ => simp
  | imp φ₁ φ₂ ih₁ ih₂ => exact ZFClass.hereditarilyReflects_imp_iff.mpr ⟨ih₁, ih₂⟩
  | @all m ψ ih =>
    refine ⟨fun xs ↦ ?_, ih⟩
    let inc := Set.inclusion (ZFClass.isCumulativeFiltration_vonNeumann.coe_subset α)
    have htr := (realize_setToSetTheory_onBoundedFormula_iff ψ.all default xs).1
    have hE := ((ZFSet.elementaryStageSubstructure hα).subtype.map_boundedFormula
      (FirstOrder.SetTheory.setToSetTheory.onBoundedFormula ψ.all)
      (stageClassEquivSubstructure α ∘ default) (stageClassEquivSubstructure α ∘ xs)).symm
    have huniv : (FirstOrder.SetTheory.setToSetTheory.onBoundedFormula ψ.all).Realize
        (Subtype.val ∘ stageClassEquivSubstructure α ∘ default)
        (Subtype.val ∘ stageClassEquivSubstructure α ∘ xs) ↔
        ψ.all.Realize default (inc ∘ xs) := by
      rw [show (Subtype.val ∘ stageClassEquivSubstructure α ∘ (default : Empty → _)) = default from
        funext fun e ↦ Empty.elim e, show (Subtype.val ∘ stageClassEquivSubstructure α ∘ xs) =
        Subtype.val ∘ (inc ∘ xs) from rfl, LHom.realize_onBoundedFormula]
      have hU := ZFClass.realize_boundedFormula_univ_iff ψ.all (inc ∘ default) (inc ∘ xs)
      rwa [Subsingleton.elim (Subtype.val ∘ inc ∘ (default : Empty → _)) default,
        ← Subsingleton.elim (default : Empty → (Set.univ : ZFClass.{u})) (inc ∘ default)] at hU
    exact htr.symm.trans (hE.trans huniv)

/-- Every limit elementary reflecting stage `α` reflects every finite formula list `Γ`. -/
theorem mem_limitReflectingStages_of_mem_elementaryReflectingStages
    {Γ : List (Σ k : ℕ, Language.set.BoundedFormula Empty k)} {α : Ordinal.{u}}
    (hlim : Order.IsSuccLimit α) (hα : α ∈ ZFSet.elementaryReflectingStages.{u}) :
    α ∈ limitReflectingStages.{u} Γ :=
  mem_limitReflectingStages_iff.mpr ⟨hlim, fun p _ ↦ hereditarilyReflects_of_isElementary hα p.2⟩

/-- **Lévy–Montague Club Reflection Principle for $V_\alpha$**:
clubness, bounded `sSup` closure, cofinality, parameter reflection, and `Language.setTheory`
bridge. -/
theorem levyMontague_clubReflection_cumulHierarchy
    (Γ : List (Σ k : ℕ, Language.set.BoundedFormula Empty k)) :
    IsClub (limitReflectingStages.{u} Γ) ∧
    (∀ {T : Set Ordinal.{u}}, T ⊆ limitReflectingStages.{u} Γ → T.Nonempty → BddAbove T →
      sSup T ∈ limitReflectingStages.{u} Γ) ∧
    (∀ β : Ordinal.{u}, ∃ α > β, Order.IsSuccLimit α ∧ α ∈ limitReflectingStages.{u} Γ) ∧
    (∀ {m n : ℕ} (φ : Language.set.BoundedFormula (Fin m) n)
      (ps : Fin m → ZFSet.{u}) (β : Ordinal.{u}),
      ∃ α > β, Order.IsSuccLimit α ∧ α ∈ limitReflectingStages.{u} Γ ∧
        ∃ ps' : Fin m → (ZFSet.vonNeumann α : ZFClass.{u}),
          (∀ i, (ps' i).1 = ps i) ∧
          ∀ xs : Fin n → (ZFSet.vonNeumann α : ZFClass.{u}),
            φ.Realize ps' xs ↔
              φ.Realize (fun i ↦ (⟨ps i, trivial⟩ : (Set.univ : ZFClass.{u})))
                (Set.inclusion (ZFClass.isCumulativeFiltration_vonNeumann.coe_subset α) ∘
                  xs)) ∧
    (∀ β : Ordinal.{u},
      ∃ α > β, Order.IsSuccLimit α ∧
        α ∈ ZFSet.elementaryReflectingStages.{u} ∧
        α ∈ limitReflectingStages.{u} Γ ∧
        ∀ {m n : ℕ} (φ : Language.setTheory.BoundedFormula (Fin m) n)
          (ps : Fin m → ZFSet.stageSubstructure α) (xs : Fin n → ZFSet.stageSubstructure α),
          φ.Realize ps xs ↔ φ.Realize (Subtype.val ∘ ps) (Subtype.val ∘ xs)) := by
  -- Step 1: Clubness, bounded `sSup` closure, and cofinality of `limitReflectingStages Γ`.
  refine ⟨limitReflectingStages_isClub Γ,
    fun hT hne hbdd ↦ sSup_mem_limitReflectingStages hT hne hbdd,
    fun β ↦ ?_, fun {m' n'} φ ps β ↦ ?_, fun β ↦ ?_⟩
  · obtain ⟨α, hα, hβα⟩ := exists_gt_mem_limitReflectingStages Γ β
    exact ⟨α, hβα, isSuccLimit_of_mem_limitReflectingStages hα, hα⟩
  -- Step 2: Parameter reflection via relabeling parameters into leading bound variables.
  · let Γ' := Γ ++ [⟨m' + n', φ.relabel (Sum.inr : Fin m' → Empty ⊕ Fin m')⟩]
    let psU : Fin m' → (Set.univ : ZFClass.{u}) := fun i ↦ ⟨ps i, trivial⟩
    obtain ⟨β', hββ', hps⟩ := ZFClass.isCumulativeFiltration_vonNeumann.exists_tuple_mem psU β
    obtain ⟨α, hβ'α, hlim, href⟩ :=
      ZFClass.exists_isSuccLimit_gt_reflectsFormulas_vonNeumann Γ' β'
    have hαΓ : α ∈ limitReflectingStages.{u} Γ :=
      ((limitReflectingStages_append Γ _).subset (mem_limitReflectingStages_iff.mpr
        ⟨hlim, href⟩)).1
    let ps' : Fin m' → (ZFSet.vonNeumann α : ZFClass.{u}) :=
      fun i ↦ ⟨ps i, ZFSet.vonNeumann_subset_of_le hβ'α.le (hps i)⟩
    refine ⟨α, hββ'.trans_lt hβ'α, hlim, hαΓ, ps', fun _ ↦ rfl, fun xs ↦ ?_⟩
    have hrefl := (href ⟨m' + n', φ.relabel (Sum.inr : Fin m' → Empty ⊕ Fin m')⟩
      (by simp [Γ'])).reflectsFormula (Fin.append ps' xs)
    let inc := Set.inclusion (ZFClass.isCumulativeFiltration_vonNeumann.coe_subset α)
    have hrel : ∀ {M : Type (u + 1)} [Language.set.Structure M] (a : Fin m' → M) (b : Fin n' → M),
        (φ.relabel (Sum.inr : Fin m' → Empty ⊕ Fin m')).Realize default (Fin.append a b) ↔
          φ.Realize a b := fun a b ↦ by
      rw [BoundedFormula.realize_relabel,
        show (Sum.elim default (Fin.append a b ∘ Fin.castAdd n') ∘
          (Sum.inr : Fin m' → Empty ⊕ Fin m')) = a from funext (Fin.append_left a b),
        show Fin.append a b ∘ Fin.natAdd m' = b from funext (Fin.append_right a b)]
    have happ : inc ∘ Fin.append ps' xs = Fin.append psU (inc ∘ xs) := funext
      (Fin.addCases (fun i ↦ by simp only [Function.comp_apply, Fin.append_left]; rfl)
        fun j ↦ by simp only [Function.comp_apply, Fin.append_right])
    exact (hrel ps' xs).symm.trans (hrefl.trans (by rw [happ]; exact hrel psU (inc ∘ xs)))
  -- Step 3: Elementary reflecting stages for `Language.setTheory`.
  · obtain ⟨α, hβα, hlim, hα⟩ := ZFSet.exists_gt_isSuccLimit_mem_elementaryReflectingStages.{u} β
    exact ⟨α, hβα, hlim, hα, mem_limitReflectingStages_of_mem_elementaryReflectingStages hlim hα,
      fun φ ps xs ↦
        ((ZFSet.elementaryStageSubstructure hα).subtype.map_boundedFormula φ ps xs).symm⟩

/-- **Sharpness of Lévy–Montague reflection**: `V_1 = {∅}` fails to reflect `∃ x, v₀ ∈ x` in
`V`, and `0` and `1` do not belong to `limitReflectingStages`. -/
theorem not_mem_limitReflectingStages_one_exists_mem :
    let φ : Language.set.BoundedFormula Empty 1 := ((&0).bdMem (&1)).ex
    (0 : Ordinal.{u}) ∉ limitReflectingStages.{u} [⟨1, φ⟩] ∧
      (1 : Ordinal.{u}) ∉ limitReflectingStages.{u} [⟨1, φ⟩] ∧
      ¬ ZFClass.ReflectsFormula φ
        (ZFClass.isCumulativeFiltration_vonNeumann.coe_subset (1 : Ordinal.{u})) := by
  intro φ
  refine ⟨fun h0 ↦ (isSuccLimit_of_mem_limitReflectingStages h0).ne_zero rfl, fun h1 ↦ ?_, ?_⟩
  · have hlim1 := isSuccLimit_of_mem_limitReflectingStages h1
    rw [((Order.succ_eq_add_one 0).trans (zero_add 1)).symm] at hlim1
    exact Order.not_isSuccLimit_succ (0 : Ordinal.{u}) hlim1
  · intro href
    let xs : Fin 1 → (ZFSet.vonNeumann (1 : Ordinal.{u}) : ZFClass.{u}) :=
      fun _ ↦ ⟨∅, ZFSet.mem_vonNeumann.mpr (by rw [ZFSet.rank_empty]; exact zero_lt_one)⟩
    have hV1 := (href xs).mpr (by
      simp only [φ, BoundedFormula.realize_ex, Term.realize_bdMem, ZFClass.relMap_memSymb,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨⟨{∅}, trivial⟩, ZFSet.mem_singleton.mpr rfl⟩)
    simp only [φ, BoundedFormula.realize_ex, Term.realize_bdMem, ZFClass.relMap_memSymb,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hV1
    obtain ⟨⟨y, hy⟩, hy_mem⟩ := hV1
    exact (zero_le.trans_lt ((ZFSet.rank_lt_of_mem hy_mem).trans_eq
      (Order.lt_one_iff.mp (ZFSet.mem_vonNeumann.mp hy)))).false

end LevyMontagueReflection

/-! ### Section 3: Mostowski–Shepherdson Collapsing and Transitive Rigidity -/

section MostowskiShepherdson

open PaperLib.SetTheory.InnerModel

/-- **Mostowski–Shepherdson Collapsing & Uniqueness for Transitive Classes**: a locally `Small`
well-founded relation `r` embeds onto `(M, ∈)` iff `r` is extensional and
`M = Set.range (ZFSet.mostowskiCollapse r)`. -/
theorem mostowskiShepherdson_classCollapse_unique {α : Type v} (r : α → α → Prop)
    [WellFounded r] [∀ a : α, Small.{u} {b : α // r b a}] {M : ZFClass.{u}}
    (hM : ZFClass.IsTransitiveClass M) :
    (Nonempty (r ≃r Subrel (· ∈ ·) (· ∈ M)) ↔
      Relation.IsExtensional r ∧ M = Set.range (ZFSet.mostowskiCollapse.{u} r)) ∧
    (∀ e : r ≃r Subrel (· ∈ ·) (· ∈ M), ∀ a : α,
      (e a : ZFSet.{u}) = ZFSet.mostowskiCollapse.{u} r a) :=
  ⟨by have hbr := mostowskiImage_eq_iff_relIso (r := r) hM
      rwa [ZFSet.mostowskiImage_def] at hbr,
   fun e a ↦ (ZFSet.eq_and_class_eq_range_mostowskiCollapse_of_relIso
     (fun _ hx _ hy ↦ hM hx hy) e).2 a⟩

/-- **Mostowski–Shepherdson Collapsing & Uniqueness for Transitive Sets**: a `u`-small
well-founded relation `r` is isomorphic to `(T, ∈)` iff `r` is extensional and
`T = ZFSet.mostowskiCollapseSet r`. -/
theorem mostowskiShepherdson_setCollapse_unique {α : Type v} (r : α → α → Prop)
    [WellFounded r] [Small.{u} α] {T : ZFSet.{u}} (hT : T.IsTransitive) :
    (Nonempty (r ≃r Subrel (· ∈ ·) (· ∈ T)) ↔
      Relation.IsExtensional r ∧ T = ZFSet.mostowskiCollapseSet.{u, v} r) ∧
    (∀ e : r ≃r Subrel (· ∈ ·) (· ∈ T), ∀ a : α,
      (e a : ZFSet.{u}) = ZFSet.mostowskiCollapse.{u, v} r a) :=
  ⟨mostowskiCollapseSet_eq_iff_relIso hT,
   fun e a ↦ (ZFSet.eq_and_set_eq_mostowskiCollapseSet_of_relIso hT e).2 a⟩

/-- **Mostowski–Shepherdson Transitive Rigidity**: any `∈`-isomorphism between transitive models
forces equality and equals the identity map. -/
theorem mostowskiShepherdson_transitiveRigidity :
    (∀ {M₁ M₂ : ZFClass.{u}}, M₁.IsTransitiveClass → M₂.IsTransitiveClass →
      ∀ e : Subrel (· ∈ ·) (· ∈ M₁) ≃r Subrel (· ∈ ·) (· ∈ M₂),
        M₁ = M₂ ∧ ∀ x : M₁, (e x : ZFSet.{u}) = x.1) ∧
    (∀ {M : ZFClass.{u}}, M.IsTransitiveClass →
      ∀ e : Subrel (· ∈ ·) (· ∈ M) ≃r Subrel (· ∈ ·) (· ∈ M), e = RelIso.refl _) ∧
    (∀ {M₁ M₂ : ZFClass.{u}}, M₁.IsTransitiveClass → M₂.IsTransitiveClass →
      Subsingleton (Subrel (· ∈ ·) (· ∈ M₁) ≃r Subrel (· ∈ ·) (· ∈ M₂))) ∧
    (∀ {T₁ T₂ : ZFSet.{u}}, T₁.IsTransitive → T₂.IsTransitive →
      ∀ e : Subrel (· ∈ ·) (· ∈ T₁) ≃r Subrel (· ∈ ·) (· ∈ T₂),
        T₁ = T₂ ∧ ∀ x : T₁, (e x : ZFSet.{u}) = x.1) ∧
    (∀ {T : ZFSet.{u}}, T.IsTransitive →
      ∀ e : Subrel (· ∈ ·) (· ∈ T) ≃r Subrel (· ∈ ·) (· ∈ T), e = RelIso.refl _) :=
  ⟨fun h₁ h₂ e ↦ transitiveClass_eq_and_relIso_apply_eq h₁ h₂ e,
   fun hM e ↦ transitiveClass_relIso_self_eq_refl hM e,
   fun h₁ h₂ ↦ transitiveClass_subsingleton_relIso h₁ h₂,
   fun h₁ h₂ e ↦ h₁.eq_and_relIso_apply_eq h₂ e,
   fun hT e ↦ hT.relIso_self_eq_refl e⟩

/-- `(ZFSet.vonNeumann β : ZFClass.{u})` is an end-extension of
`(ZFSet.vonNeumann α : ZFClass.{u})` if and only if `α ≤ β`. -/
@[simp] theorem isEndExtension_vonNeumann_iff {α β : Ordinal.{u}} :
    ZFClass.IsEndExtension (ZFSet.vonNeumann α : ZFClass.{u})
      (ZFSet.vonNeumann β : ZFClass.{u}) ↔ α ≤ β :=
  ⟨fun h ↦ ZFSet.vonNeumann_subset_vonNeumann_iff.mp (ZFSet.coe_subset_coe.mp h.subset),
   fun h ↦ (ZFClass.isTransitiveClass_coe_iff.mpr (ZFSet.isTransitive_vonNeumann α)).isEndExtension
     (ZFSet.coe_subset_coe.mpr (ZFSet.vonNeumann_subset_of_le h))⟩

/-- **Zermelo Cumulative-Stage End-Extension & Absoluteness Characterization**:
transitivity, supertransitivity, end-extensions, collapse rigidity, rank bounds,
and absoluteness. -/
theorem zermelo_cumulStage_endExtension_characterization (α : Ordinal.{u}) :
    (ZFSet.vonNeumann α).IsTransitive ∧
    ZFClass.IsSupertransitive (ZFSet.vonNeumann α : ZFClass.{u}) ∧
    ZFClass.IsEndExtension (ZFSet.vonNeumann α : ZFClass.{u}) Set.univ ∧
    (∀ β : Ordinal.{u}, ZFClass.IsEndExtension (ZFSet.vonNeumann α : ZFClass.{u})
      (ZFSet.vonNeumann β : ZFClass.{u}) ↔ α ≤ β) ∧
    ZFSet.mostowskiCollapseSet.{u, u + 1}
      (Subrel (· ∈ ·) (· ∈ ZFSet.vonNeumann α)) = ZFSet.vonNeumann α ∧
    (∀ e : Subrel (· ∈ ·) (· ∈ ZFSet.vonNeumann α) ≃r
        Subrel (· ∈ ·) (· ∈ ZFSet.vonNeumann α), e = RelIso.refl _) ∧
    (∀ {T : ZFSet.{u}}, T.IsTransitive → (T ⊆ ZFSet.vonNeumann α ↔ T.rank ≤ α)) ∧
    (∀ {β : Ordinal.{u}} (hαβ : α ≤ β) {γ : Type v} {k : ℕ}
      {φ : Language.set.BoundedFormula γ k},
        (φ.IsDelta0 →
          ZFClass.IsAbsolute φ (ZFSet.coe_subset_coe.mpr (ZFSet.vonNeumann_subset_of_le hαβ))) ∧
        (φ.IsLevySigma 1 →
          ZFClass.IsUpwardAbsolute φ
            (ZFSet.coe_subset_coe.mpr (ZFSet.vonNeumann_subset_of_le hαβ))) ∧
        (φ.IsLevyPi 1 →
          ZFClass.IsDownwardAbsolute φ
            (ZFSet.coe_subset_coe.mpr (ZFSet.vonNeumann_subset_of_le hαβ)))) := by
  have htrans : (ZFSet.vonNeumann α).IsTransitive := ZFSet.isTransitive_vonNeumann α
  have htrans_cls : ZFClass.IsTransitiveClass (ZFSet.vonNeumann α : ZFClass.{u}) :=
    ZFClass.isTransitiveClass_coe_iff.mpr htrans
  refine ⟨htrans, ZFClass.isSupertransitive_vonNeumann α, htrans_cls.isEndExtension_univ,
    fun _ ↦ isEndExtension_vonNeumann_iff, htrans.mostowskiCollapseSet_subrel,
    fun e ↦ htrans.relIso_self_eq_refl e, fun _ ↦ ZFSet.subset_vonNeumann, fun hαβ φ ↦
      ⟨fun h0 ↦ (deltaZeroFormula_transitiveAbsoluteness h0).2.2.2 htrans
          (ZFSet.vonNeumann_subset_of_le hαβ),
       fun hS1 ↦ (sigmaOneFormula_upwardAbsoluteness hS1).2.2.2 htrans
          (ZFSet.vonNeumann_subset_of_le hαβ),
       fun hP1 ↦ (piOneFormula_downwardAbsoluteness hP1).2.2.2 htrans
          (ZFSet.vonNeumann_subset_of_le hαβ)⟩⟩

private lemma singleton_ne_empty_zfset (x : ZFSet.{u}) : ({x} : ZFSet.{u}) ≠ ∅ :=
  fun h ↦ ZFSet.notMem_empty x (h ▸ ZFSet.mem_singleton.mpr rfl)

private lemma singleton_ne_singleton_empty : ({({∅} : ZFSet.{u})} : ZFSet.{u}) ≠ {∅} := fun h ↦
  singleton_ne_empty_zfset ∅
    (ZFSet.mem_singleton.mp ((ZFSet.ext_iff.mp h {∅}).mp (ZFSet.mem_singleton.mpr rfl)))

-- Sharpness of transitivity for Mostowski rigidity: `T₁ = {∅}` and `T₂ = {{∅}}` have isomorphic
-- `(· ∈ ·)` subrelations, yet `T₁ ≠ T₂`.
private theorem exists_nonTransitive_relIso_ne :
    let T₁ : ZFSet.{u} := {∅}
    let T₂ : ZFSet.{u} := {{∅}}
    T₁.IsTransitive ∧ ¬ T₂.IsTransitive ∧
      Nonempty (Subrel (· ∈ ·) (· ∈ T₁) ≃r Subrel (· ∈ ·) (· ∈ T₂)) ∧ T₁ ≠ T₂ :=
  ⟨ZFSet.isTransitive_singleton_empty, ZFSet.not_isTransitive_singleton_singleton_empty,
    ⟨{ toFun := fun _ ↦ ⟨{∅}, ZFSet.mem_singleton.mpr rfl⟩
       invFun := fun _ ↦ ⟨∅, ZFSet.mem_singleton.mpr rfl⟩
       left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext (ZFSet.mem_singleton.mp hx).symm
       right_inv := fun ⟨_, hy⟩ ↦ Subtype.ext (ZFSet.mem_singleton.mp hy).symm
       map_rel_iff' := @fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
         have hx0 := ZFSet.mem_singleton.mp hx; have hy0 := ZFSet.mem_singleton.mp hy
         change ({∅} : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) ↔ x ∈ y
         simp only [hx0, hy0, ZFSet.mem_irrefl] }⟩,
    singleton_ne_singleton_empty.symm⟩

example :
    let T₁ : ZFSet.{u} := {∅}
    let T₂ : ZFSet.{u} := {{∅}}
    T₁.IsTransitive ∧ ¬ T₂.IsTransitive ∧
      Nonempty (Subrel (· ∈ ·) (· ∈ T₁) ≃r Subrel (· ∈ ·) (· ∈ T₂)) ∧ T₁ ≠ T₂ :=
  exists_nonTransitive_relIso_ne

end MostowskiShepherdson

/-! ### Section 4: Dana Scott's Bounded-Rank Equivalence-Class Trick -/

section ScottTrick

/-- The minimal cumulative stage `α₀` containing at least one `r`-equivalent mate of `x`. -/
noncomputable def scottMinStage (r : ZFSet.{u} → ZFSet.{u} → Prop) (x : ZFSet.{u}) : Ordinal.{u} :=
  sInf {α : Ordinal.{u} | ∃ y : ZFSet.{u}, r x y ∧ y ∈ ZFSet.vonNeumann α}

/-- **Scott's Trick Representative**: `scottClass r x = {y ∈ V_{α₀} | r x y}` collects all
minimal-rank sets `r`-equivalent to `x`. -/
noncomputable def scottClass (r : ZFSet.{u} → ZFSet.{u} → Prop) (x : ZFSet.{u}) : ZFSet.{u} :=
  (ZFSet.vonNeumann (scottMinStage r x)).sep (fun y ↦ r x y)

/-- Membership characterization for `scottClass`. -/
@[grind =] theorem mem_scottClass_iff {r : ZFSet.{u} → ZFSet.{u} → Prop} {x y : ZFSet.{u}} :
    y ∈ scottClass r x ↔ y ∈ ZFSet.vonNeumann (scottMinStage r x) ∧ r x y := by
  dsimp only [scottClass]
  exact ZFSet.mem_sep

/-- Every member of `scottClass r x` belongs to `ZFSet.vonNeumann (scottMinStage r x)`. -/
theorem mem_vonNeumann_of_mem_scottClass {r : ZFSet.{u} → ZFSet.{u} → Prop} {x y : ZFSet.{u}}
    (hy : y ∈ scottClass r x) : y ∈ ZFSet.vonNeumann (scottMinStage r x) :=
  (mem_scottClass_iff.mp hy).1

/-- Every member of `scottClass r x` is `r`-related to `x`. -/
theorem rel_of_mem_scottClass {r : ZFSet.{u} → ZFSet.{u} → Prop} {x y : ZFSet.{u}}
    (hy : y ∈ scottClass r x) : r x y :=
  (mem_scottClass_iff.mp hy).2

private lemma scottMinStage_witness {r : ZFSet.{u} → ZFSet.{u} → Prop} {x : ZFSet.{u}}
    (h : ∃ y : ZFSet.{u}, r x y) :
    ∃ y : ZFSet.{u}, r x y ∧ y ∈ ZFSet.vonNeumann (scottMinStage r x) :=
  let ⟨y, hy⟩ := h
  csInf_mem (s := {α : Ordinal.{u} | ∃ z : ZFSet.{u}, r x z ∧ z ∈ ZFSet.vonNeumann α})
    ⟨y.rank + 1, y, hy, ZFSet.mem_vonNeumann.mpr (Order.lt_succ y.rank)⟩

/-- Any `r`-mate `z` of `x` bounds `scottMinStage r x ≤ Order.succ z.rank`. -/
theorem scottMinStage_le_succ_rank {r : ZFSet.{u} → ZFSet.{u} → Prop} {x z : ZFSet.{u}}
    (hz : r x z) : scottMinStage r x ≤ Order.succ z.rank := by
  rw [Order.succ_eq_add_one]
  exact csInf_le (OrderBot.bddBelow _) ⟨z, hz, ZFSet.mem_vonNeumann.mpr (Order.lt_succ z.rank)⟩

/-- When no set is `r`-related to `x`, `scottMinStage r x = 0`. -/
theorem scottMinStage_eq_zero_of_forall_not {r : ZFSet.{u} → ZFSet.{u} → Prop} {x : ZFSet.{u}}
    (hx : ∀ y : ZFSet.{u}, ¬ r x y) : scottMinStage r x = 0 := by
  have hempty : {α : Ordinal.{u} | ∃ y : ZFSet.{u}, r x y ∧ y ∈ ZFSet.vonNeumann α} = ∅ := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun y hy _ ↦ hx y hy
  dsimp only [scottMinStage]
  rw [hempty, Ordinal.sInf_empty]

/-- Congruence of `scottMinStage` under pointwise equivalence of mate predicates. -/
theorem scottMinStage_congr {r₁ r₂ : ZFSet.{u} → ZFSet.{u} → Prop} {x y : ZFSet.{u}}
    (h : ∀ z : ZFSet.{u}, r₁ x z ↔ r₂ y z) : scottMinStage r₁ x = scottMinStage r₂ y := by
  dsimp only [scottMinStage]
  simp only [h]

/-- Congruence of `scottClass` under pointwise equivalence of mate predicates. -/
theorem scottClass_congr {r₁ r₂ : ZFSet.{u} → ZFSet.{u} → Prop} {x y : ZFSet.{u}}
    (h : ∀ z : ZFSet.{u}, r₁ x z ↔ r₂ y z) : scottClass r₁ x = scottClass r₂ y := by
  ext z
  simp only [mem_scottClass_iff, scottMinStage_congr h, h]

/-- Exact minimal-rank characterization: `y ∈ scottClass r x` iff `r x y` and `y.rank ≤ z.rank`
for every `z` with `r x z`. -/
theorem mem_scottClass_iff_minimal_rank {r : ZFSet.{u} → ZFSet.{u} → Prop} {x y : ZFSet.{u}} :
    y ∈ scottClass r x ↔ r x y ∧ ∀ z : ZFSet.{u}, r x z → y.rank ≤ z.rank := by
  rw [mem_scottClass_iff, ZFSet.mem_vonNeumann]
  refine ⟨fun ⟨hy_lt, hxy⟩ ↦ ⟨hxy, fun z hxz ↦
      Order.lt_succ_iff.mp (hy_lt.trans_le (scottMinStage_le_succ_rank hxz))⟩,
    fun ⟨hxy, hmin⟩ ↦ let ⟨y₀, hy₀, hy₀_mem⟩ := scottMinStage_witness ⟨y, hxy⟩
      ⟨(hmin y₀ hy₀).trans_lt (ZFSet.mem_vonNeumann.mp hy₀_mem), hxy⟩⟩

/-- Whenever `y ∈ scottClass r x`, `scottMinStage r x` equals `Order.succ y.rank`. -/
theorem scottMinStage_eq_succ_rank_of_mem {r : ZFSet.{u} → ZFSet.{u} → Prop} {x y : ZFSet.{u}}
    (hy : y ∈ scottClass r x) : scottMinStage r x = Order.succ y.rank := by
  obtain ⟨hy_lt, hxy⟩ := mem_scottClass_iff.mp hy
  exact le_antisymm (scottMinStage_le_succ_rank hxy)
    (Order.succ_le_of_lt (ZFSet.mem_vonNeumann.mp hy_lt))

/-- Whenever `{y | r x y}` is nonempty, `scottMinStage r x` is the successor of the minimal
`r`-mate rank. -/
theorem scottMinStage_eq_succ_rank {r : ZFSet.{u} → ZFSet.{u} → Prop} {x : ZFSet.{u}}
    (hx : ∃ y : ZFSet.{u}, r x y) : scottMinStage r x =
      Order.succ (sInf {γ : Ordinal.{u} | ∃ y : ZFSet.{u}, r x y ∧ y.rank = γ}) := by
  obtain ⟨y₀, hy₀, hy₀_mem⟩ := scottMinStage_witness hx
  have hy₀_class : y₀ ∈ scottClass r x := mem_scottClass_iff.mpr ⟨hy₀_mem, hy₀⟩
  have hrank_eq : sInf {γ : Ordinal.{u} | ∃ y : ZFSet.{u}, r x y ∧ y.rank = γ} = y₀.rank :=
    le_antisymm (csInf_le (OrderBot.bddBelow _) ⟨y₀, hy₀, rfl⟩) (le_csInf ⟨y₀.rank, y₀, hy₀, rfl⟩
      fun _ ⟨z, hxz, hz⟩ ↦ hz ▸ (mem_scottClass_iff_minimal_rank.mp hy₀_class).2 z hxz)
  exact hrank_eq ▸ scottMinStage_eq_succ_rank_of_mem hy₀_class

/-- `scottClass r x` is nonempty if and only if some set is `r`-related to `x`. -/
theorem scottClass_nonempty_iff {r : ZFSet.{u} → ZFSet.{u} → Prop} {x : ZFSet.{u}} :
    (scottClass r x).Nonempty ↔ ∃ y : ZFSet.{u}, r x y :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨y, rel_of_mem_scottClass hy⟩, fun h ↦
    let ⟨y₀, hy₀, hy₀_mem⟩ := scottMinStage_witness h
    ⟨y₀, mem_scottClass_iff.mpr ⟨hy₀_mem, hy₀⟩⟩⟩

/-- `scottClass r x` is empty if and only if no set is `r`-related to `x`. -/
theorem scottClass_eq_empty_iff {r : ZFSet.{u} → ZFSet.{u} → Prop} {x : ZFSet.{u}} :
    scottClass r x = ∅ ↔ ∀ y : ZFSet.{u}, ¬ r x y := by
  rw [ZFSet.eq_empty]
  exact ⟨fun h y hy ↦ let ⟨y₀, hy₀⟩ := scottClass_nonempty_iff.mpr ⟨y, hy⟩; h y₀ hy₀,
    fun h y hy ↦ h y (rel_of_mem_scottClass hy)⟩

/-- Under reflexivity at `x`, `scottClass r x` is nonempty. -/
theorem scottClass_nonempty {r : ZFSet.{u} → ZFSet.{u} → Prop} {x : ZFSet.{u}} (hx : r x x) :
    (scottClass r x).Nonempty :=
  scottClass_nonempty_iff.mpr ⟨x, hx⟩

/-- Every element of `scottClass r x` has minimal rank among sets `r`-related to `x`. -/
theorem scottClass_minimal_rank {r : ZFSet.{u} → ZFSet.{u} → Prop} {x y : ZFSet.{u}}
    (hy : y ∈ scottClass r x) (z : ZFSet.{u}) (hxz : r x z) : y.rank ≤ z.rank :=
  (mem_scottClass_iff_minimal_rank.mp hy).2 z hxz

/-- All members of `scottClass r x` share the exact same von Neumann rank. -/
theorem scottClass_rank_eq_of_mem {r : ZFSet.{u} → ZFSet.{u} → Prop} {x y z : ZFSet.{u}}
    (hy : y ∈ scottClass r x) (hz : z ∈ scottClass r x) : y.rank = z.rank :=
  le_antisymm (scottClass_minimal_rank hy z (rel_of_mem_scottClass hz))
    (scottClass_minimal_rank hz y (rel_of_mem_scottClass hy))

/-- Every `scottClass r x` is a subset of `ZFSet.vonNeumann (scottMinStage r x)`. -/
theorem scottClass_subset_vonNeumann (r : ZFSet.{u} → ZFSet.{u} → Prop) (x : ZFSet.{u}) :
    scottClass r x ⊆ ZFSet.vonNeumann (scottMinStage r x) := fun _ hy ↦
  mem_vonNeumann_of_mem_scottClass hy

/-- Under reflexivity at `x`, `scottClass r x` belongs to `ZFSet.vonNeumann (x.rank + 2)`. -/
theorem scottClass_mem_vonNeumann_add_two {r : ZFSet.{u} → ZFSet.{u} → Prop} {x : ZFSet.{u}}
    (hx : r x x) : scottClass r x ∈ ZFSet.vonNeumann (x.rank + (2 : Ordinal.{u})) := by
  rw [ZFSet.mem_vonNeumann, show (2 : Ordinal.{u}) =
    1 + 1 from one_add_one_eq_two.symm, ← add_assoc]
  exact (ZFSet.rank_le_iff.mpr fun _ hy ↦
    (scottClass_minimal_rank hy x hx).trans_lt (Order.lt_succ x.rank)).trans_lt (Order.lt_succ _)

/-- Equivalence-class soundness: for an equivalence `r`, `scottClass r x = scottClass r y ↔ r x y`.
-/
theorem scottClass_eq_iff {r : ZFSet.{u} → ZFSet.{u} → Prop} (hr : Equivalence r)
    {x y : ZFSet.{u}} : scottClass r x = scottClass r y ↔ r x y := by
  refine ⟨fun heq ↦ ?_, fun hxy ↦ ?_⟩
  · obtain ⟨z, hz⟩ := scottClass_nonempty (hr.refl x)
    exact hr.trans (rel_of_mem_scottClass hz) (hr.symm (rel_of_mem_scottClass (heq ▸ hz)))
  · exact scottClass_congr fun z ↦ ⟨hr.trans (hr.symm hxy), hr.trans hxy⟩

/-- Minimal stage within a class `M : ZFClass.{u}` containing a witness `y ∈ M` with `r x y`. -/
noncomputable def scottMinStageIn (M : ZFClass.{u}) (r : ZFSet.{u} → ZFSet.{u} → Prop)
    (x : ZFSet.{u}) : Ordinal.{u} :=
  sInf {α : Ordinal.{u} | ∃ y ∈ M, r x y ∧ y ∈ ZFSet.vonNeumann α}

/-- Internal Scott representative `(ZFClass.rankSlice M (scottMinStageIn M r x)).sep (r x ·)`. -/
noncomputable def scottClassIn (M : ZFClass.{u}) (r : ZFSet.{u} → ZFSet.{u} → Prop)
    (x : ZFSet.{u}) : ZFSet.{u} :=
  (ZFClass.rankSlice M (scottMinStageIn M r x)).sep (fun y ↦ r x y)

/-- Membership characterization for `scottClassIn`. -/
@[grind =] theorem mem_scottClassIn_iff {M : ZFClass.{u}} {r : ZFSet.{u} → ZFSet.{u} → Prop}
    {x y : ZFSet.{u}} :
    y ∈ scottClassIn M r x ↔ y ∈ ZFSet.vonNeumann (scottMinStageIn M r x) ∧ y ∈ M ∧ r x y := by
  dsimp only [scottClassIn]
  rw [ZFSet.mem_sep, ZFClass.mem_rankSlice_iff]
  tauto

/-- Every member of `scottClassIn M r x` belongs to `ZFSet.vonNeumann (scottMinStageIn M r x)`. -/
theorem mem_vonNeumann_of_mem_scottClassIn {M : ZFClass.{u}} {r : ZFSet.{u} → ZFSet.{u} → Prop}
    {x y : ZFSet.{u}} (hy : y ∈ scottClassIn M r x) :
    y ∈ ZFSet.vonNeumann (scottMinStageIn M r x) :=
  (mem_scottClassIn_iff.mp hy).1

/-- Every member of `scottClassIn M r x` lies in `M`. -/
theorem mem_of_mem_scottClassIn {M : ZFClass.{u}} {r : ZFSet.{u} → ZFSet.{u} → Prop}
    {x y : ZFSet.{u}} (hy : y ∈ scottClassIn M r x) : y ∈ M :=
  (mem_scottClassIn_iff.mp hy).2.1

/-- Every member of `scottClassIn M r x` is `r`-related to `x`. -/
theorem rel_of_mem_scottClassIn {M : ZFClass.{u}} {r : ZFSet.{u} → ZFSet.{u} → Prop}
    {x y : ZFSet.{u}} (hy : y ∈ scottClassIn M r x) : r x y :=
  (mem_scottClassIn_iff.mp hy).2.2

/-- Every member of `scottClassIn M r x` lies in `M`. -/
theorem scottClassIn_subset_class (M : ZFClass.{u}) (r : ZFSet.{u} → ZFSet.{u} → Prop)
    (x : ZFSet.{u}) : (scottClassIn M r x : ZFClass.{u}) ⊆ M :=
  fun _ hy ↦ mem_of_mem_scottClassIn hy

/-- Every `scottClassIn M r x` is a subset of `ZFSet.vonNeumann (scottMinStageIn M r x)`. -/
theorem scottClassIn_subset_vonNeumann (M : ZFClass.{u}) (r : ZFSet.{u} → ZFSet.{u} → Prop)
    (x : ZFSet.{u}) : scottClassIn M r x ⊆ ZFSet.vonNeumann (scottMinStageIn M r x) :=
  fun _ hy ↦ mem_vonNeumann_of_mem_scottClassIn hy

private lemma scottMinStageIn_witness {M : ZFClass.{u}} {r : ZFSet.{u} → ZFSet.{u} → Prop}
    {x : ZFSet.{u}} (h : ∃ y ∈ M, r x y) :
    ∃ y ∈ M, r x y ∧ y ∈ ZFSet.vonNeumann (scottMinStageIn M r x) :=
  let ⟨y, hyM, hy⟩ := h
  csInf_mem (s := {α : Ordinal.{u} | ∃ z ∈ M, r x z ∧ z ∈ ZFSet.vonNeumann α})
    ⟨y.rank + 1, y, hyM, hy, ZFSet.mem_vonNeumann.mpr (Order.lt_succ y.rank)⟩

/-- Any witness `z ∈ M` with `r x z` bounds `scottMinStageIn M r x ≤ Order.succ z.rank`. -/
theorem scottMinStageIn_le_succ_rank {M : ZFClass.{u}} {r : ZFSet.{u} → ZFSet.{u} → Prop}
    {x z : ZFSet.{u}} (hzM : z ∈ M) (hz : r x z) :
    scottMinStageIn M r x ≤ Order.succ z.rank := by
  rw [Order.succ_eq_add_one]
  exact csInf_le (OrderBot.bddBelow _) ⟨z, hzM, hz, ZFSet.mem_vonNeumann.mpr (Order.lt_succ z.rank)⟩

/-- When no element of `M` is `r`-related to `x`, `scottMinStageIn M r x = 0`. -/
theorem scottMinStageIn_eq_zero_of_forall_not {M : ZFClass.{u}} {r : ZFSet.{u} → ZFSet.{u} → Prop}
    {x : ZFSet.{u}} (hx : ∀ y ∈ M, ¬ r x y) : scottMinStageIn M r x = 0 := by
  have hempty :
      {α : Ordinal.{u} | ∃ y ∈ M, r x y ∧ y ∈ ZFSet.vonNeumann α} = ∅ := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun y hyM hy _ ↦ hx y hyM hy
  dsimp only [scottMinStageIn]
  rw [hempty, Ordinal.sInf_empty]

/-- Congruence of `scottMinStageIn` under equivalence of mate predicates on `M`. -/
theorem scottMinStageIn_congr {M : ZFClass.{u}} {r₁ r₂ : ZFSet.{u} → ZFSet.{u} → Prop}
    {x y : ZFSet.{u}} (h : ∀ z ∈ M, r₁ x z ↔ r₂ y z) :
    scottMinStageIn M r₁ x = scottMinStageIn M r₂ y := by
  dsimp only [scottMinStageIn]
  congr 1
  exact Set.ext fun α ↦ exists_congr fun z ↦ and_congr_right fun hzM ↦
    and_congr_left fun _ ↦ h z hzM

/-- Congruence of `scottClassIn` under equivalence of mate predicates on `M`. -/
theorem scottClassIn_congr {M : ZFClass.{u}} {r₁ r₂ : ZFSet.{u} → ZFSet.{u} → Prop}
    {x y : ZFSet.{u}} (h : ∀ z ∈ M, r₁ x z ↔ r₂ y z) :
    scottClassIn M r₁ x = scottClassIn M r₂ y := by
  ext z
  simp only [mem_scottClassIn_iff, scottMinStageIn_congr h]
  exact and_congr_right fun _ ↦ ⟨fun ⟨hzM, hz⟩ ↦ ⟨hzM, (h z hzM).mp hz⟩,
    fun ⟨hzM, hz⟩ ↦ ⟨hzM, (h z hzM).mpr hz⟩⟩

/-- Exact minimal-rank characterization of membership in `scottClassIn M r x`. -/
theorem mem_scottClassIn_iff_minimal_rank {M : ZFClass.{u}} {r : ZFSet.{u} → ZFSet.{u} → Prop}
    {x y : ZFSet.{u}} :
    y ∈ scottClassIn M r x ↔ y ∈ M ∧ r x y ∧ ∀ z ∈ M, r x z → y.rank ≤ z.rank := by
  rw [mem_scottClassIn_iff, ZFSet.mem_vonNeumann]
  refine ⟨fun ⟨hy_lt, hyM, hxy⟩ ↦ ⟨hyM, hxy, fun z hzM hxz ↦
      Order.lt_succ_iff.mp (hy_lt.trans_le (scottMinStageIn_le_succ_rank hzM hxz))⟩,
    fun ⟨hyM, hxy, hmin⟩ ↦ let ⟨y₀, hy₀M, hy₀, hy₀_mem⟩ := scottMinStageIn_witness ⟨y, hyM, hxy⟩
      ⟨(hmin y₀ hy₀M hy₀).trans_lt (ZFSet.mem_vonNeumann.mp hy₀_mem), hyM, hxy⟩⟩

/-- Whenever `y ∈ scottClassIn M r x`, `scottMinStageIn M r x = Order.succ y.rank`. -/
theorem scottMinStageIn_eq_succ_rank_of_mem {M : ZFClass.{u}} {r : ZFSet.{u} → ZFSet.{u} → Prop}
    {x y : ZFSet.{u}} (hy : y ∈ scottClassIn M r x) :
    scottMinStageIn M r x = Order.succ y.rank := by
  obtain ⟨hy_lt, hyM, hxy⟩ := mem_scottClassIn_iff.mp hy
  exact le_antisymm (scottMinStageIn_le_succ_rank hyM hxy)
    (Order.succ_le_of_lt (ZFSet.mem_vonNeumann.mp hy_lt))

/-- Whenever `{y ∈ M | r x y}` is nonempty, `scottMinStageIn M r x` is the successor of the
minimal rank of an `r`-mate of `x` in `M`. -/
theorem scottMinStageIn_eq_succ_rank {M : ZFClass.{u}} {r : ZFSet.{u} → ZFSet.{u} → Prop}
    {x : ZFSet.{u}} (hx : ∃ y ∈ M, r x y) : scottMinStageIn M r x =
      Order.succ (sInf {γ : Ordinal.{u} | ∃ y ∈ M, r x y ∧ y.rank = γ}) := by
  obtain ⟨y₀, hy₀M, hy₀, hy₀_mem⟩ := scottMinStageIn_witness hx
  have hy₀_class : y₀ ∈ scottClassIn M r x := mem_scottClassIn_iff.mpr ⟨hy₀_mem, hy₀M, hy₀⟩
  have hrank_eq : sInf {γ : Ordinal.{u} | ∃ y ∈ M, r x y ∧ y.rank = γ} = y₀.rank :=
    le_antisymm (csInf_le (OrderBot.bddBelow _) ⟨y₀, hy₀M, hy₀, rfl⟩)
      (le_csInf ⟨y₀.rank, y₀, hy₀M, hy₀, rfl⟩ fun _ ⟨z, hzM, hxz, hz⟩ ↦
        hz ▸ (mem_scottClassIn_iff_minimal_rank.mp hy₀_class).2.2 z hzM hxz)
  exact hrank_eq ▸ scottMinStageIn_eq_succ_rank_of_mem hy₀_class

/-- `scottClassIn M r x` is nonempty if and only if some element of `M` is `r`-related to `x`. -/
theorem scottClassIn_nonempty_iff {M : ZFClass.{u}} {r : ZFSet.{u} → ZFSet.{u} → Prop}
    {x : ZFSet.{u}} : (scottClassIn M r x).Nonempty ↔ ∃ y ∈ M, r x y :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨y, mem_of_mem_scottClassIn hy, rel_of_mem_scottClassIn hy⟩, fun h ↦
    let ⟨y₀, hy₀M, hy₀, hy₀_mem⟩ := scottMinStageIn_witness h
    ⟨y₀, mem_scottClassIn_iff.mpr ⟨hy₀_mem, hy₀M, hy₀⟩⟩⟩

/-- `scottClassIn M r x` is empty if and only if no element of `M` is `r`-related to `x`. -/
theorem scottClassIn_eq_empty_iff {M : ZFClass.{u}} {r : ZFSet.{u} → ZFSet.{u} → Prop}
    {x : ZFSet.{u}} : scottClassIn M r x = ∅ ↔ ∀ y ∈ M, ¬ r x y := by
  rw [ZFSet.eq_empty]
  exact ⟨fun h y hyM hy ↦
      let ⟨y₀, hy₀⟩ := scottClassIn_nonempty_iff.mpr ⟨y, hyM, hy⟩; h y₀ hy₀,
    fun h y hy ↦ h y (mem_of_mem_scottClassIn hy) (rel_of_mem_scottClassIn hy)⟩

/-- For `x ∈ M` with `r x x`, `scottClassIn M r x` is nonempty. -/
theorem scottClassIn_nonempty {M : ZFClass.{u}} {r : ZFSet.{u} → ZFSet.{u} → Prop}
    {x : ZFSet.{u}} (hxM : x ∈ M) (hx : r x x) : (scottClassIn M r x).Nonempty :=
  scottClassIn_nonempty_iff.mpr ⟨x, hxM, hx⟩

/-- Every element of `scottClassIn M r x` has minimal rank among `r`-mates of `x` in `M`. -/
theorem scottClassIn_minimal_rank {M : ZFClass.{u}} {r : ZFSet.{u} → ZFSet.{u} → Prop}
    {x y : ZFSet.{u}} (hy : y ∈ scottClassIn M r x) {z : ZFSet.{u}} (hzM : z ∈ M)
    (hxz : r x z) : y.rank ≤ z.rank :=
  (mem_scottClassIn_iff_minimal_rank.mp hy).2.2 z hzM hxz

/-- All members of `scottClassIn M r x` share the exact same von Neumann rank. -/
theorem scottClassIn_rank_eq_of_mem {M : ZFClass.{u}} {r : ZFSet.{u} → ZFSet.{u} → Prop}
    {x y z : ZFSet.{u}} (hy : y ∈ scottClassIn M r x) (hz : z ∈ scottClassIn M r x) :
    y.rank = z.rank :=
  le_antisymm
    (scottClassIn_minimal_rank hy (mem_of_mem_scottClassIn hz) (rel_of_mem_scottClassIn hz))
    (scottClassIn_minimal_rank hz (mem_of_mem_scottClassIn hy) (rel_of_mem_scottClassIn hy))

/-- When `x ∈ M` and `r x x`, `scottClassIn M r x ∈ ZFSet.vonNeumann (x.rank + 2)`. -/
theorem scottClassIn_mem_vonNeumann_add_two {M : ZFClass.{u}} {r : ZFSet.{u} → ZFSet.{u} → Prop}
    {x : ZFSet.{u}} (hxM : x ∈ M) (hx : r x x) :
    scottClassIn M r x ∈ ZFSet.vonNeumann (x.rank + (2 : Ordinal.{u})) := by
  rw [ZFSet.mem_vonNeumann, show (2 : Ordinal.{u}) =
    1 + 1 from one_add_one_eq_two.symm, ← add_assoc]
  exact (ZFSet.rank_le_iff.mpr fun _ hy ↦
    (scottClassIn_minimal_rank hy hxM hx).trans_lt (Order.lt_succ x.rank)).trans_lt
    (Order.lt_succ _)

/-- Within the universal class `Set.univ`, `scottMinStageIn Set.univ r x = scottMinStage r x`. -/
theorem scottMinStageIn_univ (r : ZFSet.{u} → ZFSet.{u} → Prop) (x : ZFSet.{u}) :
    scottMinStageIn Set.univ r x = scottMinStage r x := by
  dsimp only [scottMinStageIn, scottMinStage]
  simp only [Set.mem_univ, true_and]

/-- Within the universal class `Set.univ`, `scottClassIn Set.univ r x = scottClass r x`. -/
theorem scottClassIn_univ (r : ZFSet.{u} → ZFSet.{u} → Prop) (x : ZFSet.{u}) :
    scottClassIn Set.univ r x = scottClass r x := by
  ext y
  simp only [mem_scottClassIn_iff, mem_scottClass_iff, scottMinStageIn_univ, Set.mem_univ, true_and]

/-- Internal equivalence soundness: for equivalence `r` and `x ∈ M`, `scottClassIn` agrees iff
`r x y`. -/
theorem scottClassIn_eq_iff {M : ZFClass.{u}} {r : ZFSet.{u} → ZFSet.{u} → Prop}
    (hr : Equivalence r) {x y : ZFSet.{u}} (hxM : x ∈ M) :
    scottClassIn M r x = scottClassIn M r y ↔ r x y := by
  refine ⟨fun heq ↦ ?_, fun hxy ↦ ?_⟩
  · obtain ⟨z, hz⟩ := scottClassIn_nonempty hxM (hr.refl x)
    exact hr.trans (rel_of_mem_scottClassIn hz)
      (hr.symm (rel_of_mem_scottClassIn (heq ▸ hz)))
  · exact scottClassIn_congr fun z _ ↦ ⟨hr.trans (hr.symm hxy), hr.trans hxy⟩

private lemma rankSlice_scottMinStageIn_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {r : ZFSet.{u} → ZFSet.{u} → Prop} {x : ZFSet.{u}} (hxM : x ∈ M) (hx : r x x) :
    ZFClass.rankSlice M (scottMinStageIn M r x) ∈ M := by
  obtain ⟨y₀, hy₀⟩ := scottClassIn_nonempty hxM hx
  have hsuccM : (scottMinStageIn M r x).toZFSet ∈ M := by
    rw [scottMinStageIn_eq_succ_rank_of_mem hy₀, Order.succ_eq_add_one, Ordinal.toZFSet_add_one]
    exact hM.isRudimentaryClosed.succ_mem (hM.rank_toZFSet_mem (mem_of_mem_scottClassIn hy₀))
  exact hM.rankSlice_mem hsuccM

/-- Choice-free internal existence of `scottClassIn M r x ∈ M` for `(M, ∈)`-definable relations. -/
theorem scottClassIn_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {r : ZFSet.{u} → ZFSet.{u} → Prop} {x : ZFSet.{u}} (hxM : x ∈ M) (hx : r x x)
    (hdef : ∃ φ : Language.set.Formula (M ⊕ Fin 1),
      ∀ z : M, r x z.1 ↔ φ.Realize (Sum.elim id ![z])) : scottClassIn M r x ∈ M := by
  obtain ⟨φ, hφ⟩ := hdef
  rw [show scottClassIn M r x = (ZFClass.rankSlice M (scottMinStageIn M r x)).sep
      (fun z ↦ ∃ hz : z ∈ M, φ.Realize (Sum.elim id ![⟨z, hz⟩])) from by
    ext z
    rw [mem_scottClassIn_iff, ZFSet.mem_sep, ZFClass.mem_rankSlice_iff]
    exact ⟨fun ⟨hV, hM, h⟩ ↦ ⟨⟨hV, hM⟩, hM, (hφ ⟨z, hM⟩).mp h⟩,
      fun ⟨⟨hV, hM⟩, _, h⟩ ↦ ⟨hV, hM, (hφ ⟨z, hM⟩).mpr h⟩⟩]
  exact hM.satisfiesComprehension.sep_mem (rankSlice_scottMinStageIn_mem hM hxM hx) φ

/-- Choice-free internal membership of `scottClassIn M r x` for binary `Language.set` formulas. -/
theorem scottClassIn_mem_of_formula2 {M : ZFClass.{u}} (hM : M.IsZFModel)
    {r : ZFSet.{u} → ZFSet.{u} → Prop} {x : ZFSet.{u}} (hxM : x ∈ M) (hx : r x x)
    (hdef : ∃ ψ : Language.set.Formula (Fin 2), ∀ a b : M, r a.1 b.1 ↔ ψ.Realize ![a, b]) :
    scottClassIn M r x ∈ M := by
  obtain ⟨ψ, hψ⟩ := hdef
  refine scottClassIn_mem hM hxM hx ⟨ψ.relabel ![Sum.inl ⟨x, hxM⟩, Sum.inr 0], fun z ↦ ?_⟩
  rw [hψ ⟨x, hxM⟩ z, Formula.realize_relabel]
  exact iff_of_eq (congrArg ψ.Realize (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)))

/-- In any supertransitive `ZF`-model class `M`, `scottClassIn M r x ∈ M` holds unconditionally. -/
theorem scottClassIn_mem_of_isSupertransitive {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hsup : M.IsSupertransitive) {r : ZFSet.{u} → ZFSet.{u} → Prop} {x : ZFSet.{u}}
    (hxM : x ∈ M) (hx : r x x) : scottClassIn M r x ∈ M :=
  hsup.mem_of_subset (rankSlice_scottMinStageIn_mem hM hxM hx) (by
    dsimp only [scottClassIn]
    exact ZFSet.sep_subset)

/-- **Dana Scott's Bounded-Rank Equivalence-Class Trick**: nonempty minimal-rank set
representatives in `V` and Choice-free internal representatives in any `ZFClass.IsZFModel`. -/
theorem scottTrick_boundedRank_equivRepresentative {r : ZFSet.{u} → ZFSet.{u} → Prop}
    (hr : Equivalence r) :
    (∀ x : ZFSet.{u}, (scottClass r x).Nonempty) ∧
    (∀ x y : ZFSet.{u}, scottClass r x = scottClass r y ↔ r x y) ∧
    (∀ x : ZFSet.{u}, ∀ y ∈ scottClass r x, ∀ z : ZFSet.{u}, r x z → y.rank ≤ z.rank) ∧
    (∀ x : ZFSet.{u}, scottClass r x ⊆ ZFSet.vonNeumann (scottMinStage r x) ∧
      scottClass r x ∈ ZFSet.vonNeumann (x.rank + (2 : Ordinal.{u}))) ∧
    (∀ {M : ZFClass.{u}}, M.IsZFModel →
      (∀ x ∈ M, (scottClassIn M r x).Nonempty) ∧
      (∀ x ∈ M, ∀ y ∈ M, scottClassIn M r x = scottClassIn M r y ↔ r x y) ∧
      (∀ x ∈ M, (∃ φ : Language.set.Formula (M ⊕ Fin 1),
        ∀ z : M, r x z.1 ↔ φ.Realize (Sum.elim id ![z])) → scottClassIn M r x ∈ M)) :=
  ⟨fun x ↦ scottClass_nonempty (hr.refl x), fun _ _ ↦ scottClass_eq_iff hr,
   fun _ _ hy _ hxz ↦ scottClass_minimal_rank hy _ hxz,
   fun x ↦ ⟨scottClass_subset_vonNeumann r x, scottClass_mem_vonNeumann_add_two (hr.refl x)⟩,
   fun hM ↦ ⟨fun _ hxM ↦ scottClassIn_nonempty hxM (hr.refl _),
     fun _ hxM _ _ ↦ scottClassIn_eq_iff hr hxM,
     fun _ hxM hdef ↦ scottClassIn_mem hM hxM (hr.refl _) hdef⟩⟩

private lemma rank_eq_zero_iff_eq_empty {z : ZFSet.{u}} : z.rank = 0 ↔ z = ∅ :=
  ⟨fun hz ↦ (ZFSet.eq_empty z).mpr fun _ hw ↦
      (zero_le.trans_lt ((ZFSet.rank_lt_of_mem hw).trans_eq hz)).false, (· ▸ ZFSet.rank_empty)⟩

private lemma nonempty_rank_le_one_iff {z : ZFSet.{u}} :
    z.Nonempty ∧ z.rank ≤ 1 ↔ z = ({∅} : ZFSet.{u}) := by
  refine ⟨fun ⟨⟨u, hu⟩, hle⟩ ↦ ZFSet.ext fun w ↦ ?_, fun h ↦ h ▸ ⟨ZFSet.singleton_nonempty ∅,
    by simp⟩⟩
  rw [ZFSet.mem_singleton]
  have hlt : ∀ {v : ZFSet.{u}}, v ∈ z → v = ∅ := fun hv ↦
    rank_eq_zero_iff_eq_empty.mp (Order.lt_one_iff.mp ((ZFSet.rank_lt_of_mem hv).trans_le hle))
  exact ⟨hlt, fun h ↦ h ▸ (hlt hu) ▸ hu⟩

private lemma scottClass_eq_singleton_empty {r : ZFSet.{u} → ZFSet.{u} → Prop} {x : ZFSet.{u}}
    (h0 : r x ∅) : scottClass r x = ({∅} : ZFSet.{u}) := by
  ext z; simp only [mem_scottClass_iff_minimal_rank, ZFSet.mem_singleton]
  exact ⟨fun ⟨_, hmin⟩ ↦ rank_eq_zero_iff_eq_empty.mp (le_antisymm (by simpa using hmin ∅ h0)
    zero_le), fun h ↦ h ▸ ⟨h0, fun _ _ ↦ by rw [ZFSet.rank_empty]; exact zero_le⟩⟩

private lemma scottClass_eq_singleton_singleton_empty {r : ZFSet.{u} → ZFSet.{u} → Prop}
    {x : ZFSet.{u}} (h1 : r x {∅}) (hne : ∀ z, r x z → z.Nonempty) :
    scottClass r x = ({({∅} : ZFSet.{u})} : ZFSet.{u}) := by
  ext z; simp only [mem_scottClass_iff_minimal_rank, ZFSet.mem_singleton]
  refine ⟨fun ⟨hxz, hmin⟩ ↦ nonempty_rank_le_one_iff.mp ⟨hne z hxz, by simpa using hmin {∅} h1⟩,
    fun h ↦ h ▸ ⟨h1, fun w hxw ↦ ?_⟩⟩
  obtain ⟨_, hu⟩ := hne w hxw
  simpa using Order.succ_le_of_lt (zero_le.trans_lt (ZFSet.rank_lt_of_mem hu))

/-- Rank equality `fun x y ↦ x.rank = y.rank` is an equivalence relation on `ZFSet.{u}`. -/
theorem equivalence_rankEq : Equivalence (fun x y : ZFSet.{u} ↦ x.rank = y.rank) :=
  ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Set equipollence `fun x y ↦ Nonempty (↥x ≃ ↥y)` is an equivalence relation on `ZFSet.{u}`. -/
theorem equivalence_equipollent : Equivalence (fun x y : ZFSet.{u} ↦ Nonempty (↥x ≃ ↥y)) :=
  ⟨fun _ ↦ ⟨Equiv.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

-- Non-vacuity witness for rank equivalence: Scott's trick collapses equi-rank to `{∅}`, `{{∅}}`.
private theorem scottClass_rankEq_example :
    let r : ZFSet.{u} → ZFSet.{u} → Prop := fun x y ↦ x.rank = y.rank
    scottClass r ∅ = ({∅} : ZFSet.{u}) ∧
      scottClass r ({∅} : ZFSet.{u}) = ({({∅} : ZFSet.{u})} : ZFSet.{u}) ∧
      scottClass r ({({∅} : ZFSet.{u})} : ZFSet.{u}) =
        scottClass r ({∅, ({∅} : ZFSet.{u})} : ZFSet.{u}) ∧
      scottClass r ∅ ≠ scottClass r ({∅} : ZFSet.{u}) := by
  intro r
  have h0 : scottClass r ∅ = ({∅} : ZFSet.{u}) := scottClass_eq_singleton_empty rfl
  have h1 : scottClass r ({∅} : ZFSet.{u}) = ({({∅} : ZFSet.{u})} : ZFSet.{u}) :=
    scottClass_eq_singleton_singleton_empty rfl fun z hz ↦ by
      by_contra hempty
      have hz0 : z = ∅ := (ZFSet.eq_empty z).mpr fun w hw ↦ hempty ⟨w, hw⟩
      have hz1 : (1 : Ordinal.{u}) = 0 := by
        simpa [r, hz0, Order.succ_eq_add_one] using hz.symm
      exact one_ne_zero hz1
  exact ⟨h0, h1, (scottClass_eq_iff equivalence_rankEq).mpr (by simp), fun heq ↦
    singleton_ne_singleton_empty.symm (h0.symm.trans (heq.trans h1))⟩

example :
    let r : ZFSet.{u} → ZFSet.{u} → Prop := fun x y ↦ x.rank = y.rank
    scottClass r ∅ = ({∅} : ZFSet.{u}) ∧
      scottClass r ({∅} : ZFSet.{u}) = ({({∅} : ZFSet.{u})} : ZFSet.{u}) ∧
      scottClass r ({({∅} : ZFSet.{u})} : ZFSet.{u}) =
        scottClass r ({∅, ({∅} : ZFSet.{u})} : ZFSet.{u}) ∧
      scottClass r ∅ ≠ scottClass r ({∅} : ZFSet.{u}) :=
  scottClass_rankEq_example

-- Non-vacuity witness for Choice-free Scott cardinals: equipollence classes without Choice.
private theorem scottClass_equipollent_example :
    let eqv : ZFSet.{u} → ZFSet.{u} → Prop := fun x y ↦ Nonempty (↥x ≃ ↥y)
    scottClass eqv ∅ = ({∅} : ZFSet.{u}) ∧
      scottClass eqv ({∅} : ZFSet.{u}) = ({({∅} : ZFSet.{u})} : ZFSet.{u}) ∧
      scottClass eqv ({({∅} : ZFSet.{u})} : ZFSet.{u}) = ({({∅} : ZFSet.{u})} : ZFSet.{u}) ∧
      scottClass eqv ∅ ≠ scottClass eqv ({∅} : ZFSet.{u}) := by
  intro eqv
  have h0 : scottClass eqv ∅ = ({∅} : ZFSet.{u}) := scottClass_eq_singleton_empty ⟨Equiv.refl _⟩
  have h1 : scottClass eqv ({∅} : ZFSet.{u}) = ({({∅} : ZFSet.{u})} : ZFSet.{u}) :=
    scottClass_eq_singleton_singleton_empty ⟨Equiv.refl _⟩ fun _ ⟨e⟩ ↦
      ⟨(e ⟨∅, ZFSet.mem_singleton.mpr rfl⟩).1, (e ⟨∅, ZFSet.mem_singleton.mpr rfl⟩).2⟩
  have h2 : scottClass eqv ({({∅} : ZFSet.{u})} : ZFSet.{u}) =
      scottClass eqv ({∅} : ZFSet.{u}) := (scottClass_eq_iff equivalence_equipollent).mpr
    ⟨⟨fun _ ↦ ⟨∅, ZFSet.mem_singleton.mpr rfl⟩, fun _ ↦ ⟨{∅}, ZFSet.mem_singleton.mpr rfl⟩,
      fun ⟨_, ha⟩ ↦ Subtype.ext (ZFSet.mem_singleton.mp ha).symm,
      fun ⟨_, hb⟩ ↦ Subtype.ext (ZFSet.mem_singleton.mp hb).symm⟩⟩
  exact ⟨h0, h1, h2.trans h1, fun heq ↦
    singleton_ne_singleton_empty.symm (h0.symm.trans (heq.trans h1))⟩

example :
    let eqv : ZFSet.{u} → ZFSet.{u} → Prop := fun x y ↦ Nonempty (↥x ≃ ↥y)
    scottClass eqv ∅ = ({∅} : ZFSet.{u}) ∧
      scottClass eqv ({∅} : ZFSet.{u}) = ({({∅} : ZFSet.{u})} : ZFSet.{u}) ∧
      scottClass eqv ({({∅} : ZFSet.{u})} : ZFSet.{u}) = ({({∅} : ZFSet.{u})} : ZFSet.{u}) ∧
      scottClass eqv ∅ ≠ scottClass eqv ({∅} : ZFSet.{u}) :=
  scottClass_equipollent_example

/-- **Sharpness counterexample**: `scottClass_eq_iff` fails in both directions for preorders. -/
theorem exists_not_equivalence_scottClass_eq_iff_fails :
    (∃ (r : ZFSet.{u} → ZFSet.{u} → Prop) (x y : ZFSet.{u}),
      (∀ z, r z z) ∧ (∀ a b c, r a b → r b c → r a c) ∧
      scottClass r x = scottClass r y ∧ ¬ r x y) ∧
    (∃ (r : ZFSet.{u} → ZFSet.{u} → Prop) (x y : ZFSet.{u}),
      (∀ z, r z z) ∧ (∀ a b c, r a b → r b c → r a c) ∧
      r x y ∧ scottClass r x ≠ scottClass r y) := by
  refine ⟨⟨fun a b ↦ a = b ∨ b = ∅, {∅}, {{∅}}, fun _ ↦ Or.inl rfl,
      fun _ _ _ hab hbc ↦ hbc.elim (fun h ↦ h ▸ hab) Or.inr, ?_, ?_⟩,
    ⟨fun a b ↦ a = b ∨ (a = ∅ ∧ b = {∅}), ∅, {∅}, fun _ ↦ Or.inl rfl, fun _ _ _ hab hbc ↦ ?_,
      Or.inr ⟨rfl, rfl⟩, ?_⟩⟩
  · rw [scottClass_eq_singleton_empty (Or.inr rfl), scottClass_eq_singleton_empty (Or.inr rfl)]
  · exact (·.elim singleton_ne_singleton_empty.symm (singleton_ne_empty_zfset {∅}))
  · rcases hab with rfl | ⟨rfl, rfl⟩ <;> rcases hbc with rfl | ⟨h1, h2⟩ <;>
      first | exact Or.inl rfl | exact Or.inr ⟨h1, h2⟩ | exact Or.inr ⟨rfl, rfl⟩ |
        exact absurd h1 (singleton_ne_empty_zfset ∅)
  · intro heq
    have h0 : (∅ : ZFSet.{u}) ∈ scottClass (fun a b ↦ a = b ∨ (a = ∅ ∧ b = {∅})) {∅} := by
      rw [← heq, scottClass_eq_singleton_empty (Or.inl rfl)]; exact ZFSet.mem_singleton.mpr rfl
    rcases (mem_scottClass_iff_minimal_rank.mp h0).1 with h | ⟨h, _⟩ <;>
      exact singleton_ne_empty_zfset ∅ h

end ScottTrick

end PaperLib.SetTheory.ZFC

end
