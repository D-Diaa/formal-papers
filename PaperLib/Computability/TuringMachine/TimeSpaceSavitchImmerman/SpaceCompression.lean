module

public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.MultiTapeMachine

import PaperLib.Computability.Complexity.SpaceComplexity
import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.TapeNormalization
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sequential Composition and Linear Space Compression of Multi-Tape Machines

Formalization under standard Lean axioms of the single-tape `SpaceTM` embedding bridges,
sequential composition (`MultiTapeTM.seqCompose`) preserving determinism across runs, and linear
space compression (`exists_spaceTM_compress`) reducing space `c * S + d` to exact `SpaceTM` space
`S`.

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.MultiTapeTM.seqCompose`: sequential composition of
  a `k₁`-tape machine and a `(k₁ + k₂)`-tape machine.
- `PaperLib.Computability.SchaeferHolantKernel.seqLiftCfg₁`,
  `PaperLib.Computability.SchaeferHolantKernel.seqLiftCfg₂`: lifted configurations for sequential
  composition.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.isDeterministic_spaceTMToMultiTapeTM`,
  `PaperLib.Computability.SchaeferHolantKernel.rejectsInSpace_spaceTMToMultiTapeTM_iff`:
  determinism and rejection bridges for `spaceTMToMultiTapeTM`.
- `PaperLib.Computability.SchaeferHolantKernel.MultiTapeTM.seqCompose_isDeterministic`,
  `PaperLib.Computability.SchaeferHolantKernel.seqCompose_run`,
  `PaperLib.Computability.SchaeferHolantKernel.seqCompose_run_step`: correctness of sequential
  composition.
- `PaperLib.Computability.SchaeferHolantKernel.exists_spaceTM_compress`: linear space
  compression into exact `SpaceTM` space `S`.

## References

- R. E. Stearns, J. Hartmanis, and P. M. Lewis, *Hierarchies of memory limited computations*,
  IEEE Conf. Record Switching Circuit Theory and Logical Design (1965), 179–190,
  doi:10.1109/FOCS.1965.11.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Ch. 4, ISBN 978-0-521-42426-4.
-/

public section

open Computability Digraph

namespace PaperLib.Computability.SchaeferHolantKernel

universe u v

/-! ### Section 1: `SpaceTM` Bridges, Sequential Composition, and Linear Space Compression -/

/-- Embedding a deterministic `SpaceTM` into `MultiTapeTM 1` preserves determinism. -/
theorem isDeterministic_spaceTMToMultiTapeTM {αΓ : Type} {M : SpaceTM αΓ}
    (hdet : M.IsDeterministic) : (spaceTMToMultiTapeTM M).IsDeterministic := by
  intro q a w q₁ w₁ dIn₁ dW₁ q₂ w₂ dIn₂ dW₂ h₁ h₂
  rcases (SpaceTM.isDeterministic_iff.mp hdet) q a (w 0) q₁ (w₁ 0) dIn₁ (dW₁ 0)
      q₂ (w₂ 0) dIn₂ (dW₂ 0) h₁ h₂ with ⟨hq, hw, hdin, hdw⟩
  refine ⟨hq, funext fun i ↦ ?_, hdin, funext fun i ↦ ?_⟩ <;>
    obtain rfl := Fin.eq_zero i <;> assumption

/-- Rejection in space `S` transfers identically along `spaceTMToMultiTapeTM`. -/
theorem rejectsInSpace_spaceTMToMultiTapeTM_iff {αΓ : Type} (M : SpaceTM αΓ) (S : ℕ)
    (input : List αΓ) :
    (spaceTMToMultiTapeTM M).RejectsInSpace S input ↔ M.RejectsInSpace S input := by
  let e := spaceTMConfigRelIso M input S
  have hinit : e (M.initSpaceCfg input S) = (spaceTMToMultiTapeTM M).initSpaceCfg input S := by
    apply MultiTapeTM.SpaceCfg.ext; apply MultiTapeTM.Cfg.ext
    · rw [spaceTMConfigRelIso_apply_cfg, SpaceTM.initSpaceCfg_cfg, MultiTapeTM.initSpaceCfg_cfg]
      dsimp only
      rw [SpaceTM.initCfg_q, MultiTapeTM.initCfg_q, spaceTMToMultiTapeTM_q₀]
    · rw [spaceTMConfigRelIso_apply_cfg, SpaceTM.initSpaceCfg_cfg, MultiTapeTM.initSpaceCfg_cfg]
      dsimp only
      rw [SpaceTM.initCfg_inPos, MultiTapeTM.initCfg_inPos]
    · funext i j
      rw [spaceTMConfigRelIso_apply_cfg, SpaceTM.initSpaceCfg_cfg, MultiTapeTM.initSpaceCfg_cfg]
      dsimp only
      rw [SpaceTM.initCfg_work, MultiTapeTM.initCfg_work]
    · funext i
      rw [spaceTMConfigRelIso_apply_cfg, SpaceTM.initSpaceCfg_cfg, MultiTapeTM.initSpaceCfg_cfg]
      dsimp only
      rw [SpaceTM.initCfg_workPos, MultiTapeTM.initCfg_workPos]
  have rtg_map : ∀ {α β : Type} {R : α → α → Prop} {T : β → β → Prop}
      (f : α → β) (hf : ∀ x y, R x y → T (f x) (f y)) {x y : α},
      Relation.ReflTransGen R x y → Relation.ReflTransGen T (f x) (f y) := by
    intro α β R T f hf x y h
    induction h with
    | refl => exact .refl
    | tail _ ha ih => exact ih.tail (hf _ _ ha)
  constructor
  · rintro ⟨c, hr, hrej⟩
    rcases MultiTapeTM.lift_spaceCfg (spaceTMToMultiTapeTM M) input S hr
        ((spaceTMToMultiTapeTM M).usesSpaceAtMost_initCfg S input) with ⟨hc, hrc⟩
    have hr' := rtg_map e.symm (fun _ _ h ↦ (e.symm.map_rel_iff).mpr h) hrc
    change Relation.ReflTransGen (M.configDigraph input S).Adj
      (e.symm ((spaceTMToMultiTapeTM M).initSpaceCfg input S)) (e.symm ⟨c, hc⟩) at hr'
    rw [← hinit, e.symm_apply_apply] at hr'
    rw [SpaceTM.rejectsInSpace_iff]
    have hr'' := rtg_map SpaceTM.SpaceCfg.cfg
      (fun _ _ h ↦ (SpaceTM.configDigraph_adj M input S _ _).mp h) hr'
    rw [SpaceTM.initSpaceCfg_cfg] at hr''
    refine ⟨(e.symm ⟨c, hc⟩).cfg, hr'', ?_⟩
    rw [spaceTMToMultiTapeTM_reject] at hrej
    rw [spaceTMConfigRelIso_symm_apply_cfg]
    exact hrej
  · rw [SpaceTM.rejectsInSpace_iff]
    rintro ⟨c, hr, hrej⟩
    have hlift : ∀ {x y : M.Cfg input},
        Relation.ReflTransGen (M.StepWithinSpace input S) x y →
        ∀ (hx : M.UsesSpaceAtMost S x) (hy : M.UsesSpaceAtMost S y),
          Relation.ReflTransGen (M.configDigraph input S).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hxy; induction hxy with
      | refl => intro hx hy; exact .refl
      | @tail b d _ hbd ih =>
        intro hx hd
        exact (ih hx (SpaceTM.stepWithinSpace_iff.mp hbd).1).tail
          ((SpaceTM.configDigraph_adj M input S _ _).mpr hbd)
    have hc : M.UsesSpaceAtMost S c := by
      cases hr with
      | refl => exact M.usesSpaceAtMost_initCfg S input
      | tail _ hs => exact (SpaceTM.stepWithinSpace_iff.mp hs).2.1
    have hrc := hlift hr (M.usesSpaceAtMost_initCfg S input) hc
    rw [← SpaceTM.initSpaceCfg_def] at hrc
    have hr' := hinit ▸ rtg_map e (fun _ _ h ↦ (e.map_rel_iff).mpr h) hrc
    have hr'' := rtg_map MultiTapeTM.SpaceCfg.cfg
      (fun _ _ h ↦ (MultiTapeTM.configDigraph_adj (spaceTMToMultiTapeTM M) input S _ _).mp h) hr'
    rw [MultiTapeTM.initSpaceCfg_cfg] at hr''
    refine ⟨(e ⟨c, hc⟩).cfg, hr'', ?_⟩
    rw [spaceTMToMultiTapeTM_reject, spaceTMConfigRelIso_apply_cfg]
    exact hrej

/-- Sequentially compose a `k₁`-tape machine `M₁` (running on tapes `0..k₁-1` via `Sum.inl`)
with a `(k₁ + k₂)`-tape machine `M₂` over `Γ₁ ⊕ Γ₂`: when `M₁` reaches `M₁.accept`, control
transfers silently to `M₂.q₀` preserving all tapes and head positions. -/
@[expose] def MultiTapeTM.seqCompose {k₁ k₂ : ℕ} {Γ₁ : Type u} {Γ₂ : Type v}
    (M₁ : MultiTapeTM k₁ Bool Γ₁) (M₂ : MultiTapeTM (k₁ + k₂) Bool (Γ₁ ⊕ Γ₂)) :
    MultiTapeTM (k₁ + k₂) Bool (Γ₁ ⊕ Γ₂) :=
  MultiTapeTM.mk (M₁.Q ⊕ M₂.Q)
    (@instFintypeSum _ _ M₁.qFin M₂.qFin)
    (@instDecidableEqSum _ _ M₁.qDec M₂.qDec)
    (Sum.inl M₁.q₀)
    (Sum.inr '' M₂.accept) ((Sum.inl '' M₁.reject) ∪ (Sum.inr '' M₂.reject))
    (by
      rw [Set.disjoint_union_right]
      refine ⟨Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
      · rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
      · rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', heq⟩
        obtain rfl := Sum.inr.inj heq
        exact Set.disjoint_left.mp M₂.disjoint_accept_reject hq hq')
    fun q a w ↦ {t |
      let (q', w', dIn, dW) := t
      match q with
      | .inl q₁ =>
        @ite Prop (q₁ ∈ M₁.accept) (Classical.propDecidable _)
          (q' = .inr M₂.q₀ ∧ w' = w ∧ dIn = .stay ∧ dW = fun _ ↦ .stay)
          (q₁ ∉ M₁.reject ∧
            ∃ (q₁' : M₁.Q) (w₁' : Fin k₁ → Option Γ₁) (dW₁ : Fin k₁ → HeadMove),
              M₁.trans q₁ a
                (fun i ↦ (w ⟨i.1, by omega⟩).bind (Sum.elim some (fun _ ↦ none)))
                q₁' w₁' dIn dW₁ ∧
              q' = .inl q₁' ∧
              (∀ i : Fin k₁, w' ⟨i.1, by omega⟩ = (w₁' i).map Sum.inl ∧
                dW ⟨i.1, by omega⟩ = dW₁ i) ∧
              (∀ j : Fin (k₁ + k₂), k₁ ≤ j.1 → w' j = w j ∧ dW j = .stay))
      | .inr q₂ =>
        ∃ q₂' : M₂.Q, M₂.trans q₂ a w q₂' w' dIn dW ∧ q' = .inr q₂'}

@[simp] lemma MultiTapeTM.seqCompose_q₀ {k₁ k₂ : ℕ} {Γ₁ : Type u} {Γ₂ : Type v}
    (M₁ : MultiTapeTM k₁ Bool Γ₁) (M₂ : MultiTapeTM (k₁ + k₂) Bool (Γ₁ ⊕ Γ₂)) :
    (M₁.seqCompose M₂).q₀ = Sum.inl M₁.q₀ := rfl

@[simp] lemma MultiTapeTM.seqCompose_accept {k₁ k₂ : ℕ} {Γ₁ : Type u} {Γ₂ : Type v}
    (M₁ : MultiTapeTM k₁ Bool Γ₁) (M₂ : MultiTapeTM (k₁ + k₂) Bool (Γ₁ ⊕ Γ₂)) :
    (M₁.seqCompose M₂).accept = Sum.inr '' M₂.accept := rfl

@[simp] lemma MultiTapeTM.seqCompose_reject {k₁ k₂ : ℕ} {Γ₁ : Type u} {Γ₂ : Type v}
    (M₁ : MultiTapeTM k₁ Bool Γ₁) (M₂ : MultiTapeTM (k₁ + k₂) Bool (Γ₁ ⊕ Γ₂)) :
    (M₁.seqCompose M₂).reject = (Sum.inl '' M₁.reject) ∪ (Sum.inr '' M₂.reject) := rfl

lemma MultiTapeTM.seqCompose_trans_inl {k₁ k₂ : ℕ} {Γ₁ : Type u} {Γ₂ : Type v}
    (M₁ : MultiTapeTM k₁ Bool Γ₁) (M₂ : MultiTapeTM (k₁ + k₂) Bool (Γ₁ ⊕ Γ₂))
    (q₁ : M₁.Q) (a : Option Bool) (w : Fin (k₁ + k₂) → Option (Γ₁ ⊕ Γ₂))
    (q' : (M₁.seqCompose M₂).Q) (w' : Fin (k₁ + k₂) → Option (Γ₁ ⊕ Γ₂))
    (dIn : HeadMove) (dW : Fin (k₁ + k₂) → HeadMove) :
    (M₁.seqCompose M₂).trans (Sum.inl q₁) a w q' w' dIn dW ↔
      @ite Prop (q₁ ∈ M₁.accept) (Classical.propDecidable _)
        (q' = .inr M₂.q₀ ∧ w' = w ∧ dIn = .stay ∧ dW = fun _ ↦ .stay)
        (q₁ ∉ M₁.reject ∧
          ∃ (q₁' : M₁.Q) (w₁' : Fin k₁ → Option Γ₁) (dW₁ : Fin k₁ → HeadMove),
            M₁.trans q₁ a
              (fun i ↦ (w ⟨i.1, by omega⟩).bind (Sum.elim some (fun _ ↦ none)))
              q₁' w₁' dIn dW₁ ∧
            q' = .inl q₁' ∧
            (∀ i : Fin k₁, w' ⟨i.1, by omega⟩ = (w₁' i).map Sum.inl ∧
              dW ⟨i.1, by omega⟩ = dW₁ i) ∧
            (∀ j : Fin (k₁ + k₂), k₁ ≤ j.1 → w' j = w j ∧ dW j = .stay)) := Iff.rfl

lemma MultiTapeTM.seqCompose_trans_inr {k₁ k₂ : ℕ} {Γ₁ : Type u} {Γ₂ : Type v}
    (M₁ : MultiTapeTM k₁ Bool Γ₁) (M₂ : MultiTapeTM (k₁ + k₂) Bool (Γ₁ ⊕ Γ₂))
    (q₂ : M₂.Q) (a : Option Bool) (w : Fin (k₁ + k₂) → Option (Γ₁ ⊕ Γ₂))
    (q' : (M₁.seqCompose M₂).Q) (w' : Fin (k₁ + k₂) → Option (Γ₁ ⊕ Γ₂))
    (dIn : HeadMove) (dW : Fin (k₁ + k₂) → HeadMove) :
    (M₁.seqCompose M₂).trans (Sum.inr q₂) a w q' w' dIn dW ↔
      ∃ q₂' : M₂.Q, M₂.trans q₂ a w q₂' w' dIn dW ∧ q' = .inr q₂' := Iff.rfl

/-- `MultiTapeTM.seqCompose` preserves determinism. -/
theorem MultiTapeTM.seqCompose_isDeterministic {k₁ k₂ : ℕ} {Γ₁ : Type u} {Γ₂ : Type v}
    {M₁ : MultiTapeTM k₁ Bool Γ₁} {M₂ : MultiTapeTM (k₁ + k₂) Bool (Γ₁ ⊕ Γ₂)}
    (h₁ : M₁.IsDeterministic) (h₂ : M₂.IsDeterministic) :
    (MultiTapeTM.seqCompose M₁ M₂).IsDeterministic := by
  intro q a w q'₁ w'₁ dIn₁ dW₁ q'₂ w'₂ dIn₂ dW₂ ht₁ ht₂
  cases q with
  | inl q₁ =>
    rw [MultiTapeTM.seqCompose_trans_inl] at ht₁ ht₂
    split_ifs at ht₁ ht₂ with ha
    · rcases ht₁ with ⟨rfl, rfl, rfl, rfl⟩
      rcases ht₂ with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rcases ht₁ with ⟨_, q₁'₁, w₁'₁, dW₁'₁, hm₁, rfl, hf₁, hg₁⟩
      rcases ht₂ with ⟨_, q₁'₂, w₁'₂, dW₁'₂, hm₂, rfl, hf₂, hg₂⟩
      rcases h₁ _ _ _ _ _ _ _ _ _ _ _ hm₁ hm₂ with ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨rfl, funext fun j ↦ ?_, rfl, funext fun j ↦ ?_⟩
      · by_cases hj : j.1 < k₁
        · rw [(hf₁ ⟨j.1, hj⟩).1, (hf₂ ⟨j.1, hj⟩).1]
        · rw [(hg₁ j (by omega)).1, (hg₂ j (by omega)).1]
      · by_cases hj : j.1 < k₁
        · rw [(hf₁ ⟨j.1, hj⟩).2, (hf₂ ⟨j.1, hj⟩).2]
        · rw [(hg₁ j (by omega)).2, (hg₂ j (by omega)).2]
  | inr q₂ =>
    rw [MultiTapeTM.seqCompose_trans_inr] at ht₁ ht₂
    rcases ht₁ with ⟨q₂'₁, hm₁, rfl⟩
    rcases ht₂ with ⟨q₂'₂, hm₂, rfl⟩
    rcases h₂ _ _ _ _ _ _ _ _ _ _ _ hm₁ hm₂ with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Lift a `M₁` configuration onto the first `k₁` tapes of `seqCompose M₁ M₂`. -/
@[expose] def seqLiftCfg₁ {k₁ k₂ : ℕ} {Γ₁ : Type u} {Γ₂ : Type v}
    (M₁ : MultiTapeTM k₁ Bool Γ₁) (M₂ : MultiTapeTM (k₁ + k₂) Bool (Γ₁ ⊕ Γ₂))
    {input : List Bool} (c : M₁.Cfg input) : (MultiTapeTM.seqCompose M₁ M₂).Cfg input where
  q := .inl c.q
  inPos := c.inPos
  inPos_le := c.inPos_le
  work i j := if hi : i.1 < k₁ then (c.work ⟨i.1, hi⟩ j).map Sum.inl else none
  workPos i := if hi : i.1 < k₁ then c.workPos ⟨i.1, hi⟩ else 0

/-- Configuration entering `M₂` after `M₁` halts in an accepting state. -/
@[expose] def seqMidCfg {k₁ k₂ : ℕ} {Γ₁ : Type u} {Γ₂ : Type v}
    (M₁ : MultiTapeTM k₁ Bool Γ₁) (M₂ : MultiTapeTM (k₁ + k₂) Bool (Γ₁ ⊕ Γ₂))
    {input : List Bool} (c : M₁.Cfg input) : M₂.Cfg input where
  q := M₂.q₀
  inPos := c.inPos
  inPos_le := c.inPos_le
  work i j := if hi : i.1 < k₁ then (c.work ⟨i.1, hi⟩ j).map Sum.inl else none
  workPos i := if hi : i.1 < k₁ then c.workPos ⟨i.1, hi⟩ else 0

/-- Lift an `M₂` configuration into `(MultiTapeTM.seqCompose M₁ M₂).Cfg`. -/
@[expose] def seqLiftCfg₂ {k₁ k₂ : ℕ} {Γ₁ : Type u} {Γ₂ : Type v}
    (M₁ : MultiTapeTM k₁ Bool Γ₁) (M₂ : MultiTapeTM (k₁ + k₂) Bool (Γ₁ ⊕ Γ₂))
    {input : List Bool} (c : M₂.Cfg input) : (MultiTapeTM.seqCompose M₁ M₂).Cfg input where
  q := .inr c.q
  inPos := c.inPos
  inPos_le := c.inPos_le
  work := c.work
  workPos := c.workPos

private lemma seqLiftCfg₁_initCfg {k₁ k₂ : ℕ} {Γ₁ : Type u} {Γ₂ : Type v}
    (M₁ : MultiTapeTM k₁ Bool Γ₁) (M₂ : MultiTapeTM (k₁ + k₂) Bool (Γ₁ ⊕ Γ₂))
    (input : List Bool) :
    seqLiftCfg₁ M₁ M₂ (M₁.initCfg input) = (MultiTapeTM.seqCompose M₁ M₂).initCfg input := by
  apply MultiTapeTM.Cfg.ext
  · simp [seqLiftCfg₁]; rfl
  · simp [seqLiftCfg₁]
  · funext i j; simp [seqLiftCfg₁]
  · funext i; simp [seqLiftCfg₁]

/-- Transfer a bounded-time and bounded-space execution of `M₁` followed by `M₂` into
`MultiTapeTM.seqCompose M₁ M₂`. -/
theorem seqCompose_run {k₁ k₂ : ℕ} {Γ₁ : Type u} {Γ₂ : Type v}
    (M₁ : MultiTapeTM k₁ Bool Γ₁) (M₂ : MultiTapeTM (k₁ + k₂) Bool (Γ₁ ⊕ Γ₂))
    {input : List Bool} {S₁ S₂ t₁ t₂ : ℕ} {c₁ : M₁.Cfg input} {c₂ : M₂.Cfg input}
    (h1_run : Relation.ReachesExact (M₁.StepWithinSpace input S₁) t₁ (M₁.initCfg input) c₁)
    (h1_acc : c₁.q ∈ M₁.accept)
    (h2_run : Relation.ReachesExact (M₂.StepWithinSpace input S₂) t₂ (seqMidCfg M₁ M₂ c₁) c₂) :
    Relation.ReachesExact ((MultiTapeTM.seqCompose M₁ M₂).StepWithinSpace input (max S₁ S₂))
      (t₁ + 1 + t₂) ((MultiTapeTM.seqCompose M₁ M₂).initCfg input) (seqLiftCfg₂ M₁ M₂ c₂) := by
  let M := MultiTapeTM.seqCompose M₁ M₂
  have hS1 : M₁.UsesSpaceAtMost S₁ c₁ := by
    cases t₁ with
    | zero =>
      obtain rfl := (Relation.reachesExact_zero _ _ _).mp h1_run
      exact M₁.usesSpaceAtMost_initCfg S₁ input
    | succ _ =>
      rcases (Relation.reachesExact_succ_right _ _ _ _).mp h1_run with ⟨_, _, hs⟩
      exact hs.2.1
  have hLiftSpace : ∀ {S : ℕ} {x : M₁.Cfg input},
      M₁.UsesSpaceAtMost S x → M.UsesSpaceAtMost S (seqLiftCfg₁ M₁ M₂ x) := by
    intro S x hx i
    by_cases hi : i.1 < k₁
    · refine ⟨by simpa [seqLiftCfg₁, hi] using (hx ⟨i.1, hi⟩).1, fun j hj ↦ ?_⟩
      simp [seqLiftCfg₁, hi, (hx ⟨i.1, hi⟩).2 j hj]
    · simp [seqLiftCfg₁, hi]
  have h1 : Relation.ReachesExact (M.StepWithinSpace input (max S₁ S₂)) t₁
      (M.initCfg input) (seqLiftCfg₁ M₁ M₂ c₁) := by
    rw [← seqLiftCfg₁_initCfg M₁ M₂ input]
    refine h1_run.map (seqLiftCfg₁ M₁ M₂) fun a b ⟨haS, hbS, hna, hnr, w', dIn, dW, htr, hin, hpos,
        hw⟩ ↦ ?_
    refine ⟨(hLiftSpace haS).mono (le_max_left _ _),
      (hLiftSpace hbS).mono (le_max_left _ _), ?_, ?_,
      fun i ↦ if hi : i.1 < k₁ then (w' ⟨i.1, hi⟩).map Sum.inl else none, dIn,
      fun i ↦ if hi : i.1 < k₁ then dW ⟨i.1, hi⟩ else .stay, ?_, hin, fun i ↦ ?_, fun i ↦ ?_⟩
    · rintro ⟨q, _, heq⟩; cases heq
    · rintro (⟨q, hq, heq⟩ | ⟨q, _, heq⟩)
      · exact hnr (Sum.inl.inj heq ▸ hq)
      · cases heq
    · refine (MultiTapeTM.seqCompose_trans_inl M₁ M₂ a.q _ _ (.inl b.q) _ _ _).mpr ?_
      split_ifs
      refine ⟨hnr, b.q, w', dW, ?_, rfl, fun i ↦ ?_, fun j hj ↦ ?_⟩
      · convert htr using 2
        · rfl
        · rename_i i; simp only [seqLiftCfg₁, i.isLt, ↓reduceDIte]
          cases a.work i (a.workPos i) <;> rfl
      · simp [i.isLt]
      · simp [seqLiftCfg₁, show ¬ j.1 < k₁ by omega]
    · by_cases hi : i.1 < k₁
      · simp [seqLiftCfg₁, hi, hpos ⟨i.1, hi⟩]
      · simp [seqLiftCfg₁, hi]
    · funext j; by_cases hi : i.1 < k₁
      · simp only [seqLiftCfg₁, hi, ↓reduceDIte, hw ⟨i.1, hi⟩]
        by_cases hj : j = a.workPos ⟨i.1, hi⟩ <;> simp [Function.update, hj]
      · simp [seqLiftCfg₁, hi]
  have hmid : M.StepWithinSpace input (max S₁ S₂)
      (seqLiftCfg₁ M₁ M₂ c₁) (seqLiftCfg₂ M₁ M₂ (seqMidCfg M₁ M₂ c₁)) := by
    have hsp : M.UsesSpaceAtMost (max S₁ S₂) (seqLiftCfg₁ M₁ M₂ c₁) :=
      (hLiftSpace hS1).mono (le_max_left _ _)
    have hsp₂ : M.UsesSpaceAtMost (max S₁ S₂) (seqLiftCfg₂ M₁ M₂ (seqMidCfg M₁ M₂ c₁)) :=
      fun i ↦ ⟨(hsp i).1, (hsp i).2⟩
    refine ⟨hsp, hsp₂, ?_, ?_,
      fun i ↦ (seqLiftCfg₁ M₁ M₂ c₁).work i ((seqLiftCfg₁ M₁ M₂ c₁).workPos i), .stay,
      fun _ ↦ .stay, ?_, by simp [seqLiftCfg₁, seqLiftCfg₂, seqMidCfg],
      fun _ ↦ by simp [seqLiftCfg₁, seqLiftCfg₂, seqMidCfg],
      fun _ ↦ by rw [Function.update_eq_self]; rfl⟩
    · rintro ⟨q, _, heq⟩; cases heq
    · rintro (⟨q, hq, heq⟩ | ⟨q, _, heq⟩)
      · exact Set.disjoint_left.mp M₁.disjoint_accept_reject h1_acc (Sum.inl.inj heq ▸ hq)
      · cases heq
    · refine (MultiTapeTM.seqCompose_trans_inl M₁ M₂ c₁.q _ _ (.inr M₂.q₀) _ _ _).mpr ?_
      split_ifs
      exact ⟨rfl, rfl, rfl, rfl⟩
  have h2 : Relation.ReachesExact (M.StepWithinSpace input (max S₁ S₂)) t₂
      (seqLiftCfg₂ M₁ M₂ (seqMidCfg M₁ M₂ c₁)) (seqLiftCfg₂ M₁ M₂ c₂) := by
    refine h2_run.map (seqLiftCfg₂ M₁ M₂) fun a b ⟨haS, hbS, hna, hnr, w', dIn, dW, htr, hin, hpos,
        hw⟩ ↦ ?_
    refine ⟨haS.mono (le_max_right _ _), hbS.mono (le_max_right _ _), ?_, ?_, w', dIn, dW,
      ?_, hin, hpos, hw⟩
    · rintro ⟨q, hq, heq⟩; exact hna (Sum.inr.inj heq ▸ hq)
    · rintro (⟨q, _, heq⟩ | ⟨q, hq, heq⟩)
      · cases heq
      · exact hnr (Sum.inr.inj heq ▸ hq)
    · exact ⟨b.q, htr, rfl⟩
  exact (h1.tail hmid).trans h2

/-- Transfer an unbounded-space (time-bounded) execution of `M₁` followed by `M₂` into
`MultiTapeTM.seqCompose M₁ M₂`. -/
theorem seqCompose_run_step {k₁ k₂ : ℕ} {Γ₁ : Type u} {Γ₂ : Type v}
    (M₁ : MultiTapeTM k₁ Bool Γ₁) (M₂ : MultiTapeTM (k₁ + k₂) Bool (Γ₁ ⊕ Γ₂))
    {input : List Bool} {t₁ t₂ : ℕ} {c₁ : M₁.Cfg input} {c₂ : M₂.Cfg input}
    (h1_run : Relation.ReachesExact (M₁.Step input) t₁ (M₁.initCfg input) c₁)
    (h1_acc : c₁.q ∈ M₁.accept)
    (h2_run : Relation.ReachesExact (M₂.Step input) t₂ (seqMidCfg M₁ M₂ c₁) c₂) :
    Relation.ReachesExact ((MultiTapeTM.seqCompose M₁ M₂).Step input)
      (t₁ + 1 + t₂) ((MultiTapeTM.seqCompose M₁ M₂).initCfg input) (seqLiftCfg₂ M₁ M₂ c₂) := by
  let M := MultiTapeTM.seqCompose M₁ M₂
  have h1 : Relation.ReachesExact (M.Step input) t₁
      (M.initCfg input) (seqLiftCfg₁ M₁ M₂ c₁) := by
    rw [← seqLiftCfg₁_initCfg M₁ M₂ input]
    refine h1_run.map (seqLiftCfg₁ M₁ M₂) fun a b ⟨hna, hnr, w', dIn, dW, htr, hin, hpos, hw⟩ ↦ ?_
    refine ⟨?_, ?_, fun i ↦ if hi : i.1 < k₁ then (w' ⟨i.1, hi⟩).map Sum.inl else none, dIn,
      fun i ↦ if hi : i.1 < k₁ then dW ⟨i.1, hi⟩ else .stay, ?_, hin, fun i ↦ ?_, fun i ↦ ?_⟩
    · rintro ⟨q, _, heq⟩; cases heq
    · rintro (⟨q, hq, heq⟩ | ⟨q, _, heq⟩)
      · exact hnr (Sum.inl.inj heq ▸ hq)
      · cases heq
    · refine (MultiTapeTM.seqCompose_trans_inl M₁ M₂ a.q _ _ (.inl b.q) _ _ _).mpr ?_
      split_ifs
      refine ⟨hnr, b.q, w', dW, ?_, rfl, fun i ↦ ?_, fun j hj ↦ ?_⟩
      · convert htr using 2
        · rfl
        · rename_i i; simp only [seqLiftCfg₁, i.isLt, ↓reduceDIte]
          cases a.work i (a.workPos i) <;> rfl
      · simp [i.isLt]
      · simp [seqLiftCfg₁, show ¬ j.1 < k₁ by omega]
    · by_cases hi : i.1 < k₁ <;> simp [seqLiftCfg₁, hi, hpos]
    · funext j; by_cases hi : i.1 < k₁
      · simp only [seqLiftCfg₁, hi, ↓reduceDIte, hw ⟨i.1, hi⟩]
        by_cases hj : j = a.workPos ⟨i.1, hi⟩ <;> simp [Function.update, hj]
      · simp [seqLiftCfg₁, hi]
  have hmid : M.Step input (seqLiftCfg₁ M₁ M₂ c₁) (seqLiftCfg₂ M₁ M₂ (seqMidCfg M₁ M₂ c₁)) := by
    refine ⟨?_, ?_,
      fun i ↦ (seqLiftCfg₁ M₁ M₂ c₁).work i ((seqLiftCfg₁ M₁ M₂ c₁).workPos i), .stay,
      fun _ ↦ .stay, ?_, by simp [seqLiftCfg₁, seqLiftCfg₂, seqMidCfg],
      fun _ ↦ by simp [seqLiftCfg₁, seqLiftCfg₂, seqMidCfg],
      fun _ ↦ by rw [Function.update_eq_self]; rfl⟩
    · rintro ⟨q, _, heq⟩; cases heq
    · rintro (⟨q, hq, heq⟩ | ⟨q, _, heq⟩)
      · exact Set.disjoint_left.mp M₁.disjoint_accept_reject h1_acc (Sum.inl.inj heq ▸ hq)
      · cases heq
    · refine (MultiTapeTM.seqCompose_trans_inl M₁ M₂ c₁.q _ _ (.inr M₂.q₀) _ _ _).mpr ?_
      split_ifs
      exact ⟨rfl, rfl, rfl, rfl⟩
  have h2 : Relation.ReachesExact (M.Step input) t₂
      (seqLiftCfg₂ M₁ M₂ (seqMidCfg M₁ M₂ c₁)) (seqLiftCfg₂ M₁ M₂ c₂) := by
    refine h2_run.map (seqLiftCfg₂ M₁ M₂) fun a b ⟨hna, hnr, w', dIn, dW, htr, hin, hpos, hw⟩ ↦ ?_
    refine ⟨?_, ?_, w', dIn, dW, ?_, hin, hpos, hw⟩
    · rintro ⟨q, hq, heq⟩; exact hna (Sum.inr.inj heq ▸ hq)
    · rintro (⟨q, _, heq⟩ | ⟨q, hq, heq⟩)
      · cases heq
      · exact hnr (Sum.inr.inj heq ▸ hq)
    · exact ⟨b.q, htr, rfl⟩
  exact (h1.tail hmid).trans h2

/-! #### Linear Space Compression (`MultiTapeTM` in space `c * S + d` → `SpaceTM` in space `S`) -/

private def compBlock (K H₀ : ℕ) (p : ℤ) : ℤ :=
  (p + (H₀ : ℤ)) / (K : ℤ)

private def compOff (K H₀ : ℕ) (hK : 0 < K) (p : ℤ) : Fin K :=
  ⟨((p + (H₀ : ℤ)) % (K : ℤ)).toNat, by
    have h1 := Int.emod_nonneg (p + (H₀ : ℤ)) (by omega : (K : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (p + (H₀ : ℤ)) (by omega : (0 : ℤ) < K)
    omega⟩

private lemma compCoord_eq (K H₀ : ℕ) (hK : 0 < K) (p : ℤ) :
    (K : ℤ) * compBlock K H₀ p + ((compOff K H₀ hK p).1 : ℤ) - (H₀ : ℤ) = p := by
  dsimp only [compBlock, compOff]
  have h1 := Int.emod_nonneg (p + (H₀ : ℤ)) (by omega : (K : ℤ) ≠ 0)
  have h2 := Int.mul_ediv_add_emod (p + (H₀ : ℤ)) (K : ℤ)
  omega

private lemma comp_div_mod_unique {K H₀ : ℕ} (hK : 0 < K) (q : ℤ) (r : Fin K) :
    compBlock K H₀ ((K : ℤ) * q + (r.1 : ℤ) - (H₀ : ℤ)) = q ∧
    compOff K H₀ hK ((K : ℤ) * q + (r.1 : ℤ) - (H₀ : ℤ)) = r := by
  have hKz : (0 : ℤ) < K := by omega
  have hr0 : (0 : ℤ) ≤ r.1 := Int.natCast_nonneg r.1
  have hrlt : (r.1 : ℤ) < K := Int.ofNat_lt.mpr r.isLt
  have hsum : ((K : ℤ) * q + (r.1 : ℤ) - (H₀ : ℤ)) + (H₀ : ℤ) = (r.1 : ℤ) + (K : ℤ) * q := by ring
  refine ⟨?_, Fin.ext ?_⟩
  · dsimp only [compBlock]
    rw [hsum, Int.add_mul_ediv_left _ _ hKz.ne', Int.ediv_eq_zero_of_lt hr0 hrlt, zero_add]
  · dsimp only [compOff]
    rw [hsum, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr0 hrlt, Int.toNat_natCast]

private lemma abs_compBlock_le {A B₀ S : ℕ} {p : ℤ} (hp : |p| ≤ (A * S + B₀ : ℕ)) :
    let H₀ := A + B₀
    let K := 2 * H₀ + 1
    |compBlock K H₀ p| ≤ (S : ℤ) := by
  intro H₀ K
  have hK : (0 : ℤ) < K := by omega
  dsimp only [compBlock]
  rw [abs_le] at hp ⊢
  constructor
  · apply Int.le_ediv_of_mul_le hK
    have hle : -(K : ℤ) * (S : ℤ) ≤ p + (H₀ : ℤ) := by
      cases S with
      | zero => simp only [Nat.cast_zero, mul_zero] at *; omega
      | succ s =>
        dsimp only [K, H₀] at *; push_cast at hp ⊢; nlinarith
    linarith
  · have hlt : p + (H₀ : ℤ) < ((S : ℤ) + 1) * (K : ℤ) := by
      dsimp only [K, H₀] at *; push_cast at hp ⊢; nlinarith
    exact Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul hK hlt)

private lemma compOff_step {K H₀ : ℕ} (hK : 0 < K) (p : ℤ) (d : HeadMove) :
    let off := compOff K H₀ hK p
    let off' : Fin K := match d with
      | .stay => off
      | .right => if h : off.1 + 1 < K then ⟨off.1 + 1, h⟩ else ⟨0, hK⟩
      | .left => if h : 0 < off.1 then ⟨off.1 - 1, by omega⟩ else ⟨K - 1, by omega⟩
    let dB : HeadMove := match d with
      | .stay => .stay
      | .right => if off.1 + 1 < K then .stay else .right
      | .left => if 0 < off.1 then .stay else .left
    compBlock K H₀ (p + d.toInt) = compBlock K H₀ p + dB.toInt ∧
    compOff K H₀ hK (p + d.toInt) = off' := by
  have hdiv : ∀ (q : ℤ) (r : ℕ), r < K →
      ((K : ℤ) * q + (r : ℤ)) / (K : ℤ) = q ∧
      ((K : ℤ) * q + (r : ℤ)) % (K : ℤ) = (r : ℤ) := fun q r hr ↦ by
    have hr0 : (0 : ℤ) ≤ r := Int.natCast_nonneg r
    have hKz : (0 : ℤ) < K := by omega
    rw [add_comm, Int.add_mul_ediv_left _ _ hKz.ne', Int.ediv_eq_zero_of_lt hr0 (by omega),
      zero_add, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr0 (by omega)]
    exact ⟨rfl, rfl⟩
  have hmain := compCoord_eq K H₀ hK p
  set q := compBlock K H₀ p
  set off := compOff K H₀ hK p
  cases d
  · simp only [HeadMove.toInt_left]
    by_cases h0 : 0 < off.1
    · have hp : (p + -1) + (H₀ : ℤ) = (K : ℤ) * q + ((off.1 - 1 : ℕ) : ℤ) := by omega
      have hd := hdiv q (off.1 - 1) (by omega)
      refine ⟨?_, Fin.ext ?_⟩
      · dsimp only [compBlock]; rw [hp, hd.1]
        change q = q + (if 0 < off.1 then HeadMove.stay else .left).toInt
        split_ifs; simp
      · dsimp only [compOff]; rw [hp, hd.2, Int.toNat_natCast]
        change off.1 - 1 = (if h : 0 < off.1 then ⟨off.1 - 1, _⟩ else ⟨K - 1, _⟩ : Fin K).1
        split_ifs; rfl
    · have hoff0 : off.1 = 0 := by omega
      have hp : (p + -1) + (H₀ : ℤ) = (K : ℤ) * (q - 1) + ((K - 1 : ℕ) : ℤ) := by
        calc (p + -1) + (H₀ : ℤ) = (K : ℤ) * q - 1 := by omega
          _ = (K : ℤ) * (q - 1) + ((K - 1 : ℕ) : ℤ) := by
              rw [Nat.cast_sub (by omega : 1 ≤ K)]; push_cast; ring
      have hd := hdiv (q - 1) (K - 1) (by omega)
      refine ⟨?_, Fin.ext ?_⟩
      · dsimp only [compBlock]; rw [hp, hd.1]
        change q - 1 = q + (if 0 < off.1 then HeadMove.stay else .left).toInt
        split_ifs; simp; omega
      · dsimp only [compOff]; rw [hp, hd.2, Int.toNat_natCast]
        change K - 1 = (if h : 0 < off.1 then ⟨off.1 - 1, _⟩ else ⟨K - 1, _⟩ : Fin K).1
        split_ifs; rfl
  · refine ⟨by rw [HeadMove.toInt_stay, add_zero, add_zero],
      by rw [HeadMove.toInt_stay, add_zero]⟩
  · simp only [HeadMove.toInt_right]
    by_cases hlt : off.1 + 1 < K
    · have hp : (p + 1) + (H₀ : ℤ) = (K : ℤ) * q + ((off.1 + 1 : ℕ) : ℤ) := by omega
      have hd := hdiv q (off.1 + 1) hlt
      refine ⟨?_, Fin.ext ?_⟩
      · dsimp only [compBlock]; rw [hp, hd.1]
        change q = q + (if off.1 + 1 < K then HeadMove.stay else .right).toInt
        split_ifs; simp
      · dsimp only [compOff]; rw [hp, hd.2, Int.toNat_natCast]
        change off.1 + 1 = (if h : off.1 + 1 < K then ⟨off.1 + 1, _⟩ else ⟨0, hK⟩ : Fin K).1
        split_ifs; rfl
    · have hoffK : off.1 + 1 = K := by have := off.isLt; omega
      have hp : (p + 1) + (H₀ : ℤ) = (K : ℤ) * (q + 1) + ((0 : ℕ) : ℤ) := by
        calc (p + 1) + (H₀ : ℤ) = (K : ℤ) * q + ((off.1 : ℤ) + 1) := by omega
          _ = (K : ℤ) * (q + 1) + ((0 : ℕ) : ℤ) := by
              rw [← Nat.cast_one, ← Nat.cast_add, hoffK]; push_cast; ring
      have hd := hdiv (q + 1) 0 hK
      refine ⟨?_, Fin.ext ?_⟩
      · dsimp only [compBlock]; rw [hp, hd.1]
        change q + 1 = q + (if off.1 + 1 < K then HeadMove.stay else .right).toInt
        split_ifs; simp
      · dsimp only [compOff]; rw [hp, hd.2, Int.toNat_natCast]
        change 0 = (if h : off.1 + 1 < K then ⟨off.1 + 1, _⟩ else ⟨0, hK⟩ : Fin K).1
        split_ifs; rfl

/-- Compress any deterministic `MultiTapeTM k Bool Γ` running in space `c * S + d` into a
deterministic `SpaceTM Bool` running in exact space `S`. -/
theorem exists_spaceTM_compress {k : ℕ} {Γ : Type} [Finite Γ]
    (M : MultiTapeTM k Bool Γ) (hdet : M.IsDeterministic) (c d : ℕ) :
    ∃ M' : SpaceTM Bool, M'.IsDeterministic ∧
      ∀ (S : ℕ) (x : List Bool),
        (M.AcceptsInSpace (c * S + d) x → M'.AcceptsInSpace S x) ∧
        (M.RejectsInSpace (c * S + d) x → M'.RejectsInSpace S x) := by
  rcases exists_normTM1_sim M hdet with ⟨N, C, hC, hspace, _⟩
  let A := C * c; let B₀ := C * d + C
  let H₀ := A + B₀; let K := 2 * H₀ + 1
  have hK : 0 < K := by omega
  have hHK : H₀ < K := by omega
  let W' := Fin K → Option Bool
  let Q' := Fin (N.numStates + 3) × Fin K
  let M' : SpaceTM Bool :=
    { Q := Q', qFin := inferInstance, qDec := inferInstance
      W := W', wFin := inferInstance, wDec := inferInstance
      q₀ := (0, ⟨H₀, hHK⟩)
      accept := {p | p.1 = 1}
      reject := {p | p.1 = 2}
      disjoint_accept_reject := Set.disjoint_left.mpr fun p h1 h2 ↦ by
        have hp1 : p.1 = (1 : Fin (N.numStates + 3)) := h1
        have hp2 : p.1 = (2 : Fin (N.numStates + 3)) := h2
        have hv : ((1 : Fin (N.numStates + 3)).val) = (2 : Fin (N.numStates + 3)).val :=
          congrArg Fin.val (hp1.symm.trans hp2)
        simp [Nat.mod_eq_of_lt (by omega : 1 < N.numStates + 3),
          Nat.mod_eq_of_lt (by omega : 2 < N.numStates + 3)] at hv
      transSet := fun ⟨q, off⟩ a wBlock ↦ {t |
        let w : Option Bool := wBlock.bind (fun tbl ↦ tbl off)
        let r := N.δ q a w
        let tbl' : W' := Function.update (wBlock.getD fun _ ↦ none) off r.2.1
        let off' : Fin K := match r.2.2.2 with
          | .stay => off
          | .right => if h : off.1 + 1 < K then ⟨off.1 + 1, h⟩ else ⟨0, hK⟩
          | .left => if h : 0 < off.1 then ⟨off.1 - 1, by omega⟩ else ⟨K - 1, by omega⟩
        let dB' : HeadMove := match r.2.2.2 with
          | .stay => .stay
          | .right => if off.1 + 1 < K then .stay else .right
          | .left => if 0 < off.1 then .stay else .left
        t.1 = (r.1, off') ∧ t.2.1 = some tbl' ∧ t.2.2.1 = r.2.2.1 ∧ t.2.2.2 = dB' } }
  have hdet' : M'.IsDeterministic := by
    rw [SpaceTM.isDeterministic_iff]
    rintro ⟨q, off⟩ a w q₁ w₁ dIn₁ dB₁ q₂ w₂ dIn₂ dB₂ h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl, rfl⟩
    rcases h₂ with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hsim : ∀ (S : ℕ) (x : List Bool) (c₁ : N.toTM.Cfg x),
      Relation.ReflTransGen (N.toTM.StepWithinSpace x (A * S + B₀)) (N.toTM.initCfg x) c₁ →
      ∃ c' : M'.Cfg x,
        Relation.ReflTransGen (M'.StepWithinSpace x S) (M'.initCfg x) c' ∧
        c'.q.1 = c₁.q ∧ c'.inPos = c₁.inPos ∧
        c'.workPos = compBlock K H₀ (c₁.workPos 0) ∧
        c'.q.2 = compOff K H₀ hK (c₁.workPos 0) ∧
        M'.UsesSpaceAtMost S c' ∧
        ∀ q' : ℤ, ∀ off : Fin K,
          (c'.work q').bind (fun tbl ↦ tbl off) =
            c₁.work 0 ((K : ℤ) * q' + (off.1 : ℤ) - (H₀ : ℤ)) := by
    intro S x c₁ hr
    induction hr with
    | refl =>
      refine ⟨M'.initCfg x, .refl,
        by simp only [SpaceTM.initCfg_q, MultiTapeTM.initCfg_q]
           exact (show (N.toTM.q₀ : Fin (N.numStates + 3)) =
             (0 : Fin (N.numStates + 3)) from rfl).symm,
        by simp [SpaceTM.initCfg_inPos], ?_, ?_, M'.usesSpaceAtMost_initCfg S x,
        fun _ _ ↦ by simp [SpaceTM.initCfg_work]⟩
      · simp only [SpaceTM.initCfg_workPos, MultiTapeTM.initCfg_workPos, compBlock, zero_add]
        exact (Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by omega)).symm
      · apply Fin.ext
        simp only [SpaceTM.initCfg_q, MultiTapeTM.initCfg_workPos, compOff, zero_add]
        rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : (H₀ : ℤ) < K), Int.toNat_natCast]
    | @tail b d _ hbd ih =>
      rcases ih with ⟨c', hrc', hq, hin, hwp, hoff, hsp', htap⟩
      rcases hbd with ⟨hbS, hdS, hna, hnr, w', dIn, dW, htr, hdin, hpos, hw⟩
      have htr' : N.δ b.q x[b.inPos]? (b.work 0 (b.workPos 0)) =
          (d.q, w' 0, dIn, dW 0) := by
        have h1 := htr
        change ((N.δ b.q x[b.inPos]? (b.work 0 (b.workPos 0))).1,
            fun _ : Fin 1 ↦ (N.δ b.q x[b.inPos]? (b.work 0 (b.workPos 0))).2.1,
            (N.δ b.q x[b.inPos]? (b.work 0 (b.workPos 0))).2.2.1,
            fun _ : Fin 1 ↦ (N.δ b.q x[b.inPos]? (b.work 0 (b.workPos 0))).2.2.2) =
            (d.q, w', dIn, dW) at h1
        have hfst := congrArg Prod.fst h1
        have hw0 := congrFun (congrArg (fun p ↦ p.2.1) h1) 0
        have hdin0 := congrArg (fun p ↦ p.2.2.1) h1
        have hdw0 := congrFun (congrArg (fun p ↦ p.2.2.2) h1) 0
        exact Prod.ext hfst (Prod.ext hw0 (Prod.ext hdin0 hdw0))
      have hr : N.δ c'.q.1 x[c'.inPos]? ((c'.work c'.workPos).bind fun tbl ↦ tbl c'.q.2) =
          (d.q, w' 0, dIn, dW 0) := by
        rw [hq, hin, htap c'.workPos c'.q.2, hwp, hoff, compCoord_eq]; exact htr'
      have hstep_off := @compOff_step K H₀ hK (b.workPos 0) (dW 0)
      dsimp only at hstep_off
      let tbl' : W' := Function.update ((c'.work c'.workPos).getD fun _ ↦ none) c'.q.2 (w' 0)
      let off' : Fin K := match dW 0 with
        | .stay => c'.q.2
        | .right => if h : c'.q.2.1 + 1 < K then ⟨c'.q.2.1 + 1, h⟩ else ⟨0, hK⟩
        | .left => if h : 0 < c'.q.2.1 then ⟨c'.q.2.1 - 1, by omega⟩ else ⟨K - 1, by omega⟩
      let dB' : HeadMove := match dW 0 with
        | .stay => .stay
        | .right => if c'.q.2.1 + 1 < K then .stay else .right
        | .left => if 0 < c'.q.2.1 then .stay else .left
      let c'' : M'.Cfg x :=
        { q := (d.q, off')
          inPos := dIn.moveNat c'.inPos x.length
          inPos_le := HeadMove.moveNat_le c'.inPos_le _
          work := Function.update c'.work c'.workPos (some tbl')
          workPos := c'.workPos + dB'.toInt }
      have hc''_wp : c''.workPos = compBlock K H₀ (d.workPos 0) := by
        change c'.workPos + dB'.toInt = _
        dsimp only [dB']
        rw [hwp, hpos 0]
        simp only [hoff, hstep_off.1]
      have hc''_off : c''.q.2 = compOff K H₀ hK (d.workPos 0) := by
        change off' = _
        dsimp only [off']
        rw [hpos 0]
        simp only [hoff, hstep_off.2]
      have hsp'' : M'.UsesSpaceAtMost S c'' := by
        rw [SpaceTM.usesSpaceAtMost_iff]
        refine ⟨?_, fun q' hq' ↦ ?_⟩
        · rw [hc''_wp]; exact @abs_compBlock_le A B₀ S (d.workPos 0) (hdS 0).1
        · have hne : q' ≠ c'.workPos := fun h ↦ by
            rw [h] at hq'; exact absurd (SpaceTM.usesSpaceAtMost_iff.mp hsp').1 (not_le_of_gt hq')
          change Function.update c'.work c'.workPos (some tbl') q' = none
          rw [Function.update_of_ne hne]
          exact (SpaceTM.usesSpaceAtMost_iff.mp hsp').2 q' hq'
      have htap'' : ∀ q' : ℤ, ∀ off : Fin K,
          (c''.work q').bind (fun tbl ↦ tbl off) =
            d.work 0 ((K : ℤ) * q' + (off.1 : ℤ) - (H₀ : ℤ)) := fun q' off ↦ by
        rw [hw 0]
        change (Function.update c'.work c'.workPos (some tbl') q').bind (fun tbl ↦ tbl off) = _
        by_cases hq' : q' = c'.workPos
        · subst hq'
          rw [Function.update_self, Option.bind_some]
          by_cases ho : off = c'.q.2
          · subst ho; simp only [tbl', Function.update_self]
            rw [hwp, hoff, compCoord_eq, Function.update_self]
          · simp only [tbl', Function.update_of_ne ho]
            have hne : (K : ℤ) * c'.workPos + (off.1 : ℤ) - (H₀ : ℤ) ≠ b.workPos 0 := by
              intro h
              have hu := (@comp_div_mod_unique K H₀ hK c'.workPos off).2
              rw [h, ← hoff] at hu; exact ho hu.symm
            rw [Function.update_of_ne hne, ← htap c'.workPos off]
            cases c'.work c'.workPos <;> rfl
        · rw [Function.update_of_ne hq', htap q' off]
          have hne : (K : ℤ) * q' + (off.1 : ℤ) - (H₀ : ℤ) ≠ b.workPos 0 := by
            intro h
            have hu := (@comp_div_mod_unique K H₀ hK q' off).1
            rw [h, ← hwp] at hu; exact hq' hu.symm
          rw [Function.update_of_ne hne]
      have hstep' : M'.StepWithinSpace x S c' c'' := by
        rw [SpaceTM.stepWithinSpace_iff]
        refine ⟨hsp', hsp'', ?_⟩
        rw [SpaceTM.step_iff]
        refine ⟨?_, ?_, some tbl', dIn, dB', ?_, rfl, rfl, rfl⟩
        · change c'.q.1 ≠ (1 : Fin (N.numStates + 3)); rw [hq]; exact hna
        · change c'.q.1 ≠ (2 : Fin (N.numStates + 3)); rw [hq]; exact hnr
        · change _ ∈ M'.transSet _ _ _
          rcases hc'q : c'.q with ⟨q0, off0⟩
          have hr' : N.δ q0 x[c'.inPos]? ((c'.work c'.workPos).bind fun tbl ↦ tbl off0) =
              (d.q, w' 0, dIn, dW 0) := by
            simpa [hc'q] using hr
          dsimp only [M', Set.mem_ofPred_eq, c'', off', tbl', dB']
          rw [hr']
          simp only [hc'q]
          exact ⟨trivial, trivial, trivial, trivial⟩
      exact ⟨c'', hrc'.tail hstep', rfl,
        by change HeadMove.moveNat c'.inPos x.length dIn = d.inPos; rw [hin, ← hdin],
        hc''_wp, hc''_off, hsp'', htap''⟩
  refine ⟨M', hdet', fun S x ↦ ⟨?_, ?_⟩⟩
  · rintro hacc
    have hnsim : N.toTM.AcceptsInSpace (A * S + B₀) x := by
      convert (hspace (c * S + d) x).1 hacc using 2; simp only [A, B₀]; ring
    rcases hnsim with ⟨c₁, hrc₁, ha₁⟩
    rcases hsim S x c₁ hrc₁ with ⟨c', hrc', hq, _, _, _, _, _⟩
    rw [SpaceTM.acceptsInSpace_iff]
    exact ⟨c', hrc', by change c'.q.1 = 1; rw [hq]; exact ha₁⟩
  · rintro hrej
    have hnsim : N.toTM.RejectsInSpace (A * S + B₀) x := by
      convert (hspace (c * S + d) x).2 hrej using 2; simp only [A, B₀]; ring
    rcases hnsim with ⟨c₁, hrc₁, hr₁⟩
    rcases hsim S x c₁ hrc₁ with ⟨c', hrc', hq, _, _, _, _, _⟩
    rw [SpaceTM.rejectsInSpace_iff]
    exact ⟨c', hrc', by change c'.q.1 = 2; rw [hq]; exact hr₁⟩


end PaperLib.Computability.SchaeferHolantKernel
