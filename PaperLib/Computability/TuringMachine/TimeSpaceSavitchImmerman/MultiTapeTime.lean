module

public import PaperLib.Computability.TuringMachine.TimeSpaceSavitchImmerman.MultiTapeMachine

import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Logic.Relation

/-!
# Deterministic Multi-Tape Time Complexity (`InMultiTapeDTIME`)

Formalization under standard Lean axioms of the deterministic multi-tape time complexity class
`InMultiTapeDTIME`, together with monotonicity in the time bound, closure under complementation,
and membership of the empty language.

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.InMultiTapeDTIME`: languages decided by a
  deterministic `MultiTapeTM` within time bound `T`.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.InMultiTapeDTIME.mono`: time-bound monotonicity.
- `PaperLib.Computability.SchaeferHolantKernel.InMultiTapeDTIME.compl`: complementation closure.
- `PaperLib.Computability.SchaeferHolantKernel.InMultiTapeDTIME.empty`: empty language membership.

## References

- J. Hartmanis and R. E. Stearns, *On the computational complexity of algorithms*, Trans. Amer.
  Math. Soc. **117** (1965), 285–306, doi:10.1090/S0002-9947-1965-0170805-7.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Ch. 1, ISBN 978-0-521-42426-4.
-/

public section

open Computability

namespace PaperLib.Computability.SchaeferHolantKernel

universe u v

/-! ### Section 1: Multi-Tape Time Complexity and Linear Time Speedup -/

/-- Deterministic multi-tape time complexity class: `L : Set α` lies in `InMultiTapeDTIME ea T`
iff some deterministic `MultiTapeTM k Bool Γ` over a finite alphabet `Γ` decides `L` via `ea`
within `T (ea x).length` steps. -/
@[expose] def InMultiTapeDTIME {α : Type u} (ea : α → List Bool) (T : ℕ → ℕ)
    (L : Set α) : Prop :=
  ∃ (k : ℕ) (Γ : Type) (_ : Finite Γ) (M : MultiTapeTM k Bool Γ),
    M.IsDeterministic ∧
    ∀ x : α, M.DecidesInTime (T (ea x).length) (ea x) ∧
      (x ∈ L ↔ M.AcceptsInTime (T (ea x).length) (ea x))

lemma inMultiTapeDTIME_def {α : Type u} (ea : α → List Bool) (T : ℕ → ℕ) (L : Set α) :
    InMultiTapeDTIME ea T L =
      (∃ (k : ℕ) (Γ : Type) (_ : Finite Γ) (M : MultiTapeTM k Bool Γ),
        M.IsDeterministic ∧
        ∀ x : α, M.DecidesInTime (T (ea x).length) (ea x) ∧
          (x ∈ L ↔ M.AcceptsInTime (T (ea x).length) (ea x))) := rfl

@[grind =] lemma inMultiTapeDTIME_iff {α : Type u} {ea : α → List Bool} {T : ℕ → ℕ}
    {L : Set α} :
    InMultiTapeDTIME ea T L ↔
      ∃ (k : ℕ) (Γ : Type) (_ : Finite Γ) (M : MultiTapeTM k Bool Γ),
        M.IsDeterministic ∧
        ∀ x : α, M.DecidesInTime (T (ea x).length) (ea x) ∧
          (x ∈ L ↔ M.AcceptsInTime (T (ea x).length) (ea x)) := Iff.rfl

private lemma reachesWithin_map {α : Type u} {β : Type v} {R : α → α → Prop}
    {S : β → β → Prop} (f : α → β) (hf : ∀ x y, R x y → S (f x) (f y))
    {N : ℕ} {x y : α} (h : Relation.ReachesWithin R N x y) :
    Relation.ReachesWithin S N (f x) (f y) := by
  rcases Relation.reachesWithin_iff.mp h with ⟨m, hm, hex⟩
  refine Relation.reachesWithin_iff.mpr ⟨m, hm, ?_⟩
  clear hm h
  induction m generalizing y with
  | zero =>
    rw [(Relation.reachesExact_zero _ _ _).mp hex]
    exact (Relation.reachesExact_zero _ _ _).mpr rfl
  | succ m ih =>
    rcases (Relation.reachesExact_succ_right _ _ _ _).mp hex with ⟨z, hz, hs⟩
    exact (Relation.reachesExact_succ_right _ _ _ _).mpr ⟨f z, ih hz, hf z y hs⟩

private lemma acceptsInTime_mono {k : ℕ} {αΓ Γ : Type} {M : MultiTapeTM k αΓ Γ}
    {T₁ T₂ : ℕ} {x : List αΓ} (h : M.AcceptsInTime T₁ x) (hT : T₁ ≤ T₂) :
    M.AcceptsInTime T₂ x :=
  let ⟨c, hr, hc⟩ := h
  ⟨c, hr.mono hT (fun _ _ ↦ id), hc⟩

private lemma rejectsInTime_mono {k : ℕ} {αΓ Γ : Type} {M : MultiTapeTM k αΓ Γ}
    {T₁ T₂ : ℕ} {x : List αΓ} (h : M.RejectsInTime T₁ x) (hT : T₁ ≤ T₂) :
    M.RejectsInTime T₂ x :=
  let ⟨c, hr, hc⟩ := h
  ⟨c, hr.mono hT (fun _ _ ↦ id), hc⟩

private lemma accepts_of_acceptsInTime {k : ℕ} {αΓ Γ : Type} {M : MultiTapeTM k αΓ Γ}
    {T : ℕ} {x : List αΓ} (h : M.AcceptsInTime T x) : M.Accepts x :=
  let ⟨c, hr, hc⟩ := h
  ⟨c, Relation.ReachesWithin.reflTransGen hr, hc⟩

private lemma rejects_of_rejectsInTime {k : ℕ} {αΓ Γ : Type} {M : MultiTapeTM k αΓ Γ}
    {T : ℕ} {x : List αΓ} (h : M.RejectsInTime T x) : M.Rejects x :=
  let ⟨c, hr, hc⟩ := h
  ⟨c, Relation.ReachesWithin.reflTransGen hr, hc⟩

/-- Monotonicity of `InMultiTapeDTIME` in the time bound `T`. -/
theorem InMultiTapeDTIME.mono {α : Type u} {ea : α → List Bool} {T₁ T₂ : ℕ → ℕ} {L : Set α}
    (h : InMultiTapeDTIME ea T₁ L) (hT : ∀ n, T₁ n ≤ T₂ n) : InMultiTapeDTIME ea T₂ L := by
  rcases h with ⟨k, Γ, hfin, M, hdet, hM⟩
  refine ⟨k, Γ, hfin, M, hdet, fun x ↦ ?_⟩
  obtain ⟨hdec, hiff⟩ := hM x
  refine ⟨hdec.elim (fun ha ↦ Or.inl (acceptsInTime_mono ha (hT _)))
    (fun hr ↦ Or.inr (rejectsInTime_mono hr (hT _))), ?_⟩
  refine ⟨fun hx ↦ acceptsInTime_mono (hiff.mp hx) (hT _), fun hacc ↦ ?_⟩
  by_contra hx
  have hrej : M.RejectsInTime (T₁ (ea x).length) (ea x) :=
    hdec.resolve_left (fun ha ↦ hx (hiff.mpr ha))
  exact hdet.not_accepts_and_rejects ⟨accepts_of_acceptsInTime hacc, rejects_of_rejectsInTime hrej⟩

/-- Deterministic multi-tape time is closed under complementation. -/
theorem InMultiTapeDTIME.compl {α : Type u} {ea : α → List Bool} {T : ℕ → ℕ} {L : Set α}
    (h : InMultiTapeDTIME ea T L) : InMultiTapeDTIME ea T Lᶜ := by
  rcases h with ⟨k, Γ, hfin, M, hdet, hM⟩
  let M' : MultiTapeTM k Bool Γ :=
    MultiTapeTM.mk M.Q M.qFin M.qDec M.q₀ M.reject M.accept M.disjoint_accept_reject.symm M.transSet
  have hdet' : M'.IsDeterministic := hdet
  refine ⟨k, Γ, hfin, M', hdet', fun x ↦ ?_⟩
  obtain ⟨hdec, hiff⟩ := hM x
  let toM' : M.Cfg (ea x) → M'.Cfg (ea x) := fun c ↦ ⟨c.q, c.inPos, c.inPos_le, c.work, c.workPos⟩
  let toM : M'.Cfg (ea x) → M.Cfg (ea x) := fun c ↦ ⟨c.q, c.inPos, c.inPos_le, c.work, c.workPos⟩
  have hstep₁ : ∀ c₁ c₂, M.Step (ea x) c₁ c₂ → M'.Step (ea x) (toM' c₁) (toM' c₂) := by
    rintro c₁ c₂ ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3⟩
  have hstep₂ : ∀ c₁ c₂, M'.Step (ea x) c₁ c₂ → M.Step (ea x) (toM c₁) (toM c₂) := by
    rintro c₁ c₂ ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3⟩
  have hacc' : M'.AcceptsInTime (T (ea x).length) (ea x) ↔
      M.RejectsInTime (T (ea x).length) (ea x) :=
    ⟨fun ⟨c, hr, hc⟩ ↦ ⟨toM c, reachesWithin_map toM hstep₂ hr, hc⟩,
     fun ⟨c, hr, hc⟩ ↦ ⟨toM' c, reachesWithin_map toM' hstep₁ hr, hc⟩⟩
  have hrej' : M'.RejectsInTime (T (ea x).length) (ea x) ↔
      M.AcceptsInTime (T (ea x).length) (ea x) :=
    ⟨fun ⟨c, hr, hc⟩ ↦ ⟨toM c, reachesWithin_map toM hstep₂ hr, hc⟩,
     fun ⟨c, hr, hc⟩ ↦ ⟨toM' c, reachesWithin_map toM' hstep₁ hr, hc⟩⟩
  refine ⟨?_, ?_⟩
  · rw [MultiTapeTM.decidesInTime_iff, hacc', hrej', or_comm]
    exact hdec
  · rw [Set.mem_compl_iff, hacc', hiff]
    exact ⟨fun hna ↦ hdec.resolve_left hna, fun hrej hacc ↦
      hdet.not_accepts_and_rejects ⟨accepts_of_acceptsInTime hacc, rejects_of_rejectsInTime hrej⟩⟩

/-- Every constant empty language lies in `InMultiTapeDTIME ea T`. -/
theorem InMultiTapeDTIME.empty {α : Type u} (ea : α → List Bool) (T : ℕ → ℕ) :
    InMultiTapeDTIME ea T ∅ := by
  let M : MultiTapeTM 0 Bool Empty :=
    MultiTapeTM.ofDet Bool false {true} {false} (by simp) fun q _ w ↦ (q, w, .stay, fun i ↦ i.elim0)
  refine ⟨0, Empty, inferInstance, M, MultiTapeTM.isDeterministic_ofDet _ _ _ _ _ _, fun x ↦ ?_⟩
  have hrej : M.RejectsInTime (T (ea x).length) (ea x) :=
    ⟨M.initCfg (ea x), ((Relation.reachesWithin_zero _ _ _).mpr rfl).mono (Nat.zero_le _)
      (fun _ _ ↦ id), rfl⟩
  exact ⟨Or.inr hrej, ⟨fun hx ↦ False.elim hx, fun hacc ↦
    False.elim ((MultiTapeTM.isDeterministic_ofDet _ _ _ _ _ _).not_accepts_and_rejects
      ⟨accepts_of_acceptsInTime hacc, rejects_of_rejectsInTime hrej⟩)⟩⟩


end PaperLib.Computability.SchaeferHolantKernel
