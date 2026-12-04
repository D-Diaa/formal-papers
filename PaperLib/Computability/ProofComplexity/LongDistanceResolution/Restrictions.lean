module

public import PaperLib.Computability.ProofComplexity.LongDistanceResolution.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size

/-!
# Existential Restriction Closure of `Q-Res` through `LQU⁺-Res`

This module proves that every reduction-based QBF resolution calculus in the `LDMode` hierarchy
(`Q-Res`, `QU-Res`, `LD-Q-Res`, `LQU-Res`, `LQU⁺-Res`) is closed under existential restrictions
with a polynomial certificate-size bound (`exists_restrict_ldDeriv_poly`), all under standard
Lean axioms.

## Main results

* `PaperLib.PrenexQBF.idxOf_filter_lt_of_idxOf_lt`: filtering a `Nodup` list preserves
  strict `List.idxOf` ordering.
* `PaperLib.PrenexQBF.restrict_ldDeriv`: simultaneous existential restriction closure for
  every `mode : LDMode` with clause-membership and line-count bounds.
* `PaperLib.PrenexQBF.exists_restrict_ldDeriv_poly`: polynomial bit-length bound for
  existential restriction of `LDMode` refutations.

## References

* H. Kleine Büning, M. Karpinski, and A. Flögel, "Resolution for quantified Boolean formulas",
  *Information and Computation* 117(1):12–18, 1995, doi:10.1006/inco.1995.1025.
* V. Balabanov, M. Widmer, and J.-H. R. Jiang, "QBF resolution systems and their proof
  complexities", *Theory and Applications of Satisfiability Testing (SAT 2014)*, LNCS 8561,
  pp. 154–170, 2014, doi:10.1007/978-3-319-09284-3_12.
-/

public section

namespace PaperLib
namespace PrenexQBF

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Auxiliary subclause, `idxOf`, and `filterMap` lemmas -/

/-- Filtering a `Nodup` list preserves strict `List.idxOf` ordering of retained elements. -/
theorem idxOf_filter_lt_of_idxOf_lt {α : Type*} [BEq α] [LawfulBEq α] {l : List α}
    (hnd : l.Nodup) (p : α → Bool) {a b : α} (ha : a ∈ l.filter p) (hb : b ∈ l.filter p)
    (hlt : l.idxOf a < l.idxOf b) :
    (l.filter p).idxOf a < (l.filter p).idxOf b := by
  induction l with
  | nil => simp at ha
  | cons x t ih =>
    rw [List.nodup_cons] at hnd
    by_cases hax : a = x
    · subst hax
      have hbx : b ≠ a := by rintro rfl; exact Nat.lt_irrefl _ hlt
      have hpa : p a = true := (List.mem_filter.1 ha).2
      rw [List.filter_cons_of_pos hpa, List.idxOf_cons_self,
        List.idxOf_cons_ne _ (by simp [Ne.symm hbx])]
      exact Nat.zero_lt_succ _
    · have hbx : b ≠ x := by
        rintro rfl
        rw [List.idxOf_cons_self] at hlt
        exact Nat.not_lt_zero _ hlt
      have hlt' : t.idxOf a < t.idxOf b := by
        rw [List.idxOf_cons_ne _ (by simp [Ne.symm hax]),
          List.idxOf_cons_ne _ (by simp [Ne.symm hbx])] at hlt
        exact Nat.lt_of_succ_lt_succ hlt
      have ha' : a ∈ t.filter p := List.mem_filter.2
        ⟨(List.mem_cons.1 (List.mem_filter.1 ha).1).resolve_left hax, (List.mem_filter.1 ha).2⟩
      have hb' : b ∈ t.filter p := List.mem_filter.2
        ⟨(List.mem_cons.1 (List.mem_filter.1 hb).1).resolve_left hbx, (List.mem_filter.1 hb).2⟩
      have hrec := ih hnd.2 ha' hb' hlt'
      cases hpx : p x
      · rwa [List.filter_cons_of_neg (by simp [hpx])]
      · rw [List.filter_cons_of_pos hpx, List.idxOf_cons_ne _ (by simp [Ne.symm hax]),
          List.idxOf_cons_ne _ (by simp [Ne.symm hbx])]
        exact Nat.succ_lt_succ hrec

/-- In a key-`Nodup` list `us`, `uLookup` returns `some e` iff `(u, e) ∈ us`. -/
theorem uLookup_eq_some_iff_of_nodup {C : LDClause} (hnd : (C.uLits.map Prod.fst).Nodup)
    {u : ℕ} {e : UnivEntry} :
    C.uLookup u = some e ↔ (u, e) ∈ C.uLits := by
  constructor
  · intro h
    have hf := LDClause.find?_eq_some_of_uLookup_eq_some (us := C.uLits) h
    exact List.mem_of_find?_eq_some hf
  · intro hmem
    obtain ⟨p, hp⟩ : ∃ p, C.uLits.find? (fun q ↦ q.1 == u) = some p := by
      cases hf : C.uLits.find? (fun q ↦ q.1 == u) with
      | some p => exact ⟨p, rfl⟩
      | none =>
        have := (List.find?_eq_none.1 hf) (u, e) hmem
        simp at this
    have hpMem := List.mem_of_find?_eq_some hp
    have hpEq : p.1 = u := beq_iff_eq.1 (by simpa using List.find?_some hp)
    obtain ⟨i, hi, hei⟩ := List.getElem_of_mem hmem
    obtain ⟨j, hj, hej⟩ := List.getElem_of_mem hpMem
    have hij : i = j := by
      have hinj := List.nodup_iff_injective_getElem.1 hnd
      have heq : (C.uLits.map Prod.fst)[i]'(by simpa using hi) =
          (C.uLits.map Prod.fst)[j]'(by simpa using hj) := by simp [hei, hej, hpEq]
      exact congrArg Fin.val
        (hinj (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) heq)
    subst hij
    rw [hei] at hej
    have hps : p.2 = e := (congrArg Prod.snd hej).symm
    change (C.uLits.find? fun q ↦ q.1 == u).map Prod.snd = some e
    rw [hp, Option.map_some, hps]

/-- Membership characterization of `mergeULitsResult`. -/
theorem mem_mergeULitsResult_iff {u₁ u₂ : List (ℕ × UnivEntry)}
    (_hnd₁ : (u₁.map Prod.fst).Nodup) (hnd₂ : (u₂.map Prod.fst).Nodup) {u : ℕ} {e : UnivEntry} :
    (u, e) ∈ mergeULitsResult u₁ u₂ ↔
      (∃ e₁, (u, e₁) ∈ u₁ ∧
        ((∃ e₂, (u, e₂) ∈ u₂ ∧ e = e₁.combine e₂) ∨ ((∀ e₂, (u, e₂) ∉ u₂) ∧ e = e₁))) ∨
      ((∀ e₁, (u, e₁) ∉ u₁) ∧ (u, e) ∈ u₂) := by
  rw [mergeULitsResult_eq, List.mem_append, List.mem_map, List.mem_filter]
  have h1 : (∀ e₁, (u, e₁) ∉ u₁) ↔ (!(u₁.any fun p ↦ p.1 == u)) = true := by
    simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq, Prod.forall]
    exact ⟨fun h a b hab ha ↦ by subst ha; exact h b hab, fun h b hb ↦ h u b hb rfl⟩
  constructor
  · rintro (⟨p, hp, hpe⟩ | ⟨hu2, hnot1⟩)
    · cases hf : u₂.find? (fun q ↦ q.1 == p.1) with
      | none =>
        rcases p with ⟨pu, pe⟩; simp only [hf] at hpe
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpe
        refine Or.inl ⟨pe, hp, Or.inr ⟨fun e₂ he₂ ↦ ?_, rfl⟩⟩
        have := (List.find?_eq_none.1 hf) (pu, e₂) he₂; simp at this
      | some q =>
        simp only [hf] at hpe
        have hpu : p.1 = u := congrArg Prod.fst hpe
        have hqu : q.1 = u := (beq_iff_eq.1 (by simpa using List.find?_some hf)).trans hpu
        refine Or.inl ⟨p.2, hpu ▸ hp, Or.inl ⟨q.2, hqu ▸ List.mem_of_find?_eq_some hf,
          (congrArg Prod.snd hpe).symm⟩⟩
    · exact Or.inr ⟨h1.2 hnot1, hu2⟩
  · rintro (⟨e₁, hu1, ⟨e₂, hu2, rfl⟩ | ⟨hnot2, rfl⟩⟩ | ⟨hnot1, hu2⟩)
    · refine Or.inl ⟨(u, e₁), hu1, ?_⟩
      have hf := LDClause.find?_eq_some_of_uLookup_eq_some
        ((uLookup_eq_some_iff_of_nodup (C := ⟨[], u₂⟩) hnd₂).2 hu2)
      simp [hf]
    · refine Or.inl ⟨(u, e), hu1, ?_⟩
      have hf : u₂.find? (fun q ↦ q.1 == u) = none :=
        List.find?_eq_none.2 fun q hq ↦ by
          simp only [beq_iff_eq]; rintro rfl; exact hnot2 q.2 hq
      simp [hf]
    · exact Or.inr ⟨hu2, h1.1 hnot1⟩

/-- `mergeULitsResult` preserves `uLitsWfB`. -/
theorem uLitsWfB_mergeULitsResult {Φ : PCNF} {u₁ u₂ : List (ℕ × UnivEntry)}
    (hw₁ : uLitsWfB Φ u₁ = true) (hw₂ : uLitsWfB Φ u₂ = true) :
    uLitsWfB Φ (mergeULitsResult u₁ u₂) = true := by
  rw [uLitsWfB_eq_true_iff] at hw₁ hw₂ ⊢
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · rcases (mem_mergeULitsResult_iff hw₁.2 hw₂.2).1 hp with ⟨e₁, h1, _⟩ | ⟨-, h2⟩
    · exact hw₁.1 (p.1, e₁) h1
    · exact hw₂.1 _ h2
  · rw [mergeULitsResult_eq, List.map_append, List.nodup_append]
    have hfst : ∀ p : ℕ × UnivEntry, (match u₂.find? (fun q : ℕ × UnivEntry ↦ q.1 == p.1) with
        | none => p | some q => (p.1, p.2.combine q.2)).1 = p.1 := fun p ↦ by
      cases u₂.find? (fun q : ℕ × UnivEntry ↦ q.1 == p.1) <;> rfl
    refine ⟨?_, hw₂.2.sublist (List.filter_sublist.map Prod.fst), fun a ha b hb heq ↦ ?_⟩
    · rw [List.map_map]
      have hcongr : List.map (Prod.fst ∘ fun p : ℕ × UnivEntry ↦
          match u₂.find? (fun q : ℕ × UnivEntry ↦ q.1 == p.1) with
          | none => p | some q => (p.1, p.2.combine q.2)) u₁ = u₁.map Prod.fst :=
        List.map_congr_left fun p _ ↦ hfst p
      exact hcongr.symm ▸ hw₁.2
    · subst heq
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
      rw [List.mem_filter] at hq
      obtain ⟨p, hp, hpe⟩ := List.mem_map.1 ha
      obtain ⟨p', hp', hp'e⟩ := List.mem_map.1 hp
      have hpe' : p'.1 = q.1 := by rw [← hpe, ← hp'e]; exact (hfst p').symm
      have := hq.2
      simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at this
      exact this p' hp' hpe'

/-- `LDClause.Subclause` is reflexive on key-`Nodup` clauses. -/
theorem LDClause.Subclause.refl {C : LDClause} (hnd : (C.uLits.map Prod.fst).Nodup) :
    C.Subclause C :=
  ⟨fun _ h ↦ h, fun p hp ↦ ⟨p.2, (uLookup_eq_some_iff_of_nodup hnd).2 hp, Or.inl rfl⟩⟩

/-- `LDClause.Subclause` is transitive. -/
theorem LDClause.Subclause.trans {A B C : LDClause} (h₁ : A.Subclause B) (h₂ : B.Subclause C)
    (hndB : (B.uLits.map Prod.fst).Nodup) : A.Subclause C := by
  refine ⟨fun l hl ↦ h₂.1 l (h₁.1 l hl), fun p hp ↦ ?_⟩
  obtain ⟨eB, hB, hAB⟩ := h₁.2 p hp
  obtain ⟨eC, hC, hBC⟩ := h₂.2 (p.1, eB) ((uLookup_eq_some_iff_of_nodup hndB).1 hB)
  refine ⟨eC, hC, ?_⟩
  rcases hBC with rfl | rfl
  · exact hAB
  · exact Or.inr rfl

/-- `clauseSatBy C ρ` holds when `ρ` satisfies some existential literal of `C`. -/
private def clauseSatBy (C : LDClause) (ρ : ℕ → Option Bool) : Prop :=
  ∃ l ∈ C.eLits, ρ l.1 = some l.2

/-- Existential literals of `c` left unassigned by `ρ`. -/
private def restrictELits (c : Clause ℕ) (ρ : ℕ → Option Bool) : Clause ℕ :=
  c.filter fun l ↦ (ρ l.1).isNone

/-- Left universal list refines `mergeULitsResult u₁ u₂`. -/
theorem subclause_mergeULitsResult_left {u₁ u₂ : List (ℕ × UnivEntry)}
    (hnd₁ : (u₁.map Prod.fst).Nodup) (hnd₂ : (u₂.map Prod.fst).Nodup) :
    (LDClause.mk [] u₁).Subclause ⟨[], mergeULitsResult u₁ u₂⟩ := by
  have hndM : ((mergeULitsResult u₁ u₂).map Prod.fst).Nodup := by
    have h1 := uLitsWfB_mergeULitsResult (Φ := ⟨[(false, u₁.map Prod.fst ++ u₂.map Prod.fst)], []⟩)
      (uLitsWfB_eq_true_iff.2 ⟨fun p hp ↦ by
        simp only [PCNF.mem_univVars_iff]
        exact ⟨_, List.mem_cons_self, List.mem_append_left _ (List.mem_map_of_mem hp)⟩, hnd₁⟩)
      (uLitsWfB_eq_true_iff.2 ⟨fun p hp ↦ by
        simp only [PCNF.mem_univVars_iff]
        exact ⟨_, List.mem_cons_self, List.mem_append_right _ (List.mem_map_of_mem hp)⟩, hnd₂⟩)
    exact (uLitsWfB_eq_true_iff.1 h1).2
  refine ⟨by simp, fun p hp ↦ ?_⟩
  by_cases h2 : ∃ e₂, (p.1, e₂) ∈ u₂
  · obtain ⟨e₂, he₂⟩ := h2
    refine ⟨p.2.combine e₂, (uLookup_eq_some_iff_of_nodup hndM).2
      ((mem_mergeULitsResult_iff hnd₁ hnd₂).2 (Or.inl ⟨p.2, hp, Or.inl ⟨e₂, he₂, rfl⟩⟩)), ?_⟩
    cases p.2 <;> cases e₂ <;> simp
  · push Not at h2
    exact ⟨p.2, (uLookup_eq_some_iff_of_nodup hndM).2
      ((mem_mergeULitsResult_iff hnd₁ hnd₂).2 (Or.inl ⟨p.2, hp, Or.inr ⟨h2, rfl⟩⟩)), Or.inl rfl⟩

/-- Right universal list refines `mergeULitsResult u₁ u₂`. -/
theorem subclause_mergeULitsResult_right {u₁ u₂ : List (ℕ × UnivEntry)}
    (hnd₁ : (u₁.map Prod.fst).Nodup) (hnd₂ : (u₂.map Prod.fst).Nodup) :
    (LDClause.mk [] u₂).Subclause ⟨[], mergeULitsResult u₁ u₂⟩ := by
  have hndM : ((mergeULitsResult u₁ u₂).map Prod.fst).Nodup := by
    have h1 := uLitsWfB_mergeULitsResult (Φ := ⟨[(false, u₁.map Prod.fst ++ u₂.map Prod.fst)], []⟩)
      (uLitsWfB_eq_true_iff.2 ⟨fun p hp ↦ by
        simp only [PCNF.mem_univVars_iff]
        exact ⟨_, List.mem_cons_self, List.mem_append_left _ (List.mem_map_of_mem hp)⟩, hnd₁⟩)
      (uLitsWfB_eq_true_iff.2 ⟨fun p hp ↦ by
        simp only [PCNF.mem_univVars_iff]
        exact ⟨_, List.mem_cons_self, List.mem_append_right _ (List.mem_map_of_mem hp)⟩, hnd₂⟩)
    exact (uLitsWfB_eq_true_iff.1 h1).2
  refine ⟨by simp, fun p hp ↦ ?_⟩
  by_cases h1 : ∃ e₁, (p.1, e₁) ∈ u₁
  · obtain ⟨e₁, he₁⟩ := h1
    refine ⟨e₁.combine p.2, (uLookup_eq_some_iff_of_nodup hndM).2
      ((mem_mergeULitsResult_iff hnd₁ hnd₂).2 (Or.inl ⟨e₁, he₁, Or.inl ⟨p.2, hp, rfl⟩⟩)), ?_⟩
    cases e₁ <;> cases p.2 <;> simp
  · push Not at h1
    exact ⟨p.2, (uLookup_eq_some_iff_of_nodup hndM).2
      ((mem_mergeULitsResult_iff hnd₁ hnd₂).2 (Or.inr ⟨h1, hp⟩)), Or.inl rfl⟩

/-- `UnivEntry.combine` is monotone with respect to `UnivEntry.Refines`. -/
theorem combine_refines_of_refines {a₁ a₂ b₁ b₂ : UnivEntry}
    (h₁ : a₁.Refines b₁) (h₂ : a₂.Refines b₂) :
    (a₁.combine a₂).Refines (b₁.combine b₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all

/-- `UnivEntry.sameSingle` is downward-closed with respect to `UnivEntry.Refines`. -/
theorem sameSingle_of_refines {a₁ a₂ b₁ b₂ : UnivEntry}
    (h₁ : a₁.Refines b₁) (h₂ : a₂.Refines b₂) (hb : b₁.sameSingle b₂ = true) :
    a₁.sameSingle a₂ = true := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all

/-- `mergeULitsResult` is monotone with respect to universal subclauses. -/
theorem mergeULitsResult_subclause_mono {u₁ u₂ v₁ v₂ : List (ℕ × UnivEntry)}
    (hndU1 : (u₁.map Prod.fst).Nodup) (hndU2 : (u₂.map Prod.fst).Nodup)
    (hndV1 : (v₁.map Prod.fst).Nodup) (hndV2 : (v₂.map Prod.fst).Nodup)
    (h₁ : (LDClause.mk [] u₁).Subclause ⟨[], v₁⟩)
    (h₂ : (LDClause.mk [] u₂).Subclause ⟨[], v₂⟩) :
    (LDClause.mk [] (mergeULitsResult u₁ u₂)).Subclause ⟨[], mergeULitsResult v₁ v₂⟩ := by
  have hndM : ((mergeULitsResult v₁ v₂).map Prod.fst).Nodup := by
    have hm := uLitsWfB_mergeULitsResult (Φ := ⟨[(false, v₁.map Prod.fst ++ v₂.map Prod.fst)], []⟩)
      (uLitsWfB_eq_true_iff.2 ⟨fun p hp ↦ by
        simp only [PCNF.mem_univVars_iff]
        exact ⟨_, List.mem_cons_self, List.mem_append_left _ (List.mem_map_of_mem hp)⟩, hndV1⟩)
      (uLitsWfB_eq_true_iff.2 ⟨fun p hp ↦ by
        simp only [PCNF.mem_univVars_iff]
        exact ⟨_, List.mem_cons_self, List.mem_append_right _ (List.mem_map_of_mem hp)⟩, hndV2⟩)
    exact (uLitsWfB_eq_true_iff.1 hm).2
  refine ⟨by simp, fun p hp ↦ ?_⟩
  rcases p with ⟨u, e⟩
  dsimp only at hp ⊢
  rcases (mem_mergeULitsResult_iff hndU1 hndU2).1 hp with
    ⟨e₁, he₁, ⟨e₂, he₂, rfl⟩ | ⟨hnot2, rfl⟩⟩ | ⟨hnot1, he₂⟩
  · obtain ⟨f₁, hf₁, hr₁⟩ := h₁.2 (u, e₁) he₁
    obtain ⟨f₂, hf₂, hr₂⟩ := h₂.2 (u, e₂) he₂
    have hm1 := (uLookup_eq_some_iff_of_nodup hndV1).1 hf₁
    have hm2 := (uLookup_eq_some_iff_of_nodup hndV2).1 hf₂
    exact ⟨f₁.combine f₂, (uLookup_eq_some_iff_of_nodup hndM).2
      ((mem_mergeULitsResult_iff hndV1 hndV2).2 (Or.inl ⟨f₁, hm1, Or.inl ⟨f₂, hm2, rfl⟩⟩)),
      combine_refines_of_refines hr₁ hr₂⟩
  · obtain ⟨f₁, hf₁, hr₁⟩ := h₁.2 (u, e) he₁
    have hm1 := (uLookup_eq_some_iff_of_nodup hndV1).1 hf₁
    have hsub := (subclause_mergeULitsResult_left hndV1 hndV2).2 (u, f₁) hm1
    obtain ⟨f', hf', hrf'⟩ := hsub
    exact ⟨f', hf', hrf'.elim (fun h ↦ h ▸ hr₁) (fun h ↦ Or.inr h)⟩
  · obtain ⟨f₂, hf₂, hr₂⟩ := h₂.2 (u, e) he₂
    have hm2 := (uLookup_eq_some_iff_of_nodup hndV2).1 hf₂
    have hsub := (subclause_mergeULitsResult_right hndV1 hndV2).2 (u, f₂) hm2
    obtain ⟨f', hf', hrf'⟩ := hsub
    exact ⟨f', hf', hrf'.elim (fun h ↦ h ▸ hr₂) (fun h ↦ Or.inr h)⟩

/-- `mergeULitsOkB` is downward-closed with respect to universal subclauses when the merge
side condition is preserved. -/
theorem mergeULitsOkB_of_subclause {allowMerge : Bool} {c₁ c₂ : ℕ → Bool}
    {u₁ u₂ v₁ v₂ : List (ℕ × UnivEntry)}
    (hndV1 : (v₁.map Prod.fst).Nodup) (_hndV2 : (v₂.map Prod.fst).Nodup)
    (h₁ : (LDClause.mk [] u₁).Subclause ⟨[], v₁⟩)
    (h₂ : (LDClause.mk [] u₂).Subclause ⟨[], v₂⟩)
    (hc : ∀ u, (∃ e₁, (u, e₁) ∈ u₁) → (∃ e₂, (u, e₂) ∈ u₂) → c₁ u = true → c₂ u = true)
    (hok : mergeULitsOkB allowMerge c₁ v₁ v₂ = true) :
    mergeULitsOkB allowMerge c₂ u₁ u₂ = true := by
  rw [mergeULitsOkB_eq_true_iff] at hok ⊢
  intro p hp q hf
  have hqMem := List.mem_of_find?_eq_some hf
  have hqp : q.1 = p.1 := beq_iff_eq.1 (by simpa using List.find?_some hf)
  obtain ⟨f₁, hf₁, hr₁⟩ := h₁.2 p hp
  obtain ⟨f₂, hf₂, hr₂⟩ := h₂.2 q hqMem
  rw [hqp] at hf₂
  have hm1 := (uLookup_eq_some_iff_of_nodup hndV1).1 hf₁
  have hfv := LDClause.find?_eq_some_of_uLookup_eq_some hf₂
  rcases hok (p.1, f₁) hm1 (p.1, f₂) hfv with hs | ⟨ha, hc1⟩
  · exact Or.inl (sameSingle_of_refines hr₁ hr₂ hs)
  · exact Or.inr ⟨ha, hc p.1 ⟨p.2, hp⟩ ⟨q.2, hqp ▸ hqMem⟩ hc1⟩

private theorem length_encNat_le_of_le {a b : ℕ} (h : a ≤ b) :
    (encNat a).length ≤ (encNat b).length := by
  simpa [Nat.size_eq_bits_len] using Nat.size_le_size h

/-- Any element matched by `filterMap f` at index `i` appears in `l.filterMap f` at some index
`j ≤ i`. -/
theorem exists_index_filterMap_le {α β : Type*} (f : α → Option β) :
    ∀ (l : List α) {i : ℕ} (hi : i < l.length) {y : β}, f l[i] = some y →
      ∃ (j : ℕ) (hj : j < (l.filterMap f).length), j ≤ i ∧ (l.filterMap f)[j] = y
  | [], _, hi, _, _ => by simp at hi
  | a :: t, 0, _, y, hf => by
    simp only [List.getElem_cons_zero] at hf
    simp only [List.filterMap_cons, hf]
    exact ⟨0, Nat.zero_lt_succ _, le_rfl, rfl⟩
  | a :: t, i + 1, hi, y, hf => by
    simp only [List.getElem_cons_succ] at hf
    obtain ⟨j, hj, hji, hjy⟩ :=
      exists_index_filterMap_le f t (Nat.lt_of_succ_lt_succ hi) hf
    cases hfa : f a with
    | none =>
      simp only [List.filterMap_cons, hfa]
      exact ⟨j, hj, Nat.le_succ_of_le hji, hjy⟩
    | some z =>
      simp only [List.filterMap_cons, hfa]
      exact ⟨j + 1, Nat.succ_lt_succ hj, Nat.succ_le_succ hji, by simpa using hjy⟩

/-- Simultaneous existential restriction closure for every `mode : LDMode`, preserving clause
membership bounds so the resulting certificate has polynomial encoding size. -/
theorem restrict_ldDeriv {mode : LDMode} {Φ : PCNF} (hwf : Φ.WellFormed)
    {ρ : ℕ → Option Bool} (hρ : Φ.IsExistRestriction ρ)
    {ls : List (LDClause × LDStep)} (h : checkLDDerivB mode Φ ls = true) :
    ∃ ls' : List (LDClause × LDStep),
      checkLDDerivB mode (Φ.restrict ρ) ls' = true ∧
      ls'.length ≤ ls.length + (ls.flatMap fun e ↦ e.1.uLits).length ∧
      (∀ e ∈ ls',
        e.1.eLits.Nodup ∧
        (∀ l ∈ e.1.eLits, ∃ e₀ ∈ ls, l ∈ e₀.1.eLits) ∧
        (∀ p ∈ e.1.uLits, ∃ e₀ ∈ ls, ∃ f, (p.1, f) ∈ e₀.1.uLits) ∧
        (∀ aIdx, e.2 = .axiomIdx aIdx → ∃ e₀ ∈ ls, ∃ a₀, e₀.2 = .axiomIdx a₀ ∧ aIdx ≤ a₀) ∧
        (∀ i u, e.2 = .univRed i u → i < ls'.length ∧ ∃ e₀ ∈ ls, ∃ f, (u, f) ∈ e₀.1.uLits) ∧
        (∀ i₁ i₂ piv, e.2 = .res i₁ i₂ piv →
          i₁ < ls'.length ∧ i₂ < ls'.length ∧
            ∃ e₀ ∈ ls, (∃ b, (piv, b) ∈ e₀.1.eLits) ∨ (∃ f, (piv, f) ∈ e₀.1.uLits))) := by
  rw [checkLDDerivB_eq_true_iff] at h
  obtain ⟨-, hne, hderiv, hlast⟩ := h
  have hwf' : (Φ.restrict ρ).WellFormed := hwf.restrict ρ
  have huniv' : (Φ.restrict ρ).univVars = Φ.univVars :=
    PCNF.univVars_restrict_of_isExistRestriction hwf hρ
  -- Helper invariant over prefixes `ls.take k`
  have hprefix : ∀ (k : ℕ) (hk : k ≤ ls.length),
      ∃ (out : List (LDClause × LDStep)) (idxMap : ℕ → Option ℕ),
        IsLDDeriv mode (Φ.restrict ρ) out ∧
        out.length ≤ k ∧
        (∀ e ∈ out,
          e.1.eLits.Nodup ∧
          (∀ l ∈ e.1.eLits, ∃ e₀ ∈ ls, l ∈ e₀.1.eLits) ∧
          (∀ p ∈ e.1.uLits, ∃ e₀ ∈ ls, ∃ f, (p.1, f) ∈ e₀.1.uLits) ∧
          (∀ aIdx, e.2 = .axiomIdx aIdx → ∃ e₀ ∈ ls, ∃ a₀, e₀.2 = .axiomIdx a₀ ∧ aIdx ≤ a₀) ∧
          (∀ i u, e.2 = .univRed i u → i < out.length ∧ ∃ e₀ ∈ ls, ∃ f, (u, f) ∈ e₀.1.uLits) ∧
          (∀ i₁ i₂ piv, e.2 = .res i₁ i₂ piv →
            i₁ < out.length ∧ i₂ < out.length ∧
              ∃ e₀ ∈ ls, (∃ b, (piv, b) ∈ e₀.1.eLits) ∨ (∃ f, (piv, f) ∈ e₀.1.uLits))) ∧
        ∀ (i : ℕ) (hi : i < k), ¬ clauseSatBy (ls[i]'(hi.trans_le hk)).1 ρ →
          ∃ (j : ℕ) (hj : j < out.length), idxMap i = some j ∧
            (out[j]).1.Subclause ⟨restrictELits (ls[i]'(hi.trans_le hk)).1.eLits ρ,
              (ls[i]'(hi.trans_le hk)).1.uLits⟩ := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨[], fun _ ↦ none, fun _ hp ↦ by simp at hp, le_rfl, by simp, fun _ hi ↦ by omega⟩
    | succ k ih =>
      obtain ⟨out, idxMap, houtD, houtLen, houtMeta, houtMap⟩ := ih (Nat.le_of_succ_le hk)
      have hkLt : k < ls.length := hk
      have hstepK : checkLDStepB mode Φ ls k ls[k] = true := by
        have hmem : (ls[k], k) ∈ ls.zipIdx := by
          rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hkLt]
        exact hderiv _ hmem
      set C := (ls[k]).1
      have hwfC : ldClauseWfB Φ C = true := hderiv.clauseWfB hkLt
      have hwfCE := ldClauseWfB_eq_true_iff.1 hwfC
      have hndCU : (C.uLits.map Prod.fst).Nodup := (uLitsWfB_eq_true_iff.1 hwfCE.2.2).2
      -- Helper to lift `houtMeta` when keeping `out` unchanged
      have keepOut : ∀ (j : ℕ) (hj : j < out.length),
          (out[j]).1.Subclause ⟨restrictELits C.eLits ρ, C.uLits⟩ →
          ∃ (out' : List (LDClause × LDStep)) (idxMap' : ℕ → Option ℕ),
            IsLDDeriv mode (Φ.restrict ρ) out' ∧
            out'.length ≤ k + 1 ∧
            (∀ e ∈ out',
              e.1.eLits.Nodup ∧
              (∀ l ∈ e.1.eLits, ∃ e₀ ∈ ls, l ∈ e₀.1.eLits) ∧
              (∀ p ∈ e.1.uLits, ∃ e₀ ∈ ls, ∃ f, (p.1, f) ∈ e₀.1.uLits) ∧
              (∀ aIdx, e.2 = .axiomIdx aIdx →
                ∃ e₀ ∈ ls, ∃ a₀, e₀.2 = .axiomIdx a₀ ∧ aIdx ≤ a₀) ∧
              (∀ i u, e.2 = .univRed i u → i < out'.length ∧
                ∃ e₀ ∈ ls, ∃ f, (u, f) ∈ e₀.1.uLits) ∧
              (∀ i₁ i₂ piv, e.2 = .res i₁ i₂ piv →
                i₁ < out'.length ∧ i₂ < out'.length ∧
                  ∃ e₀ ∈ ls, (∃ b, (piv, b) ∈ e₀.1.eLits) ∨ (∃ f, (piv, f) ∈ e₀.1.uLits))) ∧
            ∀ (i : ℕ) (hi : i < k + 1), ¬ clauseSatBy (ls[i]'(hi.trans_le hk)).1 ρ →
              ∃ (j' : ℕ) (hj' : j' < out'.length), idxMap' i = some j' ∧
                (out'[j']).1.Subclause ⟨restrictELits (ls[i]'(hi.trans_le hk)).1.eLits ρ,
                  (ls[i]'(hi.trans_le hk)).1.uLits⟩ := by
        intro j hj hsub
        refine ⟨out, fun i ↦ if i = k then some j else idxMap i, houtD, by omega, houtMeta,
          fun i hi hunsat ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · obtain ⟨j', hj', hm', hs'⟩ := houtMap i hlt hunsat
          exact ⟨j', hj', by dsimp only; simp only [Nat.ne_of_lt hlt, ↓reduceIte]; exact hm', hs'⟩
        · exact ⟨j, hj, by simp, hsub⟩
      -- Helper to lift `houtMeta` when appending one new entry `newEntry` to `out`
      have pushEntry : ∀ (newEntry : LDClause × LDStep),
          checkLDStepB mode (Φ.restrict ρ) (out ++ [newEntry]) out.length newEntry = true →
          newEntry.1.Subclause ⟨restrictELits C.eLits ρ, C.uLits⟩ →
          newEntry.1.eLits.Nodup →
          ((∀ aIdx, newEntry.2 = .axiomIdx aIdx →
              ∃ e₀ ∈ ls, ∃ a₀, e₀.2 = .axiomIdx a₀ ∧ aIdx ≤ a₀) ∧
            (∀ i u, newEntry.2 = .univRed i u → i < out.length + 1 ∧
              ∃ e₀ ∈ ls, ∃ f, (u, f) ∈ e₀.1.uLits) ∧
            (∀ i₁ i₂ piv, newEntry.2 = .res i₁ i₂ piv →
              i₁ < out.length + 1 ∧ i₂ < out.length + 1 ∧
                ∃ e₀ ∈ ls, (∃ b, (piv, b) ∈ e₀.1.eLits) ∨ (∃ f, (piv, f) ∈ e₀.1.uLits))) →
          ∃ (out' : List (LDClause × LDStep)) (idxMap' : ℕ → Option ℕ),
            IsLDDeriv mode (Φ.restrict ρ) out' ∧
            out'.length ≤ k + 1 ∧
            (∀ e ∈ out',
              e.1.eLits.Nodup ∧
              (∀ l ∈ e.1.eLits, ∃ e₀ ∈ ls, l ∈ e₀.1.eLits) ∧
              (∀ p ∈ e.1.uLits, ∃ e₀ ∈ ls, ∃ f, (p.1, f) ∈ e₀.1.uLits) ∧
              (∀ aIdx, e.2 = .axiomIdx aIdx →
                ∃ e₀ ∈ ls, ∃ a₀, e₀.2 = .axiomIdx a₀ ∧ aIdx ≤ a₀) ∧
              (∀ i u, e.2 = .univRed i u → i < out'.length ∧
                ∃ e₀ ∈ ls, ∃ f, (u, f) ∈ e₀.1.uLits) ∧
              (∀ i₁ i₂ piv, e.2 = .res i₁ i₂ piv →
                i₁ < out'.length ∧ i₂ < out'.length ∧
                  ∃ e₀ ∈ ls, (∃ b, (piv, b) ∈ e₀.1.eLits) ∨ (∃ f, (piv, f) ∈ e₀.1.uLits))) ∧
            ∀ (i : ℕ) (hi : i < k + 1), ¬ clauseSatBy (ls[i]'(hi.trans_le hk)).1 ρ →
              ∃ (j' : ℕ) (hj' : j' < out'.length), idxMap' i = some j' ∧
                (out'[j']).1.Subclause ⟨restrictELits (ls[i]'(hi.trans_le hk)).1.eLits ρ,
                  (ls[i]'(hi.trans_le hk)).1.uLits⟩ := by
        intro newEntry hnewStep hnewSub hnewNodup hnewMeta
        refine ⟨out ++ [newEntry], fun i ↦ if i = k then some out.length else idxMap i,
          houtD.append_step hnewStep, by simp; omega, fun e he ↦ ?_, fun i hi hunsat ↦ ?_⟩
        · rcases List.mem_append.1 he with he1 | he2
          · obtain ⟨m0, m1, m2, m3, m4, m5⟩ := houtMeta e he1
            refine ⟨m0, m1, m2, m3, fun i u h' ↦ ?_, fun i₁ i₂ piv h' ↦ ?_⟩
            · obtain ⟨hi', rest⟩ := m4 i u h'
              exact ⟨by simp; omega, rest⟩
            · obtain ⟨h1', h2', rest⟩ := m5 i₁ i₂ piv h'
              exact ⟨by simp; omega, by simp; omega, rest⟩
          · rw [List.mem_singleton] at he2
            subst he2
            refine ⟨hnewNodup, fun l hl ↦ ⟨ls[k], List.getElem_mem hkLt,
              List.mem_of_mem_filter (hnewSub.1 l hl)⟩,
              fun p hp ↦ ?_,
              hnewMeta.1, by simpa using hnewMeta.2.1, by simpa using hnewMeta.2.2⟩
            obtain ⟨e', he', _⟩ := hnewSub.2 p hp
            exact ⟨ls[k], List.getElem_mem hkLt, e', (uLookup_eq_some_iff_of_nodup hndCU).1 he'⟩
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
          · obtain ⟨j', hj', hm', hs'⟩ := houtMap i hlt hunsat
            refine ⟨j', by simp; omega,
              by dsimp only; simp only [Nat.ne_of_lt hlt, ↓reduceIte]; exact hm', ?_⟩
            simpa [List.getElem_append_left hj'] using hs'
          · refine ⟨out.length, by simp, by simp, ?_⟩
            simpa using hnewSub
      -- Case split on whether `C` is satisfied by `ρ`
      by_cases hsatC : clauseSatBy C ρ
      · refine ⟨out, idxMap, houtD, by omega, houtMeta, fun i hi hunsat ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · exact houtMap i hlt hunsat
        · exact absurd hsatC hunsat
      -- Now `¬ clauseSatBy C ρ`; split on `(ls[k]).2`
      rcases hlk : ls[k] with ⟨C₀, s⟩
      have hCeq : C₀ = C := congrArg Prod.fst hlk.symm
      subst hCeq
      rw [hlk] at hstepK
      cases s with
      | axiomIdx aIdx =>
        rw [checkLDStepB_axiomIdx] at hstepK
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hstepK
        obtain ⟨-, ⟨haLt, hAnt⟩, hCax⟩ := hstepK
        set A := Φ.matrix.getD aIdx []
        have hAeq : A = Φ.matrix[aIdx] := List.getD_eq_getElem _ _ haLt
        have hAunsat : ∀ l ∈ A, ρ l.1 ≠ some l.2 := by
          intro l hl hρl
          have hle : l.1 ∈ Φ.existVars := hρ l.1 (by simp [hρl])
          have hmem : l ∈ C.eLits := by
            rw [hCax]
            exact mem_eraseDupsBy_beq.2 (List.mem_filter.2 ⟨hl, decide_eq_true hle⟩)
          exact hsatC ⟨l, hmem, hρl⟩
        have haIdx'Ex : ∃ (aIdx' : ℕ) (haIdx'Lt : aIdx' < (Φ.matrix.restrictBy ρ).length),
            aIdx' ≤ aIdx ∧
              (Φ.matrix.restrictBy ρ)[aIdx'] = A.filter fun l ↦ decide (ρ l.1 = none) := by
          rw [hAeq]
          have hgen : ∀ (m : CNF ℕ) (i : ℕ) (hi : i < m.length),
              (∀ l ∈ m[i], ρ l.1 ≠ some l.2) →
              ∃ (j : ℕ) (hj : j < (m.restrictBy ρ).length),
                j ≤ i ∧ (m.restrictBy ρ)[j] = m[i].filter fun l ↦ decide (ρ l.1 = none) := by
            intro m
            induction m with
            | nil => intro _ hi; simp at hi
            | cons c t ih =>
              intro i hi hc
              cases i with
              | zero =>
                simp only [List.getElem_cons_zero] at hc ⊢
                have hdec : decide (∀ l ∈ c, ρ l.1 ≠ some l.2) = true := decide_eq_true hc
                refine ⟨0, by simp [CNF.restrictBy, hdec], le_rfl, by simp [CNF.restrictBy, hdec]⟩
              | succ i =>
                simp only [List.getElem_cons_succ] at hc ⊢
                obtain ⟨j, hj, hji, hjeq⟩ := ih i (Nat.lt_of_succ_lt_succ hi) hc
                by_cases hdec : ∀ l ∈ c, ρ l.1 ≠ some l.2
                · have hstep : CNF.restrictBy (c :: t) ρ =
                      (c.filter fun l ↦ decide (ρ l.1 = none)) :: CNF.restrictBy t ρ := by
                    simp [CNF.restrictBy, decide_eq_true hdec]
                  exact ⟨j + 1, by rw [hstep, List.length_cons]; exact Nat.succ_lt_succ hj,
                    Nat.succ_le_succ hji, by simp [hstep, hjeq]⟩
                · have hstep : CNF.restrictBy (c :: t) ρ = CNF.restrictBy t ρ := by
                    simp [CNF.restrictBy, decide_eq_false hdec]
                  exact ⟨j, by rw [hstep]; exact hj, Nat.le_succ_of_le hji, by simp [hstep, hjeq]⟩
          exact hgen Φ.matrix aIdx haLt (by rw [← hAeq]; exact hAunsat)
        obtain ⟨aIdx', haIdx'Lt, haIdx'Le, haIdx'Eq⟩ := haIdx'Ex
        have haIdx'Lt' : aIdx' < (Φ.restrict ρ).matrix.length := haIdx'Lt
        set A' := A.filter fun l ↦ decide (ρ l.1 = none)
        set D := axiomLDClause (Φ.restrict ρ) A'
        have hDsub : D.Subclause ⟨restrictELits C.eLits ρ, C.uLits⟩ := by
          have hDe : D.eLits = restrictELits C.eLits ρ := by
            rw [hCax]
            dsimp only [D, restrictELits]
            rw [axiomLDClause_eLits, axiomLDClause_eLits]
            change _ = List.filter (fun (l : Literal ℕ) ↦ (ρ (id l).1).isNone)
              (List.eraseDupsBy (fun a b ↦ id a == id b) _)
            rw [filter_eraseDupsBy_key (id : Literal ℕ → Literal ℕ) (fun l ↦ (ρ l.1).isNone)]
            congr 1
            rw [List.filter_filter, List.filter_filter]
            refine List.filter_congr fun l hl ↦ ?_
            cases hρl : ρ l.1 <;> simp [PCNF.existVars_restrict, hρl]
          have hDu : D.uLits = C.uLits := by
            dsimp only [D]
            rw [hCax, axiomLDClause_uLits, axiomLDClause_uLits, huniv']
            congr 1
            rw [List.filter_filter]
            congr 1
            refine List.filter_congr fun l _ ↦ ?_
            by_cases hlu : l.1 ∈ Φ.univVars
            · have hnone : ρ l.1 = none := by
                cases hρl : ρ l.1 with
                | none => rfl
                | some b =>
                  exact False.elim (hwf.disjoint_exist_univ (hρ l.1 (by simp [hρl])) hlu)
              simp [hlu, hnone]
            · simp [hlu]
          have hDeq : D = ⟨restrictELits C.eLits ρ, C.uLits⟩ := LDClause.ext hDe hDu
          rw [hDeq]
          exact LDClause.Subclause.refl hndCU
        have hDwf : ldClauseWfB (Φ.restrict ρ) D = true := by
          rw [ldClauseWfB_eq_true_iff]
          refine ⟨fun l hl ↦ ?_, ?_, ?_⟩
          · dsimp only [D] at hl; rw [axiomLDClause_eLits] at hl
            have := (List.mem_filter.1 (mem_eraseDupsBy_beq.1 hl)).2
            simpa using this
          · rw [clauseNonTautB_eq_true_iff]
            intro l hl hneg
            have hl' := hDsub.1 l hl
            have hneg' := hDsub.1 (l.1, !l.2) hneg
            exact (clauseNonTautB_eq_true_iff C.eLits).1 hwfCE.2.1 l
              (List.mem_of_mem_filter hl') (List.mem_of_mem_filter hneg')
          · rw [uLitsWfB_eq_true_iff]
            have hDu : D.uLits = C.uLits := by
              dsimp only [D]
              rw [hCax, axiomLDClause_uLits, axiomLDClause_uLits, huniv']
              congr 1
              rw [List.filter_filter]
              congr 1
              refine List.filter_congr fun l _ ↦ ?_
              by_cases hlu : l.1 ∈ Φ.univVars
              · have hnone : ρ l.1 = none := by
                  cases hρl : ρ l.1 with
                  | none => rfl
                  | some b =>
                    exact False.elim (hwf.disjoint_exist_univ (hρ l.1 (by simp [hρl])) hlu)
                simp [hlu, hnone]
              · simp [hlu]
            rw [hDu, huniv']
            exact uLitsWfB_eq_true_iff.1 hwfCE.2.2
        have hnewStep : checkLDStepB mode (Φ.restrict ρ) (out ++ [(D, .axiomIdx aIdx')]) out.length
            (D, .axiomIdx aIdx') = true := by
          rw [checkLDStepB_axiomIdx]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨hDwf, ⟨haIdx'Lt', ?_⟩, ?_⟩
          · rw [List.getD_eq_getElem _ _ haIdx'Lt']
            change clauseNonTautB ((CNF.restrictBy Φ.matrix ρ)[aIdx']'haIdx'Lt) = true
            rw [haIdx'Eq, clauseNonTautB_eq_true_iff]
            intro l hl hneg
            exact (clauseNonTautB_eq_true_iff A).1 hAnt l (List.mem_of_mem_filter hl)
              (List.mem_of_mem_filter hneg)
          · rw [List.getD_eq_getElem _ _ haIdx'Lt']
            change D = axiomLDClause (Φ.restrict ρ) ((CNF.restrictBy Φ.matrix ρ)[aIdx']'haIdx'Lt)
            rw [haIdx'Eq]
        refine pushEntry (D, .axiomIdx aIdx') hnewStep hDsub (nodup_eraseDupsBy_beq _)
          ⟨?_, by simp, by simp⟩
        intro a' ha'
        cases ha'
        exact ⟨ls[k], List.getElem_mem hkLt, aIdx, by simp [hlk], haIdx'Le⟩
      | univRed i u =>
        rw [checkLDStepB_univRed] at hstepK
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hstepK
        obtain ⟨-, ⟨⟨⟨⟨⟨hik, huMem⟩, huAny⟩, hprec⟩, hCe⟩, hCu⟩⟩ := hstepK
        set C₁ := (ls.getD i (LDClause.empty, .axiomIdx 0)).1
        have hC1eq : C₁ = (ls[i]'(hik.trans hkLt)).1 := by
          dsimp only [C₁]; rw [List.getD_eq_getElem _ _ (hik.trans hkLt)]
        have hndC1 : (C₁.uLits.map Prod.fst).Nodup :=
          (uLitsWfB_eq_true_iff.1 (ldClauseWfB_eq_true_iff.1
            (by rw [hC1eq]; exact hderiv.clauseWfB (hik.trans hkLt))).2.2).2
        have hunsat1 : ¬ clauseSatBy C₁ ρ := by
          simpa only [clauseSatBy, hCe] using hsatC
        obtain ⟨j, hj, -, hsub1⟩ := houtMap i hik (by simpa only [← hC1eq] using hunsat1)
        rw [← hC1eq] at hsub1
        set D₁ := (out[j]).1
        have hwfD1 := houtD.clauseWfB hj
        have hndD1 : (D₁.uLits.map Prod.fst).Nodup :=
          (uLitsWfB_eq_true_iff.1 (ldClauseWfB_eq_true_iff.1 hwfD1).2.2).2
        by_cases huD1 : D₁.uLits.any (fun p ↦ p.1 == u) = true
        · set D : LDClause := ⟨D₁.eLits, D₁.uLits.filter fun p ↦ p.1 != u⟩
          have hDsub : D.Subclause ⟨restrictELits C.eLits ρ, C.uLits⟩ := by
            refine ⟨fun l hl ↦ by rw [hCe]; exact hsub1.1 l hl, fun p hp ↦ ?_⟩
            rw [List.mem_filter] at hp
            obtain ⟨e', he', href⟩ := hsub1.2 p hp.1
            refine ⟨e', ?_, href⟩
            change C₁.uLookup p.1 = some e' at he'
            change C.uLookup p.1 = some e'
            rw [uLookup_eq_some_iff_of_nodup hndC1] at he'
            rw [uLookup_eq_some_iff_of_nodup hndCU, hCu, List.mem_filter]
            exact ⟨he', hp.2⟩
          have hnewStep : checkLDStepB mode (Φ.restrict ρ) (out ++ [(D, .univRed j u)]) out.length
              (D, .univRed j u) = true := by
            rw [checkLDStepB_univRed]
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            have hwfD1' := ldClauseWfB_eq_true_iff.1 hwfD1
            have hu1 := uLitsWfB_eq_true_iff.1 hwfD1'.2.2
            refine ⟨ldClauseWfB_eq_true_iff.2 ⟨hwfD1'.1, hwfD1'.2.1, uLitsWfB_eq_true_iff.2
              ⟨fun p hp ↦ hu1.1 p (List.mem_of_mem_filter hp),
                hu1.2.sublist (List.filter_sublist.map Prod.fst)⟩⟩, ?_⟩
            · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hj]
              refine ⟨⟨⟨⟨⟨hj, by rw [huniv']; exact huMem⟩, huD1⟩, ?_⟩, rfl⟩, rfl⟩
              rw [List.all_eq_true]
              intro l hl
              simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, PCNF.precedesB_eq_true_iff]
              intro hpr
              have hpr' := (PCNF.precedes_of_precedes_restrict hpr).1
              have hlC1 : l ∈ C₁.eLits := List.mem_of_mem_filter (hsub1.1 l hl)
              have := (List.all_eq_true.1 hprec) l hlC1
              simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
                PCNF.precedesB_eq_true_iff] at this
              exact this hpr'
          refine pushEntry (D, .univRed j u) hnewStep hDsub
            (houtMeta out[j] (List.getElem_mem hj)).1 ⟨by simp, ?_, by simp⟩
          intro i' u' h'
          cases h'
          exact ⟨by omega, ls[i]'(hik.trans hkLt), List.getElem_mem (hik.trans hkLt),
            by
              rw [← hC1eq]
              obtain ⟨p, hp, hpu⟩ := List.any_eq_true.1 huAny
              exact ⟨p.2, by rw [← beq_iff_eq.1 hpu]; exact hp⟩⟩
        · refine keepOut j hj ⟨fun l hl ↦ by rw [hCe]; exact hsub1.1 l hl, fun p hp ↦ ?_⟩
          have hpne : (p.1 != u) = true := by
            simp only [List.any_eq_true, not_exists, not_and] at huD1
            simp only [bne_iff_ne, ne_eq]
            intro heq
            exact huD1 p hp (beq_iff_eq.2 heq)
          obtain ⟨e', he', href⟩ := hsub1.2 p hp
          refine ⟨e', ?_, href⟩
          change C₁.uLookup p.1 = some e' at he'
          change C.uLookup p.1 = some e'
          rw [uLookup_eq_some_iff_of_nodup hndC1] at he'
          rw [uLookup_eq_some_iff_of_nodup hndCU, hCu, List.mem_filter]
          exact ⟨he', hpne⟩
      | res i₁ i₂ pivot =>
        rw [checkLDStepB_res] at hstepK
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hstepK
        obtain ⟨-, ⟨h1k, h2k⟩, hres⟩ := hstepK
        set C₁ := (ls.getD i₁ (LDClause.empty, .axiomIdx 0)).1
        set C₂ := (ls.getD i₂ (LDClause.empty, .axiomIdx 0)).1
        have hC1eq : C₁ = (ls[i₁]'(h1k.trans hkLt)).1 := by
          dsimp only [C₁]; rw [List.getD_eq_getElem _ _ (h1k.trans hkLt)]
        have hC2eq : C₂ = (ls[i₂]'(h2k.trans hkLt)).1 := by
          dsimp only [C₂]; rw [List.getD_eq_getElem _ _ (h2k.trans hkLt)]
        have hwfC1 : ldClauseWfB Φ C₁ = true := by
          rw [hC1eq]; exact hderiv.clauseWfB (h1k.trans hkLt)
        have hwfC2 : ldClauseWfB Φ C₂ = true := by
          rw [hC2eq]; exact hderiv.clauseWfB (h2k.trans hkLt)
        have hndC1 : (C₁.uLits.map Prod.fst).Nodup :=
          (uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfC1).2).2
        have hndC2 : (C₂.uLits.map Prod.fst).Nodup :=
          (uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfC2).2).2
        split_ifs at hres with hpivE hpivU
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hres
          obtain ⟨⟨⟨⟨hp1, hp2⟩, hCe⟩, hok⟩, hCu⟩ := hres
          have hCeSub1 : ∀ l ∈ C₁.eLits, l ≠ (pivot, true) → l ∈ C.eLits := fun l hl hne ↦ by
            rw [hCe]
            exact mem_eraseDupsBy_beq.2 (List.mem_append_left _
              (List.mem_filter.2 ⟨hl, bne_iff_ne.2 hne⟩))
          have hCeSub2 : ∀ l ∈ C₂.eLits, l ≠ (pivot, false) → l ∈ C.eLits := fun l hl hne ↦ by
            rw [hCe]
            exact mem_eraseDupsBy_beq.2 (List.mem_append_right _
              (List.mem_filter.2 ⟨hl, bne_iff_ne.2 hne⟩))
          cases hρp : ρ pivot with
          | some b =>
            cases b
            · -- `ρ pivot = some false`: reuse `C₁`
              have hunsat1 : ¬ clauseSatBy C₁ ρ := by
                rintro ⟨l, hl, hρl⟩
                by_cases hlp : l = (pivot, true)
                · subst hlp; rw [hρp] at hρl; cases hρl
                · exact hsatC ⟨l, hCeSub1 l hl hlp, hρl⟩
              obtain ⟨j₁, hj₁, -, hsub1⟩ := houtMap i₁ h1k (by simpa [← hC1eq] using hunsat1)
              rw [← hC1eq] at hsub1
              refine keepOut j₁ hj₁ ⟨fun l hl ↦ ?_, fun p hp ↦ ?_⟩
              · have hl1 := hsub1.1 l hl
                rw [restrictELits, List.mem_filter, Option.isNone_iff_eq_none] at hl1 ⊢
                refine ⟨hCeSub1 l hl1.1 fun heq ↦ ?_, hl1.2⟩
                subst heq; simp [hρp] at hl1
              · obtain ⟨e₁, he₁, hr₁⟩ := hsub1.2 p hp
                obtain ⟨e', he', hr'⟩ :=
                  (subclause_mergeULitsResult_left hndC1 hndC2).2 (p.1, e₁)
                    ((uLookup_eq_some_iff_of_nodup hndC1).1 he₁)
                exact ⟨e', by rw [hCu]; exact he',
                  by rcases hr' with rfl | rfl <;> [exact hr₁; exact Or.inr rfl]⟩
            · -- `ρ pivot = some true`: reuse `C₂`
              have hunsat2 : ¬ clauseSatBy C₂ ρ := by
                rintro ⟨l, hl, hρl⟩
                by_cases hlp : l = (pivot, false)
                · subst hlp; rw [hρp] at hρl; cases hρl
                · exact hsatC ⟨l, hCeSub2 l hl hlp, hρl⟩
              obtain ⟨j₂, hj₂, -, hsub2⟩ := houtMap i₂ h2k (by simpa [← hC2eq] using hunsat2)
              rw [← hC2eq] at hsub2
              refine keepOut j₂ hj₂ ⟨fun l hl ↦ ?_, fun p hp ↦ ?_⟩
              · have hl2 := hsub2.1 l hl
                rw [restrictELits, List.mem_filter, Option.isNone_iff_eq_none] at hl2 ⊢
                refine ⟨hCeSub2 l hl2.1 fun heq ↦ ?_, hl2.2⟩
                subst heq; simp [hρp] at hl2
              · obtain ⟨e₂, he₂, hr₂⟩ := hsub2.2 p hp
                obtain ⟨e', he', hr'⟩ :=
                  (subclause_mergeULitsResult_right hndC1 hndC2).2 (p.1, e₂)
                    ((uLookup_eq_some_iff_of_nodup hndC2).1 he₂)
                exact ⟨e', by rw [hCu]; exact he',
                  by rcases hr' with rfl | rfl <;> [exact hr₂; exact Or.inr rfl]⟩
          | none =>
            have hunsat1 : ¬ clauseSatBy C₁ ρ := by
              rintro ⟨l, hl, hρl⟩
              by_cases hlp : l = (pivot, true)
              · subst hlp; rw [hρp] at hρl; cases hρl
              · exact hsatC ⟨l, hCeSub1 l hl hlp, hρl⟩
            have hunsat2 : ¬ clauseSatBy C₂ ρ := by
              rintro ⟨l, hl, hρl⟩
              by_cases hlp : l = (pivot, false)
              · subst hlp; rw [hρp] at hρl; cases hρl
              · exact hsatC ⟨l, hCeSub2 l hl hlp, hρl⟩
            obtain ⟨j₁, hj₁, -, hsub1⟩ := houtMap i₁ h1k (by simpa [← hC1eq] using hunsat1)
            obtain ⟨j₂, hj₂, -, hsub2⟩ := houtMap i₂ h2k (by simpa [← hC2eq] using hunsat2)
            rw [← hC1eq] at hsub1
            rw [← hC2eq] at hsub2
            set D₁ := (out[j₁]).1
            set D₂ := (out[j₂]).1
            by_cases hD1p : (pivot, true) ∈ D₁.eLits
            · by_cases hD2p : (pivot, false) ∈ D₂.eLits
              · -- Resolve `D₁` and `D₂` on `pivot`
                have hwfD1 := houtD.clauseWfB hj₁
                have hwfD2 := houtD.clauseWfB hj₂
                have hndD1 : (D₁.uLits.map Prod.fst).Nodup :=
                  (uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfD1).2).2
                have hndD2 : (D₂.uLits.map Prod.fst).Nodup :=
                  (uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfD2).2).2
                set De := (D₁.eLits.filter (· != (pivot, true)) ++
                    D₂.eLits.filter (· != (pivot, false))).eraseDupsBy (· == ·)
                set Du := mergeULitsResult D₁.uLits D₂.uLits
                set D : LDClause := ⟨De, Du⟩
                have hDsubE : ∀ l ∈ D.eLits, l ∈ restrictELits C.eLits ρ := by
                  intro l hl
                  rw [mem_eraseDupsBy_beq, List.mem_append, List.mem_filter, List.mem_filter] at hl
                  rcases hl with ⟨hl1, hne⟩ | ⟨hl2, hne⟩
                  · have h1 := hsub1.1 l hl1
                    rw [restrictELits, List.mem_filter] at h1 ⊢
                    exact ⟨hCeSub1 l h1.1 (bne_iff_ne.1 hne), h1.2⟩
                  · have h2 := hsub2.1 l hl2
                    rw [restrictELits, List.mem_filter] at h2 ⊢
                    exact ⟨hCeSub2 l h2.1 (bne_iff_ne.1 hne), h2.2⟩
                have hDsubU : (LDClause.mk [] D.uLits).Subclause ⟨[], C.uLits⟩ := by
                  rw [hCu]
                  exact mergeULitsResult_subclause_mono hndD1 hndD2 hndC1 hndC2
                    ⟨by simp, hsub1.2⟩ ⟨by simp, hsub2.2⟩
                have hDsub : D.Subclause ⟨restrictELits C.eLits ρ, C.uLits⟩ :=
                  ⟨hDsubE, hDsubU.2⟩
                have hnewStep : checkLDStepB mode (Φ.restrict ρ)
                    (out ++ [(D, .res j₁ j₂ pivot)]) out.length (D, .res j₁ j₂ pivot) = true := by
                  have hpivE' : pivot ∈ (Φ.restrict ρ).existVars := by
                    rw [PCNF.existVars_restrict, List.mem_filter, Option.isNone_iff_eq_none]
                    exact ⟨hpivE, hρp⟩
                  have hwfDu : uLitsWfB (Φ.restrict ρ) Du = true :=
                    uLitsWfB_mergeULitsResult
                      (Eq.mp (Bool.and_eq_true _ _) hwfD1).2
                      (Eq.mp (Bool.and_eq_true _ _) hwfD2).2
                  have hwfD : ldClauseWfB (Φ.restrict ρ) D = true := by
                    rw [ldClauseWfB_eq_true_iff]
                    refine ⟨fun l hl ↦ ?_, ?_, hwfDu⟩
                    · have h1 := hDsubE l hl
                      rw [restrictELits, List.mem_filter, Option.isNone_iff_eq_none] at h1
                      rw [PCNF.existVars_restrict, List.mem_filter, Option.isNone_iff_eq_none]
                      exact ⟨hwfCE.1 l h1.1, h1.2⟩
                    · rw [clauseNonTautB_eq_true_iff]
                      intro l hl hneg
                      exact (clauseNonTautB_eq_true_iff C.eLits).1 hwfCE.2.1 l
                        (List.mem_of_mem_filter (hDsubE l hl))
                        (List.mem_of_mem_filter (hDsubE (l.1, !l.2) hneg))
                  rw [checkLDStepB_res]
                  simp only [Bool.and_eq_true, decide_eq_true_eq, hwfD, true_and]
                  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hj₁,
                    List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hj₂]
                  simp only [hpivE', ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
                  refine ⟨⟨hj₁, hj₂⟩, ⟨⟨⟨⟨hD1p, hD2p⟩, rfl⟩, ?_⟩, rfl⟩⟩
                  refine mergeULitsOkB_of_subclause hndC1 hndC2 ⟨by simp, hsub1.2⟩
                    ⟨by simp, hsub2.2⟩ (fun u _ _ hpr ↦ ?_) hok
                  rw [PCNF.precedesB_eq_true_iff] at hpr ⊢
                  have hume : u ∈ Φ.univVars := by
                    obtain ⟨e₁, he₁⟩ := ‹∃ e₁, (u, e₁) ∈ D₁.uLits›
                    have huD1 := (uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfD1).2).1
                    rw [← huniv']
                    exact huD1 (u, e₁) he₁
                  have hρu : ρ u = none := by
                    cases hu : ρ u with
                    | none => rfl
                    | some b =>
                      exact False.elim (hwf.disjoint_exist_univ (hρ u (by simp [hu])) hume)
                  exact PCNF.precedes_restrict_of_opposite hρp hρu (Or.inl ⟨hpivE, hume⟩) hwf hpr
                refine pushEntry (D, .res j₁ j₂ pivot) hnewStep hDsub (nodup_eraseDupsBy_beq _)
                  ⟨by simp, by simp, ?_⟩
                intro a b p h'
                cases h'
                exact ⟨by omega, by omega, ls[i₁]'(h1k.trans hkLt),
                  List.getElem_mem (h1k.trans hkLt),
                  Or.inl ⟨true, by rw [← hC1eq]; exact hp1⟩⟩
              · refine keepOut j₂ hj₂ ⟨fun l hl ↦ ?_, fun p hp ↦ ?_⟩
                · have hl2 := hsub2.1 l hl
                  rw [restrictELits, List.mem_filter] at hl2 ⊢
                  exact ⟨hCeSub2 l hl2.1 fun heq ↦ hD2p (heq ▸ hl), hl2.2⟩
                · obtain ⟨e₂, he₂, hr₂⟩ := hsub2.2 p hp
                  obtain ⟨e', he', hr'⟩ :=
                    (subclause_mergeULitsResult_right hndC1 hndC2).2 (p.1, e₂)
                      ((uLookup_eq_some_iff_of_nodup hndC2).1 he₂)
                  exact ⟨e', by rw [hCu]; exact he',
                    by rcases hr' with rfl | rfl <;> [exact hr₂; exact Or.inr rfl]⟩
            · refine keepOut j₁ hj₁ ⟨fun l hl ↦ ?_, fun p hp ↦ ?_⟩
              · have hl1 := hsub1.1 l hl
                rw [restrictELits, List.mem_filter] at hl1 ⊢
                exact ⟨hCeSub1 l hl1.1 fun heq ↦ hD1p (heq ▸ hl), hl1.2⟩
              · obtain ⟨e₁, he₁, hr₁⟩ := hsub1.2 p hp
                obtain ⟨e', he', hr'⟩ :=
                  (subclause_mergeULitsResult_left hndC1 hndC2).2 (p.1, e₁)
                    ((uLookup_eq_some_iff_of_nodup hndC1).1 he₁)
                exact ⟨e', by rw [hCu]; exact he',
                  by rcases hr' with rfl | rfl <;> [exact hr₁; exact Or.inr rfl]⟩
        · -- Universal pivot `pivot ∈ Φ.univVars`
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hres
          obtain ⟨⟨⟨⟨⟨hallowU, hlu1⟩, hlu2⟩, hCe⟩, hok⟩, hCu⟩ := hres
          have hCeSub1 : ∀ l ∈ C₁.eLits, l ∈ C.eLits := fun l hl ↦ by
            rw [hCe]; exact mem_eraseDupsBy_beq.2 (List.mem_append_left _ hl)
          have hCeSub2 : ∀ l ∈ C₂.eLits, l ∈ C.eLits := fun l hl ↦ by
            rw [hCe]; exact mem_eraseDupsBy_beq.2 (List.mem_append_right _ hl)
          have hunsat1 : ¬ clauseSatBy C₁ ρ := fun ⟨l, hl, hρl⟩ ↦ hsatC ⟨l, hCeSub1 l hl, hρl⟩
          have hunsat2 : ¬ clauseSatBy C₂ ρ := fun ⟨l, hl, hρl⟩ ↦ hsatC ⟨l, hCeSub2 l hl, hρl⟩
          obtain ⟨j₁, hj₁, -, hsub1⟩ := houtMap i₁ h1k (by simpa [← hC1eq] using hunsat1)
          obtain ⟨j₂, hj₂, -, hsub2⟩ := houtMap i₂ h2k (by simpa [← hC2eq] using hunsat2)
          rw [← hC1eq] at hsub1
          rw [← hC2eq] at hsub2
          set D₁ := (out[j₁]).1
          set D₂ := (out[j₂]).1
          have hwfD1 := houtD.clauseWfB hj₁
          have hwfD2 := houtD.clauseWfB hj₂
          have hndD1 : (D₁.uLits.map Prod.fst).Nodup :=
            (uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfD1).2).2
          have hndD2 : (D₂.uLits.map Prod.fst).Nodup :=
            (uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfD2).2).2
          set u1 := C₁.uLits.filter fun p ↦ p.1 != pivot
          set u2 := C₂.uLits.filter fun p ↦ p.1 != pivot
          have hndu1 : (u1.map Prod.fst).Nodup := hndC1.sublist (List.filter_sublist.map Prod.fst)
          have hndu2 : (u2.map Prod.fst).Nodup := hndC2.sublist (List.filter_sublist.map Prod.fst)
          cases hD1u : D₁.uLookup pivot with
          | none =>
            refine keepOut j₁ hj₁ ⟨fun l hl ↦ ?_, fun p hp ↦ ?_⟩
            · have hl1 := hsub1.1 l hl
              rw [restrictELits, List.mem_filter] at hl1 ⊢
              exact ⟨hCeSub1 l hl1.1, hl1.2⟩
            · have hpne : p.1 ≠ pivot := by
                rintro rfl
                rw [(uLookup_eq_some_iff_of_nodup hndD1).2 hp] at hD1u
                cases hD1u
              obtain ⟨e₁, he₁, hr₁⟩ := hsub1.2 p hp
              have hm1 : (p.1, e₁) ∈ u1 := List.mem_filter.2
                ⟨(uLookup_eq_some_iff_of_nodup hndC1).1 he₁, bne_iff_ne.2 hpne⟩
              obtain ⟨e', he', hr'⟩ := (subclause_mergeULitsResult_left hndu1 hndu2).2 (p.1, e₁) hm1
              exact ⟨e', by rw [hCu]; exact he',
                by rcases hr' with rfl | rfl <;> [exact hr₁; exact Or.inr rfl]⟩
          | some e₁ =>
            cases hD2u : D₂.uLookup pivot with
            | none =>
              refine keepOut j₂ hj₂ ⟨fun l hl ↦ ?_, fun p hp ↦ ?_⟩
              · have hl2 := hsub2.1 l hl
                rw [restrictELits, List.mem_filter] at hl2 ⊢
                exact ⟨hCeSub2 l hl2.1, hl2.2⟩
              · have hpne : p.1 ≠ pivot := by
                  rintro rfl
                  rw [(uLookup_eq_some_iff_of_nodup hndD2).2 hp] at hD2u
                  cases hD2u
                obtain ⟨e₂, he₂, hr₂⟩ := hsub2.2 p hp
                have hm2 : (p.1, e₂) ∈ u2 := List.mem_filter.2
                  ⟨(uLookup_eq_some_iff_of_nodup hndC2).1 he₂, bne_iff_ne.2 hpne⟩
                obtain ⟨e', he', hr'⟩ :=
                  (subclause_mergeULitsResult_right hndu1 hndu2).2 (p.1, e₂) hm2
                exact ⟨e', by rw [hCu]; exact he',
                  by rcases hr' with rfl | rfl <;> [exact hr₂; exact Or.inr rfl]⟩
            | some e₂ =>
              have he1pos : e₁ = .pos := by
                obtain ⟨f₁, hf₁, hr₁⟩ := hsub1.2 (pivot, e₁)
                  ((uLookup_eq_some_iff_of_nodup hndD1).1 hD1u)
                change C₁.uLookup pivot = some f₁ at hf₁
                rw [hlu1] at hf₁; cases hf₁
                rcases hr₁ with rfl | h' <;> [rfl; cases h']
              have he2neg : e₂ = .neg := by
                obtain ⟨f₂, hf₂, hr₂⟩ := hsub2.2 (pivot, e₂)
                  ((uLookup_eq_some_iff_of_nodup hndD2).1 hD2u)
                change C₂.uLookup pivot = some f₂ at hf₂
                rw [hlu2] at hf₂; cases hf₂
                rcases hr₂ with rfl | h' <;> [rfl; cases h']
              subst he1pos he2neg
              set du1 := D₁.uLits.filter fun p ↦ p.1 != pivot
              set du2 := D₂.uLits.filter fun p ↦ p.1 != pivot
              have hnddu1 : (du1.map Prod.fst).Nodup :=
                hndD1.sublist (List.filter_sublist.map Prod.fst)
              have hnddu2 : (du2.map Prod.fst).Nodup :=
                hndD2.sublist (List.filter_sublist.map Prod.fst)
              set De := (D₁.eLits ++ D₂.eLits).eraseDupsBy (· == ·)
              set Du := mergeULitsResult du1 du2
              set D : LDClause := ⟨De, Du⟩
              have hDsubE : ∀ l ∈ D.eLits, l ∈ restrictELits C.eLits ρ := by
                intro l hl
                rw [mem_eraseDupsBy_beq, List.mem_append] at hl
                rcases hl with hl1 | hl2
                · have h1 := hsub1.1 l hl1
                  rw [restrictELits, List.mem_filter] at h1 ⊢
                  exact ⟨hCeSub1 l h1.1, h1.2⟩
                · have h2 := hsub2.1 l hl2
                  rw [restrictELits, List.mem_filter] at h2 ⊢
                  exact ⟨hCeSub2 l h2.1, h2.2⟩
              have hsubdu1 : (LDClause.mk [] du1).Subclause ⟨[], u1⟩ := by
                refine ⟨by simp, fun p hp ↦ ?_⟩
                rw [List.mem_filter] at hp
                obtain ⟨f, hf, hr⟩ := hsub1.2 p hp.1
                refine ⟨f, (uLookup_eq_some_iff_of_nodup hndu1).2
                  (List.mem_filter.2 ⟨(uLookup_eq_some_iff_of_nodup hndC1).1 hf, hp.2⟩), hr⟩
              have hsubdu2 : (LDClause.mk [] du2).Subclause ⟨[], u2⟩ := by
                refine ⟨by simp, fun p hp ↦ ?_⟩
                rw [List.mem_filter] at hp
                obtain ⟨f, hf, hr⟩ := hsub2.2 p hp.1
                refine ⟨f, (uLookup_eq_some_iff_of_nodup hndu2).2
                  (List.mem_filter.2 ⟨(uLookup_eq_some_iff_of_nodup hndC2).1 hf, hp.2⟩), hr⟩
              have hDsub : D.Subclause ⟨restrictELits C.eLits ρ, C.uLits⟩ :=
                ⟨hDsubE, by
                  rw [hCu]
                  exact (mergeULitsResult_subclause_mono hnddu1 hnddu2 hndu1 hndu2
                    hsubdu1 hsubdu2).2⟩
              have hnewStep : checkLDStepB mode (Φ.restrict ρ)
                  (out ++ [(D, .res j₁ j₂ pivot)]) out.length (D, .res j₁ j₂ pivot) = true := by
                have hpivNotE : pivot ∉ (Φ.restrict ρ).existVars := by
                  intro hpe
                  rw [PCNF.existVars_restrict, List.mem_filter] at hpe
                  exact hwf.disjoint_exist_univ hpe.1 hpivU
                have hpivU' : pivot ∈ (Φ.restrict ρ).univVars := by
                  rw [huniv']; exact hpivU
                have hwfDu : uLitsWfB (Φ.restrict ρ) Du = true := by
                  refine uLitsWfB_mergeULitsResult ?_ ?_
                  · have hw1 := uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfD1).2
                    exact uLitsWfB_eq_true_iff.2 ⟨fun p hp ↦ hw1.1 p (List.mem_of_mem_filter hp),
                      hnddu1⟩
                  · have hw2 := uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfD2).2
                    exact uLitsWfB_eq_true_iff.2 ⟨fun p hp ↦ hw2.1 p (List.mem_of_mem_filter hp),
                      hnddu2⟩
                have hwfD : ldClauseWfB (Φ.restrict ρ) D = true := by
                  rw [ldClauseWfB_eq_true_iff]
                  refine ⟨fun l hl ↦ ?_, ?_, hwfDu⟩
                  · have h1 := hDsubE l hl
                    rw [restrictELits, List.mem_filter, Option.isNone_iff_eq_none] at h1
                    rw [PCNF.existVars_restrict, List.mem_filter, Option.isNone_iff_eq_none]
                    exact ⟨hwfCE.1 l h1.1, h1.2⟩
                  · rw [clauseNonTautB_eq_true_iff]
                    intro l hl hneg
                    exact (clauseNonTautB_eq_true_iff C.eLits).1 hwfCE.2.1 l
                      (List.mem_of_mem_filter (hDsubE l hl))
                      (List.mem_of_mem_filter (hDsubE (l.1, !l.2) hneg))
                rw [checkLDStepB_res]
                simp only [Bool.and_eq_true, decide_eq_true_eq, hwfD, true_and]
                rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hj₁,
                  List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hj₂]
                simp only [hpivNotE, hpivU', ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
                refine ⟨⟨hj₁, hj₂⟩, ⟨⟨⟨⟨⟨hallowU, hD1u⟩, hD2u⟩, rfl⟩, ?_⟩, rfl⟩⟩
                refine mergeULitsOkB_of_subclause hndu1 hndu2 hsubdu1 hsubdu2
                  (fun w hw1 _ hpr ↦ ?_) hok
                simp only [decide_eq_true_eq] at hpr ⊢
                rw [PCNF.vars_restrict]
                have hpivMem : pivot ∈ Φ.vars.filter fun v ↦ (ρ v).isNone := by
                  rw [← PCNF.vars_restrict, PCNF.mem_vars_iff]
                  obtain ⟨Z, hZ, hv⟩ := PCNF.mem_univVars_iff.1 hpivU'
                  exact ⟨(false, Z), hZ, hv⟩
                have hwMem : w ∈ Φ.vars.filter fun v ↦ (ρ v).isNone := by
                  obtain ⟨ew, hew⟩ := hw1
                  have hwu : w ∈ (Φ.restrict ρ).univVars :=
                    (uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfD1).2).1
                      (w, ew) (List.mem_of_mem_filter hew)
                  rw [← PCNF.vars_restrict, PCNF.mem_vars_iff]
                  obtain ⟨Z, hZ, hv⟩ := PCNF.mem_univVars_iff.1 hwu
                  exact ⟨(false, Z), hZ, hv⟩
                exact idxOf_filter_lt_of_idxOf_lt hwf.2.2.1 _ hpivMem hwMem hpr
              refine pushEntry (D, .res j₁ j₂ pivot) hnewStep hDsub (nodup_eraseDupsBy_beq _)
                ⟨by simp, by simp, ?_⟩
              intro a b p h'
              cases h'
              exact ⟨by omega, by omega, ls[i₁]'(h1k.trans hkLt), List.getElem_mem (h1k.trans hkLt),
                Or.inr ⟨.pos, by rw [← hC1eq]; exact (uLookup_eq_some_iff_of_nodup hndC1).1 hlu1⟩⟩
  obtain ⟨out, idxMap, houtD, houtLen, houtMeta, houtMap⟩ := hprefix ls.length le_rfl
  have hlastIdx : ls.length - 1 < ls.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one
  have hlastEq : (ls[ls.length - 1]).1 = LDClause.empty := by
    rw [← List.getD_eq_getElem _ _ hlastIdx]; exact hlast
  have hunsatLast : ¬ clauseSatBy (ls[ls.length - 1]).1 ρ := by
    simp [clauseSatBy, hlastEq]
  obtain ⟨j, hj, -, hsubLast⟩ := houtMap (ls.length - 1) hlastIdx hunsatLast
  have hDeEmpty : (out[j]).1.eLits = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun l hl ↦ ?_
    have := hsubLast.1 l hl
    simp [restrictELits, hlastEq] at this
  obtain ⟨ls', hls'D, hls'Ne, hls'Len, hls'Mem, hls'Last⟩ := houtD.reduce_to_empty hj hDeEmpty
  have hflat : (out[j]).1.uLits.length ≤ (ls.flatMap fun e ↦ e.1.uLits).length := by
    have hwfOj := houtD.clauseWfB hj
    have hndOj : ((out[j]).1.uLits.map Prod.fst).Nodup :=
      (uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfOj).2).2
    have hsubKeys : ∀ u ∈ (out[j]).1.uLits.map Prod.fst,
        u ∈ (ls.flatMap fun e ↦ e.1.uLits).map Prod.fst := by
      intro u hu
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu
      obtain ⟨e₀, he₀, f, hf⟩ := (houtMeta out[j] (List.getElem_mem hj)).2.2.1 p hp
      exact List.mem_map.2 ⟨(p.1, f), List.mem_flatMap.2 ⟨e₀, he₀, hf⟩, rfl⟩
    calc (out[j]).1.uLits.length
        = ((out[j]).1.uLits.map Prod.fst).length := (List.length_map _).symm
      _ ≤ ((ls.flatMap fun e ↦ e.1.uLits).map Prod.fst).length := by
          have := Finset.card_le_card (Finset.subset_iff.2 fun u hu ↦
            List.mem_toFinset.2 (hsubKeys u (List.mem_toFinset.1 hu)))
          rw [List.toFinset_card_of_nodup hndOj] at this
          exact this.trans (List.toFinset_card_le _)
      _ = (ls.flatMap fun e ↦ e.1.uLits).length := List.length_map _
  refine ⟨ls', checkLDDerivB_eq_true_iff.2 ⟨hwf', hls'Ne, hls'D, hls'Last⟩, by omega, ?_⟩
  intro e he
  obtain ⟨pos, hpos, rfl⟩ := List.getElem_of_mem he
  have hstepPos : checkLDStepB mode (Φ.restrict ρ) ls' pos ls'[pos] = true :=
    hls'D (ls'[pos], pos) (by rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hpos])
  rcases hls'Mem ls'[pos] (List.getElem_mem hpos) with h1 | ⟨he0, hu0, i, u, hstep, hiLen, f, hf⟩
  · obtain ⟨m0, m1, m2, m3, m4, m5⟩ := houtMeta ls'[pos] h1
    refine ⟨m0, m1, m2, m3, fun i u h' ↦ ?_, fun i₁ i₂ piv h' ↦ ?_⟩
    · obtain ⟨_, rest⟩ := m4 i u h'
      rw [show ls'[pos] = ((ls'[pos]).1, LDStep.univRed i u) from Prod.ext rfl h',
        checkLDStepB_univRed] at hstepPos
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hstepPos
      exact ⟨hstepPos.2.1.1.1.1.1.trans hpos, rest⟩
    · obtain ⟨_, _, rest⟩ := m5 i₁ i₂ piv h'
      rw [show ls'[pos] = ((ls'[pos]).1, LDStep.res i₁ i₂ piv) from Prod.ext rfl h',
        checkLDStepB_res] at hstepPos
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hstepPos
      exact ⟨hstepPos.2.1.1.trans hpos, hstepPos.2.1.2.trans hpos, rest⟩
  · refine ⟨by simp [he0], by simp [he0],
      fun p hp ↦ (houtMeta out[j] (List.getElem_mem hj)).2.2.1 p (hu0 p hp),
      (fun aIdx haIdx ↦ by rw [hstep] at haIdx; cases haIdx),
      (fun i' u' h' ↦ by
        rw [hstep] at h'; cases h'
        exact ⟨hiLen, (houtMeta out[j] (List.getElem_mem hj)).2.2.1 (u, f) hf⟩),
      (fun i₁ i₂ piv h' ↦ by rw [hstep] at h'; cases h')⟩

private theorem length_le_encList {α : Type*} (enc : α ↪ List Bool) :
    ∀ l : List α, l.length ≤ (encList enc l).length
  | [] => by simp
  | a :: t => by
    have ih := length_le_encList enc t
    simp only [List.length_cons, encList_cons, List.length_append, length_frame]
    omega

private theorem length_mem_le_encList {α : Type*} (enc : α ↪ List Bool) :
    ∀ {l : List α} {a : α}, a ∈ l → (enc a).length ≤ (encList enc l).length
  | [], _, h => by simp at h
  | x :: t, a, h => by
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.1 h with rfl | ht
    · omega
    · have ih := length_mem_le_encList enc ht; omega

private theorem length_flatMap_le_encList {α β : Type*} (enc : α ↪ List Bool) (f : α → List β)
    (hf : ∀ a, (f a).length ≤ (enc a).length) :
    ∀ l : List α, (l.flatMap f).length ≤ (encList enc l).length
  | [] => by simp
  | a :: t => by
    have ih := length_flatMap_le_encList enc f hf t
    have ha := hf a
    simp only [List.flatMap_cons, List.length_append, encList_cons, length_frame]
    omega

/-- Polynomial bit-length certificate bound for existential restriction closure of every `LDMode`
calculus. -/
theorem exists_restrict_ldDeriv_poly (mode : LDMode) :
    ∃ q : Polynomial ℕ,
      ∀ Φ ∈ FalsePCNF, ∀ ls : List (LDClause × LDStep), ∀ ρ : ℕ → Option Bool,
        Φ.IsExistRestriction ρ →
        checkLDDerivB mode Φ ls = true →
        ∃ ls' : List (LDClause × LDStep),
          checkLDDerivB mode (Φ.restrict ρ) ls' = true ∧
          (encList encLDEntry ls').length ≤ q.eval (encList encLDEntry ls).length := by
  refine ⟨.C 256 * .X ^ 3 + .C 256 * .X ^ 2 + .C 256 * .X + 64,
    fun Φ hΦ ls ρ hρ hls ↦ ?_⟩
  obtain ⟨ls', hls', hlen, hmeta⟩ := restrict_ldDeriv hΦ.1 hρ hls
  refine ⟨ls', hls', ?_⟩
  set L := (encList encLDEntry ls).length
  have hwf' := (checkLDDerivB_eq_true_iff.1 hls').1
  have hderiv' := (checkLDDerivB_eq_true_iff.1 hls').2.2.1
  have hlsLen : ls.length ≤ L := length_le_encList encLDEntry ls
  have hflatE : (ls.flatMap fun e ↦ e.1.eLits).length ≤ L :=
    length_flatMap_le_encList encLDEntry (fun e ↦ e.1.eLits) (fun e ↦ by
      have h1 := length_le_encList (encPair encNat encBool) e.1.eLits
      change e.1.eLits.length ≤ (encClause encNat e.1.eLits).length at h1
      have h2 : (encLDClause e.1).length =
          2 * (encClause encNat e.1.eLits).length + 1 +
            (encList (encPair encNat encUnivEntry) e.1.uLits).length :=
        length_encPair (e.1.eLits, e.1.uLits)
      have h3 : (encLDEntry e).length =
          2 * (encLDClause e.1).length + 1 + (encLDStep e.2).length := length_encPair e
      omega) ls
  have hflatU : (ls.flatMap fun e ↦ e.1.uLits).length ≤ L :=
    length_flatMap_le_encList encLDEntry (fun e ↦ e.1.uLits) (fun e ↦ by
      have h1 := length_le_encList (encPair encNat encUnivEntry) e.1.uLits
      have h2 : (encLDClause e.1).length =
          2 * (encClause encNat e.1.eLits).length + 1 +
            (encList (encPair encNat encUnivEntry) e.1.uLits).length :=
        length_encPair (e.1.eLits, e.1.uLits)
      have h3 : (encLDEntry e).length =
          2 * (encLDClause e.1).length + 1 + (encLDStep e.2).length := length_encPair e
      omega) ls
  have hls'Len : ls'.length ≤ 2 * L := by omega
  have hnatE : ∀ e₀ ∈ ls, ∀ l ∈ e₀.1.eLits, (encNat l.1).length ≤ L := by
    intro e₀ he₀ l hl
    have h1 := length_mem_le_encList encLDEntry he₀
    have h2 := length_mem_le_encList (encPair encNat encBool) hl
    change (encPair encNat encBool l).length ≤ (encClause encNat e₀.1.eLits).length at h2
    have h3 : (encLDClause e₀.1).length =
        2 * (encClause encNat e₀.1.eLits).length + 1 +
          (encList (encPair encNat encUnivEntry) e₀.1.uLits).length :=
      length_encPair (e₀.1.eLits, e₀.1.uLits)
    have h4 : (encLDEntry e₀).length =
        2 * (encLDClause e₀.1).length + 1 + (encLDStep e₀.2).length := length_encPair e₀
    have h5 : (encPair encNat encBool l).length =
        2 * (encNat l.1).length + 1 + (encBool l.2).length := length_encPair l
    omega
  have hnatU : ∀ e₀ ∈ ls, ∀ p ∈ e₀.1.uLits, (encNat p.1).length ≤ L := by
    intro e₀ he₀ p hp
    have h1 := length_mem_le_encList encLDEntry he₀
    have h2 := length_mem_le_encList (encPair encNat encUnivEntry) hp
    have h3 : (encLDClause e₀.1).length =
        2 * (encClause encNat e₀.1.eLits).length + 1 +
          (encList (encPair encNat encUnivEntry) e₀.1.uLits).length :=
      length_encPair (e₀.1.eLits, e₀.1.uLits)
    have h4 : (encLDEntry e₀).length =
        2 * (encLDClause e₀.1).length + 1 + (encLDStep e₀.2).length := length_encPair e₀
    have h5 : (encPair encNat encUnivEntry p).length =
        2 * (encNat p.1).length + 1 + (encUnivEntry p.2).length := length_encPair p
    omega
  have hentry : ∀ e ∈ ls', (encLDEntry e).length ≤ 24 * L ^ 2 + 47 * L + 11 := by
    intro e he
    obtain ⟨m0, m1, m2, m3, m4, m5⟩ := hmeta e he
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he
    have hwfE := hderiv'.clauseWfB hidx
    have hndU : (ls'[idx].1.uLits.map Prod.fst).Nodup :=
      (uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfE).2).2
    have heLen : ls'[idx].1.eLits.length ≤ L := by
      have hsub : ls'[idx].1.eLits.toFinset ⊆ (ls.flatMap fun e₀ ↦ e₀.1.eLits).toFinset := by
        intro l hl
        obtain ⟨e₀, he₀, hl₀⟩ := m1 l (List.mem_toFinset.1 hl)
        exact List.mem_toFinset.2 (List.mem_flatMap.2 ⟨e₀, he₀, hl₀⟩)
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup m0] at hcard
      exact (hcard.trans (List.toFinset_card_le _)).trans hflatE
    have huLen : ls'[idx].1.uLits.length ≤ L := by
      have hsub : (ls'[idx].1.uLits.map Prod.fst).toFinset ⊆
          ((ls.flatMap fun e₀ ↦ e₀.1.uLits).map Prod.fst).toFinset := by
        intro u hu
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hu)
        obtain ⟨e₀, he₀, f, hf⟩ := m2 p hp
        exact List.mem_toFinset.2 (List.mem_map.2 ⟨(p.1, f), List.mem_flatMap.2 ⟨e₀, he₀, hf⟩, rfl⟩)
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hndU] at hcard
      calc ls'[idx].1.uLits.length = (ls'[idx].1.uLits.map Prod.fst).length :=
            (List.length_map _).symm
        _ ≤ ((ls.flatMap fun e₀ ↦ e₀.1.uLits).map Prod.fst).length :=
            hcard.trans (List.toFinset_card_le _)
        _ = (ls.flatMap fun e₀ ↦ e₀.1.uLits).length := List.length_map _
        _ ≤ L := hflatU
    have heEnc : (encClause encNat ls'[idx].1.eLits).length ≤ L * (4 * L + 5) := by
      refine (length_encList_le (encPair encNat encBool) _ (b := 2 * L + 2) fun l hl ↦ ?_).trans
        (by rw [show 2 * (2 * L + 2) + 1 = 4 * L + 5 by omega]; exact Nat.mul_le_mul_right _ heLen)
      obtain ⟨e₀, he₀, hl₀⟩ := m1 l hl
      have hn := hnatE e₀ he₀ l hl₀
      have hb : (encBool l.2).length = 1 := by simp [encBool_apply]
      rw [length_encPair, hb]; omega
    have huEnc : (encList (encPair encNat encUnivEntry) ls'[idx].1.uLits).length ≤
      L * (4 * L + 7) := by
      refine (length_encList_le (encPair encNat encUnivEntry) _ (b :=
        2 * L + 3) fun p hp ↦ ?_).trans
        (by rw [show 2 * (2 * L + 3) + 1 = 4 * L + 7 by omega]; exact Nat.mul_le_mul_right _ huLen)
      obtain ⟨e₀, he₀, f, hf⟩ := m2 p hp
      have hn : (encNat p.1).length ≤ L := hnatU e₀ he₀ (p.1, f) hf
      have hu := length_encUnivEntry_le p.2
      rw [length_encPair]; omega
    have hCenc : (encLDClause ls'[idx].1).length ≤ 12 * L ^ 2 + 17 * L + 1 := by
      have hC : (encLDClause ls'[idx].1).length =
          2 * (encClause encNat ls'[idx].1.eLits).length + 1 +
            (encList (encPair encNat encUnivEntry) ls'[idx].1.uLits).length :=
        length_encPair (ls'[idx].1.eLits, ls'[idx].1.uLits)
      nlinarith
    have hSenc : (encLDStep ls'[idx].2).length ≤ 13 * L + 8 := by
      cases hs : ls'[idx].2 with
      | axiomIdx a =>
        obtain ⟨e₀, he₀, a₀, ha₀, hale⟩ := m3 a hs
        have h1 := length_mem_le_encList encLDEntry he₀
        have h2 : (encLDEntry e₀).length =
            2 * (encLDClause e₀.1).length + 1 + (encLDStep e₀.2).length := length_encPair e₀
        have h3 : (encLDStep e₀.2).length = (encNat a₀).length + 1 := by
          rw [ha₀, length_encLDStep_axiomIdx]
        have h4 : (encLDStep (.axiomIdx a)).length = (encNat a).length + 1 :=
          length_encLDStep_axiomIdx a
        have h5 := length_encNat_le_of_le hale
        omega
      | univRed i u =>
        obtain ⟨hi, e₀, he₀, f, hf⟩ := m4 i u hs
        have h1 : (encNat i).length ≤ 2 * L := (length_encNat_le i).trans (by omega)
        have h2 : (encNat u).length ≤ L := hnatU e₀ he₀ (u, f) hf
        have h3 := length_encLDStep_univRed i u
        omega
      | res i₁ i₂ piv =>
        obtain ⟨h1, h2, e₀, he₀, hmem⟩ := m5 i₁ i₂ piv hs
        have hi1 : (encNat i₁).length ≤ 2 * L := (length_encNat_le i₁).trans (by omega)
        have hi2 : (encNat i₂).length ≤ 2 * L := (length_encNat_le i₂).trans (by omega)
        have hpiv : (encNat piv).length ≤ L := by
          rcases hmem with ⟨b, hb⟩ | ⟨f, hf⟩
          · exact hnatE e₀ he₀ (piv, b) hb
          · exact hnatU e₀ he₀ (piv, f) hf
        have h3 := length_encLDStep_res i₁ i₂ piv
        omega
    have hE : (encLDEntry ls'[idx]).length =
        2 * (encLDClause ls'[idx].1).length + 1 + (encLDStep ls'[idx].2).length :=
      length_encPair ls'[idx]
    nlinarith
  have htot := (length_encList_le encLDEntry ls' hentry).trans (Nat.mul_le_mul_right _ hls'Len)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  nlinarith

end PrenexQBF
end PaperLib

