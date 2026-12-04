module

public import PaperLib.Computability.ProofComplexity.InstantiationResolution.Basic
import Mathlib.Data.List.GetD
import PaperLib.Computability.ProofComplexity.LongDistanceResolution.Basic

/-!
# Strict Annotation Refinement and Clause Collapse for `IRM`

This module develops the strict annotation refinement relation `AnnRefinesStrict` on `IRM`
annotations, its compatibility with instantiation (`annInstAux`), merging (`annMergeAux`), and
`*`-free extraction (`starFreePairs`), and the `collapseToTarget` merge-normalization lemma used
in existential restriction closure of `IRM`, all under standard Lean axioms.

## Main definitions

* `PaperLib.PrenexQBF.AnnRefinesStrict`: strict annotation refinement preserving `*`-free
  entries and allowing arbitrary refinement beneath `*`.
* `PaperLib.PrenexQBF.AtMostOnePerTarget`: uniqueness of refiners per target literal.

## Main results

* `PaperLib.PrenexQBF.annRefinesStrict_annMergeAux`,
  `PaperLib.PrenexQBF.annRefinesStrict_annInstAux`: compatibility of strict refinement with
  merging and instantiation.
* `PaperLib.PrenexQBF.collapseToTarget`: bounded merge-collapse establishing
  `AtMostOnePerTarget`.

## References

* O. Beyersdorff, L. Chew, and M. Janota, "New resolution-based QBF calculi and their proof
  complexity", *ACM Transactions on Computation Theory* 11(4):26:1–26:42, 2019,
  doi:10.1145/3352155.
-/

public section

namespace PaperLib
namespace PrenexQBF

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Strict annotation refinement and helper lemmas -/

/-- Strict annotation refinement: every key agrees with `ξ₂`, unless `ξ₂` maps it to `.star`. -/
@[expose] def AnnRefinesStrict (ξ₁ ξ₂ : Ann) : Prop :=
  ∀ u : ℕ, annLookup ξ₁ u = annLookup ξ₂ u ∨ annLookup ξ₂ u = some .star

@[simp] theorem annRefinesStrict_refl (ξ : Ann) : AnnRefinesStrict ξ ξ :=
  fun _ ↦ Or.inl rfl

theorem annRefinesStrict_trans {ξ₁ ξ₂ ξ₃ : Ann}
    (h12 : AnnRefinesStrict ξ₁ ξ₂) (h23 : AnnRefinesStrict ξ₂ ξ₃) :
    AnnRefinesStrict ξ₁ ξ₃ := by
  intro u
  rcases h23 u with h2 | h3
  · rcases h12 u with h1 | hs
    · exact Or.inl (h1.trans h2)
    · exact Or.inr (h2 ▸ hs)
  · exact Or.inr h3

theorem nodup_map_fst_annInstAux {Φ : PCNF} {x : ℕ} {ξ τ : Ann}
    (hndξ : (ξ.map Prod.fst).Nodup) (hndτ : (τ.map Prod.fst).Nodup) :
    ((annInstAux Φ x ξ τ).map Prod.fst).Nodup := by
  rw [map_fst_annInstAux, List.nodup_append]
  refine ⟨hndξ, hndτ.sublist (List.filter_sublist.map Prod.fst), fun a ha b hb heq ↦ ?_⟩
  subst heq
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
  rw [List.mem_filter] at hq
  obtain ⟨p, hp, hpq⟩ := List.mem_map.1 ha
  have := hq.2
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at this
  exact this.2 p hp (beq_iff_eq.2 hpq)

theorem annLookup_annInstAux {Φ : PCNF} {x : ℕ} {ξ τ : Ann}
    (hndξ : (ξ.map Prod.fst).Nodup) (hndτ : (τ.map Prod.fst).Nodup) (u : ℕ) :
    annLookup (annInstAux Φ x ξ τ) u =
      match annLookup ξ u with
      | some v => some v
      | none => if u ∈ Φ.univVars ∧ Φ.Precedes u x then annLookup τ u else none := by
  have hndI := nodup_map_fst_annInstAux (Φ := Φ) (x := x) hndξ hndτ
  cases hlu : annLookup ξ u with
  | some v =>
    have hmem : (u, v) ∈ ξ := (annLookup_eq_some_iff_of_nodup hndξ).1 hlu
    exact (annLookup_eq_some_iff_of_nodup hndI).2 (mem_annInstAux_iff.2 (Or.inl hmem))
  | none =>
    have hnot : ∀ v, (u, v) ∉ ξ := annLookup_eq_none_iff.1 hlu
    split_ifs with hcond
    · cases hτ : annLookup τ u with
      | some v =>
        have hmem : (u, v) ∈ τ := (annLookup_eq_some_iff_of_nodup hndτ).1 hτ
        exact (annLookup_eq_some_iff_of_nodup hndI).2
          (mem_annInstAux_iff.2 (Or.inr ⟨hmem, hcond.1, hcond.2, hnot⟩))
      | none =>
        have hnotτ : ∀ v, (u, v) ∉ τ := annLookup_eq_none_iff.1 hτ
        refine annLookup_eq_none_iff.2 fun v hv ↦ ?_
        rcases mem_annInstAux_iff.1 hv with h1 | ⟨h2, _, _, _⟩
        · exact hnot v h1
        · exact hnotτ v h2
    · refine annLookup_eq_none_iff.2 fun v hv ↦ ?_
      rcases mem_annInstAux_iff.1 hv with h1 | ⟨_, huU, hpr, _⟩
      · exact hnot v h1
      · exact hcond ⟨huU, hpr⟩

theorem nodup_map_fst_annMergeAux {ξ₁ ξ₂ : Ann}
    (hnd₁ : (ξ₁.map Prod.fst).Nodup) (hnd₂ : (ξ₂.map Prod.fst).Nodup) :
    ((annMergeAux ξ₁ ξ₂).map Prod.fst).Nodup := by
  rw [map_fst_annMergeAux, List.nodup_append]
  refine ⟨hnd₁, hnd₂.sublist (List.filter_sublist.map Prod.fst), fun a ha b hb heq ↦ ?_⟩
  subst heq
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
  rw [List.mem_filter] at hq
  obtain ⟨p, hp, hpq⟩ := List.mem_map.1 ha
  have := hq.2
  simp only [Bool.not_eq_true', List.any_eq_false] at this
  exact this p hp (beq_iff_eq.2 hpq)

theorem annLookup_annMergeAux {ξ₁ ξ₂ : Ann}
    (hnd₁ : (ξ₁.map Prod.fst).Nodup) (hnd₂ : (ξ₂.map Prod.fst).Nodup) (u : ℕ) :
    annLookup (annMergeAux ξ₁ ξ₂) u =
      match annLookup ξ₁ u, annLookup ξ₂ u with
      | none, none => none
      | some v₁, some v₂ => some (v₁.merge v₂)
      | _, _ => some .star := by
  have hndM := nodup_map_fst_annMergeAux hnd₁ hnd₂
  cases h1 : annLookup ξ₁ u with
  | none =>
    have hn1 := annLookup_eq_none_iff.1 h1
    cases h2 : annLookup ξ₂ u with
    | none =>
      have hn2 := annLookup_eq_none_iff.1 h2
      refine annLookup_eq_none_iff.2 fun v hv ↦ ?_
      rcases (mem_annMergeAux_iff hnd₁ hnd₂).1 hv with ⟨v₁, hv₁, _⟩ | ⟨_, ⟨v₂, hv₂⟩, _⟩
      · exact hn1 v₁ hv₁
      · exact hn2 v₂ hv₂
    | some v₂ =>
      have hm2 := (annLookup_eq_some_iff_of_nodup hnd₂).1 h2
      exact (annLookup_eq_some_iff_of_nodup hndM).2
        ((mem_annMergeAux_iff hnd₁ hnd₂).2 (Or.inr ⟨hn1, ⟨v₂, hm2⟩, rfl⟩))
  | some v₁ =>
    have hm1 := (annLookup_eq_some_iff_of_nodup hnd₁).1 h1
    cases h2 : annLookup ξ₂ u with
    | none =>
      have hn2 := annLookup_eq_none_iff.1 h2
      exact (annLookup_eq_some_iff_of_nodup hndM).2
        ((mem_annMergeAux_iff hnd₁ hnd₂).2 (Or.inl ⟨v₁, hm1, Or.inr ⟨hn2, rfl⟩⟩))
    | some v₂ =>
      have hm2 := (annLookup_eq_some_iff_of_nodup hnd₂).1 h2
      exact (annLookup_eq_some_iff_of_nodup hndM).2
        ((mem_annMergeAux_iff hnd₁ hnd₂).2 (Or.inl ⟨v₁, hm1, Or.inl ⟨v₂, hm2, rfl⟩⟩))

theorem annRefinesStrict_annMergeAux_self {q₁ q₂ p : Ann}
    (hnd1 : (q₁.map Prod.fst).Nodup) (hnd2 : (q₂.map Prod.fst).Nodup)
    (h1 : AnnRefinesStrict q₁ p) (h2 : AnnRefinesStrict q₂ p) :
    AnnRefinesStrict (annMergeAux q₁ q₂) p := by
  intro u
  rw [annLookup_annMergeAux hnd1 hnd2 u]
  rcases h1 u with h1' | hs
  · rcases h2 u with h2' | hs
    · rw [h1', h2']
      cases hp : annLookup p u with
      | none => exact Or.inl rfl
      | some v =>
        cases v with
        | const c => exact Or.inl (by simp)
        | star => exact Or.inr rfl
    · exact Or.inr hs
  · exact Or.inr hs

theorem annRefinesStrict_annMergeAux {q₁ q₂ p₁ p₂ : Ann}
    (hndq1 : (q₁.map Prod.fst).Nodup) (hndq2 : (q₂.map Prod.fst).Nodup)
    (hndp1 : (p₁.map Prod.fst).Nodup) (hndp2 : (p₂.map Prod.fst).Nodup)
    (h1 : AnnRefinesStrict q₁ p₁) (h2 : AnnRefinesStrict q₂ p₂) :
    AnnRefinesStrict (annMergeAux q₁ q₂) (annMergeAux p₁ p₂) := by
  intro u
  rw [annLookup_annMergeAux hndq1 hndq2 u, annLookup_annMergeAux hndp1 hndp2 u]
  rcases h1 u with h1' | hs1 <;> rcases h2 u with h2' | hs2
  · rw [h1', h2']; exact Or.inl rfl
  · rw [hs2]
    cases annLookup p₁ u with
    | none => exact Or.inr rfl
    | some v₁ =>
      cases v₁ <;> exact Or.inr (by simp)
  · rw [hs1]
    cases annLookup p₂ u with
    | none => exact Or.inr rfl
    | some v₂ =>
      cases v₂ <;> exact Or.inr (by simp)
  · rw [hs1, hs2]; exact Or.inr (by simp)

theorem annRefinesStrict_annInstAux {Φ Φ' : PCNF} {x : ℕ} {q p τ₁ τ₂ : Ann}
    (hndq : (q.map Prod.fst).Nodup) (hndp : (p.map Prod.fst).Nodup)
    (hnd1 : (τ₁.map Prod.fst).Nodup) (hnd2 : (τ₂.map Prod.fst).Nodup)
    (hU : ∀ u, u ∈ Φ'.univVars ↔ u ∈ Φ.univVars)
    (hP : ∀ u, u ∈ Φ.univVars → (Φ'.Precedes u x ↔ Φ.Precedes u x))
    (hqp : AnnRefinesStrict q p) (hτ : AnnRefinesStrict τ₁ τ₂) :
    AnnRefinesStrict (annInstAux Φ' x q τ₁) (annInstAux Φ x p τ₂) := by
  intro u
  rw [annLookup_annInstAux hndq hnd1 u, annLookup_annInstAux hndp hnd2 u]
  rcases hqp u with heq | hs
  · rw [heq]
    cases annLookup p u with
    | some v => exact Or.inl rfl
    | none =>
      by_cases hu : u ∈ Φ.univVars ∧ Φ.Precedes u x
      · have hu' : u ∈ Φ'.univVars ∧ Φ'.Precedes u x :=
          ⟨(hU u).2 hu.1, (hP u hu.1).2 hu.2⟩
        simp only [hu', hu]
        exact hτ u
      · have hu' : ¬ (u ∈ Φ'.univVars ∧ Φ'.Precedes u x) := fun h ↦
          hu ⟨(hU u).1 h.1, (hP u ((hU u).1 h.1)).1 h.2⟩
        simp [hu', hu]
  · rw [hs]; exact Or.inr rfl

/-- Extract the `*`-free Boolean pairs from an annotation `ξ`. -/
@[expose] def starFreePairs (ξ : Ann) : List (ℕ × Bool) :=
  ξ.filterMap fun p ↦ match p.2 with
    | .const c => some (p.1, c)
    | .star => none

/-- `starFreePairs` of the empty annotation is empty. -/
@[simp] theorem starFreePairs_nil : starFreePairs [] = [] := rfl

theorem nodup_map_fst_starFreePairs {ξ : Ann} (hnd : (ξ.map Prod.fst).Nodup) :
    ((starFreePairs ξ).map Prod.fst).Nodup := by
  have hsub : ((starFreePairs ξ).map Prod.fst).Sublist (ξ.map Prod.fst) := by
    clear hnd
    unfold starFreePairs
    induction ξ with
    | nil => exact List.Sublist.slnil
    | cons p t ih =>
      rcases p with ⟨u, v⟩
      cases v with
      | const c => simpa using List.Sublist.cons_cons u ih
      | star => simpa using List.Sublist.cons u ih
  exact hnd.sublist hsub

theorem annRefinesStrict_starFreePairs (ξ : Ann) (hnd : (ξ.map Prod.fst).Nodup) :
    AnnRefinesStrict ((starFreePairs ξ).map fun q ↦ (q.1, AnnVal.const q.2)) ξ := by
  intro u
  have hnd' : (((starFreePairs ξ).map fun q ↦ (q.1, AnnVal.const q.2)).map Prod.fst).Nodup := by
    rw [List.map_map]; exact nodup_map_fst_starFreePairs hnd
  cases h : annLookup ξ u with
  | none =>
    left
    refine annLookup_eq_none_iff.2 fun v hv ↦ ?_
    obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hv
    obtain ⟨p, hp, hpf⟩ := List.mem_filterMap.1 hq
    cases hpv : p.2 with
    | star => simp [hpv] at hpf
    | const c =>
      simp only [hpv, Option.some.injEq] at hpf
      have hpu : p.1 = u := (congrArg Prod.fst hpf).trans (congrArg Prod.fst hqe)
      exact annLookup_eq_none_iff.1 h p.2 (hpu ▸ hp)
  | some v =>
    cases v with
    | star => exact Or.inr rfl
    | const c =>
      left
      have hmem : (u, AnnVal.const c) ∈ ξ := (annLookup_eq_some_iff_of_nodup hnd).1 h
      refine (annLookup_eq_some_iff_of_nodup hnd').2 (List.mem_map.2 ⟨(u, c), ?_, rfl⟩)
      exact List.mem_filterMap.2 ⟨(u, AnnVal.const c), hmem, rfl⟩

theorem mem_starFreePairs_imp {ξ : Ann} {u : ℕ} {c : Bool}
    (h : (u, c) ∈ starFreePairs ξ) : (u, AnnVal.const c) ∈ ξ := by
  obtain ⟨p, hp, hpf⟩ := List.mem_filterMap.1 h
  cases hpv : p.2 with
  | star => simp [hpv] at hpf
  | const b =>
    simp only [hpv, Option.some.injEq] at hpf
    rcases p with ⟨u', v'⟩
    dsimp only at hpv hpf
    have : u' = u ∧ b = c := Prod.mk.inj hpf
    subst hpv; rw [this.1, this.2] at hp; exact hp

theorem length_starFreePairs_le (ξ : Ann) : (starFreePairs ξ).length ≤ ξ.length := by
  unfold starFreePairs
  exact List.length_filterMap_le _ _

/-- `AtMostOnePerTarget D T` asserts that no two distinct indices of `D` refine the same entry of
target clause `T`. -/
@[expose] def AtMostOnePerTarget (D T : IRMClause) : Prop :=
  ∀ (j₁ j₂ : ℕ) (h₁ : j₁ < D.length) (h₂ : j₂ < D.length) (p : IRMLit),
    p ∈ T → (D[j₁]).1 = p.1 → (D[j₂]).1 = p.1 →
    AnnRefinesStrict (D[j₁]).2 p.2 → AnnRefinesStrict (D[j₂]).2 p.2 → j₁ = j₂

theorem length_le_of_atMostOnePerTarget {D T : IRMClause}
    (hcov : ∀ q ∈ D, ∃ p ∈ T, q.1 = p.1 ∧ AnnRefinesStrict q.2 p.2)
    (huniq : AtMostOnePerTarget D T) : D.length ≤ T.length := by
  have hex : ∀ j : Fin D.length, ∃ i : Fin T.length,
      (D[j.val]).1 = (T[i.val]).1 ∧ AnnRefinesStrict (D[j.val]).2 (T[i.val]).2 := by
    intro j
    obtain ⟨p, hp, hl, ha⟩ := hcov D[j.val] (List.getElem_mem j.isLt)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact ⟨⟨i, hi⟩, hl, ha⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 := hf a
    have h2 := hf b
    rw [hab] at h1
    exact Fin.ext (huniq a.val b.val a.isLt b.isLt T[(f b).val] (List.getElem_mem (f b).isLt)
      h1.1 h2.1 h1.2 h2.2)
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hinj

/-- Collapse `out[idx]` via at most `D.length` `.merge` steps so that `AtMostOnePerTarget` holds
against `T`, preserving all refinement and metadata invariants. -/
theorem collapseToTarget {Φ' : PCNF} (ρ : ℕ → Option Bool)
    (Ukeys : ℕ → Prop) (Ekeys : Literal ℕ → Prop)
    (out : List (IRMClause × IRMStep)) (hout : IsIRMDeriv Φ' out)
    (idx : ℕ) (hidx : idx < out.length) (T : IRMClause)
    (hρ : ∀ q ∈ (out[idx]).1, ρ q.1.1 = none)
    (hcov : ∀ q ∈ (out[idx]).1, ∃ p ∈ T, q.1 = p.1 ∧ AnnRefinesStrict q.2 p.2)
    (hE : ∀ q ∈ (out[idx]).1, Ekeys q.1)
    (hU : ∀ q ∈ (out[idx]).1, ∀ r ∈ q.2, Ukeys r.1) :
    ∃ (out' : List (IRMClause × IRMStep)) (resIdx : ℕ),
      IsIRMDeriv Φ' out' ∧ ∃ (hle : out.length ≤ out'.length),
      out'.length ≤ out.length + (out[idx]).1.length ∧
      ∃ (hres : resIdx < out'.length),
      (∀ (i : ℕ) (hi : i < out.length), out'[i]'(hi.trans_le hle) = out[i]) ∧
      (∀ (i : ℕ) (hi : i < out'.length), out.length ≤ i →
        (out'[i]).1.length ≤ (out[idx]).1.length ∧
        (∀ q ∈ (out'[i]).1, Ekeys q.1 ∧ ∀ r ∈ q.2, Ukeys r.1) ∧
        (∃ a b c, (out'[i]).2 = .merge a b c ∧ a < i ∧ b < (out[idx]).1.length ∧
          c < (out[idx]).1.length)) ∧
      (∀ q ∈ (out'[resIdx]'hres).1, ρ q.1.1 = none) ∧
      (∀ q ∈ (out'[resIdx]'hres).1, ∃ p ∈ T, q.1 = p.1 ∧ AnnRefinesStrict q.2 p.2) ∧
      AtMostOnePerTarget (out'[resIdx]'hres).1 T := by
  suffices ∀ (m : ℕ) (out : List (IRMClause × IRMStep)) (hout : IsIRMDeriv Φ' out)
      (idx : ℕ) (hidx : idx < out.length), (out[idx]).1.length = m →
      (∀ q ∈ (out[idx]).1, ρ q.1.1 = none) →
      (∀ q ∈ (out[idx]).1, ∃ p ∈ T, q.1 = p.1 ∧ AnnRefinesStrict q.2 p.2) →
      (∀ q ∈ (out[idx]).1, Ekeys q.1) →
      (∀ q ∈ (out[idx]).1, ∀ r ∈ q.2, Ukeys r.1) →
      ∃ (out' : List (IRMClause × IRMStep)) (resIdx : ℕ),
        IsIRMDeriv Φ' out' ∧ ∃ (hle : out.length ≤ out'.length), out'.length ≤ out.length + m ∧
        ∃ (hres : resIdx < out'.length),
        (∀ (i : ℕ) (hi : i < out.length), out'[i]'(hi.trans_le hle) = out[i]) ∧
        (∀ (i : ℕ) (hi : i < out'.length), out.length ≤ i →
          (out'[i]).1.length ≤ m ∧
          (∀ q ∈ (out'[i]).1, Ekeys q.1 ∧ ∀ r ∈ q.2, Ukeys r.1) ∧
          (∃ a b c, (out'[i]).2 = .merge a b c ∧ a < i ∧ b < m ∧ c < m)) ∧
        (∀ q ∈ (out'[resIdx]'hres).1, ρ q.1.1 = none) ∧
        (∀ q ∈ (out'[resIdx]'hres).1, ∃ p ∈ T, q.1 = p.1 ∧ AnnRefinesStrict q.2 p.2) ∧
        AtMostOnePerTarget (out'[resIdx]'hres).1 T from
    this (out[idx]).1.length out hout idx hidx rfl hρ hcov hE hU
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro out hout idx hidx hm hρ hcov hE hU
    set D := (out[idx]).1
    by_cases huniq : AtMostOnePerTarget D T
    · exact ⟨out, idx, hout, le_rfl, by omega, hidx, fun _ _ ↦ rfl,
        fun _ hi hge ↦ by omega, hρ, hcov, huniq⟩
    · unfold AtMostOnePerTarget at huniq
      push Not at huniq
      obtain ⟨j₁, j₂, hj1, hj2, p, hpT, hl1, hl2, ha1, ha2, hne12⟩ := huniq
      set q₁ := D[j₁]
      set q₂ := D[j₂]
      set D₁ := (removeAtTwoIdx D j₁ j₂ ++ [(q₁.1, annMergeAux q₁.2 q₂.2)]).eraseDupsBy (· == ·)
      have hwfD := hout.clauseWfB hidx
      have hwfQ1 : annWfB Φ' q₁.1.1 q₁.2 = true :=
        (Eq.mp (Bool.and_eq_true _ _) (List.all_eq_true.1 hwfD _ (List.getElem_mem hj1))).2
      have hwfQ2 : annWfB Φ' q₁.1.1 q₂.2 = true := by
        rw [hl1, ← hl2]
        exact (Eq.mp (Bool.and_eq_true _ _) (List.all_eq_true.1 hwfD _ (List.getElem_mem hj2))).2
      have hnd1 := (annWfB_eq_true_iff.1 hwfQ1).2
      have hnd2 := (annWfB_eq_true_iff.1 hwfQ2).2
      have hwfD1 : irmClauseWfB Φ' D₁ = true := by
        rw [irmClauseWfB_eq_true_iff]
        intro q hq
        rw [mem_eraseDupsBy_beq, List.mem_append, List.mem_singleton] at hq
        rcases hq with hrem | rfl
        · obtain ⟨j, hj, _, _, rfl⟩ := mem_removeAtTwoIdx_iff.1 hrem
          exact irmClauseWfB_eq_true_iff.1 hwfD _ (List.getElem_mem hj)
        · exact ⟨(irmClauseWfB_eq_true_iff.1 hwfD _ (List.getElem_mem hj1)).1,
            annWfB_annMergeAux hwfQ1 hwfQ2⟩
      have hstep : checkIRMStepB Φ' (out ++ [(D₁, .merge idx j₁ j₂)]) out.length
          (D₁, .merge idx j₁ j₂) = true := by
        rw [checkIRMStepB_merge]
        simp only [Bool.and_eq_true, decide_eq_true_eq, hwfD1, true_and]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hidx,
          List.getD_eq_getElem _ _ hj1, List.getD_eq_getElem _ _ hj2]
        exact ⟨⟨⟨⟨⟨hidx, hj1⟩, hj2⟩, hne12⟩, hl1.trans hl2.symm⟩, rfl⟩
      have hD1len : D₁.length < m := by
        have hED : ∀ (r : IRMLit → IRMLit → Bool) (l : List IRMLit),
            (l.eraseDupsBy r).length ≤ l.length := fun r l ↦ by
          induction hn : l.length using Nat.strongRecOn generalizing l with
          | ind n ih =>
            cases l with
            | nil => simp
            | cons a t =>
              simp only [List.length_cons] at hn
              rw [List.eraseDupsBy_cons, List.length_cons]
              have hlt : (t.filter fun b ↦ decide (r b a = false)).length < n :=
                (List.length_filter_le _ _).trans_lt (by omega)
              rw [← hn]
              exact Nat.succ_le_succ ((ih _ hlt _ rfl).trans (List.length_filter_le _ _))
        have h1 : D₁.length ≤ (removeAtTwoIdx D j₁ j₂ ++ [(q₁.1, annMergeAux q₁.2 q₂.2)]).length :=
          hED _ _
        have hremLen := length_removeAtTwoIdx_add_two_le hj1 hj2 hne12
        simp only [List.length_append, List.length_singleton] at h1
        omega
      have hD1ρ : ∀ q ∈ D₁, ρ q.1.1 = none := by
        intro q hq
        rw [mem_eraseDupsBy_beq, List.mem_append, List.mem_singleton] at hq
        rcases hq with hrem | rfl
        · obtain ⟨j, hj, _, _, rfl⟩ := mem_removeAtTwoIdx_iff.1 hrem
          exact hρ _ (List.getElem_mem hj)
        · exact hρ q₁ (List.getElem_mem hj1)
      have hD1cov : ∀ q ∈ D₁, ∃ p' ∈ T, q.1 = p'.1 ∧ AnnRefinesStrict q.2 p'.2 := by
        intro q hq
        rw [mem_eraseDupsBy_beq, List.mem_append, List.mem_singleton] at hq
        rcases hq with hrem | rfl
        · obtain ⟨j, hj, _, _, rfl⟩ := mem_removeAtTwoIdx_iff.1 hrem
          exact hcov _ (List.getElem_mem hj)
        · exact ⟨p, hpT, hl1, annRefinesStrict_annMergeAux_self hnd1 hnd2 ha1 ha2⟩
      have hD1E : ∀ q ∈ D₁, Ekeys q.1 := by
        intro q hq
        rw [mem_eraseDupsBy_beq, List.mem_append, List.mem_singleton] at hq
        rcases hq with hrem | rfl
        · obtain ⟨j, hj, _, _, rfl⟩ := mem_removeAtTwoIdx_iff.1 hrem
          exact hE _ (List.getElem_mem hj)
        · exact hE q₁ (List.getElem_mem hj1)
      have hD1U : ∀ q ∈ D₁, ∀ r ∈ q.2, Ukeys r.1 := by
        intro q hq r hr
        rw [mem_eraseDupsBy_beq, List.mem_append, List.mem_singleton] at hq
        rcases hq with hrem | rfl
        · obtain ⟨j, hj, _, _, rfl⟩ := mem_removeAtTwoIdx_iff.1 hrem
          exact hU _ (List.getElem_mem hj) r hr
        · rcases (mem_annMergeAux_iff hnd1 hnd2).1 hr with ⟨v₁, hv₁, _⟩ | ⟨_, ⟨v₂, hv₂⟩, _⟩
          · exact hU q₁ (List.getElem_mem hj1) (r.1, v₁) hv₁
          · exact hU q₂ (List.getElem_mem hj2) (r.1, v₂) hv₂
      let out1 := out ++ [(D₁, .merge idx j₁ j₂)]
      obtain ⟨out', resIdx, hout', hlen1, hlen2, hres, hpre', hnew', hρ', hcov', huniq'⟩ :=
        ih D₁.length hD1len out1 (hout.append_step hstep) out.length (by simp [out1])
          (by simp [out1]) (by simpa [out1] using hD1ρ) (by simpa [out1] using hD1cov)
          (by simpa [out1] using hD1E) (by simpa [out1] using hD1U)
      refine ⟨out', resIdx, hout', (Nat.le_succ _).trans (by simpa [out1] using hlen1),
        by simp [out1] at hlen2; omega, hres, fun i hi ↦ ?_, fun i hi hge ↦ ?_, hρ', hcov', huniq'⟩
      · have := hpre' i (by simp [out1]; omega)
        simpa [out1, List.getElem_append_left hi] using this
      · by_cases hieq : i = out.length
        · subst hieq
          have heq := hpre' out.length (by simp [out1])
          simp only [out1, List.getElem_append_right le_rfl, Nat.sub_self,
            List.getElem_cons_zero] at heq
          rw [heq]
          exact ⟨hD1len.le, fun q hq ↦ ⟨hD1E q hq, hD1U q hq⟩,
            ⟨idx, j₁, j₂, rfl, hidx, by omega, by omega⟩⟩
        · obtain ⟨hl, hmeta, a, b, c, hs, ha, hb, hc⟩ := hnew' i hi (by simp [out1]; omega)
          exact ⟨by omega, hmeta, a, b, c, hs, ha, by omega, by omega⟩

/-! ### Main restriction theorem for `IRM` derivations -/
end PrenexQBF
end PaperLib
