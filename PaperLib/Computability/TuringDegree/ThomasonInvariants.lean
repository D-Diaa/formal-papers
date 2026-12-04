module

public import PaperLib.Computability.TuringDegree.CEDegree
public import PaperLib.Computability.TuringDegree.ThomasonTree

import PaperLib.Computability.TuringDegree.Enumeration.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Set.Finite.Lattice
import TauCeti.Computability.Primrec.FiniteSet

/-!
# Thomason Priority-Tree Invariants and Uniform C.E. Sets

This module develops the stage-wise witness, interval, and true-path stabilization invariants
for Thomason's (1971) priority tree construction
(`PaperLib.Computability.TuringDegree.ThomasonTree`), along with the uniformly computably
enumerable family `Set.thomasonSet`, its total injective primitive-recursive enumeration
`Set.thomasonEnum`, effective joins `Set.thomasonJoin`, and the degree map
`TuringDegree.thomasonDeg`.

## Main declarations

- `TuringDegree.ThomasonLattice.witness_backward`,
  `TuringDegree.ThomasonLattice.nested_witness_intervals`,
  `TuringDegree.ThomasonLattice.witness_lt_of_witness_le`,
  `TuringDegree.ThomasonLattice.witness_gt_of_ge`,
  `TuringDegree.ThomasonLattice.exists_stabilization_stage`,
  `TuringDegree.ThomasonLattice.record_ge_of_visit`: priority-tree witness, interval, and
  stabilization invariants.
- `Set.thomasonSet`, `Set.thomasonEnum`, `Set.primrec₂_thomasonEnum`,
  `Set.computable₂_thomasonEnum`, `Set.thomasonEnum_injective`, `Set.range_thomasonEnum`,
  `Set.rePred_thomasonSet`, `Set.rePred_thomasonSet_at`, `Set.thomasonJoin`,
  `Set.rePred_thomasonJoin`: uniformly c.e. family of sets and finite effective joins.
- `TuringDegree.thomasonDeg`, `TuringDegree.isCE_thomasonDeg`, `TuringDegree.thomasonDeg_empty`:
  Thomason degree map into `TuringDegree` and its c.e. and bottom properties.
-/

public section

open scoped Computability
open Encodable Denumerable TauCeti.Oracle.Single PaperLib.Priority

namespace TuringDegree.ThomasonLattice

/-! ### Witness uniqueness, nested intervals, and true-path stabilization -/

section WitnessAndTruePath

/-- Backward persistence of an active witness `(w, γ)` up to its stage `s`. -/
theorem witness_backward {s : ℕ} {γ : List Bool} {w : ℕ}
    (hw : ((state s).node γ).witness = some w) :
    w < s ∧ appointAt w = some γ ∧
      ∀ t, w < t → t ≤ s →
        ¬ initialized (t - 1) γ ∧ ((state t).node γ).witness = some w := by
  induction s with
  | zero => simp at hw
  | succ s ih =>
    by_cases hinit : initialized s γ
    · rw [(node_succ_of_initialized_fields hinit).2.2] at hw
      cases hw
    · by_cases happ : appointAt s = some γ
      · rw [(odd_node_succ_of_appointAt happ).2] at hw
        obtain rfl := Option.some.inj hw
        refine ⟨Nat.lt_succ_self s, happ, fun t hlt hle => ?_⟩
        obtain rfl : t = s + 1 := by omega
        exact ⟨hinit, (odd_node_succ_of_appointAt happ).2⟩
      · by_cases hact : ∃ i w', actNodeAt s = some (γ, i, w')
        · rcases hact with ⟨i, w', hact⟩
          rw [(odd_node_succ_of_actNodeAt hact).2] at hw
          have hprev := (actNodeAt_spec hact).2.2.2.2.2.1
          rw [hw] at hprev
          obtain ⟨hwlt, happw, hfor⟩ := ih hprev
          refine ⟨Nat.lt_succ_of_lt hwlt, happw, fun t hlt hle => ?_⟩
          rcases Nat.lt_or_eq_of_le hle with hlt' | rfl
          · exact hfor t hlt (Nat.le_of_lt_succ hlt')
          · exact ⟨hinit, (odd_node_succ_of_actNodeAt hact).2.trans hw⟩
        · push Not at hact
          rw [(odd_node_succ_preserved hinit happ hact).2] at hw
          obtain ⟨hwlt, happw, hfor⟩ := ih hw
          refine ⟨Nat.lt_succ_of_lt hwlt, happw, fun t hlt hle => ?_⟩
          rcases Nat.lt_or_eq_of_le hle with hlt' | rfl
          · exact hfor t hlt (Nat.le_of_lt_succ hlt')
          · exact ⟨hinit, (odd_node_succ_preserved hinit happ hact).2.trans hw⟩

/-- Any appointed witness present at stage `s` was appointed strictly before `s`. -/
theorem witness_lt_stage {s : ℕ} {γ : List Bool} {w : ℕ}
    (hw : ((state s).node γ).witness = some w) : w < s :=
  (witness_backward hw).1

/-- If `((state s).node γ).acted = false` and `((state s).node γ).witness = some w`, then
`acted = false` held throughout `(w, s]`. -/
theorem acted_false_backward {s : ℕ} {γ : List Bool} {w : ℕ}
    (hacted : ((state s).node γ).acted = false)
    (hw : ((state s).node γ).witness = some w) :
    ∀ t, w < t → t ≤ s → ((state t).node γ).acted = false := by
  induction s with
  | zero => simp at hw
  | succ s ih =>
    intro t hlt hle
    rcases Nat.lt_or_eq_of_le hle with hlt' | rfl
    · by_cases hinit : initialized s γ
      · rw [(node_succ_of_initialized_fields hinit).2.2] at hw
        cases hw
      · by_cases happ : appointAt s = some γ
        · rw [(odd_node_succ_of_appointAt happ).2] at hw
          obtain rfl := Option.some.inj hw
          omega
        · by_cases hact : ∃ i w', actNodeAt s = some (γ, i, w')
          · rcases hact with ⟨i, w', hact⟩
            rw [(odd_node_succ_of_actNodeAt hact).1] at hacted
            cases hacted
          · push Not at hact
            have hp := odd_node_succ_preserved hinit happ hact
            exact ih (hp.1.symm.trans hacted) (hp.2.symm.trans hw) t hlt
              (Nat.le_of_lt_succ hlt')
    · exact hacted

/-- Every enumeration `actNodeAt s = some (γ, i, w)` comes from an active interval `(w, s]`
without initialization and with `acted = false` throughout `(w, s]`. -/
theorem actNodeAt_interval {s : ℕ} {γ : List Bool} {i w : ℕ}
    (hact : actNodeAt s = some (γ, i, w)) :
    w < s ∧ appointAt w = some γ ∧
      ∀ t, w < t → t ≤ s →
        ¬ initialized (t - 1) γ ∧ ((state t).node γ).witness = some w ∧
          ((state t).node γ).acted = false := by
  have hspec := actNodeAt_spec hact
  obtain ⟨hwlt, happ, hfor⟩ := witness_backward hspec.2.2.2.2.2.1
  have hact_for := acted_false_backward hspec.2.2.2.2.1 hspec.2.2.2.2.2.1
  exact ⟨hwlt, happ, fun t hlt hle =>
    ⟨(hfor t hlt hle).1, (hfor t hlt hle).2, hact_for t hlt hle⟩⟩

/-- Witness uniqueness across stages: no witness `w` is enumerated twice. -/
theorem enumAt_injective_witness {s₁ s₂ i₁ i₂ w : ℕ}
    (h₁ : enumAt s₁ = some (i₁, w)) (h₂ : enumAt s₂ = some (i₂, w)) :
    s₁ = s₂ ∧ i₁ = i₂ := by
  obtain ⟨γ₁, hact₁⟩ := enumAt_eq_some_iff.mp h₁
  obtain ⟨γ₂, hact₂⟩ := enumAt_eq_some_iff.mp h₂
  obtain ⟨hw₁, happ₁, hfor₁⟩ := actNodeAt_interval hact₁
  obtain ⟨hw₂, happ₂, hfor₂⟩ := actNodeAt_interval hact₂
  have hγ : γ₁ = γ₂ := by simpa using happ₁.symm.trans happ₂
  subst hγ
  have hs : s₁ = s₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := (odd_node_succ_of_actNodeAt hact₁).1
      have h2 := (hfor₂ (s₁ + 1) (Nat.lt_succ_of_lt hw₁) hlt).2.2
      simp [h1] at h2
    · have h1 := (odd_node_succ_of_actNodeAt hact₂).1
      have h2 := (hfor₁ (s₂ + 1) (Nat.lt_succ_of_lt hw₂) hlt).2.2
      simp [h1] at h2
  subst hs
  exact ⟨rfl, (actNodeAt_spec hact₁).2.2.1.trans (actNodeAt_spec hact₂).2.2.1.symm⟩

private theorem node_false_none_backward {u v : ℕ} {γ : List Bool}
    (hno : ∀ t, u ≤ t → t < v → ¬ initialized t γ)
    (hacted : ((state v).node γ).acted = false)
    (hw : ((state v).node γ).witness = none) :
    u ≤ v → ((state u).node γ).acted = false ∧ ((state u).node γ).witness = none := by
  intro huv
  induction v with
  | zero =>
    obtain rfl := Nat.le_zero.mp huv
    exact ⟨hacted, hw⟩
  | succ v ih =>
    rcases Nat.eq_or_lt_of_le huv with rfl | hlt
    · exact ⟨hacted, hw⟩
    · have hnot : ¬ initialized v γ := hno v (Nat.le_of_lt_succ hlt) (Nat.lt_succ_self v)
      have hnoapp : appointAt v ≠ some γ := fun happ => by
        rw [(odd_node_succ_of_appointAt happ).2] at hw
        cases hw
      have hnoact : ∀ i w, actNodeAt v ≠ some (γ, i, w) := fun i w hact => by
        rw [(odd_node_succ_of_actNodeAt hact).1] at hacted
        cases hacted
      have hp := odd_node_succ_preserved hnot hnoapp hnoact
      exact ih (fun t hut htv => hno t hut (Nat.lt_succ_of_lt htv))
        (hp.1.symm.trans hacted) (hp.2.symm.trans hw) (Nat.le_of_lt_succ hlt)

private theorem false_of_odd_acted_false_append_false {s : ℕ} {γ α : List Bool}
    (hodd : γ.length % 2 = 1)
    (hbit : (negSetCode (γ.length / 2)).testBit (negIdx (γ.length / 2)) = false)
    (hacted : ((state s).node γ).acted = false)
    (hsub : γ ++ [false] <+: α) (hacc : α <+: accPath s) : False := by
  have hout : stageOutcome s γ = true := by
    rw [stageOutcome_odd hodd]
    simp [hbit, hacted]
  have hf := stageOutcome_of_append_singleton_isPrefix (hsub.trans hacc)
  rw [hout] at hf
  cases hf

/-- **Nested witness intervals.** If `w₁` is enumerated at `t₁`, `w₂` at `t₂`, with `t₁ < t₂`
and `w₁ < w₂`, then `t₁ < w₂` (intervals `(w₁, t₁]` and `(w₂, t₂]` cannot cross). -/
theorem nested_witness_intervals {t₁ t₂ : ℕ} {γ₁ γ₂ : List Bool} {i₁ i₂ w₁ w₂ : ℕ}
    (h₁ : actNodeAt t₁ = some (γ₁, i₁, w₁)) (h₂ : actNodeAt t₂ = some (γ₂, i₂, w₂))
    (ht : t₁ < t₂) (hw : w₁ < w₂) : t₁ < w₂ := by
  by_contra hle
  have hle' : w₂ ≤ t₁ := Nat.not_lt.mp hle
  obtain ⟨hw₁lt, happ₁, hfor₁⟩ := actNodeAt_interval h₁
  obtain ⟨hw₂lt, happ₂, hfor₂⟩ := actNodeAt_interval h₂
  have hspec₁ := actNodeAt_spec h₁
  have hspec₂ := actNodeAt_spec h₂
  have hw₂_ne : w₂ ≠ t₁ := fun h => by
    subst h
    exact absurd (actNodeAt_eq_none_of_appointAt happ₂) (by simp [h₁])
  have hw₂_lt : w₂ < t₁ := lt_of_le_of_ne hle' hw₂_ne
  have hno₁_w₂ : ¬ initialized w₂ γ₁ := by
    simpa using (hfor₁ (w₂ + 1) (Nat.lt_succ_of_lt hw) hw₂_lt).1
  have hno₂_t₁ : ¬ initialized t₁ γ₂ := by
    simpa using (hfor₂ (t₁ + 1) (Nat.lt_succ_of_lt hw₂_lt) ht).1
  have hpref₂ : γ₂ <+: accPath w₂ := (appointAt_spec happ₂).1
  rcases eq_or_isPrefix_or_strictLeftOf γ₁ γ₂ with rfl | ⟨hP₁₂, hne₁₂⟩ | ⟨hP₂₁, hne₂₁⟩ | hL₁₂ | hL₂₁
  · have hw₁_eq : ((state w₂).node γ₁).witness = some w₁ := (hfor₁ w₂ hw hw₂_lt.le).2.1
    have happ₂' := (appointAt_spec happ₂).2.2.2.2.1
    rw [hw₁_eq] at happ₂'
    cases happ₂'
  · rcases hP₁₂ with ⟨ξ, hξ⟩
    cases ξ with
    | nil => exact absurd (by simpa using hξ) hne₁₂
    | cons b ξ =>
      cases b
      · exact false_of_odd_acted_false_append_false hspec₁.2.1
          (hspec₁.2.2.1 ▸ hspec₁.2.2.2.1) (hfor₁ w₂ hw hw₂_lt.le).2.2
          ⟨ξ, by simpa [List.append_assoc] using hξ⟩ hpref₂
      · exact hno₂_t₁ ((initialized_iff _ _).mpr (Or.inr ⟨γ₁, i₁, w₁, h₁,
          ⟨γ₁, false, true, [], ξ, by decide, rfl,
            by simpa [List.append_assoc] using hξ.symm⟩⟩))
  · have ⟨ξ, hξ⟩ := hP₂₁
    cases ξ with
    | nil => exact absurd (by simpa using hξ) hne₂₁
    | cons b ξ =>
      cases b
      · exact false_of_odd_acted_false_append_false hspec₂.2.1
          (hspec₂.2.2.1 ▸ hspec₂.2.2.2.1) (hfor₂ t₁ hw₂_lt ht.le).2.2
          ⟨ξ, by simpa [List.append_assoc] using hξ⟩ hspec₁.1
      · have hno₂ : ∀ t, w₁ ≤ t → t < w₂ → ¬ initialized t γ₂ := by
          intro t hwt htw hinit
          have hinit₁ := initialized_mono_isPrefix hP₂₁ hinit
          exact (hfor₁ (t + 1) (Nat.lt_succ_of_le hwt) (htw.trans hw₂_lt)).1
            (by simpa using hinit₁)
        have happs₂ := appointAt_spec happ₂
        obtain ⟨ha₁, hw_none⟩ := node_false_none_backward hno₂ happs₂.2.2.2.1 happs₂.2.2.2.2.1
          hw.le
        have helig : eligibleOdd (state w₁) w₁ γ₂ = true :=
          eligibleOdd_of_default (hspec₂.2.2.1 ▸ hspec₂.2.2.2.1) ha₁ hw_none
        have happs₁ := appointAt_spec happ₁
        have hlen₂ : γ₂.length < γ₁.length := by
          have := congrArg List.length hξ
          simp only [List.length_append, List.length_cons] at this
          omega
        have htake₂ : (accPath w₁).take γ₂.length = γ₂ := by
          rcases hP₂₁.trans happs₁.1 with ⟨ζ, hζ⟩
          have := congrArg (List.take γ₂.length) hζ
          simpa [List.take_append_of_le_length] using this.symm
        have hfalse := (actIdx_eq_some_iff.mp happs₁.2.2.2.2.2).2.2.2 γ₂.length hlen₂
        rw [htake₂, hspec₂.2.1] at hfalse
        simp [helig] at hfalse
  · exact hno₂_t₁ ((initialized_iff _ _).mpr (Or.inr ⟨γ₁, i₁, w₁, h₁,
      hL₁₂.of_isPrefix (List.prefix_append _ _) (List.prefix_refl _)⟩))
  · exact hno₁_w₂ ((initialized_iff _ _).mpr (Or.inl
      (hL₂₁.of_isPrefix hpref₂ (List.prefix_refl _))))

/-- **Contrapositive of nested intervals.** If `t₁ < t₂` and `w₂ ≤ t₁`, then `w₂ < w₁`. -/
theorem witness_lt_of_witness_le {t₁ t₂ : ℕ} {γ₁ γ₂ : List Bool} {i₁ i₂ w₁ w₂ : ℕ}
    (h₁ : actNodeAt t₁ = some (γ₁, i₁, w₁)) (h₂ : actNodeAt t₂ = some (γ₂, i₂, w₂))
    (ht : t₁ < t₂) (hle : w₂ ≤ t₁) : w₂ < w₁ := by
  by_contra hge
  rcases eq_or_lt_of_le (Nat.not_lt.mp hge) with rfl | hlt
  · exact ht.ne (enumAt_injective_witness
      (enumAt_eq_some_iff.mpr ⟨γ₁, h₁⟩) (enumAt_eq_some_iff.mpr ⟨γ₂, h₂⟩)).1
  · exact absurd (nested_witness_intervals h₁ h₂ ht hlt) (Nat.not_lt.mpr hle)

/-- Forward persistence of `acted = true` along an uninitialized odd-depth node. -/
theorem acted_true_forward {u v : ℕ} {γ : List Bool}
    (hno : ∀ t, u ≤ t → t < v → ¬ initialized t γ)
    (hacted : ((state u).node γ).acted = true) :
    u ≤ v → ((state v).node γ).acted = true := by
  intro huv
  induction v with
  | zero =>
    obtain rfl := Nat.le_zero.mp huv
    exact hacted
  | succ v ih =>
    rcases Nat.eq_or_lt_of_le huv with rfl | hlt
    · exact hacted
    · have hnot : ¬ initialized v γ := hno v (Nat.le_of_lt_succ hlt) (Nat.lt_succ_self v)
      have ha_v : ((state v).node γ).acted = true :=
        ih (fun t hut htv => hno t hut (Nat.lt_succ_of_lt htv)) (Nat.le_of_lt_succ hlt)
      have hnoapp : appointAt v ≠ some γ := fun happ => by
        have hfalse := (appointAt_spec happ).2.2.2.1
        rw [ha_v] at hfalse
        cases hfalse
      have hnoact : ∀ i w, actNodeAt v ≠ some (γ, i, w) := fun i w hact => by
        have hfalse := (actNodeAt_spec hact).2.2.2.2.1
        rw [ha_v] at hfalse
        cases hfalse
      exact (odd_node_succ_preserved hnot hnoapp hnoact).1.trans ha_v

/-- **Post-action witness lower bound.** If `γ` acts at stage `s` and is never initialized from
stage `s` onward, then every enumeration at stage `t₂ > s` has witness strictly greater than `s`.
-/
theorem witness_gt_of_ge {s t₂ : ℕ} {γ γ₂ : List Bool} {i i₂ w w₂ : ℕ}
    (h₁ : actNodeAt s = some (γ, i, w)) (h₂ : actNodeAt t₂ = some (γ₂, i₂, w₂))
    (hno : ∀ t, s ≤ t → ¬ initialized t γ) (ht : s < t₂) : s < w₂ := by
  by_contra hle
  have hle' : w₂ ≤ s := Nat.not_lt.mp hle
  obtain ⟨-, happ₂, hfor₂⟩ := actNodeAt_interval h₂
  have hspec₁ := actNodeAt_spec h₁
  have hspec₂ := actNodeAt_spec h₂
  have hw₂_ne : w₂ ≠ s := fun h => by
    subst h
    exact absurd (actNodeAt_eq_none_of_appointAt happ₂) (by simp [h₁])
  have hw₂_lt : w₂ < s := lt_of_le_of_ne hle' hw₂_ne
  have hno₂_s : ¬ initialized s γ₂ := by
    simpa using (hfor₂ (s + 1) (Nat.lt_succ_of_lt hw₂_lt) ht).1
  rcases eq_or_isPrefix_or_strictLeftOf γ γ₂ with rfl | ⟨hP₁₂, hne₁₂⟩ | ⟨hP₂₁, hne₂₁⟩ | hL₁₂ | hL₂₁
  · have hacted := (odd_node_succ_of_actNodeAt h₁).1
    have hfalse := (hfor₂ (s + 1) (Nat.lt_succ_of_lt hw₂_lt) ht).2.2
    rw [hacted] at hfalse
    cases hfalse
  · have ⟨ξ, hξ⟩ := hP₁₂
    cases ξ with
    | nil => exact absurd (by simpa using hξ) hne₁₂
    | cons b ξ =>
      cases b
      · have hact_w₂ : ((state w₂).node γ).acted = false := by
          obtain ⟨hw₁, happ₁, hfor₁⟩ := actNodeAt_interval h₁
          rcases lt_trichotomy w w₂ with hwlt | rfl | hgt
          · exact (hfor₁ w₂ hwlt hw₂_lt.le).2.2
          · exact absurd (Option.some.inj (happ₁.symm.trans happ₂)) hne₁₂
          · by_contra htrue
            have htrue' : ((state w₂).node γ).acted = true := Bool.eq_true_of_not_eq_false htrue
            have hno_sub : ∀ t, w₂ ≤ t → t < w → ¬ initialized t γ := fun t hwt htw hinit =>
              (hfor₂ (t + 1) (Nat.lt_succ_of_le hwt) ((htw.trans hw₁).trans ht)).1
                (by simpa using initialized_mono_isPrefix hP₁₂ hinit)
            have hfalse := acted_true_forward hno_sub htrue' hgt.le
            rw [(appointAt_spec happ₁).2.2.2.1] at hfalse
            cases hfalse
        exact false_of_odd_acted_false_append_false hspec₁.2.1
          (hspec₁.2.2.1 ▸ hspec₁.2.2.2.1) hact_w₂
          ⟨ξ, by simpa [List.append_assoc] using hξ⟩ (appointAt_spec happ₂).1
      · exact hno₂_s ((initialized_iff _ _).mpr (Or.inr ⟨γ, i, w, h₁,
          ⟨γ, false, true, [], ξ, by decide, rfl,
            by simpa [List.append_assoc] using hξ.symm⟩⟩))
  · obtain ⟨ξ, hξ⟩ := hP₂₁
    cases ξ with
    | nil => exact absurd (by simpa using hξ) hne₂₁
    | cons b ξ =>
      cases b
      · exact false_of_odd_acted_false_append_false hspec₂.2.1
          (hspec₂.2.2.1 ▸ hspec₂.2.2.2.1) (hfor₂ s hw₂_lt ht.le).2.2
          ⟨ξ, by simpa [List.append_assoc] using hξ⟩ hspec₁.1
      · exact hno t₂ ht.le ((initialized_iff _ _).mpr (Or.inr ⟨γ₂, i₂, w₂, h₂,
          ⟨γ₂, false, true, [], ξ, by decide, rfl,
            by simpa [List.append_assoc] using hξ.symm⟩⟩))
  · exact hno₂_s ((initialized_iff _ _).mpr (Or.inr ⟨γ, i, w, h₁,
      hL₁₂.of_isPrefix (List.prefix_append _ _) (List.prefix_refl _)⟩))
  · exact hno t₂ ht.le ((initialized_iff _ _).mpr (Or.inl
      (hL₂₁.of_isPrefix hspec₂.1 (List.prefix_refl _))))

/-- Canonical true path `thomasonTruePath` of the priority tree. -/
noncomputable def thomasonTruePath : ℕ → List Bool :=
  fun n => pathPrefix (truePath stageOutcome) n

/-- Definitional unfolding of `thomasonTruePath`. -/
theorem thomasonTruePath_def (n : ℕ) :
    thomasonTruePath n = pathPrefix (truePath stageOutcome) n := by rfl

/-- Length of `thomasonTruePath n` is `n`. -/
@[simp] theorem length_thomasonTruePath (n : ℕ) : (thomasonTruePath n).length = n :=
  length_pathPrefix _ _

/-- Recursive step of `thomasonTruePath`. -/
theorem thomasonTruePath_succ (n : ℕ) :
    thomasonTruePath (n + 1) = thomasonTruePath n ++ [truePath stageOutcome n] :=
  pathPrefix_succ _ _

/-- Every true-path node `thomasonTruePath n` is visited infinitely often. -/
theorem infinite_visitStages_thomasonTruePath (n : ℕ) :
    {s : ℕ | thomasonTruePath n <+: accPath s}.Infinite := by
  have heq : {s : ℕ | thomasonTruePath n <+: accPath s} =
      visitStages stageOutcome (pathPrefix (truePath stageOutcome) n) := by
    ext s
    simp [thomasonTruePath, mem_visitStages_iff, accPath_def]
  rw [heq]
  exact infinite_visitStages_truePath stageOutcome n

private theorem thomasonTruePath_eq_of_isPrefix {k n : ℕ} (h : k ≤ n) :
    thomasonTruePath k <+: thomasonTruePath n :=
  pathPrefix_isPrefix_of_le _ h

private theorem initialized_thomasonTruePath_mem {k t : ℕ}
    (hi : initialized t (thomasonTruePath k)) :
    t ∈ leftInjuryStages stageOutcome (thomasonTruePath k) ∨
      ∃ j < k, ∃ i w, actNodeAt t = some (thomasonTruePath j, i, w) := by
  rcases (initialized_iff _ _).mp hi with hSL | ⟨γ', i', w', hact', hSL'⟩
  · left
    simpa [leftInjuryStages_def, mem_leftInjuryStages_iff, accPath_def] using hSL
  · rcases eq_or_isPrefix_or_strictLeftOf γ' (thomasonTruePath k) with
      rfl | ⟨hP, -⟩ | ⟨hP, -⟩ | hL | hL
    · exact absurd (List.prefix_append (thomasonTruePath k) [false]) hSL'.not_isPrefix_symm
    · right
      have hlt : γ'.length < (thomasonTruePath k).length := by
        rcases hP with ⟨ξ, hξ⟩
        have hlen := congrArg List.length hξ
        cases ξ with
        | nil =>
          rw [List.append_nil] at hξ
          exact absurd (hξ ▸ List.prefix_append γ' [false]) hSL'.not_isPrefix_symm
        | cons _ _ =>
          simp only [List.length_append, List.length_cons] at hlen
          omega
      have hlenk : (thomasonTruePath k).length = k := length_pathPrefix _ k
      refine ⟨γ'.length, hlenk ▸ hlt, i', w', ?_⟩
      have hpref : thomasonTruePath γ'.length = γ' := by
        have htp : thomasonTruePath γ'.length <+: thomasonTruePath k :=
          thomasonTruePath_eq_of_isPrefix (by omega)
        have hlen1 : (thomasonTruePath γ'.length).length = γ'.length := length_pathPrefix _ _
        rcases htp with ⟨ζ, hζ⟩
        rcases hP with ⟨ξ, hξ⟩
        have h1 := congrArg (List.take γ'.length) (hζ.trans hξ.symm)
        simpa [List.take_append_of_le_length, hlen1] using h1
      rw [hpref]
      exact hact'
    · exfalso
      exact absurd (hP.trans (List.prefix_append _ [false])) hSL'.not_isPrefix_symm
    · left
      have hSLt : StrictLeftOf (accPath t) (thomasonTruePath k) :=
        hL.of_isPrefix (actNodeAt_spec hact').1 (List.prefix_refl _)
      simpa [leftInjuryStages_def, mem_leftInjuryStages_iff, accPath_def] using hSLt
    · exfalso
      exact (hL.of_isPrefix (List.prefix_refl _) (List.prefix_append _ [false])).asymm hSL'

private theorem finite_actNodeAt_thomasonTruePath (k : ℕ) :
    {t : ℕ | ∃ i w, actNodeAt t = some (thomasonTruePath k, i, w)}.Finite := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    let B : Set ℕ :=
      leftInjuryStages stageOutcome (thomasonTruePath k) ∪
        ⋃ j ∈ Finset.range k, {t : ℕ | ∃ i w, actNodeAt t = some (thomasonTruePath j, i, w)}
    have hB_fin : B.Finite := by
      refine (isTruePath_truePath stageOutcome).finite_leftInjuryStages k |>.union ?_
      exact (Finset.finite_toSet _).biUnion fun j hj => ih j (Finset.mem_range.mp hj)
    refine (finite_and_ncard_le_succ_of_separated hB_fin ?_).1
    rintro t₁ ⟨i₁, w₁, hact₁⟩ t₂ ⟨i₂, w₂, hact₂⟩ hlt
    by_contra hnone
    push Not at hnone
    have hno : ∀ t, t₁ + 1 ≤ t → t < t₂ → ¬ initialized t (thomasonTruePath k) := by
      intro t ht₁t htt₂ hi
      rcases initialized_thomasonTruePath_mem hi with hL | ⟨j, hj, i', w', hact'⟩
      · exact absurd (hnone t (Set.mem_union_left _ hL) ht₁t) (not_le_of_gt htt₂)
      · have hmem : t ∈ B := Set.mem_union_right _
          (Set.mem_biUnion (Finset.mem_range.mpr hj) ⟨i', w', hact'⟩)
        exact absurd (hnone t hmem ht₁t) (not_le_of_gt htt₂)
    have hacted := (odd_node_succ_of_actNodeAt hact₁).1
    have hfalse := (actNodeAt_spec hact₂).2.2.2.2.1
    rw [acted_true_forward hno hacted hlt] at hfalse
    cases hfalse

/-- Forward persistence of an active witness along an uninitialized odd-depth node. -/
theorem witness_some_forward {u v w : ℕ} {γ : List Bool}
    (hno : ∀ t, u ≤ t → t < v → ¬ initialized t γ)
    (hw : ((state u).node γ).witness = some w) :
    u ≤ v → ((state v).node γ).witness = some w := by
  intro huv; induction v with
  | zero => obtain rfl := Nat.le_zero.mp huv; exact hw
  | succ v ih =>
    rcases Nat.eq_or_lt_of_le huv with rfl | hlt
    · exact hw
    · have hnot := hno v (Nat.le_of_lt_succ hlt) (Nat.lt_succ_self v)
      have hw_v := ih (fun t hut htv => hno t hut (Nat.lt_succ_of_lt htv)) (Nat.le_of_lt_succ hlt)
      by_cases happ : appointAt v = some γ
      · exact absurd hw_v (by rw [(appointAt_spec happ).2.2.2.2.1]; simp)
      · by_cases hact : ∃ i w', actNodeAt v = some (γ, i, w')
        · rcases hact with ⟨i, w', hact⟩
          have hw' := (actNodeAt_spec hact).2.2.2.2.2.1; rw [hw_v] at hw'
          obtain rfl := Option.some.inj hw'; exact (odd_node_succ_of_actNodeAt hact).2
        · push Not at hact; exact (odd_node_succ_preserved hnot happ hact).2.trans hw_v

/-- Forward persistence of `acted = false` without action or initialization. -/
theorem acted_false_forward {u v : ℕ} {γ : List Bool}
    (hno_act : ∀ t, u ≤ t → t < v → ∀ i w, actNodeAt t ≠ some (γ, i, w))
    (hno_init : ∀ t, u ≤ t → t < v → ¬ initialized t γ)
    (hacted : ((state u).node γ).acted = false) :
    u ≤ v → ((state v).node γ).acted = false := by
  intro huv; induction v with
  | zero => obtain rfl := Nat.le_zero.mp huv; exact hacted
  | succ v ih =>
    rcases Nat.eq_or_lt_of_le huv with rfl | hlt
    · exact hacted
    · have ha_v := ih (fun t hut htv => hno_act t hut (Nat.lt_succ_of_lt htv))
        (fun t hut htv => hno_init t hut (Nat.lt_succ_of_lt htv)) (Nat.le_of_lt_succ hlt)
      have hnot := hno_init v (Nat.le_of_lt_succ hlt) (Nat.lt_succ_self v)
      by_cases happ : appointAt v = some γ
      · exact (odd_node_succ_of_appointAt happ).1
      · exact (odd_node_succ_preserved hnot happ
          (hno_act v (Nat.le_of_lt_succ hlt) (Nat.lt_succ_self v))).1.trans ha_v

/-- Backward trace from `acted = true` to the unique prior action stage. -/
theorem acted_true_backward {s : ℕ} {γ : List Bool}
    (hacted : ((state s).node γ).acted = true) :
    ∃ t < s, (∃ i w, actNodeAt t = some (γ, i, w)) ∧
      ∀ u, t ≤ u → u < s → ¬ initialized u γ := by
  induction s with
  | zero => simp at hacted
  | succ s ih =>
    by_cases hinit : initialized s γ
    · rw [(node_succ_of_initialized_fields hinit).2.1] at hacted; cases hacted
    · by_cases happ : appointAt s = some γ
      · rw [(odd_node_succ_of_appointAt happ).1] at hacted; cases hacted
      · by_cases hact : ∃ i w, actNodeAt s = some (γ, i, w)
        · refine ⟨s, Nat.lt_succ_self s, hact, fun u hsu hus => ?_⟩
          obtain rfl : u = s := by omega
          exact hinit
        · push Not at hact; rw [(odd_node_succ_preserved hinit happ hact).1] at hacted
          obtain ⟨t, ht, hact_t, hno_t⟩ := ih hacted
          refine ⟨t, Nat.lt_succ_of_lt ht, hact_t, fun u htu hus => ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hus) with hlt | rfl
          · exact hno_t u htu hlt
          · exact hinit

private theorem finite_appointAt_thomasonTruePath (k : ℕ) :
    {t : ℕ | appointAt t = some (thomasonTruePath k)}.Finite := by
  let B : Set ℕ :=
    leftInjuryStages stageOutcome (thomasonTruePath k) ∪
      ⋃ j ∈ Finset.range k, {t : ℕ | ∃ i w, actNodeAt t = some (thomasonTruePath j, i, w)}
  have hB_fin : B.Finite :=
    (isTruePath_truePath stageOutcome).finite_leftInjuryStages k |>.union
      ((Finset.finite_toSet _).biUnion fun j _ => finite_actNodeAt_thomasonTruePath j)
  refine (finite_and_ncard_le_succ_of_separated hB_fin ?_).1
  intro t₁ ht₁ t₂ ht₂ hlt
  by_contra hnone
  push Not at hnone
  have hno : ∀ t, t₁ + 1 ≤ t → t < t₂ → ¬ initialized t (thomasonTruePath k) := by
    intro t ht₁t htt₂ hi
    rcases initialized_thomasonTruePath_mem hi with hL | ⟨j, hj, i', w', hact'⟩
    · exact absurd (hnone t (Set.mem_union_left _ hL) ht₁t) (not_le_of_gt htt₂)
    · have hmem : t ∈ B := Set.mem_union_right _
        (Set.mem_biUnion (Finset.mem_range.mpr hj) ⟨i', w', hact'⟩)
      exact absurd (hnone t hmem ht₁t) (not_le_of_gt htt₂)
  have hw₁ := (odd_node_succ_of_appointAt ht₁).2
  have hnone₂ := (appointAt_spec ht₂).2.2.2.2.1
  rw [witness_some_forward hno hw₁ hlt] at hnone₂
  cases hnone₂

private theorem eq_thomasonTruePath_of_isPrefix {γ : List Bool} {n : ℕ}
    (hpref : γ <+: thomasonTruePath n) :
    γ.length ≤ n ∧ γ = thomasonTruePath γ.length := by
  have hlen : γ.length ≤ n := by
    have := hpref.length_le; dsimp only [thomasonTruePath] at this; rwa [length_pathPrefix] at this
  refine ⟨hlen, ?_⟩
  have htp := thomasonTruePath_eq_of_isPrefix hlen
  have hlen1 : (thomasonTruePath γ.length).length = γ.length := length_pathPrefix _ _
  rcases htp with ⟨ζ, hζ⟩; rcases hpref with ⟨ξ, hξ⟩
  have h1 := congrArg (List.take γ.length) (hζ.trans hξ.symm)
  simpa [List.take_append_of_le_length, hlen1] using h1.symm

/-- **Left-initialization stabilization.** Along `thomasonTruePath n`, left-injury,
prefix action, and prefix appointment stages are finite. -/
theorem exists_stabilization_stage (n : ℕ) :
    ∃ s₀ : ℕ,
      (∀ t ≥ s₀, ¬ initialized t (thomasonTruePath n)) ∧
      (∀ t ≥ s₀, ∀ γ i w, actNodeAt t = some (γ, i, w) → ¬ (γ <+: thomasonTruePath n)) ∧
      (∀ t ≥ s₀, ∀ γ, appointAt t = some γ → ¬ (γ <+: thomasonTruePath n)) := by
  classical
  let B : Set ℕ :=
    leftInjuryStages stageOutcome (thomasonTruePath n) ∪
      (⋃ j ∈ Finset.range (n + 1),
        {t : ℕ | ∃ i w, actNodeAt t = some (thomasonTruePath j, i, w)}) ∪
      (⋃ j ∈ Finset.range (n + 1),
        {t : ℕ | appointAt t = some (thomasonTruePath j)})
  have hB_fin : B.Finite :=
    ((isTruePath_truePath stageOutcome).finite_leftInjuryStages n |>.union
      ((Finset.finite_toSet _).biUnion fun j _ => finite_actNodeAt_thomasonTruePath j)).union
      ((Finset.finite_toSet _).biUnion fun j _ => finite_appointAt_thomasonTruePath j)
  let s₀ := hB_fin.toFinset.sup id + 1
  have hnotB : ∀ t ≥ s₀, t ∉ B := fun t ht hmem => by
    have hle : t ≤ hB_fin.toFinset.sup id := Finset.le_sup (f := id) (hB_fin.mem_toFinset.mpr hmem)
    omega
  refine ⟨s₀, fun t ht hi => ?_, fun t ht γ i w hact hpref => ?_, fun t ht γ happ hpref => ?_⟩
  · rcases initialized_thomasonTruePath_mem hi with hL | ⟨j, hj, i', w', hact'⟩
    · exact hnotB t ht (Set.mem_union_left _ (Set.mem_union_left _ hL))
    · exact hnotB t ht (Set.mem_union_left _ (Set.mem_union_right _
        (Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_lt hj)) ⟨i', w', hact'⟩)))
  · obtain ⟨hlen, hγ⟩ := eq_thomasonTruePath_of_isPrefix hpref
    rw [hγ] at hact
    exact hnotB t ht (Set.mem_union_left _ (Set.mem_union_right _
      (Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hlen)) ⟨i, w, hact⟩)))
  · obtain ⟨hlen, hγ⟩ := eq_thomasonTruePath_of_isPrefix hpref
    rw [hγ] at happ
    exact hnotB t ht (Set.mem_union_right _
      (Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hlen)) happ))

/-- Monotonicity of `record` along an uninitialized even-depth node `α`. -/
theorem record_mono_of_not_init {s : ℕ} {α : List Bool} (heven : α.length % 2 = 0)
    (hnot : ¬ initialized s α) :
    ((state s).node α).record ≤ ((state (s + 1)).node α).record := by
  by_cases hvis : α ++ [false] <+: accPath s
  · rw [record_succ_of_visit_even heven hvis hnot]
    have hf := stageOutcome_of_append_singleton_isPrefix hvis
    rw [stageOutcome_even heven] at hf
    simp only [decide_eq_false_iff_not, not_le] at hf
    exact hf.le
  · rw [record_succ_of_not_visit_even heven hvis hnot]

/-- Persistence of a lower bound on `record` at an uninitialized even-depth node `α`. -/
theorem record_ge_of_visit {s t : ℕ} {α : List Bool} (heven : α.length % 2 = 0)
    (hvis : α ++ [false] <+: accPath s) (hst : s < t)
    (hno : ∀ u, s ≤ u → u < t → ¬ initialized u α) :
    lengthAgree (state s).entries (α.length / 2) s ≤ ((state t).node α).record := by
  have h1 : ((state (s + 1)).node α).record = lengthAgree (state s).entries (α.length / 2) s :=
    record_succ_of_visit_even heven hvis (hno s le_rfl hst)
  rw [← h1]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hst)
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have hnot : ¬ initialized (s + 1 + d) α := hno (s + 1 + d) (by omega) (by omega)
    exact (ih (by omega) (fun u hu1 hu2 => hno u hu1 (by omega))).trans
      (record_mono_of_not_init heven hnot)

end WitnessAndTruePath

end TuringDegree.ThomasonLattice

/-! ### Uniform c.e. family `Set.thomasonSet`, injective enumeration, and joins -/

namespace Set

open TuringDegree.ThomasonLattice

/-- Uniformly c.e. family of sets `(Set.thomasonSet i)_{i ∈ ℕ}` constructed from Thomason's
priority tree: `2 * x` for `x ∈ A_i`, together with all odd integers `2 * k + 1`. -/
def thomasonSet (i : ℕ) : Set ℕ :=
  {y | (∃ x, x ∈ thomasonRawSet i ∧ y = 2 * x) ∨ ∃ k, y = 2 * k + 1}

/-- Explicit primitive-recursive injective enumeration `Set.thomasonEnum i` of `Set.thomasonSet i`.
-/
def thomasonEnum (i m : ℕ) : ℕ :=
  ((thomasonStageList i (m + 1))[m]?).getD 0

/-- Definitional unfolding of `Set.thomasonSet`. -/
theorem thomasonSet_def (i : ℕ) :
    thomasonSet i = {y | (∃ x, x ∈ thomasonRawSet i ∧ y = 2 * x) ∨ ∃ k, y = 2 * k + 1} :=
  (rfl)

/-- `Set.thomasonEnum` is jointly primitive recursive in `(i, m)`. -/
theorem primrec₂_thomasonEnum : Primrec₂ thomasonEnum :=
  (Primrec.option_getD.comp
    (Primrec.list_getElem?.comp
      (primrec₂_thomasonStageList.comp Primrec.fst (Primrec.succ.comp Primrec.snd)) Primrec.snd)
    (Primrec.const 0)).to₂.of_eq fun _ _ => rfl

/-- `Set.thomasonEnum` is jointly computable in `(i, m)`. -/
theorem computable₂_thomasonEnum : Computable₂ thomasonEnum :=
  primrec₂_thomasonEnum.to_comp

private theorem thomasonStageList_spec (i s : ℕ) :
    (thomasonStageList i s).Nodup ∧
      (∀ y ∈ thomasonStageList i s,
        (∃ t < s, ∃ w, enumAt t = some (i, w) ∧ y = 2 * w) ∨ (∃ k ≤ s, y = 2 * k + 1)) ∧
      (∀ k ≤ s, 2 * k + 1 ∈ thomasonStageList i s) ∧
      (∀ t < s, ∀ w, enumAt t = some (i, w) → 2 * w ∈ thomasonStageList i s) ∧
      s + 1 ≤ (thomasonStageList i s).length := by
  induction s with
  | zero =>
    refine ⟨by simp, fun y hy => ?_, fun k hk => ?_, fun t ht => by omega, by simp⟩
    · simp only [thomasonStageList_zero, List.mem_singleton] at hy
      exact Or.inr ⟨0, le_rfl, hy⟩
    · obtain rfl := Nat.le_zero.mp hk; simp
  | succ s ih =>
    rcases ih with ⟨hnod, hmem, hodd, heven, hlen⟩
    rw [thomasonStageList_succ]
    let tail : List ℕ := match enumAt s with
      | some (j, w) => if j = i then [2 * w, 2 * (s + 1) + 1] else [2 * (s + 1) + 1]
      | none => [2 * (s + 1) + 1]
    have hnew_odd : 2 * (s + 1) + 1 ∉ thomasonStageList i s := fun hy => by
      rcases hmem _ hy with ⟨t, -, w, -, hw⟩ | ⟨k, hk, hk'⟩ <;> omega
    have htail_nod : tail.Nodup := by
      dsimp only [tail]; cases he : enumAt s with
      | none => simp
      | some jw => by_cases hj : jw.1 = i <;> simp [hj]; omega
    have hdisj : ∀ x ∈ thomasonStageList i s, x ∉ tail := by
      intro x hx₁ hx₂; dsimp only [tail] at hx₂; cases he : enumAt s with
      | none => simp only [he, List.mem_singleton] at hx₂; exact hnew_odd (hx₂ ▸ hx₁)
      | some jw =>
        rcases jw with ⟨j, w⟩; rw [he] at hx₂; by_cases hj : j = i
        · subst hj; simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at hx₂
          rcases hx₂ with rfl | rfl
          · rcases hmem _ hx₁ with ⟨t, ht, w', htw', hw'⟩ | ⟨k, -, hk⟩
            · have : w' = w := by omega
              subst this; exact ht.ne (enumAt_injective_witness htw' he).1
            · omega
          · exact hnew_odd hx₁
        · simp only [hj, ↓reduceIte, List.mem_singleton] at hx₂; exact hnew_odd (hx₂ ▸ hx₁)
    have htail_mem : ∀ y ∈ tail,
        (∃ w, enumAt s = some (i, w) ∧ y = 2 * w) ∨ y = 2 * (s + 1) + 1 := by
      intro y hy; dsimp only [tail] at hy; cases he : enumAt s with
      | none => simp only [he, List.mem_singleton] at hy; exact Or.inr hy
      | some jw =>
        rcases jw with ⟨j, w⟩; rw [he] at hy; by_cases hj : j = i
        · subst hj; simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact Or.inl ⟨w, rfl, rfl⟩
          · exact Or.inr rfl
        · simp only [hj, ↓reduceIte, List.mem_singleton] at hy; exact Or.inr hy
    have hodd_tail : 2 * (s + 1) + 1 ∈ tail := by
      dsimp only [tail]; cases enumAt s with
      | none => simp
      | some jw => by_cases hj : jw.1 = i <;> simp [hj]
    have heven_tail : ∀ w, enumAt s = some (i, w) → 2 * w ∈ tail := fun w hw => by
      dsimp only [tail]; simp [hw]
    have hlen_tail : 1 ≤ tail.length := by
      dsimp only [tail]; cases enumAt s with
      | none => simp
      | some jw => by_cases hj : jw.1 = i <;> simp [hj]
    refine ⟨hnod.append htail_nod hdisj, ?_, ?_, ?_, ?_⟩
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · rcases hmem y hy with ⟨t, ht, w, htw, rfl⟩ | ⟨k, hk, rfl⟩
        · exact Or.inl ⟨t, Nat.lt_succ_of_lt ht, w, htw, rfl⟩
        · exact Or.inr ⟨k, Nat.le_succ_of_le hk, rfl⟩
      · rcases htail_mem y hy with ⟨w, hw, rfl⟩ | rfl
        · exact Or.inl ⟨s, Nat.lt_succ_self s, w, hw, rfl⟩
        · exact Or.inr ⟨s + 1, le_rfl, rfl⟩
    · intro k hk; rw [List.mem_append]
      rcases Nat.le_succ_iff_eq_or_le.mp hk with rfl | hk'
      · exact Or.inr hodd_tail
      · exact Or.inl (hodd k hk')
    · intro t ht w htw; rw [List.mem_append]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht' | rfl
      · exact Or.inl (heven t ht' w htw)
      · exact Or.inr (heven_tail w htw)
    · rw [List.length_append]
      change s + 1 + 1 ≤ (thomasonStageList i s).length + tail.length; omega

private theorem thomasonStageList_isPrefix {i s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    thomasonStageList i s₁ <+: thomasonStageList i s₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih =>
    exact (ih (Nat.le_add_right _ _)).trans ⟨_, (thomasonStageList_succ i (s₁ + d)).symm⟩

private theorem thomasonEnum_eq_getElem {i m s : ℕ} (hms : m + 1 ≤ s) :
    thomasonEnum i m =
      (thomasonStageList i s)[m]'(lt_trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hms)
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (thomasonStageList_spec i s).2.2.2.2)) := by
  have hm1 : m < (thomasonStageList i (m + 1)).length := by
    have := (thomasonStageList_spec i (m + 1)).2.2.2.2
    omega
  dsimp only [thomasonEnum]
  rw [List.getElem?_eq_getElem hm1, Option.getD_some]
  have hpref := thomasonStageList_isPrefix (i := i) hms
  exact hpref.getElem hm1

/-- For each `i`, `Set.thomasonEnum i` is injective. -/
theorem thomasonEnum_injective (i : ℕ) : Function.Injective (thomasonEnum i) := by
  intro m₁ m₂ heq
  let s := max m₁ m₂ + 1
  have hm₁ : m₁ + 1 ≤ s := by omega
  have hm₂ : m₂ + 1 ≤ s := by omega
  rw [thomasonEnum_eq_getElem hm₁, thomasonEnum_eq_getElem hm₂] at heq
  exact (thomasonStageList_spec i s).1.getElem_inj_iff.mp heq

/-- Range of `Set.thomasonEnum i` equals `Set.thomasonSet i`. -/
theorem range_thomasonEnum (i : ℕ) : range (thomasonEnum i) = thomasonSet i := by
  ext y; rw [thomasonSet_def, thomasonRawSet_def]; constructor
  · rintro ⟨m, rfl⟩
    have hmem : thomasonEnum i m ∈ thomasonStageList i (m + 1) := by
      rw [thomasonEnum_eq_getElem (s := m + 1) le_rfl]; exact List.getElem_mem _
    rcases (thomasonStageList_spec i (m + 1)).2.1 _ hmem with ⟨t, -, w, htw, hw⟩ | ⟨k, -, hk⟩
    · exact Or.inl ⟨w, ⟨t, htw⟩, hw⟩
    · exact Or.inr ⟨k, hk⟩
  · rintro (⟨w, ⟨t, htw⟩, rfl⟩ | ⟨k, rfl⟩)
    · obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp
        ((thomasonStageList_spec i (t + 1)).2.2.2.1 t (Nat.lt_succ_self t) w htw)
      refine ⟨m, ?_⟩
      rw [thomasonEnum_eq_getElem (le_max_left m.succ (t + 1)), ← hget]
      exact ((thomasonStageList_isPrefix (le_max_right (m + 1) (t + 1))).getElem hm).symm
    · obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp
        ((thomasonStageList_spec i k).2.2.1 k le_rfl)
      refine ⟨m, ?_⟩
      rw [thomasonEnum_eq_getElem (le_max_left m.succ k), ← hget]
      exact ((thomasonStageList_isPrefix (le_max_right (m + 1) k)).getElem hm).symm

/-- The uniform relation `(i, y) ↦ y ∈ Set.thomasonSet i` is computably enumerable. -/
theorem rePred_thomasonSet : REPred fun p : ℕ × ℕ => p.2 ∈ thomasonSet p.1 := by
  have hmem : ∀ p : ℕ × ℕ, p.2 ∈ thomasonSet p.1 ↔ ∃ m, thomasonEnum p.1 m = p.2 := fun p => by
    rw [← range_thomasonEnum]
    exact Iff.symm Set.mem_range
  have hpred : ComputablePred fun q : (ℕ × ℕ) × ℕ => thomasonEnum q.1.1 q.2 = q.1.2 :=
    (Primrec.eq.comp
      (primrec₂_thomasonEnum.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.snd.comp Primrec.fst)).computablePred
  exact (PaperLib.REPred.exists_primcodable hpred.to_re).of_eq fun p => (hmem p).symm

/-- Each `Set.thomasonSet i` is computably enumerable. -/
theorem rePred_thomasonSet_at (i : ℕ) : REPred (· ∈ thomasonSet i) :=
  rePred_thomasonSet.comp (Computable.pair (Computable.const i) Computable.id)

/-- Finite effective join `Set.thomasonJoin F` coding `⊕_{i ∈ F} Set.thomasonSet i` via
`Nat.pair i y ∈ thomasonJoin F ↔ i ∈ F ∧ y ∈ thomasonSet i`. -/
def thomasonJoin (F : Finset ℕ) : Set ℕ :=
  {z | z.unpair.1 ∈ F ∧ z.unpair.2 ∈ thomasonSet z.unpair.1}

/-- Definitional unfolding of `Set.thomasonJoin`. -/
theorem thomasonJoin_def (F : Finset ℕ) :
    thomasonJoin F = {z | z.unpair.1 ∈ F ∧ z.unpair.2 ∈ thomasonSet z.unpair.1} := (rfl)

/-- Membership characterization of `Set.thomasonJoin`. -/
@[simp, grind =] theorem mem_thomasonJoin {F : Finset ℕ} {z : ℕ} :
    z ∈ thomasonJoin F ↔ z.unpair.1 ∈ F ∧ z.unpair.2 ∈ thomasonSet z.unpair.1 := Iff.rfl

/-- `Set.thomasonJoin ∅ = ∅`. -/
@[simp] theorem thomasonJoin_empty : thomasonJoin ∅ = ∅ := by
  ext z; simp

/-- `Set.thomasonJoin (F ∪ G) = Set.thomasonJoin F ∪ Set.thomasonJoin G`. -/
theorem thomasonJoin_union (F G : Finset ℕ) :
    thomasonJoin (F ∪ G) = thomasonJoin F ∪ thomasonJoin G := by
  ext z
  simp only [mem_thomasonJoin, Finset.mem_union, Set.mem_union]
  tauto

/-- `Set.thomasonJoin F` is computably enumerable for every `F : Finset ℕ`. -/
theorem rePred_thomasonJoin (F : Finset ℕ) : REPred (· ∈ thomasonJoin F) := by
  let u := Finset.equivBitIndices.symm F
  have hmem : ComputablePred (fun z : ℕ => z.unpair.1 ∈ F) :=
    ((Primrec.mem_equivBitIndices.comp (Primrec.const u)
      (Primrec.fst.comp Primrec.unpair)).computablePred).of_eq fun z => by simp [u]
  exact hmem.to_re.and (rePred_thomasonSet.comp Computable.unpair)

end Set

/-! ### Thomason degree map `thomasonDeg`, upper semilattice, and c.e. properties -/

namespace TuringDegree

open TuringDegree.ThomasonLattice

/-- Thomason's lattice embedding map `Finset ℕ → TuringDegree`. -/
noncomputable def thomasonDeg (F : Finset ℕ) : TuringDegree :=
  ofSet (Set.thomasonJoin F)

/-- Definitional unfolding of `TuringDegree.thomasonDeg`. -/
theorem thomasonDeg_def (F : Finset ℕ) : thomasonDeg F = ofSet (Set.thomasonJoin F) := (rfl)

/-- Every degree in the image of `TuringDegree.thomasonDeg` is computably enumerable. -/
theorem isCE_thomasonDeg (F : Finset ℕ) : (thomasonDeg F).IsCE :=
  isCE_iff.mpr ⟨Set.thomasonJoin F, Set.rePred_thomasonJoin F, rfl⟩

/-- `thomasonDeg ∅ = ⊥`. -/
@[simp] theorem thomasonDeg_empty : thomasonDeg ∅ = ⊥ := by
  simp [thomasonDeg_def]


end TuringDegree
