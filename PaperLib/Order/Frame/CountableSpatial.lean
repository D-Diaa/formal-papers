/-
Copyright (c) 2026 Google LLC. Apache-2.0 license.
-/
module

public import PaperLib.Order.Frame.Point

/-!
# Spatiality of Countable Frames

This module proves, under standard Lean axioms, that every countable frame is spatial
(`Order.instIsSpatialOfCountable`), following Marcel Erné's binary-splitting argument:
if two elements `u` and `v` satisfy `¬ u ≤ v` and cannot be separated by any localic point
`ξ : Locale.PT L`, then iterative Heyting-implication splitting builds a binary tree whose
prefix-free branches inject `ℕ → Bool` into `L`, contradicting countability.

## Main results

* `Order.instIsSpatialOfCountable`: every countable frame `L` is spatial (`Order.IsSpatial L`).
* `Order.isSpatial_bool`, `Order.isSpatial_fin_three`: finite spatial-frame witnesses on `Bool`
  and `Fin 3`.

## References

* M. Erné, *Web spaces and worldwide web spaces: topological aspects of domain theory*,
  Logical Methods in Computer Science 15(1:23), 2019, Lemma 1.1.
  DOI: `10.23638/lmcs-15(1:23)2019`.
* J. Picado and A. Pultr, *Frames and Locales: Topology without Points*,
  Frontiers in Mathematics, Birkhäuser, 2012.
  DOI: `10.1007/978-3-0348-0154-6`.

## Tags

frame, locale, spatial frame, countable frame, localic point, completely prime filter
-/

public section

namespace Order

section CountableFrameSpatial

private def HasNoSeparatingPt {L : Type*} [CompleteLattice L] (v x : L) : Prop :=
  ¬ x ≤ v ∧ ¬ ∃ ξ : Locale.PT L, ξ x ∧ ¬ ξ v

section FrameTree

variable {L : Type*} [Frame L]

private lemma isCompletelyPrimeFilter_not_inf_le {v x : L} (hxv : ¬ x ≤ v)
    (hsplit : ∀ y : L, ¬ x ⊓ y ≤ v → x ⊓ (y ⇨ v) ≤ v) :
    IsCompletelyPrimeFilter {z : L | ¬ x ⊓ z ≤ v} := by
  refine ⟨by simpa only [Set.mem_ofPred_eq, inf_top_eq] using hxv,
    by simp only [Set.mem_ofPred_eq, inf_bot_eq, bot_le, not_true_eq_false, not_false_eq_true],
    ?_, ?_, ?_⟩
  · intro y z hy hz hxyz
    have hz_imp : x ⊓ (z ⇨ v) ≤ v := hsplit z hz
    have hyz_le : (x ⊓ y) ⊓ z ≤ v := by simpa only [inf_assoc] using hxyz
    exact hy (le_trans (le_inf inf_le_left (le_himp_iff.mpr hyz_le)) hz_imp)
  · intro y z hy hyz hxz
    exact hy (le_trans (inf_le_inf_left x hyz) hxz)
  · intro S hS
    by_contra! hall
    apply hS
    rw [inf_sSup_eq]
    refine iSup₂_le fun s hs ↦ ?_
    by_contra hnot
    exact hall s hs hnot

private lemma exists_split_of_hasNoSeparatingPt {v x : L}
    (hx : HasNoSeparatingPt v x) : ∃ y : L, ¬ x ⊓ y ≤ v ∧ ¬ x ⊓ (y ⇨ v) ≤ v := by
  by_contra! hsplit
  have hF := isCompletelyPrimeFilter_not_inf_le hx.1 hsplit
  let ξ := Locale.PT.ofCompletelyPrimeFilter
    (CompletelyPrimeFilter.ofSet {z : L | ¬ x ⊓ z ≤ v} hF)
  apply hx.2
  refine ⟨ξ, ?_, ?_⟩
  · change ¬ x ⊓ x ≤ v
    rw [inf_idem]
    exact hx.1
  · change ¬ ¬ x ⊓ v ≤ v
    exact not_not_intro inf_le_right

private noncomputable def splitElem (v x : L) : L := by
  classical
  exact if h : ∃ y : L, ¬ x ⊓ y ≤ v ∧ ¬ x ⊓ (y ⇨ v) ≤ v then h.choose else ⊥

private lemma splitElem_spec {v x : L} (hx : HasNoSeparatingPt v x) :
    ¬ x ⊓ splitElem v x ≤ v ∧ ¬ x ⊓ (splitElem v x ⇨ v) ≤ v := by
  classical
  have hex := exists_split_of_hasNoSeparatingPt hx
  simpa only [splitElem, dite_eq_left hex] using hex.choose_spec

private lemma hasNoSeparatingPt_of_le {v x z : L}
    (hx : HasNoSeparatingPt v x) (hzx : z ≤ x) (hzv : ¬ z ≤ v) : HasNoSeparatingPt v z :=
  ⟨hzv, fun ⟨ξ, hξz, hξv⟩ ↦ hx.2 ⟨ξ, OrderHomClass.mono ξ hzx hξz, hξv⟩⟩

private lemma hasNoSeparatingPt_left_branch {v x : L}
    (hx : HasNoSeparatingPt v x) : HasNoSeparatingPt v (x ⊓ splitElem v x) :=
  hasNoSeparatingPt_of_le hx inf_le_left (splitElem_spec hx).1

private lemma hasNoSeparatingPt_right_branch {v x : L}
    (hx : HasNoSeparatingPt v x) : HasNoSeparatingPt v (x ⊓ (splitElem v x ⇨ v)) :=
  hasNoSeparatingPt_of_le hx inf_le_left (splitElem_spec hx).2

private lemma split_branches_inf_le (v x : L) :
    (x ⊓ splitElem v x) ⊓ (x ⊓ (splitElem v x ⇨ v)) ≤ v :=
  (inf_le_inf inf_le_right inf_le_right).trans inf_himp_le

private noncomputable def treeElem (u v : L) : List Bool → L
  | [] => u
  | false :: s => treeElem u v s ⊓ splitElem v (treeElem u v s)
  | true :: s => treeElem u v s ⊓ (splitElem v (treeElem u v s) ⇨ v)

private lemma treeElem_cons_le (u v : L) (b : Bool) (s : List Bool) :
    treeElem u v (b :: s) ≤ treeElem u v s := by
  cases b <;> exact inf_le_left

private lemma treeElem_append_le (u v : L) (p s : List Bool) :
    treeElem u v (p ++ s) ≤ treeElem u v s := by
  induction p with
  | nil => exact le_rfl
  | cons b p ih => exact le_trans (treeElem_cons_le u v b (p ++ s)) ih

private lemma treeElem_step_inf_le (u v : L) (s : List Bool) :
    treeElem u v (false :: s) ⊓ treeElem u v (true :: s) ≤ v :=
  split_branches_inf_le v (treeElem u v s)

private lemma treeElem_divergent_inf_le (u v : L)
    {p₁ p₂ s : List Bool} {b₁ b₂ : Bool} (hb : b₁ ≠ b₂) :
    treeElem u v (p₁ ++ b₁ :: s) ⊓ treeElem u v (p₂ ++ b₂ :: s) ≤ v := by
  refine le_trans (inf_le_inf (treeElem_append_le u v p₁ (b₁ :: s))
    (treeElem_append_le u v p₂ (b₂ :: s))) ?_
  cases b₁ <;> cases b₂
  · exact (hb rfl).elim
  · exact treeElem_step_inf_le u v s
  · rw [inf_comm]
    exact treeElem_step_inf_le u v s
  · exact (hb rfl).elim

private lemma hasNoSeparatingPt_treeElem {u v : L}
    (hu : HasNoSeparatingPt v u) (s : List Bool) : HasNoSeparatingPt v (treeElem u v s) := by
  induction s with
  | nil => exact hu
  | cons b s ih =>
    cases b
    · exact hasNoSeparatingPt_left_branch ih
    · exact hasNoSeparatingPt_right_branch ih

end FrameTree

private def encBit (b : Bool) : List Bool :=
  if b then [true, false] else [false, true]

private def encPrefix (f : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => encBit (f n) ++ encPrefix f n

private def leafNode (f : ℕ → Bool) (n : ℕ) : List Bool :=
  [true, true] ++ encPrefix f n

private lemma encPrefix_eq_of_lt {f g : ℕ → Bool} {n : ℕ} (h : ∀ k < n, f k = g k) :
    encPrefix f n = encPrefix g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [encPrefix, h n (Nat.lt_succ_self n),
      ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk)]

private lemma encPrefix_decomp {f : ℕ → Bool} {k n : ℕ} (hkn : k < n) :
    ∃ q : List Bool, encPrefix f n = q ++ encBit (f k) ++ encPrefix f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkn with hlt | rfl
    · obtain ⟨q, hq⟩ := ih hlt
      refine ⟨encBit (f n) ++ q, ?_⟩
      simp only [encPrefix, hq, List.append_assoc]
    · exact ⟨[], rfl⟩

section BranchInjection

variable {L : Type*} [Frame L]

private lemma leafNode_inf_le_of_lt_diff (u v : L)
    {f g : ℕ → Bool} {n m k : ℕ} (hkn : k < n) (hnm : n ≤ m) (hfg : f k ≠ g k) :
    treeElem u v (leafNode f n) ⊓ treeElem u v (leafNode g m) ≤ v := by
  classical
  have hex : ∃ j < n, f j ≠ g j := ⟨k, hkn, hfg⟩
  have hk₀_spec := Nat.find_spec hex
  have hk₀_min : ∀ j < Nat.find hex, f j = g j := fun j hj ↦ by
    by_contra hne
    exact Nat.find_min hex hj ⟨lt_trans hj hk₀_spec.1, hne⟩
  generalize Nat.find hex = k₀ at hk₀_spec hk₀_min
  have hs : encPrefix f k₀ = encPrefix g k₀ := encPrefix_eq_of_lt hk₀_min
  obtain ⟨q₁, hq₁⟩ := encPrefix_decomp (f := f) hk₀_spec.1
  obtain ⟨q₂, hq₂⟩ := encPrefix_decomp (f := g) (lt_of_lt_of_le hk₀_spec.1 hnm)
  cases hfk₀ : f k₀ <;> cases hgk₀ : g k₀
  · exact (hk₀_spec.2 (hfk₀.trans hgk₀.symm)).elim
  · have h1 : leafNode f n = ([true, true] ++ q₁ ++ [false]) ++ (true :: encPrefix f k₀) := by
      simp [leafNode, encBit, hq₁, hfk₀]
    have h2 : leafNode g m = ([true, true] ++ q₂ ++ [true]) ++ (false :: encPrefix f k₀) := by
      simp [leafNode, encBit, hq₂, hgk₀, hs]
    rw [h1, h2]
    exact treeElem_divergent_inf_le u v (by decide)
  · have h1 : leafNode f n = ([true, true] ++ q₁ ++ [true]) ++ (false :: encPrefix f k₀) := by
      simp [leafNode, encBit, hq₁, hfk₀]
    have h2 : leafNode g m = ([true, true] ++ q₂ ++ [false]) ++ (true :: encPrefix f k₀) := by
      simp [leafNode, encBit, hq₂, hgk₀, hs]
    rw [h1, h2]
    exact treeElem_divergent_inf_le u v (by decide)
  · exact (hk₀_spec.2 (hfk₀.trans hgk₀.symm)).elim

private lemma leafNode_inf_le_of_lt_agree (u v : L)
    {f g : ℕ → Bool} {n m : ℕ} (hnm : n < m) (hagree : ∀ k < n, f k = g k) :
    treeElem u v (leafNode f n) ⊓ treeElem u v (leafNode g m) ≤ v := by
  have hs : encPrefix f n = encPrefix g n := encPrefix_eq_of_lt hagree
  obtain ⟨q, hq⟩ := encPrefix_decomp (f := g) hnm
  cases hgn : g n
  · have h1 : leafNode f n = [] ++ (true :: (true :: encPrefix f n)) := rfl
    have h2 : leafNode g m = ([true, true] ++ q) ++ (false :: (true :: encPrefix f n)) := by
      simp [leafNode, encBit, hq, hgn, hs]
    rw [h1, h2]
    exact treeElem_divergent_inf_le u v (by decide)
  · have h1 : leafNode f n = [true] ++ (true :: encPrefix f n) := rfl
    have h2 : leafNode g m = ([true, true] ++ q ++ [true]) ++ (false :: encPrefix f n) := by
      simp [leafNode, encBit, hq, hgn, hs]
    rw [h1, h2]
    exact treeElem_divergent_inf_le u v (by decide)

private lemma leafNode_inf_le_of_lt (u v : L)
    {f g : ℕ → Bool} {n m : ℕ} (hnm : n < m) :
    treeElem u v (leafNode f n) ⊓ treeElem u v (leafNode g m) ≤ v := by
  by_cases hdiff : ∃ k < n, f k ≠ g k
  · obtain ⟨k, hkn, hfg⟩ := hdiff
    exact leafNode_inf_le_of_lt_diff u v hkn (le_of_lt hnm) hfg
  · push Not at hdiff
    exact leafNode_inf_le_of_lt_agree u v hnm hdiff

private lemma leafNode_inf_le_of_ne (u v : L)
    {f g : ℕ → Bool} {n m : ℕ} (h : n ≠ m ∨ ∃ k < n, f k ≠ g k) :
    treeElem u v (leafNode f n) ⊓ treeElem u v (leafNode g m) ≤ v := by
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · exact leafNode_inf_le_of_lt u v hlt
  · obtain ⟨k, hkn, hfg⟩ := h.resolve_left (not_not_intro rfl)
    exact leafNode_inf_le_of_lt_diff u v hkn le_rfl hfg
  · rw [inf_comm]
    exact leafNode_inf_le_of_lt u v hgt

private noncomputable def branchElem (u v : L) (f : ℕ → Bool) : L :=
  ⨆ n : ℕ, treeElem u v (leafNode f n)

private lemma branchElem_injective {u v : L}
    (hu : HasNoSeparatingPt v u) : Function.Injective (branchElem u v) := by
  intro f g hfg
  by_contra hne
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  let w := treeElem u v (leafNode f (k + 1))
  have hw_le : w ≤ branchElem u v f := le_iSup (fun n ↦ treeElem u v (leafNode f n)) (k + 1)
  have hw_le_g : w ≤ branchElem u v g := hfg ▸ hw_le
  have hw_not_le : ¬ w ≤ v := (hasNoSeparatingPt_treeElem hu (leafNode f (k + 1))).1
  have hw_inf : w ⊓ branchElem u v g ≤ v := by
    rw [branchElem, ← sSup_range, inf_sSup_eq]
    refine iSup₂_le ?_
    rintro _ ⟨m, rfl⟩
    refine leafNode_inf_le_of_ne u v ?_
    by_cases hkm : k + 1 = m
    · exact Or.inr ⟨k, Nat.lt_succ_self k, hk⟩
    · exact Or.inl hkm
  exact hw_not_le (le_trans (le_inf le_rfl hw_le_g) hw_inf)

end BranchInjection

private theorem not_countable_nat_bool : ¬ Countable (ℕ → Bool) := by
  classical
  intro hcnt
  have hinj : Function.Injective (fun s : Set ℕ ↦ fun n : ℕ ↦ decide (n ∈ s)) := by
    intro s t hst
    ext n
    simpa only [decide_eq_decide] using congrFun hst n
  have hset : Countable (Set ℕ) := hinj.countable
  obtain ⟨e⟩ := nonempty_embedding_nat (Set ℕ)
  exact Function.cantor_injective e e.injective

/-- Every countable frame `L` is spatial (Erné, 2019, Lemma 1.1): if `¬ u ≤ v`, then some
localic point `ξ : Locale.PT L` satisfies `ξ u` and `¬ ξ v`. -/
instance instIsSpatialOfCountable {L : Type*} [Frame L] [Countable L] : IsSpatial L where
  exists_pt_of_not_le {u v} huv := by
    by_contra hno
    have hu : HasNoSeparatingPt v u := ⟨huv, hno⟩
    have hcnt : Countable (ℕ → Bool) := (branchElem_injective hu).countable
    exact not_countable_nat_bool hcnt

/-- Non-vacuity witness: the two-element Boolean frame `Bool` is spatial. -/
theorem isSpatial_bool : IsSpatial Bool :=
  inferInstance

/-- Non-vacuity witness: the three-element chain frame `Fin 3` is spatial. -/
theorem isSpatial_fin_three : IsSpatial (Fin 3) :=
  inferInstance

end CountableFrameSpatial

end Order
