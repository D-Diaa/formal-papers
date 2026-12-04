module

public import PaperLib.Combinatorics.Digraph.CliqueCover
public import PaperLib.Combinatorics.HereditaryGraph.Speed

/-!
# Ramsey-Based Clique Covers for Hereditary Digraph and Graph Classes

Formalization of the constructive Erdős–Szekeres Ramsey algorithms and the general
Ramsey-to-clique-cover reductions from Chawin–Haviv (`arXiv:2408.08382`, Sections 1–2 and
Appendix A):

1. **Constructive Ramsey algorithms (`Digraph.dRamsey`, `SimpleGraph.uRamsey`)**:
   explicit recursive Erdős–Szekeres algorithms producing `(C, I)` with `C` a clique and `I` an
   acyclic induced subdigraph (resp. independent set), achieving the classical Ramsey bounds
   `dRamseyBound s t = (s + t - 2).choose (s - 1) * 2 ^ (t - 1)` and
   `uRamseyBound s t = (s + t - 2).choose (s - 1)`.
2. **Hereditary bridges, restricted Ramsey numbers, and threshold function**:
   `SimpleGraph.GraphClass.toDigraphClass`, directed Ramsey numbers `Digraph.vecRamsey` (guarded by
   `IsLoopless`), undirected restricted Ramsey numbers `SimpleGraph.graphRamsey`, the exact bridge
   `graphRamsey 𝒳 s t = vecRamsey 𝒳.toDigraphClass s t`, and the threshold minimization
   `Digraph.ramseyThresholdFun Q n = min_{s, t ≥ 1} { s · t | Q(s + 1, t + 1) > n }`.
3. **General Ramsey-to-clique-cover theorems (`Theorem 1.3` and `Theorem 2.4`)**:
   both constructive peeling (`Digraph.iterativeCliqueCover_ramsey_length_le`,
   `SimpleGraph.iterativeCliqueCover_ramsey_length_le`) and existential bounds
   (`Digraph.cliqueCoverNumber_toNat_le_sum_inv_ramseyThresholdFun_mul_mais`,
   `SimpleGraph.cliqueCoverNumber_toNat_le_sum_inv_ramseyThresholdFun_mul_indepNum`) bounding
   `CC(D)` by `(∑_{i=1}^n 1 / f_Q(i)) · MAIS(D)`.

## Main declarations

- `Digraph.dRamseyBound`, `Digraph.dRamsey`, `Digraph.dRamsey_subset_and_isClique`,
  `Digraph.dRamsey_isAcyclic`, `Digraph.dRamsey_spec`, `Digraph.dRamsey_ramsey_bound`
- `SimpleGraph.uRamseyBound`, `SimpleGraph.uRamsey`, `SimpleGraph.uRamsey_spec`,
  `SimpleGraph.uRamsey_ramsey_bound`
- `SimpleGraph.GraphClass.toDigraphClass`, `SimpleGraph.IsGraphClass.toDigraphClass`,
  `SimpleGraph.IsHereditaryGraphClass.toDigraphClass`
- `Digraph.vecRamsey`, `SimpleGraph.graphRamsey`, `Digraph.ramseyThresholdFun`,
  `Digraph.exists_eq_ramseyThresholdFun`, `SimpleGraph.graphRamsey_eq_vecRamsey_toDigraphClass`
- `Digraph.cliqueCoverNumber_toNat_le_sum_inv_ramseyThresholdFun_mul_mais`,
  `Digraph.iterativeCliqueCover_ramsey_length_le`,
  `SimpleGraph.cliqueCoverNumber_toNat_le_sum_inv_ramseyThresholdFun_mul_indepNum`,
  `SimpleGraph.iterativeCliqueCover_ramsey_length_le`

-:
  - `\label{def:ramsey_algorithms_and_numbers}`: `Digraph.dRamseyBound`, `Digraph.dRamsey`,
    `SimpleGraph.uRamseyBound`, `SimpleGraph.uRamsey`, `Digraph.vecRamsey`,
    `SimpleGraph.graphRamsey`, `Digraph.ramseyThresholdFun`.
  - `\label{lem:dRamsey_uRamsey}` (`lemma:RamseyD`, `lemma:RamseyU` in `arXiv:2408.08382`):
    `Digraph.dRamsey_spec`, `Digraph.dRamsey_ramsey_bound`, `Digraph.vecRamsey_le_dRamseyBound`,
    `SimpleGraph.uRamsey_spec`, `SimpleGraph.uRamsey_ramsey_bound`,
    `SimpleGraph.graphRamsey_le_uRamseyBound`.
  - `\label{thm:ramsey_clique_cover}` (`thm:Intro_CC_general`, `thm:CC_general_Undir` in
    `arXiv:2408.08382`): `Digraph.cliqueCoverNumber_toNat_le_sum_inv_ramseyThresholdFun_mul_mais`,
    `Digraph.iterativeCliqueCover_ramsey_length_le`,
    `SimpleGraph.cliqueCoverNumber_toNat_le_sum_inv_ramseyThresholdFun_mul_indepNum`,
    `SimpleGraph.iterativeCliqueCover_ramsey_length_le`.
-/

@[expose] public section

open Finset Function Relation

/-! ### 1. Constructive Ramsey Algorithms (`dRamsey` and `uRamsey`) -/

namespace Digraph

section DirectedRamseyAlg

variable {V : Type*}

private def maxCard2 {α : Type*} (A B : Finset α) : Finset α :=
  if B.card ≤ A.card then A else B

private lemma maxCard2_ge {α : Type*} (A B : Finset α) :
    A.card ≤ (maxCard2 A B).card ∧ B.card ≤ (maxCard2 A B).card := by
  dsimp only [maxCard2]; split_ifs <;> omega

private lemma maxCard2_prop {α : Type*} {P : Finset α → Prop} {A B : Finset α}
    (hA : P A) (hB : P B) : P (maxCard2 A B) := by
  dsimp only [maxCard2]; split_ifs <;> assumption

private def maxCard3 {α : Type*} (A B C : Finset α) : Finset α :=
  maxCard2 A (maxCard2 B C)

private lemma maxCard3_ge {α : Type*} (A B C : Finset α) :
    A.card ≤ (maxCard3 A B C).card ∧ B.card ≤ (maxCard3 A B C).card ∧
      C.card ≤ (maxCard3 A B C).card :=
  let h1 := maxCard2_ge A (maxCard2 B C)
  let h2 := maxCard2_ge B C
  ⟨h1.1, h2.1.trans h1.2, h2.2.trans h1.2⟩

private lemma maxCard3_prop {α : Type*} {P : Finset α → Prop} {A B C : Finset α}
    (hA : P A) (hB : P B) (hC : P C) : P (maxCard3 A B C) :=
  maxCard2_prop hA (maxCard2_prop hB hC)

private lemma card_filter_erase_lt {α : Type*} [DecidableEq α] {S : Finset α}
    (hS : S.Nonempty) (p : α → Bool) :
    ((S.erase (Classical.choose hS)).filter (fun v ↦ p v)).card < S.card :=
  (Finset.card_filter_le _ _).trans_lt (Finset.card_erase_lt_of_mem (Classical.choose_spec hS))

private lemma filter_erase_subset {α : Type*} [DecidableEq α] (S : Finset α) (u : α)
    (p : α → Bool) : (S.erase u).filter (fun v ↦ p v) ⊆ S :=
  (Finset.filter_subset _ _).trans (Finset.erase_subset u S)

/-- Classical directed Erdős–Szekeres upper bound `\binom{s + t - 2}{s - 1} \cdot 2^{t - 1}`. -/
def dRamseyBound (s t : ℕ) : ℕ :=
  (s + t - 2).choose (s - 1) * 2 ^ (t - 1)

/-- Definitional expansion of `Digraph.dRamseyBound`. -/
lemma dRamseyBound_def (s t : ℕ) :
    dRamseyBound s t = (s + t - 2).choose (s - 1) * 2 ^ (t - 1) := rfl

/-- Positivity of `dRamseyBound s t` for all `s, t ≥ 1`. -/
theorem one_le_dRamseyBound {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) : 1 ≤ dRamseyBound s t :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (pow_pos (by decide) _)

/-- Pascal recurrence for `dRamseyBound` when `2 ≤ s` and `2 ≤ t`. -/
theorem dRamseyBound_recurrence {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) :
    dRamseyBound (s - 1) t + 2 * dRamseyBound s (t - 1) = dRamseyBound s t := by
  simp only [dRamseyBound_def]
  have h1 : s - 1 + t - 2 = (s + t - 4) + 1 := by omega
  have h2 : s + (t - 1) - 2 = (s + t - 4) + 1 := by omega
  have h3 : s + t - 2 = (s + t - 4) + 2 := by omega
  have hch : (s + t - 4 + 1).choose (s - 2) + (s + t - 4 + 1).choose ((s - 2) + 1) =
      (s + t - 4 + 2).choose ((s - 2) + 1) :=
    (Nat.choose_succ_succ (s + t - 4 + 1) (s - 2)).symm
  rw [h1, h2, h3, show s - 1 - 1 = s - 2 by omega, show t - 1 - 1 = t - 2 by omega]
  have hpow : 2 * 2 ^ (t - 2) = 2 ^ (t - 1) := by
    rw [← pow_succ', show t - 2 + 1 = t - 1 by omega]
  calc
    (s + t - 4 + 1).choose (s - 2) * 2 ^ (t - 1) +
        2 * ((s + t - 4 + 1).choose (s - 1) * 2 ^ (t - 2))
        = ((s + t - 4 + 1).choose (s - 2) + (s + t - 4 + 1).choose ((s - 2) + 1)) *
            2 ^ (t - 1) := by rw [show (s - 2) + 1 = s - 1 by omega]; nlinarith [hpow]
    _ = (s + t - 4 + 2).choose (s - 1) * 2 ^ (t - 1) := by
          rw [hch, show (s - 2) + 1 = s - 1 by omega]

/-- Recursive directed Ramsey algorithm: partitions `S \ {u}` into bidirected neighbors `S₁`,
strict in-neighbors `S₂`, and non-in-neighbors `S₃`, and returns `(C, I)` with `C` a directed
clique and `I` an acyclic induced subset. -/
noncomputable def dRamsey (D : Digraph V) [DecidableEq V] [DecidableRel D.Adj] (S : Finset V) :
    Finset V × Finset V :=
  if hS : S.Nonempty then
    let u := Classical.choose hS
    let R := S.erase u
    let p₁ := dRamsey D (R.filter (fun v ↦ D.Adj u v ∧ D.Adj v u))
    let p₂ := dRamsey D (R.filter (fun v ↦ ¬ D.Adj u v ∧ D.Adj v u))
    let p₃ := dRamsey D (R.filter (fun v ↦ ¬ D.Adj v u))
    let max2 (A B : Finset V) := if B.card ≤ A.card then A else B
    (max2 (insert u p₁.1) (max2 p₂.1 p₃.1),
      max2 p₁.2 (max2 (insert u p₂.2) (insert u p₃.2)))
  else (∅, ∅)
termination_by S.card
decreasing_by
  all_goals exact card_filter_erase_lt hS _

/-- Definitional unfolding of `Digraph.dRamsey`. -/
lemma dRamsey_def (D : Digraph V) [DecidableEq V] [DecidableRel D.Adj] (S : Finset V) :
    dRamsey D S =
      if hS : S.Nonempty then
        let u := Classical.choose hS
        let R := S.erase u
        let p₁ := dRamsey D (R.filter (fun v ↦ D.Adj u v ∧ D.Adj v u))
        let p₂ := dRamsey D (R.filter (fun v ↦ ¬ D.Adj u v ∧ D.Adj v u))
        let p₃ := dRamsey D (R.filter (fun v ↦ ¬ D.Adj v u))
        let max2 (A B : Finset V) := if B.card ≤ A.card then A else B
        (max2 (insert u p₁.1) (max2 p₂.1 p₃.1),
          max2 p₁.2 (max2 (insert u p₂.2) (insert u p₃.2)))
      else (∅, ∅) := by
  conv_lhs => rw [dRamsey]

private lemma dRamsey_pos (D : Digraph V) [DecidableEq V] [DecidableRel D.Adj]
    {S : Finset V} (hS : S.Nonempty) :
    let u := Classical.choose hS
    let R := S.erase u
    let p₁ := dRamsey D (R.filter (fun v ↦ D.Adj u v ∧ D.Adj v u))
    let p₂ := dRamsey D (R.filter (fun v ↦ ¬ D.Adj u v ∧ D.Adj v u))
    let p₃ := dRamsey D (R.filter (fun v ↦ ¬ D.Adj v u))
    dRamsey D S = (maxCard3 (insert u p₁.1) p₂.1 p₃.1,
      maxCard3 p₁.2 (insert u p₂.2) (insert u p₃.2)) := by
  dsimp only
  conv_lhs => rw [dRamsey]
  simp only [hS, ↓reduceDIte]
  rfl

private lemma dRamsey_neg (D : Digraph V) [DecidableEq V] [DecidableRel D.Adj]
    {S : Finset V} (hS : ¬ S.Nonempty) : dRamsey D S = (∅, ∅) := by
  conv_lhs => rw [dRamsey]
  simp only [hS, ↓reduceDIte]

/-- Subset, clique, and nonemptiness invariants of `Digraph.dRamsey` (requiring no looplessness
assumption). -/
theorem dRamsey_subset_and_isClique (D : Digraph V) [DecidableEq V] [DecidableRel D.Adj]
    (S : Finset V) :
    let p := dRamsey D S
    p.1 ⊆ S ∧ p.2 ⊆ S ∧ D.IsClique (p.1 : Set V) ∧
      (S.Nonempty → p.1.Nonempty ∧ p.2.Nonempty) := by
  suffices h : ∀ n : ℕ, ∀ S : Finset V, S.card = n →
      (dRamsey D S).1 ⊆ S ∧ (dRamsey D S).2 ⊆ S ∧ D.IsClique ((dRamsey D S).1 : Set V) ∧
        (S.Nonempty → (dRamsey D S).1.Nonempty ∧ (dRamsey D S).2.Nonempty) from
    h S.card S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hScard
    by_cases hS : S.Nonempty
    · rw [dRamsey_pos D hS]
      dsimp only
      set u := Classical.choose hS; have hu : u ∈ S := Classical.choose_spec hS
      set S₁ := (S.erase u).filter (fun v ↦ D.Adj u v ∧ D.Adj v u)
      set S₂ := (S.erase u).filter (fun v ↦ ¬ D.Adj u v ∧ D.Adj v u)
      set S₃ := (S.erase u).filter (fun v ↦ ¬ D.Adj v u)
      obtain ⟨h1C, h1I, h1cl, _⟩ := ih S₁.card (hScard ▸ card_filter_erase_lt hS _) S₁ rfl
      obtain ⟨h2C, h2I, h2cl, _⟩ := ih S₂.card (hScard ▸ card_filter_erase_lt hS _) S₂ rfl
      obtain ⟨h3C, h3I, h3cl, _⟩ := ih S₃.card (hScard ▸ card_filter_erase_lt hS _) S₃ rfl
      have hC1_cl : D.IsClique ((insert u (dRamsey D S₁).1 : Finset V) : Set V) := by
        rw [Finset.coe_insert]
        exact h1cl.insert fun v hv _ ↦ (Finset.mem_filter.mp (h1C hv)).2
      refine ⟨maxCard3_prop (P := (· ⊆ S))
          (Finset.insert_subset_iff.mpr ⟨hu, h1C.trans (filter_erase_subset S u _)⟩)
          (h2C.trans (filter_erase_subset S u _)) (h3C.trans (filter_erase_subset S u _)),
        maxCard3_prop (P := (· ⊆ S)) (h1I.trans (filter_erase_subset S u _))
          (Finset.insert_subset_iff.mpr ⟨hu, h2I.trans (filter_erase_subset S u _)⟩)
          (Finset.insert_subset_iff.mpr ⟨hu, h3I.trans (filter_erase_subset S u _)⟩),
        ?_, fun _ ↦ ⟨Finset.card_pos.mp ?_, Finset.card_pos.mp ?_⟩⟩
      · apply maxCard3_prop (P := fun X : Finset V ↦ D.IsClique (X : Set V))
        · exact hC1_cl
        · exact h2cl
        · exact h3cl
      · exact (Finset.insert_nonempty u _).card_pos.trans_le (maxCard3_ge _ _ _).1
      · exact (Finset.insert_nonempty u _).card_pos.trans_le (maxCard3_ge _ _ _).2.1
    · rw [dRamsey_neg D hS]
      exact ⟨Finset.empty_subset S, Finset.empty_subset S, by simp, fun h ↦ absurd h hS⟩

/-- Acyclicity of the second component returned by `Digraph.dRamsey` when `S` has no self-loops. -/
theorem dRamsey_isAcyclic (D : Digraph V) [DecidableEq V] [DecidableRel D.Adj] (S : Finset V)
    (hloop : ∀ v ∈ S, ¬ D.Adj v v) : (D.induce ((dRamsey D S).2 : Set V)).IsAcyclic := by
  suffices h : ∀ n : ℕ, ∀ S : Finset V, S.card = n → (∀ v ∈ S, ¬ D.Adj v v) →
      (D.induce ((dRamsey D S).2 : Set V)).IsAcyclic from h S.card S rfl hloop
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hScard hSloop
    by_cases hS : S.Nonempty
    · rw [dRamsey_pos D hS]
      dsimp only
      set u := Classical.choose hS; have hu : u ∈ S := Classical.choose_spec hS
      set S₁ := (S.erase u).filter (fun v ↦ D.Adj u v ∧ D.Adj v u)
      set S₂ := (S.erase u).filter (fun v ↦ ¬ D.Adj u v ∧ D.Adj v u)
      set S₃ := (S.erase u).filter (fun v ↦ ¬ D.Adj v u)
      have h1ac := ih S₁.card (hScard ▸ card_filter_erase_lt hS _) S₁ rfl fun v hv ↦
        hSloop v (filter_erase_subset S u _ hv)
      have h2ac := ih S₂.card (hScard ▸ card_filter_erase_lt hS _) S₂ rfl fun v hv ↦
        hSloop v (filter_erase_subset S u _ hv)
      have h3ac := ih S₃.card (hScard ▸ card_filter_erase_lt hS _) S₃ rfl fun v hv ↦
        hSloop v (filter_erase_subset S u _ hv)
      have hI2_ac : (D.induce ((insert u (dRamsey D S₂).2 : Finset V) : Set V)).IsAcyclic := by
        rw [Finset.coe_insert]
        exact h2ac.induce_insert_of_isSink (hSloop u hu) fun v hv ↦
          (Finset.mem_filter.mp ((dRamsey_subset_and_isClique D S₂).2.1 hv)).2.1
      have hI3_ac : (D.induce ((insert u (dRamsey D S₃).2 : Finset V) : Set V)).IsAcyclic := by
        rw [Finset.coe_insert]
        exact h3ac.induce_insert_of_isSource (hSloop u hu) fun v hv ↦
          (Finset.mem_filter.mp ((dRamsey_subset_and_isClique D S₃).2.1 hv)).2
      apply maxCard3_prop (P := fun X : Finset V ↦ (D.induce (X : Set V)).IsAcyclic)
      · exact h1ac
      · exact hI2_ac
      · exact hI3_ac
    · rw [dRamsey_neg D hS, isAcyclic_iff]; rintro ⟨x, hx⟩ _; simp at hx

/-- Combined correctness of `Digraph.dRamsey`: returns a directed clique and an acyclic induced
subset inside `S`, both nonempty when `S.Nonempty`. -/
theorem dRamsey_spec (D : Digraph V) [DecidableEq V] [DecidableRel D.Adj] (S : Finset V)
    (hloop : ∀ v ∈ S, ¬ D.Adj v v) :
    let p := dRamsey D S
    p.1 ⊆ S ∧ p.2 ⊆ S ∧ D.IsClique (p.1 : Set V) ∧ (D.induce (p.2 : Set V)).IsAcyclic ∧
      (S.Nonempty → p.1.Nonempty ∧ p.2.Nonempty) :=
  let h := dRamsey_subset_and_isClique D S
  ⟨h.1, h.2.1, h.2.2.1, dRamsey_isAcyclic D S hloop, h.2.2.2⟩

/-- Ramsey size guarantee for `Digraph.dRamsey`:
`dRamseyBound s t ≤ S.card → s ≤ (dRamsey D S).1.card ∨ t ≤ (dRamsey D S).2.card`. -/
theorem dRamsey_ramsey_bound (D : Digraph V) [DecidableEq V] [DecidableRel D.Adj]
    (S : Finset V) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hcard : dRamseyBound s t ≤ S.card) :
    s ≤ (dRamsey D S).1.card ∨ t ≤ (dRamsey D S).2.card := by
  suffices h : ∀ m s t : ℕ, s + t = m → 1 ≤ s → 1 ≤ t → ∀ S : Finset V,
      dRamseyBound s t ≤ S.card → s ≤ (dRamsey D S).1.card ∨ t ≤ (dRamsey D S).2.card from
    h (s + t) s t rfl hs ht S hcard
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro s t hsum hs ht S hcard
    have hSne : S.Nonempty := Finset.card_pos.mp ((one_le_dRamseyBound hs ht).trans hcard)
    rw [dRamsey_pos D hSne]
    dsimp only
    set u := Classical.choose hSne; have hu : u ∈ S := Classical.choose_spec hSne
    set R := S.erase u
    set S₁ := R.filter (fun v ↦ D.Adj u v ∧ D.Adj v u)
    set S₂ := R.filter (fun v ↦ ¬ D.Adj u v ∧ D.Adj v u)
    set S₃ := R.filter (fun v ↦ ¬ D.Adj v u)
    have hmaxC := maxCard3_ge (insert u (dRamsey D S₁).1) (dRamsey D S₂).1 (dRamsey D S₃).1
    have hmaxI := maxCard3_ge (dRamsey D S₁).2 (insert u (dRamsey D S₂).2)
      (insert u (dRamsey D S₃).2)
    by_cases hs1 : s = 1
    · subst hs1; exact Or.inl ((Finset.insert_nonempty u _).card_pos.trans_le hmaxC.1)
    by_cases ht1 : t = 1
    · subst ht1; exact Or.inr ((Finset.insert_nonempty u _).card_pos.trans_le hmaxI.2.1)
    have hs2 : 2 ≤ s := by omega
    have ht2 : 2 ≤ t := by omega
    have hpart : S₁.card + S₂.card + S₃.card = R.card := by
      have h12 : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1
      have h13 : Disjoint S₁ S₃ := Finset.disjoint_filter.mpr fun _ _ h1 h3 ↦ h3 h1.2
      have h23 : Disjoint S₂ S₃ := Finset.disjoint_filter.mpr fun _ _ h2 h3 ↦ h3 h2.2
      have hun : S₁ ∪ S₂ ∪ S₃ = R := by
        ext v; simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter]; tauto
      rw [← hun, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
        Finset.card_union_of_disjoint h12]
    have hR : R.card + 1 = S.card := Finset.card_erase_add_one hu
    have hrec := dRamseyBound_recurrence hs2 ht2
    have hcases : dRamseyBound (s - 1) t ≤ S₁.card ∨
        dRamseyBound s (t - 1) ≤ S₂.card ∨ dRamseyBound s (t - 1) ≤ S₃.card := by
      by_contra! hlt; omega
    rcases hcases with h1 | h2 | h3
    · rcases ih (s - 1 + t) (by omega) (s - 1) t rfl (by omega) ht S₁ h1 with hC | hI
      · have hu1 : u ∉ (dRamsey D S₁).1 := fun hu1 ↦ Finset.notMem_erase u S
          (Finset.filter_subset _ _ ((dRamsey_subset_and_isClique D S₁).1 hu1))
        have hC_ins : s ≤ (insert u (dRamsey D S₁).1).card := by
          rw [Finset.card_insert_of_notMem hu1]; omega
        exact Or.inl (hC_ins.trans hmaxC.1)
      · exact Or.inr (hI.trans hmaxI.1)
    · rcases ih (s + (t - 1)) (by omega) s (t - 1) rfl hs (by omega) S₂ h2 with hC | hI
      · exact Or.inl (hC.trans hmaxC.2.1)
      · have hu2 : u ∉ (dRamsey D S₂).2 := fun hu2 ↦ Finset.notMem_erase u S
          (Finset.filter_subset _ _ ((dRamsey_subset_and_isClique D S₂).2.1 hu2))
        have hI_ins : t ≤ (insert u (dRamsey D S₂).2).card := by
          rw [Finset.card_insert_of_notMem hu2]; omega
        exact Or.inr (hI_ins.trans hmaxI.2.1)
    · rcases ih (s + (t - 1)) (by omega) s (t - 1) rfl hs (by omega) S₃ h3 with hC | hI
      · exact Or.inl (hC.trans hmaxC.2.2)
      · have hu3 : u ∉ (dRamsey D S₃).2 := fun hu3 ↦ Finset.notMem_erase u S
          (Finset.filter_subset _ _ ((dRamsey_subset_and_isClique D S₃).2.1 hu3))
        have hI_ins : t ≤ (insert u (dRamsey D S₃).2).card := by
          rw [Finset.card_insert_of_notMem hu3]; omega
        exact Or.inr (hI_ins.trans hmaxI.2.2)

end DirectedRamseyAlg

end Digraph

namespace SimpleGraph

section UndirectedRamseyAlg

variable {V : Type*}

/-- Classical undirected Erdős–Szekeres upper bound `\binom{s + t - 2}{s - 1}`. -/
def uRamseyBound (s t : ℕ) : ℕ :=
  (s + t - 2).choose (s - 1)

/-- Definitional expansion of `SimpleGraph.uRamseyBound`. -/
lemma uRamseyBound_def (s t : ℕ) : uRamseyBound s t = (s + t - 2).choose (s - 1) := rfl

/-- Positivity of `uRamseyBound s t` for all `s, t ≥ 1`. -/
theorem one_le_uRamseyBound {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) : 1 ≤ uRamseyBound s t :=
  Nat.choose_pos (by omega)

/-- Pascal recurrence for `uRamseyBound` when `2 ≤ s` and `2 ≤ t`. -/
theorem uRamseyBound_recurrence {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) :
    uRamseyBound (s - 1) t + uRamseyBound s (t - 1) = uRamseyBound s t := by
  simp only [uRamseyBound_def]
  rw [show s - 1 + t - 2 = (s + t - 4) + 1 by omega,
    show s + (t - 1) - 2 = (s + t - 4) + 1 by omega,
    show s + t - 2 = (s + t - 4) + 2 by omega, show s - 1 - 1 = s - 2 by omega]
  simpa [show s - 2 + 1 = s - 1 by omega] using (Nat.choose_succ_succ (s + t - 4 + 1) (s - 2)).symm

/-- Recursive undirected Ramsey algorithm: partitions `S \ {u}` into neighbors `S₁` and
non-neighbors `S₂`, returning `(C, I)` with `C` a clique and `I` an independent set. -/
noncomputable def uRamsey (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) :
    Finset V × Finset V :=
  if hS : S.Nonempty then
    let u := Classical.choose hS
    let R := S.erase u
    let p₁ := uRamsey G (R.filter (fun v ↦ G.Adj u v))
    let p₂ := uRamsey G (R.filter (fun v ↦ ¬ G.Adj u v))
    let max2 (A B : Finset V) := if B.card ≤ A.card then A else B
    (max2 (insert u p₁.1) p₂.1, max2 p₁.2 (insert u p₂.2))
  else (∅, ∅)
termination_by S.card
decreasing_by
  all_goals exact Digraph.card_filter_erase_lt hS _

/-- Definitional unfolding of `SimpleGraph.uRamsey`. -/
lemma uRamsey_def (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) :
    uRamsey G S =
      if hS : S.Nonempty then
        let u := Classical.choose hS
        let R := S.erase u
        let p₁ := uRamsey G (R.filter (fun v ↦ G.Adj u v))
        let p₂ := uRamsey G (R.filter (fun v ↦ ¬ G.Adj u v))
        let max2 (A B : Finset V) := if B.card ≤ A.card then A else B
        (max2 (insert u p₁.1) p₂.1, max2 p₁.2 (insert u p₂.2))
      else (∅, ∅) := by
  conv_lhs => rw [uRamsey]

private lemma uRamsey_pos (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {S : Finset V} (hS : S.Nonempty) :
    let u := Classical.choose hS
    let R := S.erase u
    let p₁ := uRamsey G (R.filter (fun v ↦ G.Adj u v))
    let p₂ := uRamsey G (R.filter (fun v ↦ ¬ G.Adj u v))
    uRamsey G S = (Digraph.maxCard2 (insert u p₁.1) p₂.1,
      Digraph.maxCard2 p₁.2 (insert u p₂.2)) := by
  dsimp only
  conv_lhs => rw [uRamsey]
  simp only [hS, ↓reduceDIte]
  rfl

private lemma uRamsey_neg (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {S : Finset V} (hS : ¬ S.Nonempty) : uRamsey G S = (∅, ∅) := by
  conv_lhs => rw [uRamsey]
  simp only [hS, ↓reduceDIte]

/-- Correctness of `SimpleGraph.uRamsey`: returns a clique and an independent set inside `S`,
both nonempty when `S.Nonempty`. -/
theorem uRamsey_spec (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) :
    let p := uRamsey G S
    p.1 ⊆ S ∧ p.2 ⊆ S ∧ G.IsClique (p.1 : Set V) ∧ G.IsIndepSet (p.2 : Set V) ∧
      (S.Nonempty → p.1.Nonempty ∧ p.2.Nonempty) := by
  suffices h : ∀ n : ℕ, ∀ S : Finset V, S.card = n →
      (uRamsey G S).1 ⊆ S ∧ (uRamsey G S).2 ⊆ S ∧ G.IsClique ((uRamsey G S).1 : Set V) ∧
        G.IsIndepSet ((uRamsey G S).2 : Set V) ∧
        (S.Nonempty → (uRamsey G S).1.Nonempty ∧ (uRamsey G S).2.Nonempty) from h S.card S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hScard
    by_cases hS : S.Nonempty
    · rw [uRamsey_pos G hS]
      dsimp only
      set u := Classical.choose hS; have hu : u ∈ S := Classical.choose_spec hS
      set S₁ := (S.erase u).filter (fun v ↦ G.Adj u v)
      set S₂ := (S.erase u).filter (fun v ↦ ¬ G.Adj u v)
      obtain ⟨h1C, h1I, h1cl, h1ind, _⟩ :=
        ih S₁.card (hScard ▸ Digraph.card_filter_erase_lt hS _) S₁ rfl
      obtain ⟨h2C, h2I, h2cl, h2ind, _⟩ :=
        ih S₂.card (hScard ▸ Digraph.card_filter_erase_lt hS _) S₂ rfl
      have hC1_cl : G.IsClique ((insert u (uRamsey G S₁).1 : Finset V) : Set V) := by
        rw [Finset.coe_insert, isClique_iff]; intro x hx y hy hxy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact absurd rfl hxy
        · exact (Finset.mem_filter.mp (h1C hy)).2
        · exact ((Finset.mem_filter.mp (h1C hx)).2).symm
        · exact h1cl hx hy hxy
      have hI2_ind : G.IsIndepSet ((insert u (uRamsey G S₂).2 : Finset V) : Set V) := by
        rw [Finset.coe_insert, isIndepSet_iff]; intro x hx y hy hxy hadj
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact hxy rfl
        · exact (Finset.mem_filter.mp (h2I hy)).2 hadj
        · exact (Finset.mem_filter.mp (h2I hx)).2 hadj.symm
        · exact h2ind hx hy hxy hadj
      refine ⟨Digraph.maxCard2_prop (P := (· ⊆ S))
          (Finset.insert_subset_iff.mpr ⟨hu, h1C.trans (Digraph.filter_erase_subset S u _)⟩)
          (h2C.trans (Digraph.filter_erase_subset S u _)),
        Digraph.maxCard2_prop (P := (· ⊆ S)) (h1I.trans (Digraph.filter_erase_subset S u _))
          (Finset.insert_subset_iff.mpr ⟨hu, h2I.trans (Digraph.filter_erase_subset S u _)⟩),
        ?_, ?_, fun _ ↦ ⟨Finset.card_pos.mp ?_, Finset.card_pos.mp ?_⟩⟩
      · apply Digraph.maxCard2_prop (P := fun X : Finset V ↦ G.IsClique (X : Set V))
        · exact hC1_cl
        · exact h2cl
      · apply Digraph.maxCard2_prop (P := fun X : Finset V ↦ G.IsIndepSet (X : Set V))
        · exact h1ind
        · exact hI2_ind
      · exact (Finset.insert_nonempty u _).card_pos.trans_le (Digraph.maxCard2_ge _ _).1
      · exact (Finset.insert_nonempty u _).card_pos.trans_le (Digraph.maxCard2_ge _ _).2
    · rw [uRamsey_neg G hS]
      exact ⟨Finset.empty_subset S, Finset.empty_subset S, by simp, by simp, fun h ↦ absurd h hS⟩

/-- Ramsey size guarantee for `SimpleGraph.uRamsey`:
`uRamseyBound s t ≤ S.card → s ≤ (uRamsey G S).1.card ∨ t ≤ (uRamsey G S).2.card`. -/
theorem uRamsey_ramsey_bound (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hcard : uRamseyBound s t ≤ S.card) :
    s ≤ (uRamsey G S).1.card ∨ t ≤ (uRamsey G S).2.card := by
  suffices h : ∀ m s t : ℕ, s + t = m → 1 ≤ s → 1 ≤ t → ∀ S : Finset V,
      uRamseyBound s t ≤ S.card → s ≤ (uRamsey G S).1.card ∨ t ≤ (uRamsey G S).2.card from
    h (s + t) s t rfl hs ht S hcard
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro s t hsum hs ht S hcard
    have hSne : S.Nonempty := Finset.card_pos.mp ((one_le_uRamseyBound hs ht).trans hcard)
    rw [uRamsey_pos G hSne]
    dsimp only
    set u := Classical.choose hSne; have hu : u ∈ S := Classical.choose_spec hSne
    set R := S.erase u
    set S₁ := R.filter (fun v ↦ G.Adj u v)
    set S₂ := R.filter (fun v ↦ ¬ G.Adj u v)
    have hmaxC := Digraph.maxCard2_ge (insert u (uRamsey G S₁).1) (uRamsey G S₂).1
    have hmaxI := Digraph.maxCard2_ge (uRamsey G S₁).2 (insert u (uRamsey G S₂).2)
    by_cases hs1 : s = 1
    · subst hs1; exact Or.inl ((Finset.insert_nonempty u _).card_pos.trans_le hmaxC.1)
    by_cases ht1 : t = 1
    · subst ht1; exact Or.inr ((Finset.insert_nonempty u _).card_pos.trans_le hmaxI.2)
    have hs2 : 2 ≤ s := by omega
    have ht2 : 2 ≤ t := by omega
    have hpart : S₁.card + S₂.card = R.card := by
      have h12 : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hun : S₁ ∪ S₂ = R := by
        ext v; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]; tauto
      rw [← hun, Finset.card_union_of_disjoint h12]
    have hR : R.card + 1 = S.card := Finset.card_erase_add_one hu
    have hrec := uRamseyBound_recurrence hs2 ht2
    have hcases : uRamseyBound (s - 1) t ≤ S₁.card ∨ uRamseyBound s (t - 1) ≤ S₂.card := by
      by_contra! hlt; omega
    rcases hcases with h1 | h2
    · rcases ih (s - 1 + t) (by omega) (s - 1) t rfl (by omega) ht S₁ h1 with hC | hI
      · have hu1 : u ∉ (uRamsey G S₁).1 := fun hu1 ↦
          Finset.notMem_erase u S (Finset.filter_subset _ _ ((uRamsey_spec G S₁).1 hu1))
        have hC_ins : s ≤ (insert u (uRamsey G S₁).1).card := by
          rw [Finset.card_insert_of_notMem hu1]; omega
        exact Or.inl (hC_ins.trans hmaxC.1)
      · exact Or.inr (hI.trans hmaxI.1)
    · rcases ih (s + (t - 1)) (by omega) s (t - 1) rfl hs (by omega) S₂ h2 with hC | hI
      · exact Or.inl (hC.trans hmaxC.2)
      · have hu2 : u ∉ (uRamsey G S₂).2 := fun hu2 ↦
          Finset.notMem_erase u S (Finset.filter_subset _ _ ((uRamsey_spec G S₂).2.1 hu2))
        have hI_ins : t ≤ (insert u (uRamsey G S₂).2).card := by
          rw [Finset.card_insert_of_notMem hu2]; omega
        exact Or.inr (hI_ins.trans hmaxI.2)

end UndirectedRamseyAlg

/-! ### 2. Hereditary Digraph/Graph Bridges and Restricted Ramsey Numbers -/

section ClassBridges

/-- Embed `X : GraphClass` into `Digraph.DigraphClass` via loopless symmetric bidirected digraphs.
-/
def GraphClass.toDigraphClass (X : GraphClass) : Digraph.DigraphClass :=
  fun ⦃_⦄ D ↦ D.IsLoopless ∧ D.IsSymmetric ∧ X D.toSimpleGraphInclusive

/-- Definitional expansion of `SimpleGraph.GraphClass.toDigraphClass`. -/
lemma GraphClass.toDigraphClass_def (X : GraphClass) :
    X.toDigraphClass = fun ⦃_⦄ D ↦ D.IsLoopless ∧ D.IsSymmetric ∧ X D.toSimpleGraphInclusive :=
  rfl

/-- Membership characterization for `SimpleGraph.GraphClass.toDigraphClass`. -/
@[grind =]
lemma GraphClass.toDigraphClass_apply (X : GraphClass) {V : Type} (D : Digraph V) :
    X.toDigraphClass D ↔ D.IsLoopless ∧ D.IsSymmetric ∧ X D.toSimpleGraphInclusive := Iff.rfl

/-- `G ∈ X` if and only if `G.toDigraph ∈ X.toDigraphClass`. -/
@[simp]
theorem GraphClass.toDigraphClass_toDigraph_iff (X : GraphClass) {V : Type} (G : SimpleGraph V) :
    X.toDigraphClass G.toDigraph ↔ X G := by
  simp [GraphClass.toDigraphClass_apply, G.isLoopless_toDigraph, G.isSymmetric_toDigraph,
    G.toSimpleGraphInclusive_toDigraph]

private def isoToSimpleGraphInclusive {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : D.toSimpleGraphInclusive ≃g E.toSimpleGraphInclusive where
  toEquiv := φ.toEquiv
  map_rel_iff' {u v} := by
    simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, RelIso.coe_fn_toEquiv, ne_eq,
      φ.injective.eq_iff, φ.map_rel_iff]

/-- If `X` is a graph class, then `X.toDigraphClass` is a digraph class. -/
theorem IsGraphClass.toDigraphClass {X : GraphClass} (hX : IsGraphClass X) :
    Digraph.IsDigraphClass X.toDigraphClass := by
  intro V W D E φ ⟨hloop, hsymm, hG⟩
  refine ⟨φ.isLoopless_iff.mp hloop, fun x y hxy ↦ ?_, hX (isoToSimpleGraphInclusive φ) hG⟩
  obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
  exact φ.map_rel_iff.mpr (hsymm (φ.map_rel_iff.mp hxy))

/-- If `X` is hereditary, then `X.toDigraphClass` is a hereditary digraph class. -/
theorem IsHereditaryGraphClass.toDigraphClass {X : GraphClass} (hX : IsHereditaryGraphClass X) :
    Digraph.IsHereditaryDigraphClass X.toDigraphClass := by
  refine ⟨hX.isGraphClass.toDigraphClass, fun V D S ⟨hloop, hsymm, hG⟩ ↦ ?_⟩
  refine ⟨hloop.induce S, hsymm.induce S, ?_⟩
  have hiso : (D.induce S).toSimpleGraphInclusive ≃g D.toSimpleGraphInclusive.induce S :=
    { toEquiv := Equiv.refl S
      map_rel_iff' := by
        rintro ⟨u, hu⟩ ⟨v, hv⟩
        simp [Digraph.toSimpleGraphInclusive, fromRel_adj, Digraph.induce_adj] }
  exact hX.isGraphClass hiso.symm (hX.induce D.toSimpleGraphInclusive S hG)

end ClassBridges

end SimpleGraph

namespace Digraph

section RestrictedRamsey

/-- The **directed Ramsey number** `R_𝒢^→(s, t)` relative to a digraph class `𝒢` (guarded by
`D.IsLoopless`). -/
noncomputable def vecRamsey (𝒢 : DigraphClass) (s t : ℕ) : ℕ :=
  sInf {r : ℕ | ∀ ⦃V : Type⦄ [Finite V] (D : Digraph V),
    𝒢 D → D.IsLoopless → r ≤ Nat.card V → s ≤ D.cliqueNum ∨ t ≤ D.mais}

/-- Definitional expansion of `Digraph.vecRamsey`. -/
lemma vecRamsey_def (𝒢 : DigraphClass) (s t : ℕ) :
    vecRamsey 𝒢 s t =
      sInf {r : ℕ | ∀ ⦃V : Type⦄ [Finite V] (D : Digraph V),
        𝒢 D → D.IsLoopless → r ≤ Nat.card V → s ≤ D.cliqueNum ∨ t ≤ D.mais} := rfl

private lemma dRamseyBound_mem_vecRamseySet (𝒢 : DigraphClass) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    dRamseyBound s t ∈ {r : ℕ | ∀ ⦃V : Type⦄ [Finite V] (D : Digraph V),
      𝒢 D → D.IsLoopless → r ≤ Nat.card V → s ≤ D.cliqueNum ∨ t ≤ D.mais} := by
  intro V _ D _ hloop hcard; classical
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ] at hcard
  rcases dRamsey_ramsey_bound D Finset.univ hs ht hcard with hC | hI
  · exact Or.inl (hC.trans (dRamsey_subset_and_isClique D Finset.univ).2.2.1.card_le_cliqueNum)
  · exact Or.inr (hI.trans (dRamsey_isAcyclic D Finset.univ fun v _ ↦ hloop v).card_le_mais)

/-- Upper bound `vecRamsey 𝒢 s t ≤ dRamseyBound s t`. -/
theorem vecRamsey_le_dRamseyBound (𝒢 : DigraphClass) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    vecRamsey 𝒢 s t ≤ dRamseyBound s t :=
  Nat.sInf_le (dRamseyBound_mem_vecRamseySet 𝒢 hs ht)

/-- Attainment of `vecRamsey 𝒢 s t` for `s, t ≥ 1`. -/
theorem vecRamsey_spec (𝒢 : DigraphClass) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    {V : Type} [Finite V] (D : Digraph V) (hD : 𝒢 D) (hloop : D.IsLoopless)
    (hcard : vecRamsey 𝒢 s t ≤ Nat.card V) : s ≤ D.cliqueNum ∨ t ≤ D.mais :=
  Nat.sInf_mem (s := {r : ℕ | ∀ ⦃V : Type⦄ [Finite V] (D : Digraph V),
    𝒢 D → D.IsLoopless → r ≤ Nat.card V → s ≤ D.cliqueNum ∨ t ≤ D.mais})
    ⟨dRamseyBound s t, dRamseyBound_mem_vecRamseySet 𝒢 hs ht⟩ D hD hloop hcard

/-- Characterization of `vecRamsey 𝒢 s t ≤ r`. -/
theorem vecRamsey_le_iff (𝒢 : DigraphClass) {s t r : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    vecRamsey 𝒢 s t ≤ r ↔ ∀ ⦃V : Type⦄ [Finite V] (D : Digraph V),
      𝒢 D → D.IsLoopless → r ≤ Nat.card V → s ≤ D.cliqueNum ∨ t ≤ D.mais :=
  ⟨fun h _ _ D hD hloop hc ↦ vecRamsey_spec 𝒢 hs ht D hD hloop (h.trans hc), fun h ↦ Nat.sInf_le h⟩

@[simp]
theorem vecRamsey_zero_left (𝒢 : DigraphClass) (t : ℕ) : vecRamsey 𝒢 0 t = 0 :=
  Nat.le_zero.mp (Nat.sInf_le fun _ _ _ _ _ _ ↦ Or.inl (Nat.zero_le _))

@[simp]
theorem vecRamsey_zero_right (𝒢 : DigraphClass) (s : ℕ) : vecRamsey 𝒢 s 0 = 0 :=
  Nat.le_zero.mp (Nat.sInf_le fun _ _ _ _ _ _ ↦ Or.inr (Nat.zero_le _))

/-- Monotonicity of `vecRamsey` under class inclusion. -/
theorem vecRamsey_le_of_subset {𝒢₁ 𝒢₂ : DigraphClass}
    (hsub : ∀ ⦃V : Type⦄ (D : Digraph V), 𝒢₁ D → 𝒢₂ D) (s t : ℕ) :
    vecRamsey 𝒢₁ s t ≤ vecRamsey 𝒢₂ s t := by
  by_cases hs : s = 0; · subst hs; simp
  by_cases ht : t = 0; · subst ht; simp
  rw [vecRamsey_le_iff 𝒢₁ (Nat.pos_of_ne_zero hs) (Nat.pos_of_ne_zero ht)]
  intro V _ D hD hloop hc
  exact vecRamsey_spec 𝒢₂ (Nat.pos_of_ne_zero hs) (Nat.pos_of_ne_zero ht) D (hsub D hD) hloop hc

/-- Threshold function `f_Q(n)`: minimum of `s · t` over `s, t ≥ 1` with `Q(s + 1, t + 1) > n`. -/
noncomputable def ramseyThresholdFun (Q : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧ n < Q (s + 1) (t + 1) ∧ s * t = k}

/-- Definitional expansion of `Digraph.ramseyThresholdFun`. -/
lemma ramseyThresholdFun_def (Q : ℕ → ℕ → ℕ) (n : ℕ) :
    ramseyThresholdFun Q n =
      sInf {k : ℕ | ∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧ n < Q (s + 1) (t + 1) ∧ s * t = k} := rfl

/-- Attainment of `ramseyThresholdFun Q n` by a witness pair `(s, t)` with `s, t ≥ 1` and
`n < Q (s + 1) (t + 1)`. -/
theorem exists_eq_ramseyThresholdFun {Q : ℕ → ℕ → ℕ} {n : ℕ}
    (hex : ∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧ n < Q (s + 1) (t + 1)) :
    ∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧ n < Q (s + 1) (t + 1) ∧ s * t = ramseyThresholdFun Q n :=
  let ⟨s, t, hs, ht, hQ⟩ := hex
  Nat.sInf_mem (s := {k : ℕ | ∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧ n < Q (s + 1) (t + 1) ∧ s * t = k})
    ⟨s * t, s, t, hs, ht, hQ, rfl⟩

/-- Any witness `s, t ≥ 1` with `n < Q(s + 1, t + 1)` bounds `ramseyThresholdFun Q n ≤ s · t`. -/
theorem ramseyThresholdFun_le_of_lt {Q : ℕ → ℕ → ℕ} {n s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hQ : n < Q (s + 1) (t + 1)) : ramseyThresholdFun Q n ≤ s * t :=
  Nat.sInf_le ⟨s, t, hs, ht, hQ, rfl⟩

/-- Positivity of `ramseyThresholdFun Q n` when the threshold set is nonempty. -/
theorem one_le_ramseyThresholdFun_of_exists {Q : ℕ → ℕ → ℕ} {n : ℕ}
    (hex : ∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧ n < Q (s + 1) (t + 1)) :
    1 ≤ ramseyThresholdFun Q n :=
  let ⟨_, _, hs, ht, _, heq⟩ := exists_eq_ramseyThresholdFun hex
  heq ▸ Nat.mul_pos hs ht

/-- Local monotonicity of `ramseyThresholdFun Q` on `[0, n]`. -/
theorem ramseyThresholdFun_le_of_le_of_exists {Q : ℕ → ℕ → ℕ} {m n : ℕ} (hmn : m ≤ n)
    (hex : ∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧ n < Q (s + 1) (t + 1)) :
    ramseyThresholdFun Q m ≤ ramseyThresholdFun Q n :=
  let ⟨_, _, hs, ht, hQ, heq⟩ := exists_eq_ramseyThresholdFun hex
  heq ▸ ramseyThresholdFun_le_of_lt hs ht (lt_of_le_of_lt hmn hQ)

/-- Lower bound criterion for `ramseyThresholdFun Q n`. -/
theorem le_ramseyThresholdFun_of_forall {Q : ℕ → ℕ → ℕ} {n c : ℕ}
    (hex : ∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧ n < Q (s + 1) (t + 1))
    (hc : ∀ s t : ℕ, 1 ≤ s → 1 ≤ t → n < Q (s + 1) (t + 1) → c ≤ s * t) :
    c ≤ ramseyThresholdFun Q n :=
  let ⟨s, t, hs, ht, hQ, heq⟩ := exists_eq_ramseyThresholdFun hex
  heq ▸ hc s t hs ht hQ

/-- Antitonicity of `ramseyThresholdFun Q` in `Q`. -/
theorem ramseyThresholdFun_anti_of_le {Q₁ Q₂ : ℕ → ℕ → ℕ} {n : ℕ}
    (hQ : ∀ s t : ℕ, 1 ≤ s → 1 ≤ t → Q₁ s t ≤ Q₂ s t)
    (hex : ∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧ n < Q₁ (s + 1) (t + 1)) :
    ramseyThresholdFun Q₂ n ≤ ramseyThresholdFun Q₁ n :=
  let ⟨_, _, hs, ht, hQ1, heq⟩ := exists_eq_ramseyThresholdFun hex
  heq ▸ ramseyThresholdFun_le_of_lt hs ht (lt_of_lt_of_le hQ1 (hQ _ _ (by omega) (by omega)))

end RestrictedRamsey

end Digraph

namespace SimpleGraph

section UndirectedRestrictedRamsey

/-- The **restricted graph Ramsey number** `R_𝒳(s, t)` relative to a graph class `𝒳`. -/
noncomputable def graphRamsey (𝒳 : GraphClass) (s t : ℕ) : ℕ :=
  sInf {r : ℕ | ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
    𝒳 G → r ≤ Nat.card V → s ≤ G.cliqueNum ∨ t ≤ G.indepNum}

/-- Definitional expansion of `SimpleGraph.graphRamsey`. -/
lemma graphRamsey_def (𝒳 : GraphClass) (s t : ℕ) :
    graphRamsey 𝒳 s t =
      sInf {r : ℕ | ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
        𝒳 G → r ≤ Nat.card V → s ≤ G.cliqueNum ∨ t ≤ G.indepNum} := rfl

private lemma uRamseyBound_mem_graphRamseySet (𝒳 : GraphClass) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    uRamseyBound s t ∈ {r : ℕ | ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
      𝒳 G → r ≤ Nat.card V → s ≤ G.cliqueNum ∨ t ≤ G.indepNum} := by
  intro V _ G _ hcard; classical
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ] at hcard
  rcases uRamsey_ramsey_bound G Finset.univ hs ht hcard with hC | hI
  · exact Or.inl (hC.trans (uRamsey_spec G Finset.univ).2.2.1.card_le_cliqueNum)
  · exact Or.inr (hI.trans (uRamsey_spec G Finset.univ).2.2.2.1.card_le_indepNum)

/-- Upper bound `graphRamsey 𝒳 s t ≤ uRamseyBound s t`. -/
theorem graphRamsey_le_uRamseyBound (𝒳 : GraphClass) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    graphRamsey 𝒳 s t ≤ uRamseyBound s t :=
  Nat.sInf_le (uRamseyBound_mem_graphRamseySet 𝒳 hs ht)

/-- Attainment of `graphRamsey 𝒳 s t`. -/
theorem graphRamsey_spec (𝒳 : GraphClass) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    {V : Type} [Finite V] (G : SimpleGraph V) (hG : 𝒳 G) (hcard : graphRamsey 𝒳 s t ≤ Nat.card V) :
    s ≤ G.cliqueNum ∨ t ≤ G.indepNum :=
  Nat.sInf_mem (s := {r : ℕ | ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
    𝒳 G → r ≤ Nat.card V → s ≤ G.cliqueNum ∨ t ≤ G.indepNum})
    ⟨uRamseyBound s t, uRamseyBound_mem_graphRamseySet 𝒳 hs ht⟩ G hG hcard

/-- Characterization of `graphRamsey 𝒳 s t ≤ r`. -/
theorem graphRamsey_le_iff (𝒳 : GraphClass) {s t r : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    graphRamsey 𝒳 s t ≤ r ↔ ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
      𝒳 G → r ≤ Nat.card V → s ≤ G.cliqueNum ∨ t ≤ G.indepNum :=
  ⟨fun h _ _ G hG hc ↦ graphRamsey_spec 𝒳 hs ht G hG (h.trans hc), fun h ↦ Nat.sInf_le h⟩

/-- Bridge identity `graphRamsey 𝒳 s t = vecRamsey 𝒳.toDigraphClass s t`. -/
theorem graphRamsey_eq_vecRamsey_toDigraphClass (𝒳 : GraphClass) {s t : ℕ} (hs : 1 ≤ s)
    (ht : 1 ≤ t) : graphRamsey 𝒳 s t = Digraph.vecRamsey 𝒳.toDigraphClass s t := by
  refine le_antisymm ?_ ?_
  · rw [graphRamsey_le_iff 𝒳 hs ht]; intro V _ G hG hcard
    rw [← Digraph.cliqueNum_toDigraph, ← Digraph.mais_toDigraph]
    exact Digraph.vecRamsey_spec 𝒳.toDigraphClass hs ht G.toDigraph
      ((GraphClass.toDigraphClass_toDigraph_iff 𝒳 G).mpr hG) G.isLoopless_toDigraph hcard
  · rw [Digraph.vecRamsey_le_iff 𝒳.toDigraphClass hs ht]; intro V _ D hD _ hcard
    rcases (GraphClass.toDigraphClass_apply 𝒳 D).mp hD with ⟨hloop, hsymm, hG⟩
    have hDeq : D = D.toSimpleGraphInclusive.toDigraph := by
      ext u v; simp only [toDigraph_adj, Digraph.toSimpleGraphInclusive, fromRel_adj, ne_eq]
      exact ⟨fun huv ↦ ⟨hloop.ne_of_adj huv, Or.inl huv⟩, fun ⟨_, hor⟩ ↦ hor.elim id (@hsymm _ _)⟩
    rw [hDeq, Digraph.cliqueNum_toDigraph, Digraph.mais_toDigraph]
    exact graphRamsey_spec 𝒳 hs ht D.toSimpleGraphInclusive hG hcard

end UndirectedRestrictedRamsey

end SimpleGraph

/-! ### 3. General Ramsey-to-Clique-Cover Theorems (`Theorem 1.3` and `Theorem 2.4`) -/

namespace Digraph

section GeneralRamseyCC

variable {V : Type*}

private lemma clamped_threshold_pos_mono (Q : ℕ → ℕ → ℕ) (N : ℕ) (hN : 1 ≤ N)
    (hex : ∀ i : ℕ, 1 ≤ i → i ≤ N → ∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧ i < Q (s + 1) (t + 1)) :
    let f : ℕ → ℝ := fun i ↦ if i ≤ N then (ramseyThresholdFun Q i : ℝ)
      else (ramseyThresholdFun Q N : ℝ)
    (∀ i : ℕ, 1 ≤ i → 0 < f i) ∧ (∀ ⦃a b : ℕ⦄, 1 ≤ a → a ≤ b → f a ≤ f b) ∧
      ∑ i ∈ Finset.Icc 1 N, (f i)⁻¹ =
        ∑ i ∈ Finset.Icc 1 N, (ramseyThresholdFun Q i : ℝ)⁻¹ := by
  intro f
  refine ⟨fun i hi ↦ ?_, fun a b ha hab ↦ ?_, Finset.sum_congr rfl fun i hi ↦ ?_⟩
  · dsimp only [f]; split_ifs with hle
    · exact_mod_cast one_le_ramseyThresholdFun_of_exists (hex i hi hle)
    · exact_mod_cast one_le_ramseyThresholdFun_of_exists (hex N hN le_rfl)
  · dsimp only [f]; split_ifs with haN hbN hbN
    · exact_mod_cast ramseyThresholdFun_le_of_le_of_exists hab (hex b (ha.trans hab) hbN)
    · exact_mod_cast ramseyThresholdFun_le_of_le_of_exists haN (hex N hN le_rfl)
    · omega
    · exact le_rfl
  · simp only [Finset.mem_Icc] at hi; dsimp only [f]; simp only [hi.2, ↓reduceIte]

/-- Existential general directed Ramsey-to-clique-cover bound. -/
theorem cliqueCoverNumber_toNat_le_sum_inv_ramseyThresholdFun_mul_mais
    {𝒢 : DigraphClass} (h𝒢 : IsHereditaryDigraphClass 𝒢) (Q : ℕ → ℕ → ℕ)
    (hQ : ∀ s t : ℕ, 1 ≤ s → 1 ≤ t → vecRamsey 𝒢 s t ≤ Q s t)
    {V : Type} [Finite V] {D : Digraph V} (hD : 𝒢 D) (hloop : D.IsLoopless) :
    (D.cliqueCoverNumber.toNat : ℝ) ≤
      (∑ i ∈ Finset.Icc 1 (Nat.card V), (ramseyThresholdFun Q i : ℝ)⁻¹) * (D.mais : ℝ) := by
  classical
  have := Fintype.ofFinite V
  by_cases hV0 : Nat.card V = 0
  · have hcc0 : D.cliqueCoverNumber ≤ (Nat.card V : ℕ∞) := D.cliqueCoverNumber_le_natCard
    rw [hV0, Nat.cast_zero, nonpos_iff_eq_zero] at hcc0
    rw [hcc0, hV0]; simp
  have hVpos : 1 ≤ Nat.card V := Nat.pos_of_ne_zero hV0
  have hex_at : ∀ i : ℕ, 1 ≤ i → i ≤ Nat.card V →
      ∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧ i < Q (s + 1) (t + 1) := by
    intro i hi1 hin
    rw [Nat.card_eq_fintype_card] at hin
    obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) hin
    have : Nonempty (S : Set V) := (Finset.card_pos.mp (by omega)).to_subtype
    let H := D.induce (S : Set V)
    have hHloop := hloop.induce (S : Set V)
    refine ⟨H.cliqueNum, H.mais, H.one_le_cliqueNum, hHloop.one_le_mais, ?_⟩
    have hnot : ¬ vecRamsey 𝒢 (H.cliqueNum + 1) (H.mais + 1) ≤ i := by
      intro hle
      have hcardS : Nat.card (S : Set V) = i := by
        rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, hScard]
      rcases vecRamsey_spec 𝒢 (by omega) (by omega) H (h𝒢.induce D S hD) hHloop
        (hcardS ▸ hle) with h | h <;> omega
    exact lt_of_lt_of_le (lt_of_not_ge hnot) (hQ _ _ (by omega) (by omega))
  obtain ⟨hf_pos, hf_mono, hsum⟩ := clamped_threshold_pos_mono Q (Nat.card V) hVpos hex_at
  let 𝒢' : DigraphClass := fun ⦃W⦄ H ↦ Finite W ∧ 𝒢 H ∧ H.IsLoopless ∧ Nat.card W ≤ Nat.card V
  have h𝒢' : IsHereditaryDigraphClass 𝒢' :=
    ⟨fun A _ _ _ φ ⟨hfinA, h1, h2, h3⟩ ↦
      ⟨by have : Finite A := hfinA; exact Finite.of_equiv A φ.toEquiv, h𝒢.1 φ h1,
        φ.isLoopless_iff.mp h2, by rw [← Nat.card_congr φ.toEquiv]; exact h3⟩,
     fun W H S ⟨hfinW, h1, h2, h3⟩ ↦
      ⟨by have : Finite W := hfinW; exact Subtype.finite, h𝒢.2 H S h1, h2.induce S, by
        classical
        have := Fintype.ofFinite W
        have := Fintype.ofFinite S
        exact (show Nat.card S ≤ Nat.card W by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans h3⟩⟩
  have hcl : ∀ ⦃W : Type⦄ [Finite W] [Nonempty W] (H : Digraph W), 𝒢' H →
      ∃ C : Finset W, H.IsClique (C : Set W) ∧ C.Nonempty ∧
        (if Nat.card W ≤ Nat.card V then (ramseyThresholdFun Q (Nat.card W) : ℝ)
          else (ramseyThresholdFun Q (Nat.card V) : ℝ)) ≤ (C.card : ℝ) * (H.mais : ℝ) := by
    intro W _ _ H ⟨_, hH, hHloop, hWV⟩
    obtain ⟨C, hC_cl, hC_card⟩ := H.exists_finset_isClique_card_eq_cliqueNum
    have hs1 : 1 ≤ H.cliqueNum := H.one_le_cliqueNum
    have hnot : ¬ vecRamsey 𝒢 (H.cliqueNum + 1) (H.mais + 1) ≤ Nat.card W := fun hle ↦ by
      rcases vecRamsey_spec 𝒢 (by omega) (by omega) H hH hHloop hle with h | h <;> omega
    have hthr : ramseyThresholdFun Q (Nat.card W) ≤ C.card * H.mais := hC_card ▸
      ramseyThresholdFun_le_of_lt hs1 hHloop.one_le_mais
        (lt_of_lt_of_le (lt_of_not_ge hnot) (hQ _ _ (by omega) (by omega)))
    refine ⟨C, hC_cl, Finset.card_pos.mp (hC_card ▸ hs1), ?_⟩
    simp only [hWV, ↓reduceIte]; exact_mod_cast hthr
  have hres := cliqueCoverNumber_toNat_le_of_forall_clique_mul_mais h𝒢' _ hf_pos hf_mono hcl
    ⟨inferInstance, hD, hloop, le_rfl⟩
  rwa [hsum] at hres

/-- Constructive general directed Ramsey-to-clique-cover bound. -/
theorem iterativeCliqueCover_ramsey_length_le [Fintype V] [DecidableEq V] (D : Digraph V)
    (Q : ℕ → ℕ → ℕ)
    (findPair : ∀ S : Finset V, S.Nonempty → Finset V × Finset V)
    (hspec : ∀ (S : Finset V) (hS : S.Nonempty),
      let p := findPair S hS
      p.1 ⊆ S ∧ p.2 ⊆ S ∧ p.1.Nonempty ∧ p.2.Nonempty ∧
      D.IsClique (p.1 : Set V) ∧ (D.induce (p.2 : Set V)).IsAcyclic ∧
      (∀ s t : ℕ, 1 ≤ s → 1 ≤ t → Q s t ≤ S.card → s ≤ p.1.card ∨ t ≤ p.2.card)) :
    let pick : ∀ S : Finset V, S.Nonempty → Finset V := fun S hS ↦ (findPair S hS).1
    let hpick : ∀ (S : Finset V) (hS : S.Nonempty), (pick S hS).Nonempty ∧ pick S hS ⊆ S :=
      fun S hS ↦ ⟨(hspec S hS).2.2.1, (hspec S hS).1⟩
    let L := iterativeCliqueCover pick hpick
    D.IsCliqueCoverable L.length ∧
      (L.length : ℝ) ≤
        (∑ i ∈ Finset.Icc 1 (Fintype.card V), (ramseyThresholdFun Q i : ℝ)⁻¹) * (D.mais : ℝ) := by
  intro pick hpick L
  have hpick_cl : ∀ (S : Finset V) (hS : S.Nonempty),
      (pick S hS).Nonempty ∧ pick S hS ⊆ S ∧ D.IsClique (pick S hS : Set V) :=
    fun S hS ↦ ⟨(hspec S hS).2.2.1, (hspec S hS).1, (hspec S hS).2.2.2.2.1⟩
  refine ⟨iterativeCliqueCover_isCliqueCoverable D pick hpick_cl, ?_⟩
  by_cases hV0 : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
    dsimp only [L]
    rw [iterativeCliqueCover_of_isEmpty, hV0]
    simp
  have hVpos : 1 ≤ Fintype.card V := Nat.pos_of_ne_zero hV0
  have hex_at : ∀ i : ℕ, 1 ≤ i → i ≤ Fintype.card V →
      ∃ s t : ℕ, 1 ≤ s ∧ 1 ≤ t ∧ i < Q (s + 1) (t + 1) := by
    intro i hi1 hin
    obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) hin
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    have hs := hspec S hS
    refine ⟨(findPair S hS).1.card, (findPair S hS).2.card,
      Finset.card_pos.mpr hs.2.2.1, Finset.card_pos.mpr hs.2.2.2.1, ?_⟩
    rw [← hScard]; by_contra! hle
    rcases hs.2.2.2.2.2.2 _ _ (by omega) (by omega) hle with h1 | h2 <;> omega
  obtain ⟨hf_pos, hf_mono, hsum⟩ := clamped_threshold_pos_mono Q (Fintype.card V) hVpos hex_at
  have hsize : ∀ (S : Finset V) (hS : S.Nonempty),
      (if S.card ≤ Fintype.card V then (ramseyThresholdFun Q S.card : ℝ)
        else (ramseyThresholdFun Q (Fintype.card V) : ℝ)) ≤
          ((pick S hS).card : ℝ) * (D.mais : ℝ) := by
    intro S hS; have hs := hspec S hS
    have hlt : S.card < Q ((findPair S hS).1.card + 1) ((findPair S hS).2.card + 1) := by
      by_contra! hle; rcases hs.2.2.2.2.2.2 _ _ (by omega) (by omega) hle with h1 | h2 <;> omega
    have hthr : ramseyThresholdFun Q S.card ≤ (findPair S hS).1.card * (findPair S hS).2.card :=
      ramseyThresholdFun_le_of_lt (Finset.card_pos.mpr hs.2.2.1)
        (Finset.card_pos.mpr hs.2.2.2.1) hlt
    simp only [S.card_le_univ, ↓reduceIte]
    exact_mod_cast hthr.trans (Nat.mul_le_mul_left _ hs.2.2.2.2.2.1.card_le_mais)
  have hlen := iterativeCliqueCover_length_le D pick hpick_cl _ hf_pos hf_mono D.mais hsize
  rwa [hsum] at hlen

end GeneralRamseyCC

end Digraph

namespace SimpleGraph

section UndirectedRamseyCC

/-- Existential general undirected Ramsey-to-clique-cover bound. -/
theorem cliqueCoverNumber_toNat_le_sum_inv_ramseyThresholdFun_mul_indepNum
    {𝒳 : GraphClass} (h𝒳 : IsHereditaryGraphClass 𝒳) (Q : ℕ → ℕ → ℕ)
    (hQ : ∀ s t : ℕ, 1 ≤ s → 1 ≤ t → graphRamsey 𝒳 s t ≤ Q s t)
    {V : Type} [Finite V] {G : SimpleGraph V} (hG : 𝒳 G) :
    ((PaperLib.SimpleGraph.cliqueCoverNumber G).toNat : ℝ) ≤
      (∑ i ∈ Finset.Icc 1 (Nat.card V), (Digraph.ramseyThresholdFun Q i : ℝ)⁻¹) *
        (G.indepNum : ℝ) := by
  have hQ' : ∀ s t : ℕ, 1 ≤ s → 1 ≤ t → Digraph.vecRamsey 𝒳.toDigraphClass s t ≤ Q s t :=
    fun s t hs ht ↦ (graphRamsey_eq_vecRamsey_toDigraphClass 𝒳 hs ht) ▸ hQ s t hs ht
  simpa only [Digraph.cliqueCoverNumber_toDigraph, Digraph.mais_toDigraph] using
    Digraph.cliqueCoverNumber_toNat_le_sum_inv_ramseyThresholdFun_mul_mais
      h𝒳.toDigraphClass Q hQ' ((GraphClass.toDigraphClass_toDigraph_iff 𝒳 G).mpr hG)
      G.isLoopless_toDigraph

/-- Constructive general undirected Ramsey-to-clique-cover bound. -/
theorem iterativeCliqueCover_ramsey_length_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (Q : ℕ → ℕ → ℕ)
    (findPair : ∀ S : Finset V, S.Nonempty → Finset V × Finset V)
    (hspec : ∀ (S : Finset V) (hS : S.Nonempty),
      let p := findPair S hS
      p.1 ⊆ S ∧ p.2 ⊆ S ∧ p.1.Nonempty ∧ p.2.Nonempty ∧
      G.IsClique (p.1 : Set V) ∧ G.IsIndepSet (p.2 : Set V) ∧
      (∀ s t : ℕ, 1 ≤ s → 1 ≤ t → Q s t ≤ S.card → s ≤ p.1.card ∨ t ≤ p.2.card)) :
    let pick : ∀ S : Finset V, S.Nonempty → Finset V := fun S hS ↦ (findPair S hS).1
    let hpick : ∀ (S : Finset V) (hS : S.Nonempty), (pick S hS).Nonempty ∧ pick S hS ⊆ S :=
      fun S hS ↦ ⟨(hspec S hS).2.2.1, (hspec S hS).1⟩
    let L := Digraph.iterativeCliqueCover pick hpick
    PaperLib.SimpleGraph.IsCliqueCoverable G L.length ∧
      (L.length : ℝ) ≤
        (∑ i ∈ Finset.Icc 1 (Fintype.card V), (Digraph.ramseyThresholdFun Q i : ℝ)⁻¹) *
          (G.indepNum : ℝ) := by
  have hspec' : ∀ (S : Finset V) (hS : S.Nonempty),
      let p := findPair S hS
      p.1 ⊆ S ∧ p.2 ⊆ S ∧ p.1.Nonempty ∧ p.2.Nonempty ∧
      G.toDigraph.IsClique (p.1 : Set V) ∧ (G.toDigraph.induce (p.2 : Set V)).IsAcyclic ∧
      (∀ s t : ℕ, 1 ≤ s → 1 ≤ t → Q s t ≤ S.card → s ≤ p.1.card ∨ t ≤ p.2.card) := by
    intro S hS; have hs := hspec S hS
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      (Digraph.isClique_toDigraph_iff G _).mpr hs.2.2.2.2.1,
      (Digraph.isAcyclic_induce_toDigraph_iff G _).mpr hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩
  simpa only [Digraph.isCliqueCoverable_toDigraph_iff, Digraph.mais_toDigraph] using
    Digraph.iterativeCliqueCover_ramsey_length_le G.toDigraph Q findPair hspec'

end UndirectedRamseyCC

end SimpleGraph
