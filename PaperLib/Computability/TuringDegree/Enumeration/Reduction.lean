module

public import PaperLib.Computability.TuringDegree.Enumeration.Basic
import TauCeti.Computability.Inseparable
import TauCeti.Computability.Primrec.FiniteSet

/-!
# Stage-Race Reduction, Uniform Reduction Principles, and Co-Enumerable Separation

Deterministic stage-race splitting of arbitrary pairs of finite-stage enumerations, the
Kuratowski--Kleene--Post countable, binary, and finite-family reduction principles for computably
enumerable predicates on `Primcodable` types, the dual first separation theorem for disjoint
co-enumerable ($\Pi^0_1$) sets, and the failure of computable separation for disjoint computably
enumerable ($\Sigma^0_1$) sets.

## Main declarations

- `PaperLib.Enumeration.reducedStagePair`, `PaperLib.Enumeration.reducedStagePair_def`,
  `PaperLib.Enumeration.reducedStagePair_zero`, `PaperLib.Enumeration.reducedStagePair_succ`,
  `PaperLib.Enumeration.reducedStageLeft`, `PaperLib.Enumeration.reducedStageLeft_def`,
  `PaperLib.Enumeration.reducedStageLeft_zero`, `PaperLib.Enumeration.reducedStageLeft_succ`,
  `PaperLib.Enumeration.reducedStageRight`, `PaperLib.Enumeration.reducedStageRight_def`,
  `PaperLib.Enumeration.reducedStageRight_zero`, `PaperLib.Enumeration.reducedStageRight_succ`:
  stage-race reduction of finite-stage enumerations.
- `PaperLib.Enumeration.monotone_reducedStageLeft`,
  `PaperLib.Enumeration.monotone_reducedStageRight`,
  `PaperLib.Enumeration.disjoint_reducedStage`,
  `PaperLib.Enumeration.reducedStageLeft_union_reducedStageRight`,
  `PaperLib.Enumeration.stageLimit_reducedStageLeft_subset`,
  `PaperLib.Enumeration.stageLimit_reducedStageRight_subset`,
  `PaperLib.Enumeration.disjoint_stageLimit_reducedStage`,
  `PaperLib.Enumeration.stageLimit_reducedStageLeft_union_right`,
  `PaperLib.Enumeration.primrec_reducedStageLeft`,
  `PaperLib.Enumeration.primrec_reducedStageRight`,
  `PaperLib.Enumeration.computable_reducedStageLeft`,
  `PaperLib.Enumeration.computable_reducedStageRight`,
  `PaperLib.Enumeration.rePred_mem_stageLimit_reducedStageLeft`,
  `PaperLib.Enumeration.rePred_mem_stageLimit_reducedStageRight`: monotonicity, disjointness, limit
  coverage, and effectivity of stage-race reduced sequences.
- `PaperLib.REPred.exists_pairwise_disjoint_iUnion`, `PaperLib.REPred.exists_disjoint_reduction`,
  `PaperLib.REPred.exists_pairwise_disjoint_fin`: countable uniform, binary, and finite-family
  reduction principles for computably enumerable sets.
- `PaperLib.Enumeration.exists_computablePred_separating_of_compl_rePred`,
  `PaperLib.Enumeration.exists_disjoint_rePred_not_computably_separable`,
  `PaperLib.Enumeration.exists_nontrivial_compl_rePred_computably_separable`: co-enumerable first
  separation, failure of c.e. separation, and a non-degenerate co-enumerable witness on
  $\mathbb{N}$.
-/

public section

namespace PaperLib

/-! ### Disjoint stage-race reduction of finite-stage enumerations -/

namespace Enumeration

open TauCeti.Enumeration

/-- Deterministic stage-race pair `(A^{\mathrm{red}}_s, B^{\mathrm{red}}_s)` splitting two
sequences of finite subsets `A, B : ℕ → Finset ℕ` by awarding each newly seen element first to the
left sequence and then to the right sequence if unclaimed. -/
def reducedStagePair (A B : ℕ → Finset ℕ) : ℕ → Finset ℕ × Finset ℕ
  | 0 => (∅, ∅)
  | s + 1 =>
    let p := reducedStagePair A B s
    let a' := p.1 ∪ (A s \ p.2)
    (a', p.2 ∪ (B s \ a'))

/-- Definitional unfolding of `PaperLib.Enumeration.reducedStagePair`. -/
theorem reducedStagePair_def (A B : ℕ → Finset ℕ) (s : ℕ) :
    reducedStagePair A B s =
      Nat.rec (∅, ∅)
        (fun t p ↦
          let a' := p.1 ∪ (A t \ p.2)
          (a', p.2 ∪ (B t \ a')))
        s := by
  induction s with
  | zero => rfl
  | succ s ih => simp [reducedStagePair, ← ih]

/-- Stage zero of `reducedStagePair` is `(∅, ∅)`. -/
@[simp, grind =]
theorem reducedStagePair_zero (A B : ℕ → Finset ℕ) : reducedStagePair A B 0 = (∅, ∅) := (rfl)

/-- One step of `reducedStagePair` adjoins unclaimed elements of `A s` and then unclaimed elements
of `B s`. -/
@[simp, grind =]
theorem reducedStagePair_succ (A B : ℕ → Finset ℕ) (s : ℕ) :
    reducedStagePair A B (s + 1) =
      let p := reducedStagePair A B s
      let a' := p.1 ∪ (A s \ p.2)
      (a', p.2 ∪ (B s \ a')) := (rfl)

/-- Left reduced finite stage `A^{\mathrm{red}}_s` of the stage race between `A` and `B`. -/
def reducedStageLeft (A B : ℕ → Finset ℕ) (s : ℕ) : Finset ℕ := (reducedStagePair A B s).1

/-- Definitional unfolding of `PaperLib.Enumeration.reducedStageLeft`. -/
theorem reducedStageLeft_def (A B : ℕ → Finset ℕ) (s : ℕ) :
    reducedStageLeft A B s = (reducedStagePair A B s).1 := (rfl)

/-- Right reduced finite stage `B^{\mathrm{red}}_s` of the stage race between `A` and `B`. -/
def reducedStageRight (A B : ℕ → Finset ℕ) (s : ℕ) : Finset ℕ := (reducedStagePair A B s).2

/-- Definitional unfolding of `PaperLib.Enumeration.reducedStageRight`. -/
theorem reducedStageRight_def (A B : ℕ → Finset ℕ) (s : ℕ) :
    reducedStageRight A B s = (reducedStagePair A B s).2 := (rfl)

/-- `reducedStageLeft` starts empty at stage `0`. -/
@[simp, grind =]
theorem reducedStageLeft_zero (A B : ℕ → Finset ℕ) : reducedStageLeft A B 0 = ∅ := (rfl)

/-- `reducedStageRight` starts empty at stage `0`. -/
@[simp, grind =]
theorem reducedStageRight_zero (A B : ℕ → Finset ℕ) : reducedStageRight A B 0 = ∅ := (rfl)

/-- Transition rule for `reducedStageLeft` from stage `s` to `s + 1`. -/
@[simp, grind =]
theorem reducedStageLeft_succ (A B : ℕ → Finset ℕ) (s : ℕ) :
    reducedStageLeft A B (s + 1) =
      reducedStageLeft A B s ∪ (A s \ reducedStageRight A B s) := (rfl)

/-- Transition rule for `reducedStageRight` from stage `s` to `s + 1`. -/
@[simp, grind =]
theorem reducedStageRight_succ (A B : ℕ → Finset ℕ) (s : ℕ) :
    reducedStageRight A B (s + 1) =
      reducedStageRight A B s ∪ (B s \ reducedStageLeft A B (s + 1)) := (rfl)

/-- The left stage-race sequence `s ↦ reducedStageLeft A B s` is monotone. -/
theorem monotone_reducedStageLeft (A B : ℕ → Finset ℕ) : Monotone (reducedStageLeft A B) :=
  monotone_nat_of_le_succ fun s ↦ by
    rw [reducedStageLeft_succ]
    exact Finset.subset_union_left

/-- The right stage-race sequence `s ↦ reducedStageRight A B s` is monotone. -/
theorem monotone_reducedStageRight (A B : ℕ → Finset ℕ) : Monotone (reducedStageRight A B) :=
  monotone_nat_of_le_succ fun s ↦ by
    rw [reducedStageRight_succ]
    exact Finset.subset_union_left

/-- At every stage `s`, `reducedStageLeft A B s` and `reducedStageRight A B s` are disjoint. -/
theorem disjoint_reducedStage (A B : ℕ → Finset ℕ) (s : ℕ) :
    Disjoint (reducedStageLeft A B s) (reducedStageRight A B s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [reducedStageRight_succ, Finset.disjoint_union_right]
    refine ⟨?_, disjoint_sdiff_self_right⟩
    rw [reducedStageLeft_succ, Finset.disjoint_union_left]
    exact ⟨ih, disjoint_sdiff_self_left⟩

/-- At every stage `s`, the union of the reduced stages equals `⋃_{t < s} (A_t ∪ B_t)`. -/
theorem reducedStageLeft_union_reducedStageRight (A B : ℕ → Finset ℕ) (s : ℕ) :
    reducedStageLeft A B s ∪ reducedStageRight A B s =
      (Finset.range s).biUnion fun t ↦ A t ∪ B t := by
  classical
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ← ih]
    ext x
    simp only [reducedStageRight_succ, reducedStageLeft_succ, Finset.mem_union, Finset.mem_sdiff]
    tauto

/-- Every element enumerated into `stageLimit (reducedStageLeft A B)` belongs to `stageLimit A`. -/
theorem stageLimit_reducedStageLeft_subset (A B : ℕ → Finset ℕ) :
    stageLimit (reducedStageLeft A B) ⊆ stageLimit A := by
  have hsub : ∀ s x, x ∈ reducedStageLeft A B s → ∃ t, x ∈ A t := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      intro x hx
      rcases Finset.mem_union.mp (reducedStageLeft_succ A B s ▸ hx) with hleft | hnew
      · exact ih x hleft
      · exact ⟨s, (Finset.mem_sdiff.mp hnew).1⟩
  intro x hx
  obtain ⟨s, hs⟩ := mem_stageLimit.mp hx
  exact mem_stageLimit.mpr (hsub s x hs)

/-- Every element enumerated into `stageLimit (reducedStageRight A B)` belongs to `stageLimit B`. -/
theorem stageLimit_reducedStageRight_subset (A B : ℕ → Finset ℕ) :
    stageLimit (reducedStageRight A B) ⊆ stageLimit B := by
  have hsub : ∀ s x, x ∈ reducedStageRight A B s → ∃ t, x ∈ B t := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      intro x hx
      rcases Finset.mem_union.mp (reducedStageRight_succ A B s ▸ hx) with hright | hnew
      · exact ih x hright
      · exact ⟨s, (Finset.mem_sdiff.mp hnew).1⟩
  intro x hx
  obtain ⟨s, hs⟩ := mem_stageLimit.mp hx
  exact mem_stageLimit.mpr (hsub s x hs)

/-- The stage limits of `reducedStageLeft A B` and `reducedStageRight A B` are disjoint. -/
theorem disjoint_stageLimit_reducedStage (A B : ℕ → Finset ℕ) :
    Disjoint (stageLimit (reducedStageLeft A B)) (stageLimit (reducedStageRight A B)) := by
  rw [Set.disjoint_left]
  intro x hxL hxR
  obtain ⟨s₁, hs₁⟩ := mem_stageLimit.mp hxL
  obtain ⟨s₂, hs₂⟩ := mem_stageLimit.mp hxR
  exact Finset.disjoint_left.mp (disjoint_reducedStage A B (max s₁ s₂))
    (monotone_reducedStageLeft A B (le_max_left s₁ s₂) hs₁)
    (monotone_reducedStageRight A B (le_max_right s₁ s₂) hs₂)

/-- The union of the stage limits of `reducedStageLeft A B` and `reducedStageRight A B` equals
`stageLimit A ∪ stageLimit B`. -/
theorem stageLimit_reducedStageLeft_union_right (A B : ℕ → Finset ℕ) :
    stageLimit (reducedStageLeft A B) ∪ stageLimit (reducedStageRight A B) =
      stageLimit A ∪ stageLimit B := by
  ext x
  simp only [Set.mem_union, mem_stageLimit]
  constructor
  · rintro (⟨s, hs⟩ | ⟨s, hs⟩)
    · exact Or.inl (mem_stageLimit.mp
        (stageLimit_reducedStageLeft_subset A B (mem_stageLimit.mpr ⟨s, hs⟩)))
    · exact Or.inr (mem_stageLimit.mp
        (stageLimit_reducedStageRight_subset A B (mem_stageLimit.mpr ⟨s, hs⟩)))
  · intro hx
    have hmem : ∃ t, x ∈ A t ∨ x ∈ B t := by
      rcases hx with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t, Or.inl ht⟩
      · exact ⟨t, Or.inr ht⟩
    obtain ⟨t, ht⟩ := hmem
    have hu : x ∈ reducedStageLeft A B (t + 1) ∪ reducedStageRight A B (t + 1) := by
      rw [reducedStageLeft_union_reducedStageRight]
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t),
        Finset.mem_union.mpr ht⟩
    rcases Finset.mem_union.mp hu with hL | hR
    · exact Or.inl ⟨t + 1, hL⟩
    · exact Or.inr ⟨t + 1, hR⟩

private def reducedCodePair (cA cB : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | s + 1 =>
    let p := reducedCodePair cA cB s
    let a' := p.1 ||| Nat.ldiff (cA s) p.2
    (a', p.2 ||| Nat.ldiff (cB s) a')

private lemma reducedCodePair_eq (A B : ℕ → Finset ℕ) (s : ℕ) :
    reducedCodePair (fun t ↦ Finset.equivBitIndices.symm (A t))
      (fun t ↦ Finset.equivBitIndices.symm (B t)) s =
      (Finset.equivBitIndices.symm (reducedStageLeft A B s),
       Finset.equivBitIndices.symm (reducedStageRight A B s)) := by
  induction s with
  | zero => simp [reducedCodePair]
  | succ s ih =>
    simp only [reducedCodePair, ih, reducedStageLeft_succ, reducedStageRight_succ]
    have hstep : ∀ X Y Z : Finset ℕ,
        (Finset.equivBitIndices.symm X |||
          Nat.ldiff (Finset.equivBitIndices.symm Y) (Finset.equivBitIndices.symm Z)) =
          Finset.equivBitIndices.symm (X ∪ (Y \ Z)) := fun X Y Z ↦ by
      apply Finset.equivBitIndices.injective
      rw [Finset.equivBitIndices_lor, Finset.equivBitIndices_ldiff]
      simp
    rw [hstep, hstep]

private lemma primrec_reducedCodePair {cA cB : ℕ → ℕ} (hA : Primrec cA) (hB : Primrec cB) :
    Primrec (reducedCodePair cA cB) := by
  have ha' : Primrec fun q : ℕ × (ℕ × ℕ) ↦ q.2.1 ||| Nat.ldiff (cA q.1) q.2.2 :=
    Primrec.nat_lor.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_ldiff.comp (hA.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  have hb' : Primrec fun q : ℕ × (ℕ × ℕ) ↦
      q.2.2 ||| Nat.ldiff (cB q.1) (q.2.1 ||| Nat.ldiff (cA q.1) q.2.2) :=
    Primrec.nat_lor.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.nat_ldiff.comp (hB.comp Primrec.fst) ha')
  refine (Primrec.nat_rec' Primrec.id (Primrec.const (0, 0))
    ((ha'.pair hb').comp Primrec.snd).to₂).of_eq fun s ↦ ?_
  induction s with
  | zero => rfl
  | succ s ih => simp [reducedCodePair, ← ih]

private lemma computable_reducedCodePair {cA cB : ℕ → ℕ}
    (hA : Computable cA) (hB : Computable cB) :
    Computable (reducedCodePair cA cB) := by
  have ha' : Computable fun q : ℕ × (ℕ × ℕ) ↦ q.2.1 ||| Nat.ldiff (cA q.1) q.2.2 :=
    Primrec.nat_lor.to_comp.comp (Computable.fst.comp Computable.snd)
      (Primrec.nat_ldiff.to_comp.comp (hA.comp Computable.fst) (Computable.snd.comp Computable.snd))
  have hb' : Computable fun q : ℕ × (ℕ × ℕ) ↦
      q.2.2 ||| Nat.ldiff (cB q.1) (q.2.1 ||| Nat.ldiff (cA q.1) q.2.2) :=
    Primrec.nat_lor.to_comp.comp (Computable.snd.comp Computable.snd)
      (Primrec.nat_ldiff.to_comp.comp (hB.comp Computable.fst) ha')
  refine (Computable.nat_rec Computable.id (Computable.const (0, 0))
    ((ha'.pair hb').comp Computable.snd).to₂).of_eq fun s ↦ ?_
  induction s with
  | zero => rfl
  | succ s ih => simp [reducedCodePair, ← ih]

/-- If the binary finite-set codes of `A` and `B` are primitive recursive, then so are the binary
codes of `reducedStageLeft A B`. -/
theorem primrec_reducedStageLeft {A B : ℕ → Finset ℕ}
    (hA : Primrec fun s ↦ Finset.equivBitIndices.symm (A s))
    (hB : Primrec fun s ↦ Finset.equivBitIndices.symm (B s)) :
    Primrec fun s ↦ Finset.equivBitIndices.symm (reducedStageLeft A B s) :=
  (Primrec.fst.comp (primrec_reducedCodePair hA hB)).of_eq fun s ↦
    congrArg Prod.fst (reducedCodePair_eq A B s)

/-- If the binary finite-set codes of `A` and `B` are primitive recursive, then so are the binary
codes of `reducedStageRight A B`. -/
theorem primrec_reducedStageRight {A B : ℕ → Finset ℕ}
    (hA : Primrec fun s ↦ Finset.equivBitIndices.symm (A s))
    (hB : Primrec fun s ↦ Finset.equivBitIndices.symm (B s)) :
    Primrec fun s ↦ Finset.equivBitIndices.symm (reducedStageRight A B s) :=
  (Primrec.snd.comp (primrec_reducedCodePair hA hB)).of_eq fun s ↦
    congrArg Prod.snd (reducedCodePair_eq A B s)

/-- If the binary finite-set codes of `A` and `B` are computable, then so are the binary codes of
`reducedStageLeft A B`. -/
theorem computable_reducedStageLeft {A B : ℕ → Finset ℕ}
    (hA : Computable fun s ↦ Finset.equivBitIndices.symm (A s))
    (hB : Computable fun s ↦ Finset.equivBitIndices.symm (B s)) :
    Computable fun s ↦ Finset.equivBitIndices.symm (reducedStageLeft A B s) :=
  (Computable.fst.comp (computable_reducedCodePair hA hB)).of_eq fun s ↦
    congrArg Prod.fst (reducedCodePair_eq A B s)

/-- If the binary finite-set codes of `A` and `B` are computable, then so are the binary codes of
`reducedStageRight A B`. -/
theorem computable_reducedStageRight {A B : ℕ → Finset ℕ}
    (hA : Computable fun s ↦ Finset.equivBitIndices.symm (A s))
    (hB : Computable fun s ↦ Finset.equivBitIndices.symm (B s)) :
    Computable fun s ↦ Finset.equivBitIndices.symm (reducedStageRight A B s) :=
  (Computable.snd.comp (computable_reducedCodePair hA hB)).of_eq fun s ↦
    congrArg Prod.snd (reducedCodePair_eq A B s)

/-- When the binary finite-set codes of `A` and `B` are computable, the stage limit of
`reducedStageLeft A B` is computably enumerable. -/
theorem rePred_mem_stageLimit_reducedStageLeft {A B : ℕ → Finset ℕ}
    (hA : Computable fun s ↦ Finset.equivBitIndices.symm (A s))
    (hB : Computable fun s ↦ Finset.equivBitIndices.symm (B s)) :
    REPred (· ∈ stageLimit (reducedStageLeft A B)) :=
  rePred_mem_stageLimit
    (computablePred_mem_of_computable_equivBitIndices (computable_reducedStageLeft hA hB))

/-- When the binary finite-set codes of `A` and `B` are computable, the stage limit of
`reducedStageRight A B` is computably enumerable. -/
theorem rePred_mem_stageLimit_reducedStageRight {A B : ℕ → Finset ℕ}
    (hA : Computable fun s ↦ Finset.equivBitIndices.symm (A s))
    (hB : Computable fun s ↦ Finset.equivBitIndices.symm (B s)) :
    REPred (· ∈ stageLimit (reducedStageRight A B)) :=
  rePred_mem_stageLimit
    (computablePred_mem_of_computable_equivBitIndices (computable_reducedStageRight hA hB))

end Enumeration

/-! ### Countable uniform, binary, and finite-family reduction principles -/

namespace REPred

section ReductionPrinciple

variable {α : Type*} [Primcodable α]

/-- Countable uniform reduction principle: every uniformly computably enumerable sequence
`A : ℕ → Set α` shrinks to a pairwise disjoint uniformly computably enumerable sequence
`E : ℕ → Set α` with the same union. -/
theorem exists_pairwise_disjoint_iUnion {A : ℕ → Set α}
    (hA : REPred fun p : ℕ × α ↦ p.2 ∈ A p.1) :
    ∃ E : ℕ → Set α, REPred (fun p : ℕ × α ↦ p.2 ∈ E p.1) ∧
      (∀ n, E n ⊆ A n) ∧ Pairwise (fun m n ↦ Disjoint (E m) (E n)) ∧
      (⋃ n, E n) = ⋃ n, A n := by
  have hswap : REPred fun p : α × ℕ ↦ p.1 ∈ A p.2 :=
    REPred.preimage (Computable.snd.pair Computable.fst) hA
  obtain ⟨sel, hsel, hsound, hdom⟩ :=
    exists_partrec_selector (R := fun a n ↦ a ∈ A n) hswap
  let E : ℕ → Set α := fun n ↦ {a | n ∈ sel a}
  have hgraph : REPred fun p : α × ℕ ↦ p.2 ∈ sel p.1 :=
    partrec_iff_rePred_graph.mp hsel
  refine ⟨E, REPred.preimage (Computable.snd.pair Computable.fst) hgraph, ?_, ?_, ?_⟩
  · intro n a ha
    exact hsound a n ha
  · intro m n hmn
    exact Set.disjoint_left.mpr fun a hm hn ↦ hmn (Part.mem_unique hm hn)
  · ext a
    simp only [Set.mem_iUnion, E, Set.mem_ofPred_eq]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, hsound a n hn⟩,
      fun ⟨n, han⟩ ↦ Part.dom_iff_mem.mp ((hdom a).mpr ⟨n, han⟩)⟩

/-- Kuratowski--Kleene--Post binary reduction principle: any two computably enumerable subsets
`A, B : Set α` admit disjoint computably enumerable subsets `A₀ ⊆ A` and `B₀ ⊆ B` with
`A₀ ∪ B₀ = A ∪ B`. -/
theorem exists_disjoint_reduction {A B : Set α} (hA : REPred (· ∈ A)) (hB : REPred (· ∈ B)) :
    ∃ A₀ B₀ : Set α, REPred (· ∈ A₀) ∧ REPred (· ∈ B₀) ∧
      A₀ ⊆ A ∧ B₀ ⊆ B ∧ Disjoint A₀ B₀ ∧ A₀ ∪ B₀ = A ∪ B := by
  have hR : REPred fun p : α × Bool ↦ (!p.2 ∧ p.1 ∈ A) ∨ (p.2 ∧ p.1 ∈ B) := by
    have hfalse : REPred fun p : α × Bool ↦ p.2 = false :=
      ((Primrec.eq.comp Primrec.snd (Primrec.const false)).computablePred).to_re
    have htrue : REPred fun p : α × Bool ↦ p.2 = true :=
      ((Primrec.eq.comp Primrec.snd (Primrec.const true)).computablePred).to_re
    refine ((hfalse.and (REPred.preimage Computable.fst hA)).or
      (htrue.and (REPred.preimage Computable.fst hB))).of_eq fun ⟨a, b⟩ ↦ ?_
    cases b <;> simp
  obtain ⟨sel, hsel, hsound, hdom⟩ :=
    exists_partrec_selector (R := fun a (b : Bool) ↦ (!b ∧ a ∈ A) ∨ (b ∧ a ∈ B)) hR
  have hgraph : REPred fun p : α × Bool ↦ p.2 ∈ sel p.1 :=
    partrec_iff_rePred_graph.mp hsel
  let A₀ : Set α := {a | false ∈ sel a}
  let B₀ : Set α := {a | true ∈ sel a}
  have hA₀ : REPred (· ∈ A₀) :=
    (REPred.preimage (Computable.id.pair (Computable.const false)) hgraph).of_eq fun _ ↦ Iff.rfl
  have hB₀ : REPred (· ∈ B₀) :=
    (REPred.preimage (Computable.id.pair (Computable.const true)) hgraph).of_eq fun _ ↦ Iff.rfl
  have hsubA : A₀ ⊆ A := fun a ha ↦ by
    simpa using hsound a false ha
  have hsubB : B₀ ⊆ B := fun a hb ↦ by
    simpa using hsound a true hb
  have hdisj : Disjoint A₀ B₀ :=
    Set.disjoint_left.mpr fun a ha hb ↦ Bool.false_ne_true (Part.mem_unique ha hb)
  refine ⟨A₀, B₀, hA₀, hB₀, hsubA, hsubB, hdisj, Set.ext fun a ↦ ⟨?_, ?_⟩⟩
  · rintro (ha | hb)
    · exact Or.inl (hsubA ha)
    · exact Or.inr (hsubB hb)
  · intro hab
    have hex : ∃ b : Bool, (!b ∧ a ∈ A) ∨ (b ∧ a ∈ B) := by
      rcases hab with ha | hb
      · exact ⟨false, by simp [ha]⟩
      · exact ⟨true, by simp [hb]⟩
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp ((hdom a).mpr hex)
    cases b
    · exact Or.inl hb
    · exact Or.inr hb

/-- Finite-family reduction principle: every tuple `A : Fin k → Set α` of computably enumerable
sets shrinks to a pairwise disjoint tuple `E : Fin k → Set α` of computably enumerable sets with
the same union. -/
theorem exists_pairwise_disjoint_fin {k : ℕ} {A : Fin k → Set α} (hA : ∀ i, REPred (· ∈ A i)) :
    ∃ E : Fin k → Set α, (∀ i, REPred (· ∈ E i)) ∧
      (∀ i, E i ⊆ A i) ∧ Pairwise (fun i j ↦ Disjoint (E i) (E j)) ∧
      (⋃ i, E i) = ⋃ i, A i := by
  let A' : ℕ → Set α := fun n ↦ if h : n < k then A ⟨n, h⟩ else ∅
  have hA' : REPred fun p : ℕ × α ↦ p.2 ∈ A' p.1 := by
    have hunion := biUnion_finset (Finset.univ : Finset (Fin k))
      (P := fun (i : Fin k) (p : ℕ × α) ↦ p.1 = i.1 ∧ p.2 ∈ A i)
      fun i _ ↦ (((Primrec.eq.comp Primrec.fst
        (Primrec.const i.1)).computablePred).to_re).and (REPred.preimage Computable.snd (hA i))
    refine hunion.of_eq fun ⟨n, a⟩ ↦ ?_
    by_cases hn : n < k
    · simp only [Finset.mem_univ, true_and, A', hn, ↓reduceDIte]
      exact ⟨fun ⟨i, hi, ha⟩ ↦ by subst hi; exact ha, fun ha ↦ ⟨⟨n, hn⟩, rfl, ha⟩⟩
    · simp only [Finset.mem_univ, true_and, A', hn, ↓reduceDIte, Set.mem_empty_iff_false,
        iff_false, not_exists, not_and]
      intro i hi
      exact (hn (hi ▸ i.2)).elim
  obtain ⟨E', hE', hsub', hdisj', hunion'⟩ := exists_pairwise_disjoint_iUnion hA'
  refine ⟨fun i ↦ E' i.1, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (REPred.preimage ((Computable.const i.1).pair Computable.id) hE').of_eq fun _ ↦ Iff.rfl
  · intro i
    simpa [A', i.2] using hsub' i.1
  · intro i j hij
    exact hdisj' (Fin.val_ne_of_ne hij)
  · ext a
    have hempty : ∀ n, ¬ n < k → E' n = ∅ := fun n hn ↦
      Set.eq_empty_of_subset (by simpa [A', hn] using hsub' n) rfl
    have hlhs : a ∈ (⋃ i : Fin k, E' i.1) ↔ a ∈ ⋃ n, E' n := by
      simp only [Set.mem_iUnion]
      refine ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, hi⟩, fun ⟨n, hn⟩ ↦ ?_⟩
      by_cases hnk : n < k
      · exact ⟨⟨n, hnk⟩, hn⟩
      · rw [hempty n hnk] at hn
        cases hn
    have hrhs : a ∈ (⋃ i : Fin k, A i) ↔ a ∈ ⋃ n, A' n := by
      simp only [Set.mem_iUnion, A']
      refine ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, by simp [i.2, hi]⟩, fun ⟨n, hn⟩ ↦ ?_⟩
      split_ifs at hn with hnk
      · exact ⟨⟨n, hnk⟩, hn⟩
      · cases hn
    rw [hlhs, hunion', hrhs]

end ReductionPrinciple

end REPred

/-! ### Co-enumerable first separation theorem and failure of enumerable separation -/

namespace Enumeration

section Separation

/-- First separation theorem for co-enumerable ($\Pi^0_1$) sets: any two disjoint subsets
`A, B : Set α` of a `Primcodable` type whose complements are computably enumerable are separated by
a computable set `C` (`A ⊆ C` and `Disjoint C B`). -/
theorem exists_computablePred_separating_of_compl_rePred {α : Type*} [Primcodable α]
    {A B : Set α} (hd : Disjoint A B) (hA : REPred (· ∉ A)) (hB : REPred (· ∉ B)) :
    ∃ C : Set α, ComputablePred (· ∈ C) ∧ A ⊆ C ∧ Disjoint C B := by
  obtain ⟨U, V, hU, hV, hUA, hVB, hUV_disj, hUV_union⟩ :=
    REPred.exists_disjoint_reduction (A := Aᶜ) (B := Bᶜ) hA hB
  have hcompl_union : Aᶜ ∪ Bᶜ = Set.univ := by
    rw [← Set.compl_inter, hd.inter_eq, Set.compl_empty]
  have hUV_univ : U ∪ V = Set.univ := hUV_union.trans hcompl_union
  have hV_compl : Vᶜ = U := by
    ext x
    have hall : x ∈ U ∨ x ∈ V := Set.eq_univ_iff_forall.mp hUV_univ x
    have hnot : ¬ (x ∈ U ∧ x ∈ V) := fun ⟨hu, hv⟩ ↦ Set.disjoint_left.mp hUV_disj hu hv
    simp only [Set.mem_compl_iff]
    tauto
  have hV_comp : ComputablePred (· ∈ V) :=
    _root_.ComputablePred.computable_iff_re_compl_re'.mpr
      ⟨hV, hU.of_eq fun x ↦ by simpa [Set.mem_compl_iff] using (Set.ext_iff.mp hV_compl x).symm⟩
  refine ⟨V, hV_comp, ?_, ?_⟩
  · intro x hxA
    have hxnotU : x ∉ U := fun hxU ↦ hUA hxU hxA
    exact not_not.mp fun hxnotV ↦ hxnotU (hV_compl ▸ hxnotV)
  · exact Set.disjoint_left.mpr fun x hxV hxB ↦ hVB hxV hxB

/-- Failure of computable separation for computably enumerable ($\Sigma^0_1$) sets: there exist
disjoint computably enumerable sets `A, B ⊆ ℕ` separated by no computable set `C ⊆ ℕ`. -/
theorem exists_disjoint_rePred_not_computably_separable :
    ∃ A B : Set ℕ, REPred (· ∈ A) ∧ REPred (· ∈ B) ∧ Disjoint A B ∧
      ¬ ∃ C : Set ℕ, ComputablePred (· ∈ C) ∧ A ⊆ C ∧ Disjoint C B := by
  obtain ⟨A, B, hA, hB, hinsep⟩ := TauCeti.exists_computablyInseparable_rePred
  refine ⟨A, B, hA, hB, hinsep.disjoint, ?_⟩
  rintro ⟨C, hC, hAC, hdCB⟩
  obtain ⟨x, hxC, hxB⟩ := hinsep.inter_nonempty C hC hAC
  exact Set.disjoint_left.mp hdCB hxC hxB

/-- Non-degenerate witness on `ℕ` for co-enumerable separation: there exist disjoint non-c.e.
co-enumerable sets `A, B ⊆ ℕ` separated by a computable set. -/
theorem exists_nontrivial_compl_rePred_computably_separable :
    ∃ A B : Set ℕ, Disjoint A B ∧ ¬ REPred (· ∈ A) ∧ ¬ REPred (· ∈ B) ∧
      REPred (· ∉ A) ∧ REPred (· ∉ B) ∧
      ∃ C : Set ℕ, ComputablePred (· ∈ C) ∧ A ⊆ C ∧ Disjoint C B := by
  let A : Set ℕ := {x | x % 2 = 0 ∧ x / 2 ∉ _root_.Nat.Partrec.diagonalHaltingSet}
  let B : Set ℕ := {x | x % 2 = 1 ∧ x / 2 ∉ _root_.Nat.Partrec.diagonalHaltingSet}
  have hd : Disjoint A B :=
    Set.disjoint_left.mpr fun x hxA hxB ↦ by
      have h0 : x % 2 = 0 := hxA.1
      have h1 : x % 2 = 1 := hxB.1
      omega
  have hnotA : ¬ REPred (· ∈ A) := fun hA ↦
    Nat.Partrec.not_rePred_compl_diagonalHaltingSet <|
      (REPred.preimage ((Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).to_comp) hA).of_eq
        fun e ↦ by
          simp [A, Set.mem_compl_iff]
  have hnotB : ¬ REPred (· ∈ B) := fun hB ↦
    Nat.Partrec.not_rePred_compl_diagonalHaltingSet <|
      (REPred.preimage ((Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
        (Primrec.const 1)).to_comp) hB).of_eq fun e ↦ by
          have hmod : (2 * e + 1) % 2 = 1 := by omega
          have hdiv : (2 * e + 1) / 2 = e := by omega
          simp [B, hmod, hdiv, Set.mem_compl_iff]
  have hcA : REPred (· ∉ A) := by
    have hodd : REPred fun x : ℕ ↦ x % 2 ≠ 0 :=
      ((Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
        (Primrec.const 0)).computablePred.not).to_re
    have hhalt : REPred fun x : ℕ ↦ x / 2 ∈ _root_.Nat.Partrec.diagonalHaltingSet :=
      REPred.preimage ((Primrec.nat_div.comp Primrec.id (Primrec.const 2)).to_comp)
        Nat.Partrec.rePred_mem_diagonalHaltingSet
    refine (hodd.or hhalt).of_eq fun x ↦ ?_
    simp only [A, Set.mem_ofPred_eq]
    tauto
  have hcB : REPred (· ∉ B) := by
    have heven : REPred fun x : ℕ ↦ x % 2 ≠ 1 :=
      ((Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
        (Primrec.const 1)).computablePred.not).to_re
    have hhalt : REPred fun x : ℕ ↦ x / 2 ∈ _root_.Nat.Partrec.diagonalHaltingSet :=
      REPred.preimage ((Primrec.nat_div.comp Primrec.id (Primrec.const 2)).to_comp)
        Nat.Partrec.rePred_mem_diagonalHaltingSet
    refine (heven.or hhalt).of_eq fun x ↦ ?_
    simp only [B, Set.mem_ofPred_eq]
    tauto
  exact ⟨A, B, hd, hnotA, hnotB, hcA, hcB,
    exists_computablePred_separating_of_compl_rePred hd hcA hcB⟩

end Separation

end Enumeration

end PaperLib
