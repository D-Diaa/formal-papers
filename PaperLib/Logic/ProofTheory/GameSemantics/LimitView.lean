module

public import PaperLib.Logic.ProofTheory.GameSemantics.Interaction
public import Mathlib.Data.Nat.Nth
public import Mathlib.SetTheory.Ordinal.Arithmetic

import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Berardi's Unique Limit View Theorem and Transfinite View Extensions

This module (`PaperLib.Logic.ProofTheory.GameSemantics.LimitView`, building on
`PaperLib.Logic.ProofTheory.GameSemantics.Interaction`) proves Berardi's refinement of Coquand's
limit theorem for well-founded interaction sequences (`existsUnique_isPartition`) together with
the induced limit view $V(\omega)$ and one-step transfinite extension $V(\omega + 1)$ under
standard Lean axioms.

Given an interaction sequence $(V, \varphi)$, an infinite view partition is a strictly increasing
sequence $(n_k)_{k \in \mathbb{N}}$ with $\varphi(n_0) = 0$ and $\varphi(n_{k+1}) = n_k + 1$ whose
segments $S(n_k) = [\varphi(n_k), n_k]$ partition $\mathbb{N}$. When the reverse pointer relation
is not well-founded, distinct infinite partitions can coexist
(`not_existsUnique_isPartition_predSeq`). Under well-foundedness (`InteractionSeq.IsWellFounded`),
transfinite elimination of stage-definite segments preserves stage closure (`IsStageClosed`),
induces restricted interaction sequences (`restrictSeq`), and terminates at a finite stage set at a
countable ordinal (`exists_stageSet_finite`), yielding a *unique* infinite view partition
`limitPartition`. All moves in `limitView` share a single parity, identifying the unique player
responsible for an infinite dialogue and allowing the interaction sequence to continue to stage
$\omega + 1$ via `transfiniteSuccView`.

## Main definitions

- `PaperLib.GameSemantics.InteractionSeq.IsStageDefinite`,
  `PaperLib.GameSemantics.InteractionSeq.stepSet`,
  `PaperLib.GameSemantics.InteractionSeq.stageSet`,
  `PaperLib.GameSemantics.InteractionSeq.IsStageClosed`,
  `PaperLib.GameSemantics.InteractionSeq.restrictSeq`: stage-definite moves, one-step and
  transfinite ordinal elimination of stage-definite segments, stage closure, and induced
  restricted interaction sequences.
- `PaperLib.GameSemantics.InteractionSeq.limitPartition`,
  `PaperLib.GameSemantics.InteractionSeq.limitView`: the canonical unique infinite partition
  $(n_k)_{k \in \mathbb{N}}$ and limit view $V(\omega) = \{n_k \mid k \in \mathbb{N}\}$ of a
  well-founded interaction sequence.
- `PaperLib.GameSemantics.InteractionSeq.transfiniteSuccView`: the stage-$\omega + 1$ view
  $V(\omega + 1) = \{\omega\} \cup V(n_k) \subseteq \mathbb{N} \cup \{\top\}$ induced by choosing
  $\varphi(\omega) = n_k$.

## Main results

- `PaperLib.GameSemantics.InteractionSeq.isStageClosed_stepSet`,
  `PaperLib.GameSemantics.InteractionSeq.isStageClosed_stageSet`,
  `PaperLib.GameSemantics.InteractionSeq.zero_mem_stageSet`,
  `PaperLib.GameSemantics.InteractionSeq.ptr_mem_stageSet`,
  `PaperLib.GameSemantics.InteractionSeq.view_inter_stageSet`,
  `PaperLib.GameSemantics.InteractionSeq.restrictSeq_ptr_eq`,
  `PaperLib.GameSemantics.InteractionSeq.restrictSeq_view_mem_iff`,
  `PaperLib.GameSemantics.InteractionSeq.restrictSeq_isDefinite_iff`,
  `PaperLib.GameSemantics.InteractionSeq.exists_stageSet_finite`: preservation of stage closure,
  intertwining properties of restricted sequences, and countable-ordinal termination.
- `PaperLib.GameSemantics.InteractionSeq.existsUnique_isPartition`: Berardi's theorem that every
  well-founded interaction sequence admits a unique infinite view partition of $\mathbb{N}$.
- `PaperLib.GameSemantics.InteractionSeq.limitPartition_isPartition`,
  `PaperLib.GameSemantics.InteractionSeq.limitPartition_unique`,
  `PaperLib.GameSemantics.InteractionSeq.limitPartition_same_parity`,
  `PaperLib.GameSemantics.InteractionSeq.limitView_infinite`,
  `PaperLib.GameSemantics.InteractionSeq.limitView_same_parity`,
  `PaperLib.GameSemantics.InteractionSeq.limitView_biUnion_seg`: properties of the limit
  partition and limit view.
- `PaperLib.GameSemantics.InteractionSeq.top_mem_transfiniteSuccView`,
  `PaperLib.GameSemantics.InteractionSeq.coe_mem_transfiniteSuccView_iff`,
  `PaperLib.GameSemantics.InteractionSeq.biUnion_seg_transfiniteSuccView`,
  `PaperLib.GameSemantics.InteractionSeq.pairwiseDisjoint_seg_transfiniteSuccView`,
  `PaperLib.GameSemantics.InteractionSeq.transfiniteSuccView_finite_parity_ne`: properties of the
  stage-$\omega + 1$ view extension.
- `PaperLib.GameSemantics.InteractionSeq.not_existsUnique_isPartition_predSeq`: sharpness
  counterexample showing non-uniqueness of infinite partitions when well-foundedness is omitted.

## References

- T. Coquand, *A semantics of evidence for classical arithmetic*, Journal of Symbolic Logic
  (1995), DOI: `10.2307/2275524`.
- A. Blass, *A game semantics for linear logic*, Annals of Pure and Applied Logic 56 (1992),
  no. 1–3, 183–220, DOI: `10.1016/0168-0072(92)90073-9`.
-/

public section

namespace PaperLib.GameSemantics

namespace InteractionSeq

/-! ### Stage-definite elements and transfinite stage reduction -/

section TransfiniteReduction

variable (I : InteractionSeq)

/-- An element `d ∈ U` is *stage-definite* relative to `U ⊆ ℕ` if `0 < d` and no positive element
of `U` points to `d`. -/
def IsStageDefinite (U : Set ℕ) (d : ℕ) : Prop :=
  d ∈ U ∧ 0 < d ∧ ∀ y ∈ U, 0 < y → I.ptr y ≠ d

/-- Unfolding characterization of `InteractionSeq.IsStageDefinite`. -/
theorem isStageDefinite_iff (U : Set ℕ) (d : ℕ) :
    I.IsStageDefinite U d ↔ d ∈ U ∧ 0 < d ∧ ∀ y ∈ U, 0 < y → I.ptr y ≠ d := by rfl

/-- One-step reduction of a stage set `U ⊆ ℕ`: if `U` is infinite, remove all segments `I.seg d`
of `U`-definite moves `d`; if `U` is finite, leave `U` unchanged. -/
noncomputable def stepSet (U : Set ℕ) : Set ℕ := by
  classical
  exact if U.Infinite then {x ∈ U | ∀ d, I.IsStageDefinite U d → x ∉ I.seg d} else U

/-- Defining equation for `InteractionSeq.stepSet`. -/
theorem stepSet_def (U : Set ℕ) :
    I.stepSet U =
      @ite _ U.Infinite (Classical.propDecidable _)
        {x ∈ U | ∀ d, I.IsStageDefinite U d → x ∉ I.seg d} U := by rfl

/-- On an infinite stage set `U`, `I.stepSet U` removes every segment `I.seg d` of a
`U`-definite move `d`. -/
theorem stepSet_of_infinite {U : Set ℕ} (hinf : U.Infinite) :
    I.stepSet U = {x ∈ U | ∀ d, I.IsStageDefinite U d → x ∉ I.seg d} := by
  classical
  rw [stepSet, ite_eq_left_iff.mpr fun h ↦ absurd hinf h]

/-- On a finite stage set `U`, `I.stepSet U` leaves `U` unchanged. -/
theorem stepSet_of_finite {U : Set ℕ} (hfin : U.Finite) :
    I.stepSet U = U := by
  classical
  rw [stepSet, ite_eq_right_iff.mpr fun h ↦ absurd h hfin.not_infinite]

/-- One-step reduction `I.stepSet U` is always a subset of `U`. -/
theorem stepSet_subset (U : Set ℕ) : I.stepSet U ⊆ U := by
  rcases U.finite_or_infinite with hfin | hinf
  · rw [I.stepSet_of_finite hfin]
  · rw [I.stepSet_of_infinite hinf]
    exact fun _ hx ↦ hx.1

/-- Transfinite stage-set hierarchy `stageSet I α ⊆ ℕ` indexed by `α : Ordinal.{0}`, starting at
`Set.univ`, applying `stepSet` at successor ordinals, and intersecting at limit ordinals. -/
noncomputable def stageSet (α : Ordinal.{0}) : Set ℕ :=
  Ordinal.limitRecOn α Set.univ (fun _ U ↦ I.stepSet U)
    (fun o _ f ↦ ⋂ β : Set.Iio o, f β.1 β.2)

@[simp]
theorem stageSet_zero : I.stageSet 0 = Set.univ :=
  Ordinal.limitRecOn_zero ..

@[simp]
theorem stageSet_add_one (α : Ordinal.{0}) :
    I.stageSet (α + 1) = I.stepSet (I.stageSet α) :=
  Ordinal.limitRecOn_add_one ..

/-- At a limit ordinal `o`, `stageSet I o` is the intersection of all earlier stages. -/
theorem stageSet_limit {o : Ordinal.{0}} (ho : Order.IsSuccLimit o) :
    I.stageSet o = ⋂ β < o, I.stageSet β := by
  rw [stageSet, Ordinal.limitRecOn_limit _ _ _ _ ho]
  ext x
  simp only [Set.mem_iInter, Subtype.forall, Set.mem_Iio]
  rfl

/-- `stageSet I` is antitone: larger ordinals give smaller (or equal) subsets of `ℕ`. -/
theorem stageSet_anti : Antitone I.stageSet := by
  intro α β hle
  induction β using Ordinal.limitRecOn generalizing α with
  | zero =>
    have hα : α = 0 := le_bot_iff.mp hle
    subst hα
    exact Set.Subset.rfl
  | add_one γ ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact Set.Subset.rfl
    · have hle' : α ≤ γ := Order.lt_add_one_iff.mp hlt
      rw [I.stageSet_add_one]
      exact (I.stepSet_subset _).trans (ih hle')
  | limit o ho ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact Set.Subset.rfl
    · rw [I.stageSet_limit ho]
      intro x hx
      exact (Set.mem_iInter₂.mp hx) α hlt

/-- Structural closure invariant of an active stage set `U ⊆ ℕ` during transfinite reduction:
`0 ∈ U`, `U` is closed under `I.ptr`, and between any two consecutive elements `a < b` of `U`,
views intersect `U` according to `I.view b ∩ U = insert a (I.view (I.ptr a) ∩ U)`. -/
structure IsStageClosed (U : Set ℕ) : Prop where
  /-- Move `0` belongs to `U`. -/
  zero_mem : 0 ∈ U
  /-- `U` is closed under the pointer map `I.ptr`. -/
  ptr_mem : ∀ x ∈ U, I.ptr x ∈ U
  /-- Consecutive-element view recurrence restricted to `U`. -/
  view_inter : ∀ a ∈ U, ∀ b ∈ U, a < b → (∀ z ∈ U, ¬ (a < z ∧ z < b)) →
    I.view b ∩ U = insert a (I.view (I.ptr a) ∩ U)

/-- Unfolding characterization of `InteractionSeq.IsStageClosed`. -/
theorem isStageClosed_iff (U : Set ℕ) :
    I.IsStageClosed U ↔
      0 ∈ U ∧ (∀ x ∈ U, I.ptr x ∈ U) ∧
        ∀ a ∈ U, ∀ b ∈ U, a < b → (∀ z ∈ U, ¬ (a < z ∧ z < b)) →
          I.view b ∩ U = insert a (I.view (I.ptr a) ∩ U) :=
  ⟨fun h ↦ ⟨h.zero_mem, h.ptr_mem, h.view_inter⟩, fun ⟨h0, hp, hv⟩ ↦ ⟨h0, hp, hv⟩⟩

/-- The full set `Set.univ` is stage-closed for every interaction sequence `I`. -/
theorem isStageClosed_univ : I.IsStageClosed Set.univ where
  zero_mem := trivial
  ptr_mem _ _ := trivial
  view_inter a _ b _ hab hgap := by
    have hba : b = a + 1 := by
      by_contra hne
      have hlt : a + 1 < b := by omega
      exact hgap (a + 1) trivial ⟨Nat.lt_succ_self a, hlt⟩
    subst hba
    simp only [Set.inter_univ]
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · simp
    · exact I.view_succ a hpos

/-! #### Induced interaction sequence on an infinite stage-closed set -/

/-- Induced interaction sequence `(V_U, φ_U)` on an infinite stage-closed subset `U ⊆ ℕ` via its
strictly increasing enumeration `Nat.nth (· ∈ U)`. -/
noncomputable def restrictSeq {U : Set ℕ} (hV : I.IsStageClosed U) (hinf : U.Infinite) :
    InteractionSeq := by
  classical
  let u : ℕ → ℕ := Nat.nth (· ∈ U)
  let c : ℕ → ℕ := Nat.count (· ∈ U)
  have hu_mono : StrictMono u := Nat.nth_strictMono hinf
  have hu_mem : ∀ n, u n ∈ U := Nat.nth_mem_of_infinite hinf
  have hu0 : u 0 = 0 := Nat.nth_zero_of_zero hV.zero_mem
  have hu_c : ∀ {x}, x ∈ U → u (c x) = x := fun hx ↦ Nat.nth_count hx
  have hconsec : ∀ n, ∀ z ∈ U, ¬ (u n < z ∧ z < u (n + 1)) := by
    intro n z hz ⟨h1, h2⟩
    have hle : z ≤ u n := Nat.le_nth_of_lt_nth_succ h2 hz
    omega
  refine
    { view := fun n ↦ {i | u i ∈ I.view (u n)}
      ptr := fun n ↦ c (I.ptr (u n))
      ptr_zero := by simp [c, u, hu0]
      view_subset := fun n k hk ↦ by
        simp only [Set.mem_ofPred_eq] at hk
        exact hu_mono.lt_iff_lt.mp (I.view_subset (u n) (u k) hk)
      ptr_mem_view := fun n hn ↦ by
        simp only [Set.mem_ofPred_eq]
        have hun_pos : 0 < u n := by
          rw [← hu0]
          exact hu_mono hn
        rw [hu_c (hV.ptr_mem (u n) (hu_mem n))]
        exact I.ptr_mem_view (u n) hun_pos
      view_one := by
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        have h1 : I.view (u 1) ∩ U = insert (u 0) (I.view (I.ptr (u 0)) ∩ U) :=
          hV.view_inter (u 0) (hu_mem 0) (u 1) (hu_mem 1) (hu_mono Nat.one_pos) (hconsec 0)
        have hmem : u i ∈ I.view (u 1) ↔ u i ∈ I.view (u 1) ∩ U :=
          ⟨fun h ↦ ⟨h, hu_mem i⟩, fun h ↦ h.1⟩
        rw [hmem, h1, hu0, I.ptr_zero, I.view_zero, Set.empty_inter]
        simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false]
        nth_rw 1 [← hu0]
        exact hu_mono.injective.eq_iff
      view_succ := fun n _ ↦ by
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
        have h1 : I.view (u (n + 1)) ∩ U = insert (u n) (I.view (I.ptr (u n)) ∩ U) :=
          hV.view_inter (u n) (hu_mem n) (u (n + 1)) (hu_mem (n + 1))
            (hu_mono (Nat.lt_succ_self n)) (hconsec n)
        have hmem1 : u i ∈ I.view (u (n + 1)) ↔ u i ∈ I.view (u (n + 1)) ∩ U :=
          ⟨fun h ↦ ⟨h, hu_mem i⟩, fun h ↦ h.1⟩
        have hptr_eq : u (c (I.ptr (u n))) = I.ptr (u n) := hu_c (hV.ptr_mem (u n) (hu_mem n))
        rw [hmem1, h1, Set.mem_insert_iff, hu_mono.injective.eq_iff, hptr_eq]
        exact or_congr_right ⟨fun h ↦ h.1, fun h ↦ ⟨h, hu_mem i⟩⟩ }

/-- Formula for the views of `I.restrictSeq hV hinf` in terms of `Nat.nth (· ∈ U)`. -/
theorem restrictSeq_view_def {U : Set ℕ} (hV : I.IsStageClosed U) (hinf : U.Infinite) (n : ℕ) :
    (I.restrictSeq hV hinf).view n = {i | Nat.nth (· ∈ U) i ∈ I.view (Nat.nth (· ∈ U) n)} := by
  rfl

/-- Membership in a view of `I.restrictSeq hV hinf`. -/
@[simp, grind =]
theorem restrictSeq_view_mem_iff {U : Set ℕ} (hV : I.IsStageClosed U) (hinf : U.Infinite)
    (n i : ℕ) :
    i ∈ (I.restrictSeq hV hinf).view n ↔
      Nat.nth (· ∈ U) i ∈ I.view (Nat.nth (· ∈ U) n) := by rfl

/-- Pointer intertwining for `I.restrictSeq hV hinf`:
`Nat.nth (· ∈ U) ((I.restrictSeq hV hinf).ptr n) = I.ptr (Nat.nth (· ∈ U) n)`. -/
@[simp, grind =]
theorem restrictSeq_ptr_eq {U : Set ℕ} (hV : I.IsStageClosed U) (hinf : U.Infinite) (n : ℕ) :
    Nat.nth (· ∈ U) ((I.restrictSeq hV hinf).ptr n) = I.ptr (Nat.nth (· ∈ U) n) := by
  classical
  have hu_mem : ∀ k, Nat.nth (· ∈ U) k ∈ U := Nat.nth_mem_of_infinite hinf
  exact Nat.nth_count (hV.ptr_mem _ (hu_mem n))

/-- Characterization of `(I.restrictSeq hV hinf).ptr n` via `Nat.nth (· ∈ U)`. -/
theorem restrictSeq_ptr_eq_iff {U : Set ℕ} (hV : I.IsStageClosed U) (hinf : U.Infinite)
    (n k : ℕ) :
    (I.restrictSeq hV hinf).ptr n = k ↔ Nat.nth (· ∈ U) k = I.ptr (Nat.nth (· ∈ U) n) := by
  constructor
  · rintro rfl
    exact I.restrictSeq_ptr_eq hV hinf n
  · intro h
    exact (Nat.nth_strictMono hinf).injective ((I.restrictSeq_ptr_eq hV hinf n).trans h.symm)

/-- Explicit pointer formula for `I.restrictSeq hV hinf` using `Nat.count (· ∈ U)`. -/
theorem restrictSeq_ptr_eq_count {U : Set ℕ} [DecidablePred (· ∈ U)]
    (hV : I.IsStageClosed U) (hinf : U.Infinite) (n : ℕ) :
    (I.restrictSeq hV hinf).ptr n = Nat.count (· ∈ U) (I.ptr (Nat.nth (· ∈ U) n)) := by
  rw [I.restrictSeq_ptr_eq_iff]
  exact Nat.nth_count (hV.ptr_mem _ (Nat.nth_mem_of_infinite hinf n))

private theorem mem_range_nth_of_mem {U : Set ℕ} {x : ℕ} (hx : x ∈ U) :
    x ∈ Set.range (Nat.nth (· ∈ U)) := by
  classical
  exact ⟨Nat.count (· ∈ U) x, Nat.nth_count hx⟩

/-- A move `k` is definite in the restricted sequence `I.restrictSeq hV hinf` if and only if
`Nat.nth (· ∈ U) k` is `U`-stage-definite (`I.IsStageDefinite U (Nat.nth (· ∈ U) k)`). -/
@[simp, grind =]
theorem restrictSeq_isDefinite_iff {U : Set ℕ} (hV : I.IsStageClosed U)
    (hinf : U.Infinite) (k : ℕ) :
    (I.restrictSeq hV hinf).IsDefinite k ↔ I.IsStageDefinite U (Nat.nth (· ∈ U) k) := by
  have hu_mono : StrictMono (Nat.nth (· ∈ U)) := Nat.nth_strictMono hinf
  have hu_mem : ∀ n, Nat.nth (· ∈ U) n ∈ U := Nat.nth_mem_of_infinite hinf
  have hu0 : Nat.nth (· ∈ U) 0 = 0 := Nat.nth_zero_of_zero hV.zero_mem
  rw [InteractionSeq.isDefinite_iff, I.isStageDefinite_iff]
  constructor
  · intro hdef
    have hkpos : 0 < k := InteractionSeq.IsDefinite.pos hdef
    have huk_pos : 0 < Nat.nth (· ∈ U) k := by rw [← hu0]; exact hu_mono hkpos
    refine ⟨hu_mem k, huk_pos, fun y hyU hypos hptr ↦ ?_⟩
    rcases mem_range_nth_of_mem hyU with ⟨m, rfl⟩
    have hmpos : 0 < m := by
      by_contra hm0
      have : m = 0 := by omega
      rw [this, hu0] at hypos
      omega
    apply hdef m hmpos
    apply hu_mono.injective
    rw [I.restrictSeq_ptr_eq hV hinf m, hptr]
  · rintro ⟨_, _, hno⟩ n hn heq
    have hptr := I.restrictSeq_ptr_eq hV hinf n
    rw [heq] at hptr
    have hun_pos : 0 < Nat.nth (· ∈ U) n := by rw [← hu0]; exact hu_mono hn
    exact hno (Nat.nth (· ∈ U) n) (hu_mem n) hun_pos hptr.symm

/-- Segment correspondence between `I.restrictSeq hV hinf` and `I` via `Nat.nth (· ∈ U)`. -/
theorem restrictSeq_seg_iff {U : Set ℕ} (hV : I.IsStageClosed U) (hinf : U.Infinite) (k i : ℕ) :
    i ∈ (I.restrictSeq hV hinf).seg k ↔
      Nat.nth (· ∈ U) i ∈ I.seg (Nat.nth (· ∈ U) k) := by
  have hu_mono : StrictMono (Nat.nth (· ∈ U)) := Nat.nth_strictMono hinf
  rw [InteractionSeq.mem_seg_iff, I.mem_seg_iff, ← I.restrictSeq_ptr_eq hV hinf k,
    hu_mono.le_iff_le, hu_mono.le_iff_le]

private theorem isStageDefinite_nest {U : Set ℕ} (hV : I.IsStageClosed U) (hinf : U.Infinite)
    {a b : ℕ} (ha : I.IsStageDefinite U a) (hb : I.IsStageDefinite U b) (hab : a ≠ b) :
    Disjoint (I.seg a) (I.seg b) ∨
      (I.ptr b < I.ptr a ∧ a < b) ∨
      (I.ptr a < I.ptr b ∧ b < a) := by
  have hu_mono : StrictMono (Nat.nth (· ∈ U)) := Nat.nth_strictMono hinf
  rcases mem_range_nth_of_mem ha.1 with ⟨ka, rfl⟩
  rcases mem_range_nth_of_mem hb.1 with ⟨kb, rfl⟩
  have hkab : ka ≠ kb := fun h ↦ hab (congrArg (Nat.nth (· ∈ U)) h)
  have hda : (I.restrictSeq hV hinf).IsDefinite ka :=
    (I.restrictSeq_isDefinite_iff hV hinf ka).mpr ha
  have hdb : (I.restrictSeq hV hinf).IsDefinite kb :=
    (I.restrictSeq_isDefinite_iff hV hinf kb).mpr hb
  have hpa := I.restrictSeq_ptr_eq hV hinf ka
  have hpb := I.restrictSeq_ptr_eq hV hinf kb
  rcases (I.restrictSeq hV hinf).definite_nest hda hdb hkab with hdisj | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    have hdisj_lt : ∀ {i j : ℕ}, i < j →
        Disjoint ((I.restrictSeq hV hinf).seg i) ((I.restrictSeq hV hinf).seg j) →
        Disjoint (I.seg (Nat.nth (· ∈ U) i)) (I.seg (Nat.nth (· ∈ U) j)) := by
      intro i j hij hd
      have hgt : i < (I.restrictSeq hV hinf).ptr j := by
        by_contra hle
        have hmem1 : i ∈ (I.restrictSeq hV hinf).seg i := (I.restrictSeq hV hinf).self_mem_seg i
        have hmem2 : i ∈ (I.restrictSeq hV hinf).seg j := by
          rw [InteractionSeq.mem_seg_iff]
          exact ⟨by omega, le_of_lt hij⟩
        exact Set.disjoint_left.mp hd hmem1 hmem2
      have hugt : Nat.nth (· ∈ U) i < I.ptr (Nat.nth (· ∈ U) j) := by
        rw [← I.restrictSeq_ptr_eq hV hinf j]
        exact hu_mono hgt
      rw [Set.disjoint_left]
      intro z hzi hzj
      rw [I.mem_seg_iff] at hzi hzj
      omega
    rcases lt_or_gt_of_ne hkab with hlt | hgt
    · exact hdisj_lt hlt hdisj
    · exact (hdisj_lt hgt hdisj.symm).symm
  · right; left
    exact ⟨by rw [← hpb, ← hpa]; exact hu_mono h1, hu_mono h2⟩
  · right; right
    exact ⟨by rw [← hpa, ← hpb]; exact hu_mono h1, hu_mono h2⟩

private theorem isStageDefinite_ptr_pos {U : Set ℕ} (hV : I.IsStageClosed U) (hinf : U.Infinite)
    {d : ℕ} (hd : I.IsStageDefinite U d) : 0 < I.ptr d := by
  have hu_mono : StrictMono (Nat.nth (· ∈ U)) := Nat.nth_strictMono hinf
  have hu0 : Nat.nth (· ∈ U) 0 = 0 := Nat.nth_zero_of_zero hV.zero_mem
  rcases mem_range_nth_of_mem hd.1 with ⟨k, rfl⟩
  have hdk : (I.restrictSeq hV hinf).IsDefinite k :=
    (I.restrictSeq_isDefinite_iff hV hinf k).mpr hd
  rw [← I.restrictSeq_ptr_eq hV hinf k, ← hu0]
  exact hu_mono hdk.ptr_pos

private theorem isStageDefinite_ptr_not_mem_seg {U : Set ℕ} (hV : I.IsStageClosed U)
    (hinf : U.Infinite) {d y : ℕ} (hd : I.IsStageDefinite U d) (hyU : y ∈ U) (hdy : d < y) :
    I.ptr y ∉ I.seg d := by
  have hu_mono : StrictMono (Nat.nth (· ∈ U)) := Nat.nth_strictMono hinf
  rcases mem_range_nth_of_mem hd.1 with ⟨kd, rfl⟩
  rcases mem_range_nth_of_mem hyU with ⟨ky, rfl⟩
  have hlt : kd < ky := hu_mono.lt_iff_lt.mp hdy
  have hdk : (I.restrictSeq hV hinf).IsDefinite kd :=
    (I.restrictSeq_isDefinite_iff hV hinf kd).mpr hd
  have hnot := hdk.ptr_not_mem_seg hlt
  rw [InteractionSeq.mem_seg_iff] at hnot ⊢
  rw [← I.restrictSeq_ptr_eq hV hinf kd, ← I.restrictSeq_ptr_eq hV hinf ky]
  rintro ⟨h1, h2⟩
  exact hnot ⟨hu_mono.le_iff_le.mp h1, hu_mono.le_iff_le.mp h2⟩

/-! #### Maximal definite elements in an interaction sequence and validity preservation -/

private theorem exists_max_definite (J : InteractionSeq) {d : ℕ} (hd : J.IsDefinite d) :
    ∃ m, J.IsDefinite m ∧ J.seg d ⊆ J.seg m ∧
      ∀ d', J.IsDefinite d' → J.seg m ⊆ J.seg d' → d' = m := by
  classical
  have hex_p : ∃ p, ∃ m, J.IsDefinite m ∧ J.seg d ⊆ J.seg m ∧ J.ptr m = p :=
    ⟨J.ptr d, d, hd, Set.Subset.rfl, rfl⟩
  let p₀ := Nat.find hex_p
  rcases Nat.find_spec hex_p with ⟨m₀, hm₀_def, hm₀_sub, hm₀_ptr⟩
  refine ⟨m₀, hm₀_def, hm₀_sub, fun d' hd' hsub' ↦ ?_⟩
  by_contra hne
  have hmin_le : p₀ ≤ J.ptr d' :=
    Nat.find_min' hex_p ⟨d', hd', hm₀_sub.trans hsub', rfl⟩
  have hm₀_in : J.ptr m₀ ∈ J.seg d' := hsub' (J.ptr_mem_seg m₀)
  rw [J.mem_seg_iff, hm₀_ptr] at hm₀_in
  have hptr_eq : J.ptr d' = p₀ := le_antisymm hm₀_in.1 hmin_le
  rcases J.definite_nest hd' hm₀_def hne with hdisj | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Set.disjoint_left.mp hdisj (hsub' (J.self_mem_seg m₀)) (J.self_mem_seg m₀)
  · omega
  · omega

private theorem uncovered_view_inter (J : InteractionSeq) :
    let W : Set ℕ := {x | ∀ d, J.IsDefinite d → x ∉ J.seg d}
    ∀ a ∈ W, ∀ b ∈ W, a < b → (∀ z ∈ W, ¬ (a < z ∧ z < b)) →
      J.view b ∩ W = insert a (J.view (J.ptr a) ∩ W) := by
  intro W a ha b hb hab hgap
  suffices hrec : ∀ k, a < k → k ≤ b →
      (∀ d, J.IsDefinite d → k ≤ d → k - 1 ∉ J.seg d) →
      J.view k ∩ W = insert a (J.view (J.ptr a) ∩ W) by
    refine hrec b hab le_rfl fun d hd hbd hb1 ↦ hb d hd ?_
    rw [J.mem_seg_iff] at hb1 ⊢
    omega
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hak hkb hknot
    cases k with
    | zero => omega
    | succ t =>
      rcases eq_or_lt_of_le (show a ≤ t by omega) with rfl | hat
      · cases a with
        | zero =>
          ext x
          simp only [J.view_one, J.ptr_zero, J.view_zero, Set.empty_inter,
            Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_insert_iff,
            Set.mem_empty_iff_false, or_false]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm ▸ ha⟩⟩
        | succ p =>
          rw [J.view_succ (p + 1) (Nat.succ_pos p)]
          ext x
          simp only [Set.mem_inter_iff, Set.mem_insert_iff]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.imp id fun h ↦ ⟨h, h2⟩,
            fun h ↦ h.elim (fun hx ↦ ⟨Or.inl hx, hx.symm ▸ ha⟩) fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
      · have ht_not_W : t ∉ W := fun htW ↦ hgap t htW ⟨hat, by omega⟩
        have hex_def : ∃ d, J.IsDefinite d ∧ t ∈ J.seg d := by
          by_contra hno
          push Not at hno
          exact ht_not_W hno
        rcases hex_def with ⟨d₀, hd₀, htd₀⟩
        rcases exists_max_definite J hd₀ with ⟨m, hm_def, hd₀_sub, hm_max⟩
        have htm : t ∈ J.seg m := hd₀_sub htd₀
        have htm_eq : t = m := by
          by_contra hne
          have hlt : t + 1 ≤ m := by
            rw [J.mem_seg_iff] at htm
            omega
          exact hknot m hm_def hlt htm
        subst htm_eq
        have ha_not_t : a ∉ J.seg t := ha t hm_def
        have hat_ptr : a < J.ptr t := by
          by_contra hle
          apply ha_not_t
          rw [J.mem_seg_iff] at htm ⊢
          omega
        have ht_pos : 0 < t := hm_def.pos
        have hview_step : J.view (t + 1) ∩ W = J.view (J.ptr t) ∩ W := by
          rw [J.view_succ t ht_pos]
          ext x
          simp only [Set.mem_inter_iff, Set.mem_insert_iff]
          constructor
          · rintro ⟨rfl | hx, hxW⟩
            · exact absurd hxW ht_not_W
            · exact ⟨hx, hxW⟩
          · rintro ⟨hx, hxW⟩
            exact ⟨Or.inr hx, hxW⟩
        rw [hview_step]
        have hptr_le_t : J.ptr t ≤ t := J.ptr_le t
        refine ih (J.ptr t) (by omega) hat_ptr (by omega) fun d' hd' hle' hin' ↦ ?_
        have hne' : d' ≠ t := by
          intro rfl
          rw [J.mem_seg_iff] at hin'
          omega
        rcases J.definite_nest hd' hm_def hne' with hdisj | ⟨h1, _⟩ | ⟨h1, h2⟩
        · rw [J.mem_seg_iff] at hin'
          have hptr_in : J.ptr t ∈ J.seg d' := by
            rw [J.mem_seg_iff]
            omega
          exact Set.disjoint_left.mp hdisj hptr_in (J.ptr_mem_seg t)
        · rw [J.mem_seg_iff] at hin'
          omega
        · have hsub' : J.seg t ⊆ J.seg d' := by
            intro z hz
            rw [J.mem_seg_iff] at hz ⊢
            omega
          exact hne' (hm_max d' hd' hsub')

/-- One-step reduction `I.stepSet U` preserves stage closure. -/
theorem isStageClosed_stepSet {U : Set ℕ} (hV : I.IsStageClosed U) :
    I.IsStageClosed (I.stepSet U) := by
  rcases U.finite_or_infinite with hfin | hinf
  · rwa [I.stepSet_of_finite hfin]
  have hstep_eq := I.stepSet_of_infinite hinf
  have h0_mem : 0 ∈ I.stepSet U := by
    rw [hstep_eq]
    refine ⟨hV.zero_mem, fun d hd h0seg ↦ ?_⟩
    have hpos := I.isStageDefinite_ptr_pos hV hinf hd
    rw [I.mem_seg_iff] at h0seg
    omega
  have hptr_mem : ∀ x ∈ I.stepSet U, I.ptr x ∈ I.stepSet U := by
    intro x hx
    rw [hstep_eq] at hx ⊢
    refine ⟨hV.ptr_mem x hx.1, fun d hd hptr_seg ↦ ?_⟩
    rcases le_or_gt x d with hxd | hdx
    · rw [I.mem_seg_iff] at hptr_seg
      have hx_seg : x ∈ I.seg d := by
        rw [I.mem_seg_iff]
        exact ⟨le_trans hptr_seg.1 (I.ptr_le x), hxd⟩
      exact hx.2 d hd hx_seg
    · exact I.isStageDefinite_ptr_not_mem_seg hV hinf hd hx.1 hdx hptr_seg
  refine ⟨h0_mem, hptr_mem, ?_⟩
  intro a ha b hb hab hgap
  let J := I.restrictSeq hV hinf
  let W : Set ℕ := {k | ∀ d, J.IsDefinite d → k ∉ J.seg d}
  have hu_mono : StrictMono (Nat.nth (· ∈ U)) := Nat.nth_strictMono hinf
  have hu_mem : ∀ k, Nat.nth (· ∈ U) k ∈ U := Nat.nth_mem_of_infinite hinf
  have hW_iff : ∀ k, k ∈ W ↔ Nat.nth (· ∈ U) k ∈ I.stepSet U := by
    intro k
    rw [hstep_eq]
    simp only [W, Set.mem_ofPred_eq]
    constructor
    · intro hk
      refine ⟨hu_mem k, fun d hd hseg ↦ ?_⟩
      rcases mem_range_nth_of_mem hd.1 with ⟨kd, rfl⟩
      exact hk kd ((I.restrictSeq_isDefinite_iff hV hinf kd).mpr hd)
        ((I.restrictSeq_seg_iff hV hinf kd k).mpr hseg)
    · rintro ⟨_, hk⟩ d hd hseg
      exact hk (Nat.nth (· ∈ U) d) ((I.restrictSeq_isDefinite_iff hV hinf d).mp hd)
        ((I.restrictSeq_seg_iff hV hinf d k).mp hseg)
  have hsub : I.stepSet U ⊆ U := I.stepSet_subset U
  rcases mem_range_nth_of_mem (hsub ha) with ⟨ia, rfl⟩
  rcases mem_range_nth_of_mem (hsub hb) with ⟨ib, rfl⟩
  have hiaW : ia ∈ W := (hW_iff ia).mpr ha
  have hibW : ib ∈ W := (hW_iff ib).mpr hb
  have hiab : ia < ib := hu_mono.lt_iff_lt.mp hab
  have hgapW : ∀ z ∈ W, ¬ (ia < z ∧ z < ib) := by
    intro z hzW ⟨h1, h2⟩
    exact hgap (Nat.nth (· ∈ U) z) ((hW_iff z).mp hzW) ⟨hu_mono h1, hu_mono h2⟩
  have hJ_inter := uncovered_view_inter J ia hiaW ib hibW hiab hgapW
  ext x
  simp only [Set.mem_inter_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨hx_view, hx_step⟩
    rcases mem_range_nth_of_mem (hsub hx_step) with ⟨ix, rfl⟩
    have hix_in : ix ∈ J.view ib ∩ W :=
      ⟨(I.restrictSeq_view_mem_iff hV hinf ib ix).mpr hx_view, (hW_iff ix).mpr hx_step⟩
    rw [hJ_inter] at hix_in
    rcases hix_in with rfl | ⟨hix_ptr, _⟩
    · exact Or.inl rfl
    · right
      have hptr_eq := I.restrictSeq_ptr_eq hV hinf ia
      have hv := (I.restrictSeq_view_mem_iff hV hinf (J.ptr ia) ix).mp hix_ptr
      rw [hptr_eq] at hv
      exact ⟨hv, hx_step⟩
  · rintro (rfl | ⟨hx_view, hx_step⟩)
    · have hia_in : ia ∈ J.view ib ∩ W := by
        rw [hJ_inter]
        exact Or.inl rfl
      exact ⟨(I.restrictSeq_view_mem_iff hV hinf ib ia).mp hia_in.1, ha⟩
    · rcases mem_range_nth_of_mem (hsub hx_step) with ⟨ix, rfl⟩
      have hptr_eq := I.restrictSeq_ptr_eq hV hinf ia
      rw [← hptr_eq] at hx_view
      have hix_in : ix ∈ J.view ib ∩ W := by
        rw [hJ_inter]
        exact Or.inr ⟨(I.restrictSeq_view_mem_iff hV hinf (J.ptr ia) ix).mpr hx_view,
          (hW_iff ix).mpr hx_step⟩
      exact ⟨(I.restrictSeq_view_mem_iff hV hinf ib ix).mp hix_in.1, hx_step⟩

/-- Every ordinal stage `I.stageSet α` is stage-closed (`0 ∈ U_α`, `φ(U_α) ⊆ U_α`, and
consecutive-element views obey `V(b) ∩ U_α = {a} ∪ (V(φ(a)) ∩ U_α)`). -/
theorem isStageClosed_stageSet (α : Ordinal.{0}) : I.IsStageClosed (I.stageSet α) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [I.stageSet_zero]
    exact I.isStageClosed_univ
  | add_one β ih =>
    rw [I.stageSet_add_one]
    exact I.isStageClosed_stepSet ih
  | limit o ho ih =>
    have hlim := I.stageSet_limit ho
    refine ⟨?_, ?_, ?_⟩
    · rw [hlim]
      exact Set.mem_iInter₂.mpr fun β hβ ↦ (ih β hβ).zero_mem
    · intro x hx
      rw [hlim] at hx ⊢
      exact Set.mem_iInter₂.mpr fun β hβ ↦ (ih β hβ).ptr_mem x (Set.mem_iInter₂.mp hx β hβ)
    · intro a ha b hb hab hgap
      classical
      have hnot : ∀ y ∈ Finset.Iic b, y ∉ I.stageSet o → ∃ β < o, y ∉ I.stageSet β := by
        intro y _ hy
        rw [hlim, Set.mem_iInter₂] at hy
        push Not at hy
        exact hy
      let f : ℕ → Ordinal.{0} := fun y ↦
        if hy : y ∈ Finset.Iic b ∧ y ∉ I.stageSet o then
          Classical.choose (hnot y hy.1 hy.2)
        else 0
      have hf_lt : ∀ y, f y < o := by
        intro y
        dsimp only [f]
        split_ifs with hy
        · exact (Classical.choose_spec (hnot y hy.1 hy.2)).1
        · exact ho.bot_lt
      let β₀ : Ordinal.{0} := (Finset.Iic b).sup f
      have hβ₀_lt : β₀ < o :=
        (Finset.sup_lt_iff ho.bot_lt).mpr fun y _ ↦ hf_lt y
      have hagrees : ∀ y ≤ b, (y ∈ I.stageSet β₀ ↔ y ∈ I.stageSet o) := by
        intro y hyb
        refine ⟨fun hyβ ↦ ?_, fun hyo ↦ I.stageSet_anti (le_of_lt hβ₀_lt) hyo⟩
        by_contra hyo
        have hy_cond : y ∈ Finset.Iic b ∧ y ∉ I.stageSet o := ⟨Finset.mem_Iic.mpr hyb, hyo⟩
        have hfy_le : f y ≤ β₀ := Finset.le_sup (Finset.mem_Iic.mpr hyb)
        have hfy_eq : f y = Classical.choose (hnot y hy_cond.1 hy_cond.2) := by
          dsimp only [f]
          exact dite_eq_left_of_eq_true (eq_true hy_cond)
        have hy_not_f : y ∉ I.stageSet (f y) := by
          rw [hfy_eq]
          exact (Classical.choose_spec (hnot y hy_cond.1 hy_cond.2)).2
        exact hy_not_f (I.stageSet_anti hfy_le hyβ)
      have haβ : a ∈ I.stageSet β₀ := (hagrees a (le_of_lt hab)).mpr ha
      have hbβ : b ∈ I.stageSet β₀ := (hagrees b le_rfl).mpr hb
      have hgapβ : ∀ z ∈ I.stageSet β₀, ¬ (a < z ∧ z < b) := by
        intro z hzβ ⟨h1, h2⟩
        exact hgap z ((hagrees z (le_of_lt h2)).mp hzβ) ⟨h1, h2⟩
      have hvβ := (ih β₀ hβ₀_lt).view_inter a haβ b hbβ hab hgapβ
      have hview_b_eq : I.view b ∩ I.stageSet o = I.view b ∩ I.stageSet β₀ := by
        ext x
        simp only [Set.mem_inter_iff]
        exact and_congr_right fun hxv ↦ (hagrees x (le_of_lt (I.view_subset b x hxv))).symm
      have hview_pa_eq : I.view (I.ptr a) ∩ I.stageSet o = I.view (I.ptr a) ∩ I.stageSet β₀ := by
        ext x
        simp only [Set.mem_inter_iff]
        exact and_congr_right fun hxv ↦ (hagrees x (by
          have := I.view_subset (I.ptr a) x hxv
          have := I.ptr_le a
          omega)).symm
      rw [hview_b_eq, hview_pa_eq, hvβ]

/-- Move `0` remains in `I.stageSet α` at every ordinal stage `α`. -/
theorem zero_mem_stageSet (α : Ordinal.{0}) : 0 ∈ I.stageSet α :=
  (I.isStageClosed_stageSet α).zero_mem

/-- Every ordinal stage `I.stageSet α` is closed under `I.ptr`. -/
theorem ptr_mem_stageSet (α : Ordinal.{0}) {x : ℕ} (hx : x ∈ I.stageSet α) :
    I.ptr x ∈ I.stageSet α :=
  (I.isStageClosed_stageSet α).ptr_mem x hx

/-- Consecutive elements `a < b` of `I.stageSet α` satisfy
`I.view b ∩ I.stageSet α = insert a (I.view (I.ptr a) ∩ I.stageSet α)`. -/
theorem view_inter_stageSet (α : Ordinal.{0}) {a b : ℕ}
    (ha : a ∈ I.stageSet α) (hb : b ∈ I.stageSet α) (hab : a < b)
    (hgap : ∀ z ∈ I.stageSet α, ¬ (a < z ∧ z < b)) :
    I.view b ∩ I.stageSet α = insert a (I.view (I.ptr a) ∩ I.stageSet α) :=
  (I.isStageClosed_stageSet α).view_inter a ha b hb hab hgap

/-! #### Termination of transfinite reduction under well-foundedness -/

private theorem exists_stage_notMem_of_isWellFounded (hI : I.IsWellFounded) (x : ℕ) :
    ∃ α : Ordinal.{0}, α.card ≤ Cardinal.aleph0 ∧
      ((I.stageSet α).Infinite → x ∉ I.stageSet α) := by
  induction x using hI.induction with
  | h x ih =>
    let Child := {y : ℕ // 0 < y ∧ I.ptr y = x}
    let f : Child → Ordinal.{0} := fun y ↦ Classical.choose (ih y.1 y.2)
    let β : Ordinal.{0} := ⨆ y : Child, f y
    have hf_card : ∀ y : Child, (f y).card ≤ Cardinal.aleph0 :=
      fun y ↦ (Classical.choose_spec (ih y.1 y.2)).1
    have hβ_card : β.card ≤ Cardinal.aleph0 :=
      Ordinal.card_iSup_le Cardinal.mk_le_aleph0 hf_card
    have hsucc_card : (β + 1).card ≤ Cardinal.aleph0 := by
      rw [Ordinal.card_add_one]
      exact Cardinal.add_le_aleph0.mpr ⟨hβ_card, Cardinal.one_le_aleph0⟩
    have hf_le : ∀ y : Child, f y ≤ β := fun y ↦ Ordinal.le_iSup f y
    refine ⟨β + 1, hsucc_card, fun hinf_succ hx_succ ↦ ?_⟩
    have hinf_β : (I.stageSet β).Infinite :=
      hinf_succ.mono (by rw [I.stageSet_add_one]; exact I.stepSet_subset _)
    have hx_β : x ∈ I.stageSet β :=
      I.stageSet_anti (Order.le_succ β) hx_succ
    have hno_child : ∀ y ∈ I.stageSet β, 0 < y → I.ptr y ≠ x := by
      intro y hyβ hypos hptr
      let yc : Child := ⟨y, hypos, hptr⟩
      have hinf_f : (I.stageSet (f yc)).Infinite :=
        hinf_β.mono (I.stageSet_anti (hf_le yc))
      have hy_not : y ∉ I.stageSet (f yc) :=
        (Classical.choose_spec (ih y ⟨hypos, hptr⟩)).2 hinf_f
      exact hy_not (I.stageSet_anti (hf_le yc) hyβ)
    rcases Nat.eq_zero_or_pos x with rfl | hxpos
    · have hVβ := I.isStageClosed_stageSet β
      let J := I.restrictSeq hVβ hinf_β
      have hu_mono : StrictMono (Nat.nth (· ∈ I.stageSet β)) := Nat.nth_strictMono hinf_β
      have hu0 : Nat.nth (· ∈ I.stageSet β) 0 = 0 := Nat.nth_zero_of_zero hVβ.zero_mem
      have hu1_pos : 0 < Nat.nth (· ∈ I.stageSet β) 1 := by
        rw [← hu0]
        exact hu_mono Nat.one_pos
      have hu1_mem : Nat.nth (· ∈ I.stageSet β) 1 ∈ I.stageSet β :=
        Nat.nth_mem_of_infinite hinf_β 1
      have hu1_ptr : I.ptr (Nat.nth (· ∈ I.stageSet β) 1) = 0 := by
        rw [← I.restrictSeq_ptr_eq hVβ hinf_β 1, J.ptr_one, hu0]
      exact hno_child (Nat.nth (· ∈ I.stageSet β) 1) hu1_mem hu1_pos hu1_ptr
    · have hx_def : I.IsStageDefinite (I.stageSet β) x := ⟨hx_β, hxpos, hno_child⟩
      rw [I.stageSet_add_one, I.stepSet_of_infinite hinf_β] at hx_succ
      exact hx_succ.2 x hx_def (I.self_mem_seg x)

/-- For every well-founded interaction sequence `I`, the transfinite reduction `I.stageSet` reaches
a finite set at some countable ordinal `α : Ordinal.{0}` (`α.card ≤ Cardinal.aleph0`). -/
theorem exists_stageSet_finite (hI : I.IsWellFounded) :
    ∃ α : Ordinal.{0}, α.card ≤ Cardinal.aleph0 ∧ (I.stageSet α).Finite := by
  rcases I.exists_stage_notMem_of_isWellFounded hI 0 with ⟨α, hα_card, hα⟩
  refine ⟨α, hα_card, ?_⟩
  by_contra hnot_fin
  exact hα (Set.not_finite.mp hnot_fin) (I.zero_mem_stageSet α)

/-! #### Eliminated definite segments and Berardi's unique partition proof -/

private noncomputable def stopOrd : Ordinal.{0} :=
  sInf {α : Ordinal.{0} | (I.stageSet α).Finite}

private theorem stageSet_stopOrd_finite (hI : I.IsWellFounded) :
    (I.stageSet I.stopOrd).Finite :=
  let ⟨α, _, hα⟩ := I.exists_stageSet_finite hI
  csInf_mem (s := {α : Ordinal.{0} | (I.stageSet α).Finite}) ⟨α, hα⟩

private theorem stageSet_infinite_of_lt_stopOrd {β : Ordinal.{0}}
    (hβ : β < I.stopOrd) : (I.stageSet β).Infinite := by
  have hnot_fin : β ∉ {α : Ordinal.{0} | (I.stageSet α).Finite} :=
    notMem_of_lt_csInf' hβ
  exact Set.not_finite.mp hnot_fin

private def ElimDef (d : ℕ) : Prop :=
  ∃ β < I.stopOrd, I.IsStageDefinite (I.stageSet β) d

private theorem notMem_stageSet_iff_elimDef {α : Ordinal.{0}}
    (hα : ∀ β < α, (I.stageSet β).Infinite) (x : ℕ) :
    x ∉ I.stageSet α ↔ ∃ β < α, ∃ d, I.IsStageDefinite (I.stageSet β) d ∧ x ∈ I.seg d := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    simp
  | add_one γ ih =>
    have hγ_inf : (I.stageSet γ).Infinite := hα γ (Order.lt_add_one_iff.mpr le_rfl)
    have ih_γ := ih fun β hβ ↦ hα β (lt_trans hβ (Order.lt_add_one_iff.mpr le_rfl))
    rw [I.stageSet_add_one, I.stepSet_of_infinite hγ_inf]
    simp only [Set.mem_sep_iff, not_and, not_forall, Classical.not_not]
    constructor
    · intro hx
      by_cases hxγ : x ∈ I.stageSet γ
      · rcases hx hxγ with ⟨d, hd, hseg⟩
        exact ⟨γ, Order.lt_add_one_iff.mpr le_rfl, d, hd, hseg⟩
      · rcases ih_γ.mp hxγ with ⟨β, hβ, d, hd, hseg⟩
        exact ⟨β, lt_trans hβ (Order.lt_add_one_iff.mpr le_rfl), d, hd, hseg⟩
    · rintro ⟨β, hβ, d, hd, hseg⟩ hxγ
      have hβle : β ≤ γ := Order.lt_add_one_iff.mp hβ
      rcases eq_or_lt_of_le hβle with rfl | hβlt
      · exact ⟨d, hd, hseg⟩
      · exfalso
        exact (ih_γ.mpr ⟨β, hβlt, d, hd, hseg⟩) hxγ
  | limit o ho ih =>
    rw [I.stageSet_limit ho, Set.mem_iInter₂]
    push Not
    constructor
    · rintro ⟨β, hβ, hxβ⟩
      have ih_β := ih β hβ fun δ hδ ↦ hα δ (lt_trans hδ hβ)
      rcases ih_β.mp hxβ with ⟨δ, hδ, d, hd, hseg⟩
      exact ⟨δ, lt_trans hδ hβ, d, hd, hseg⟩
    · rintro ⟨δ, hδ, d, hd, hseg⟩
      refine ⟨δ + 1, ho.add_one_lt hδ, ?_⟩
      have hδ_inf : (I.stageSet δ).Infinite := hα δ hδ
      rw [I.stageSet_add_one, I.stepSet_of_infinite hδ_inf]
      rintro ⟨_, hno⟩
      exact hno d hd hseg

private theorem notMem_stageSet_stopOrd_iff (x : ℕ) :
    x ∉ I.stageSet I.stopOrd ↔ ∃ d, I.ElimDef d ∧ x ∈ I.seg d := by
  rw [I.notMem_stageSet_iff_elimDef fun β hβ ↦ I.stageSet_infinite_of_lt_stopOrd hβ]
  constructor
  · rintro ⟨β, hβ, d, hd, hseg⟩
    exact ⟨d, ⟨β, hβ, hd⟩, hseg⟩
  · rintro ⟨d, ⟨β, hβ, hd⟩, hseg⟩
    exact ⟨β, hβ, d, hd, hseg⟩

private theorem elimDef_nest {a b : ℕ}
    (ha : I.ElimDef a) (hb : I.ElimDef b) (hab : a ≠ b) :
    Disjoint (I.seg a) (I.seg b) ∨
      (I.ptr b < I.ptr a ∧ a < b) ∨
      (I.ptr a < I.ptr b ∧ b < a) := by
  have hlt_case : ∀ {x y : ℕ} {α β : Ordinal.{0}}, α < β → β < I.stopOrd →
      I.IsStageDefinite (I.stageSet α) x → I.IsStageDefinite (I.stageSet β) y →
      Disjoint (I.seg x) (I.seg y) ∨
        (I.ptr y < I.ptr x ∧ x < y) := by
    intro x y α β hαβ hβ hx hy
    have hα_inf := I.stageSet_infinite_of_lt_stopOrd (lt_trans hαβ hβ)
    have hy_succ : y ∈ I.stageSet (α + 1) :=
      I.stageSet_anti (Order.add_one_le_of_lt hαβ) hy.1
    have hpy_succ : I.ptr y ∈ I.stageSet (α + 1) :=
      (I.isStageClosed_stageSet (α + 1)).ptr_mem y hy_succ
    rw [I.stageSet_add_one, I.stepSet_of_infinite hα_inf] at hy_succ hpy_succ
    have hy_not_x : y ∉ I.seg x := hy_succ.2 x hx
    have hpy_not_x : I.ptr y ∉ I.seg x := hpy_succ.2 x hx
    rw [I.mem_seg_iff] at hy_not_x hpy_not_x
    rcases lt_or_gt_of_ne (show x ≠ y from fun h ↦ hy_not_x (h ▸ ⟨I.ptr_le x, le_rfl⟩)) with
      hxy | hyx
    · rcases lt_or_ge (I.ptr y) (I.ptr x) with hplt | hpge
      · exact Or.inr ⟨hplt, hxy⟩
      · left
        have hgt : x < I.ptr y := by omega
        rw [Set.disjoint_left]
        intro z hzx hzy
        rw [I.mem_seg_iff] at hzx hzy
        omega
    · left
      have hptr_y_le : I.ptr y ≤ y := I.ptr_le y
      have hlt : y < I.ptr x := by omega
      rw [Set.disjoint_left]
      intro z hzx hzy
      rw [I.mem_seg_iff] at hzx hzy
      omega
  rcases ha with ⟨α, hα, hda⟩
  rcases hb with ⟨β, hβ, hdb⟩
  rcases lt_trichotomy α β with hαβ | rfl | hβα
  · rcases hlt_case hαβ hβ hda hdb with hdisj | hin
    · exact Or.inl hdisj
    · exact Or.inr (Or.inl hin)
  · exact I.isStageDefinite_nest (I.isStageClosed_stageSet α)
      (I.stageSet_infinite_of_lt_stopOrd hα) hda hdb hab
  · rcases hlt_case hβα hα hdb hda with hdisj | hin
    · exact Or.inl hdisj.symm
    · exact Or.inr (Or.inr hin)

private theorem exists_max_elimDef {d : ℕ} (hd : I.ElimDef d) :
    ∃ m, I.ElimDef m ∧ I.seg d ⊆ I.seg m ∧
      ∀ d', I.ElimDef d' → I.seg m ⊆ I.seg d' → d' = m := by
  classical
  have hex_p : ∃ p, ∃ m, I.ElimDef m ∧ I.seg d ⊆ I.seg m ∧ I.ptr m = p :=
    ⟨I.ptr d, d, hd, Set.Subset.rfl, rfl⟩
  let p₀ := Nat.find hex_p
  rcases Nat.find_spec hex_p with ⟨m₀, hm₀_def, hm₀_sub, hm₀_ptr⟩
  refine ⟨m₀, hm₀_def, hm₀_sub, fun d' hd' hsub' ↦ ?_⟩
  by_contra hne
  have hmin_le : p₀ ≤ I.ptr d' :=
    Nat.find_min' hex_p ⟨d', hd', hm₀_sub.trans hsub', rfl⟩
  have hm₀_in : I.ptr m₀ ∈ I.seg d' := hsub' (I.ptr_mem_seg m₀)
  rw [I.mem_seg_iff, hm₀_ptr] at hm₀_in
  have hptr_eq : I.ptr d' = p₀ := le_antisymm hm₀_in.1 hmin_le
  rcases I.elimDef_nest hd' hm₀_def hne with hdisj | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Set.disjoint_left.mp hdisj (hsub' (I.self_mem_seg m₀)) (I.self_mem_seg m₀)
  · omega
  · omega

private def MaxElimDef (m : ℕ) : Prop :=
  I.ElimDef m ∧ ∀ d', I.ElimDef d' → I.seg m ⊆ I.seg d' → d' = m

private theorem maxElimDef_disjoint {a b : ℕ}
    (ha : I.MaxElimDef a) (hb : I.MaxElimDef b) (hab : a ≠ b) :
    Disjoint (I.seg a) (I.seg b) := by
  rcases I.elimDef_nest ha.1 hb.1 hab with hdisj | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hdisj
  · exfalso
    apply hab.symm
    refine ha.2 b hb.1 fun z hz ↦ ?_
    rw [I.mem_seg_iff] at hz ⊢
    omega
  · exfalso
    apply hab
    refine hb.2 a ha.1 fun z hz ↦ ?_
    rw [I.mem_seg_iff] at hz ⊢
    omega

/-! #### Constructing the partition from maximal eliminated segments -/

private noncomputable def tailBase (hI : I.IsWellFounded) : ℕ :=
  (I.stageSet_stopOrd_finite hI).toFinset.max'
    ⟨0, (I.stageSet_stopOrd_finite hI).mem_toFinset.mpr (I.zero_mem_stageSet _)⟩

private theorem tailBase_mem_stageSet (hI : I.IsWellFounded) :
    I.tailBase hI ∈ I.stageSet I.stopOrd :=
  (I.stageSet_stopOrd_finite hI).mem_toFinset.mp <|
    Finset.max'_mem _ _

private theorem le_tailBase_of_mem_stageSet (hI : I.IsWellFounded) {x : ℕ}
    (hx : x ∈ I.stageSet I.stopOrd) : x ≤ I.tailBase hI :=
  Finset.le_max' _ x ((I.stageSet_stopOrd_finite hI).mem_toFinset.mpr hx)

private theorem notMem_stageSet_of_tailBase_lt (hI : I.IsWellFounded) {x : ℕ}
    (hx : I.tailBase hI < x) : x ∉ I.stageSet I.stopOrd :=
  fun hmem ↦ not_le_of_gt hx (I.le_tailBase_of_mem_stageSet hI hmem)

private theorem existsUnique_maxElimDef_of_tailBase_lt (hI : I.IsWellFounded) {x : ℕ}
    (hx : I.tailBase hI < x) :
    ∃! m, I.MaxElimDef m ∧ x ∈ I.seg m := by
  have hx_not := I.notMem_stageSet_of_tailBase_lt hI hx
  rcases (I.notMem_stageSet_stopOrd_iff x).mp hx_not with ⟨d, hd, hxd⟩
  rcases I.exists_max_elimDef hd with ⟨m, hm_def, hsub, hm_max⟩
  refine ⟨m, ⟨⟨hm_def, hm_max⟩, hsub hxd⟩, fun m' ⟨hm'_max, hxm'⟩ ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (I.maxElimDef_disjoint hm'_max ⟨hm_def, hm_max⟩ hne) hxm' (hsub hxd)

private theorem ptr_eq_of_maxElimDef_cover (hI : I.IsWellFounded) {y m : ℕ}
    (hym : y = I.tailBase hI ∨ I.MaxElimDef y)
    (hm : I.MaxElimDef m) (hmem : y + 1 ∈ I.seg m) :
    I.ptr m = y + 1 := by
  have hy_not : y ∉ I.seg m := by
    rcases hym with rfl | hy_max
    · intro hin
      have hnot := (I.notMem_stageSet_stopOrd_iff (I.tailBase hI)).mpr ⟨m, hm.1, hin⟩
      exact hnot (I.tailBase_mem_stageSet hI)
    · intro hin
      have hne : y ≠ m := by
        rw [I.mem_seg_iff] at hmem
        omega
      exact Set.disjoint_left.mp (I.maxElimDef_disjoint hy_max hm hne) (I.self_mem_seg y) hin
  rw [I.mem_seg_iff] at hmem hy_not
  omega

private noncomputable def nextMaxElim (hI : I.IsWellFounded) (y : ℕ) : ℕ := by
  classical
  exact if h : I.tailBase hI < y + 1 then
    Classical.choose (I.existsUnique_maxElimDef_of_tailBase_lt hI h)
  else y + 1

private theorem nextMaxElim_spec (hI : I.IsWellFounded) {y : ℕ} (hy : I.tailBase hI ≤ y) :
    I.MaxElimDef (I.nextMaxElim hI y) ∧ y + 1 ∈ I.seg (I.nextMaxElim hI y) := by
  classical
  have hlt : I.tailBase hI < y + 1 := Nat.lt_succ_of_le hy
  have heq : I.nextMaxElim hI y =
      Classical.choose (I.existsUnique_maxElimDef_of_tailBase_lt hI hlt) := by
    rw [nextMaxElim]
    exact dite_eq_left_of_eq_true (eq_true hlt)
  rw [heq]
  exact (Classical.choose_spec (I.existsUnique_maxElimDef_of_tailBase_lt hI hlt)).1

private noncomputable def tailSeq (hI : I.IsWellFounded) : ℕ → ℕ
  | 0 => I.nextMaxElim hI (I.tailBase hI)
  | k + 1 => I.nextMaxElim hI (tailSeq hI k)

private theorem tailSeq_zero (hI : I.IsWellFounded) :
    I.tailSeq hI 0 = I.nextMaxElim hI (I.tailBase hI) := rfl

private theorem tailSeq_succ (hI : I.IsWellFounded) (k : ℕ) :
    I.tailSeq hI (k + 1) = I.nextMaxElim hI (I.tailSeq hI k) := rfl

private theorem tailSeq_maxElimDef_and_gt (hI : I.IsWellFounded) (k : ℕ) :
    I.MaxElimDef (I.tailSeq hI k) ∧ I.tailBase hI < I.tailSeq hI k := by
  induction k with
  | zero =>
    rw [I.tailSeq_zero hI]
    have hspec := I.nextMaxElim_spec hI (le_rfl : I.tailBase hI ≤ I.tailBase hI)
    have hseg := hspec.2
    rw [I.mem_seg_iff] at hseg
    exact ⟨hspec.1, by omega⟩
  | succ k ih =>
    rw [I.tailSeq_succ hI k]
    have hspec := I.nextMaxElim_spec hI (le_of_lt ih.2)
    have hseg := hspec.2
    rw [I.mem_seg_iff] at hseg
    exact ⟨hspec.1, by omega⟩

private theorem tailSeq_ptr_zero (hI : I.IsWellFounded) :
    I.ptr (I.tailSeq hI 0) = I.tailBase hI + 1 := by
  rw [I.tailSeq_zero hI]
  have hspec := I.nextMaxElim_spec hI (le_rfl : I.tailBase hI ≤ I.tailBase hI)
  exact I.ptr_eq_of_maxElimDef_cover hI (Or.inl rfl) hspec.1 hspec.2

private theorem tailSeq_ptr_succ (hI : I.IsWellFounded) (k : ℕ) :
    I.ptr (I.tailSeq hI (k + 1)) = I.tailSeq hI k + 1 := by
  rw [I.tailSeq_succ hI k]
  have hk := I.tailSeq_maxElimDef_and_gt hI k
  have hspec := I.nextMaxElim_spec hI (le_of_lt hk.2)
  exact I.ptr_eq_of_maxElimDef_cover hI (Or.inr hk.1) hspec.1 hspec.2

private theorem tailSeq_strictMono (hI : I.IsWellFounded) : StrictMono (I.tailSeq hI) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hptr := I.tailSeq_ptr_succ hI k
  have hle : I.ptr (I.tailSeq hI (k + 1)) ≤ I.tailSeq hI (k + 1) := I.ptr_le _
  omega

private noncomputable def berardiSeq (hI : I.IsWellFounded) (k : ℕ) : ℕ :=
  if hk : k < (I.viewChain (I.tailBase hI + 1)).reverse.length then
    ((I.viewChain (I.tailBase hI + 1)).reverse)[k]
  else
    I.tailSeq hI (k - (I.viewChain (I.tailBase hI + 1)).reverse.length)

private theorem berardiSeq_of_lt (hI : I.IsWellFounded) {k : ℕ}
    (hk : k < (I.viewChain (I.tailBase hI + 1)).reverse.length) :
    I.berardiSeq hI k = ((I.viewChain (I.tailBase hI + 1)).reverse)[k] := by
  rw [berardiSeq]
  exact dite_eq_left_of_eq_true (eq_true hk)

private theorem berardiSeq_of_ge (hI : I.IsWellFounded) {k : ℕ}
    (hk : ¬ k < (I.viewChain (I.tailBase hI + 1)).reverse.length) :
    I.berardiSeq hI k =
      I.tailSeq hI (k - (I.viewChain (I.tailBase hI + 1)).reverse.length) := by
  rw [berardiSeq]
  exact dite_eq_right_of_eq_false (eq_false hk)

private theorem berardiSeq_isPartition (hI : I.IsWellFounded) :
    I.IsPartition (I.berardiSeq hI) := by
  have hN_pos : 0 < I.tailBase hI + 1 := Nat.succ_pos _
  have hvc_ne : I.viewChain (I.tailBase hI + 1) ≠ [] := I.viewChain_ne_nil hN_pos
  have hL_ne : (I.viewChain (I.tailBase hI + 1)).reverse ≠ [] :=
    List.reverse_ne_nil_iff.mpr hvc_ne
  have hL_len_pos : 0 < (I.viewChain (I.tailBase hI + 1)).reverse.length :=
    List.length_pos_of_ne_nil hL_ne
  have hL_lt : (I.viewChain (I.tailBase hI + 1)).reverse.Pairwise (· < ·) := by
    rw [List.pairwise_reverse]
    exact I.viewChain_pairwise_gt _
  have hL_chain : (I.viewChain (I.tailBase hI + 1)).reverse.IsChain
      (fun a b ↦ I.ptr b = a + 1) :=
    List.isChain_reverse.mpr (I.viewChain_chain_rel _)
  have hL_zero : I.ptr ((I.viewChain (I.tailBase hI + 1)).reverse[0]) = 0 := by
    rw [← List.head_eq_getElem_zero hL_ne, List.head_reverse hL_ne]
    exact I.viewChain_getLast_ptr_zero hvc_ne
  have hL_last : (I.viewChain (I.tailBase hI + 1)).reverse[
      (I.viewChain (I.tailBase hI + 1)).reverse.length - 1] = I.tailBase hI := by
    have hvc_head := I.viewChain_head hN_pos
    rw [List.head?_eq_some_head hvc_ne, Option.some.injEq] at hvc_head
    rw [← List.getLast_eq_getElem hL_ne, List.getLast_reverse hL_ne, hvc_head]
    omega
  rw [I.isPartition_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine strictMono_nat_of_lt_succ fun k ↦ ?_
    by_cases hk1 : k + 1 < (I.viewChain (I.tailBase hI + 1)).reverse.length
    · have hk0 : k < (I.viewChain (I.tailBase hI + 1)).reverse.length := Nat.lt_of_succ_lt hk1
      rw [I.berardiSeq_of_lt hI hk0, I.berardiSeq_of_lt hI hk1]
      exact List.pairwise_iff_getElem.mp hL_lt k (k + 1) hk0 hk1 (Nat.lt_succ_self k)
    · by_cases hk0 : k < (I.viewChain (I.tailBase hI + 1)).reverse.length
      · have hkeq : k = (I.viewChain (I.tailBase hI + 1)).reverse.length - 1 := by omega
        rw [I.berardiSeq_of_lt hI hk0, I.berardiSeq_of_ge hI hk1,
          show k + 1 - (I.viewChain (I.tailBase hI + 1)).reverse.length = 0 by omega]
        have hlast_val : (I.viewChain (I.tailBase hI + 1)).reverse[k] = I.tailBase hI := by
          subst hkeq
          exact hL_last
        rw [hlast_val]
        exact (I.tailSeq_maxElimDef_and_gt hI 0).2
      · rw [I.berardiSeq_of_ge hI hk0, I.berardiSeq_of_ge hI hk1]
        exact I.tailSeq_strictMono hI (by omega)
  · rw [I.berardiSeq_of_lt hI hL_len_pos]
    exact hL_zero
  · intro k
    by_cases hk1 : k + 1 < (I.viewChain (I.tailBase hI + 1)).reverse.length
    · have hk0 : k < (I.viewChain (I.tailBase hI + 1)).reverse.length := Nat.lt_of_succ_lt hk1
      rw [I.berardiSeq_of_lt hI hk1, I.berardiSeq_of_lt hI hk0]
      exact List.isChain_iff_getElem.mp hL_chain k hk1
    · by_cases hk0 : k < (I.viewChain (I.tailBase hI + 1)).reverse.length
      · have hkeq : k = (I.viewChain (I.tailBase hI + 1)).reverse.length - 1 := by omega
        rw [I.berardiSeq_of_ge hI hk1, I.berardiSeq_of_lt hI hk0,
          show k + 1 - (I.viewChain (I.tailBase hI + 1)).reverse.length = 0 by omega]
        have hlast_val : (I.viewChain (I.tailBase hI + 1)).reverse[k] = I.tailBase hI := by
          subst hkeq
          exact hL_last
        rw [hlast_val]
        exact I.tailSeq_ptr_zero hI
      · rw [I.berardiSeq_of_ge hI hk1, I.berardiSeq_of_ge hI hk0]
        have hsub_eq : k + 1 - (I.viewChain (I.tailBase hI + 1)).reverse.length =
            (k - (I.viewChain (I.tailBase hI + 1)).reverse.length) + 1 := by omega
        rw [hsub_eq]
        exact I.tailSeq_ptr_succ hI _

/-! #### Uniqueness of the infinite partition -/

private theorem partition_mem_or_strictly_inside_elimDef {p : ℕ → ℕ} (hp : I.IsPartition p) :
    ∀ α ≤ I.stopOrd, ∀ β < α, ∀ d, I.IsStageDefinite (I.stageSet β) d →
      d ∈ Set.range p ∨ ∃ j, I.ptr (p j) < I.ptr d ∧ d < p j := by
  intro α
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro _ β hβ
    exact absurd hβ (not_lt_bot)
  | add_one γ ih =>
    intro hγ1 β hβ d hd
    have hγ_le : γ ≤ I.stopOrd := le_trans (Order.le_succ γ) hγ1
    have hβ_le : β ≤ γ := Order.lt_add_one_iff.mp hβ
    rcases lt_or_eq_of_le hβ_le with hβlt | hβeq
    · exact ih hγ_le β hβlt d hd
    subst hβeq
    have hβ_lt : β < I.stopOrd := lt_of_lt_of_le (Order.lt_add_one_iff.mpr le_rfl) hγ1
    have hβ_inf : (I.stageSet β).Infinite := I.stageSet_infinite_of_lt_stopOrd hβ_lt
    have hVβ : I.IsStageClosed (I.stageSet β) := I.isStageClosed_stageSet β
    have hd_univ : d ∈ ⋃ k, I.seg (p k) := by rw [hp.2.2.1]; trivial
    rcases Set.mem_iUnion.mp hd_univ with ⟨j, hdj⟩
    rw [I.mem_seg_iff] at hdj
    rcases eq_or_lt_of_le hdj.2 with hdpj | hdlpj
    · left
      exact ⟨j, hdpj.symm⟩
    have hpj_mem : p j ∈ I.stageSet β := by
      by_contra hpj_not
      rcases (I.notMem_stageSet_iff_elimDef
        (fun δ hδ ↦ I.stageSet_infinite_of_lt_stopOrd (lt_trans hδ hβ_lt)) (p j)).mp hpj_not
        with ⟨δ, hδγ, e, he_def, hpj_e⟩
      rcases ih hγ_le δ hδγ e he_def with ⟨i, rfl⟩ | ⟨i, hi1, hi2⟩
      · have hij : i = j := by
          by_contra hne
          exact Set.disjoint_left.mp (hp.2.2.2 (Ne.symm hne)) (I.self_mem_seg (p j)) hpj_e
        subst hij
        have hd_in_e : d ∈ I.seg (p i) := by
          rw [I.mem_seg_iff]
          exact ⟨hdj.1, le_of_lt hdlpj⟩
        have hd_not_succ : d ∉ I.stageSet (δ + 1) := by
          have hδ_inf := I.stageSet_infinite_of_lt_stopOrd (lt_trans hδγ hβ_lt)
          rw [I.stageSet_add_one, I.stepSet_of_infinite hδ_inf]
          rintro ⟨_, hno⟩
          exact hno (p i) he_def hd_in_e
        exact hd_not_succ (I.stageSet_anti (Order.add_one_le_of_lt hδγ) hd.1)
      · rw [I.mem_seg_iff] at hpj_e
        have hpj_in_i : p j ∈ I.seg (p i) := by
          rw [I.mem_seg_iff]
          omega
        have hij : j = i := by
          by_contra hne
          exact Set.disjoint_left.mp (hp.2.2.2 hne) (I.self_mem_seg (p j)) hpj_in_i
        subst hij
        omega
    have hptr_not : I.ptr (p j) ∉ I.seg d :=
      I.isStageDefinite_ptr_not_mem_seg hVβ hβ_inf hd hpj_mem hdlpj
    rw [I.mem_seg_iff] at hptr_not
    have hptr_lt : I.ptr (p j) < I.ptr d := by omega
    exact Or.inr ⟨j, hptr_lt, hdlpj⟩
  | limit o ho ih =>
    intro ho_le β hβ d hd
    have hβ1_lt : β + 1 < o := ho.add_one_lt hβ
    exact ih (β + 1) hβ1_lt (le_trans (le_of_lt hβ1_lt) ho_le) β
      (Order.lt_add_one_iff.mpr le_rfl) d hd

private theorem tailSeq_mem_range_partition (hI : I.IsWellFounded) {p : ℕ → ℕ}
    (hp : I.IsPartition p) (k : ℕ) :
    I.tailSeq hI k ∈ Set.range p := by
  have hk := I.tailSeq_maxElimDef_and_gt hI k
  rcases hk.1.1 with ⟨β, hβ, hdβ⟩
  rcases I.partition_mem_or_strictly_inside_elimDef hp I.stopOrd le_rfl β hβ
      (I.tailSeq hI k) hdβ with hmem | ⟨j, hj1, hj2⟩
  · exact hmem
  · exfalso
    have hpj_gt : I.tailBase hI < p j := lt_trans hk.2 hj2
    rcases (I.existsUnique_maxElimDef_of_tailBase_lt hI hpj_gt).exists with ⟨m, hm_max, hpj_m⟩
    rcases hm_max.1 with ⟨δ, hδ, hdδ⟩
    rcases I.partition_mem_or_strictly_inside_elimDef hp I.stopOrd le_rfl δ hδ m hdδ with
      ⟨i, hmi⟩ | ⟨i, hi1, hi2⟩
    · subst hmi
      have hij : j = i := by
        by_contra hne
        exact Set.disjoint_left.mp (hp.2.2.2 hne) (I.self_mem_seg (p j)) hpj_m
      subst hij
      have hsub : I.seg (I.tailSeq hI k) ⊆ I.seg (p j) := by
        intro z hz
        rw [I.mem_seg_iff] at hz ⊢
        omega
      have heq := hk.1.2 (p j) hm_max.1 hsub
      omega
    · rw [I.mem_seg_iff] at hpj_m
      have hpj_in_i : p j ∈ I.seg (p i) := by
        rw [I.mem_seg_iff]
        omega
      have hij : j = i := by
        by_contra hne
        exact Set.disjoint_left.mp (hp.2.2.2 hne) (I.self_mem_seg (p j)) hpj_in_i
      subst hij
      omega

private theorem isPartition_eq_berardiSeq (hI : I.IsWellFounded) {p : ℕ → ℕ}
    (hp : I.IsPartition p) : p = I.berardiSeq hI := by
  rcases (I.isPartition_iff p).mp hp with ⟨hpmono, hp0, hpstep⟩
  rcases I.tailSeq_mem_range_partition hI hp 0 with ⟨j₀, hj₀⟩
  have hptr_j₀ : I.ptr (p j₀) = I.tailBase hI + 1 := by
    rw [hj₀]
    exact I.tailSeq_ptr_zero hI
  have hj₀_pos : 0 < j₀ := by
    by_contra h0
    have : j₀ = 0 := by omega
    rw [this, hp0] at hptr_j₀
    omega
  have htail_eq : ∀ k, p (j₀ + k) = I.tailSeq hI k := by
    intro k
    induction k with
    | zero => simpa using hj₀
    | succ k ih =>
      rcases I.tailSeq_mem_range_partition hI hp (k + 1) with ⟨j', hj'⟩
      have hgt : p (j₀ + k) < p j' := by
        rw [ih, hj']
        exact I.tailSeq_strictMono hI (Nat.lt_succ_self k)
      have hj'_gt : j₀ + k < j' := hpmono.lt_iff_lt.mp hgt
      have hj'_eq : j' = j₀ + (k + 1) := by
        by_contra hne
        have hj'_ge : j₀ + k + 1 < j' := by omega
        have hp_le : p (j₀ + k + 1) ≤ p (j' - 1) := hpmono.monotone (by omega)
        have hptr_j' : I.ptr (p j') = p (j' - 1) + 1 := by
          have h1 : p j' = p ((j' - 1) + 1) := congrArg p (by omega)
          rw [h1, hpstep]
        have hptr_ts : I.ptr (p j') = I.tailSeq hI k + 1 := by
          rw [hj', I.tailSeq_ptr_succ hI k]
        have : p (j₀ + k) < p (j₀ + k + 1) := hpmono (Nat.lt_succ_self _)
        omega
      rw [← hj'_eq, hj']
  let M : List ℕ := (List.range j₀).map p
  have hM_len : M.length = j₀ := by simp [M]
  have hM_ne : M ≠ [] := List.ne_nil_of_length_pos (by rw [hM_len]; exact hj₀_pos)
  have hM_chain : M.IsChain (fun a b ↦ I.ptr b = a + 1) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [M, List.length_map, List.length_range, List.getElem_map, List.getElem_range] at hi ⊢
    exact hpstep i
  have hM_head : I.ptr (M.head hM_ne) = 0 := by
    rw [List.head_eq_getElem_zero hM_ne]
    simp only [M, List.getElem_map, List.getElem_range]
    exact hp0
  have hM_last : M.getLast hM_ne = I.tailBase hI := by
    rw [List.getLast_eq_getElem hM_ne]
    simp only [M, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    have hj₀_pred : p j₀ = p ((j₀ - 1) + 1) := congrArg p (by omega)
    have hstep0 : I.ptr (p ((j₀ - 1) + 1)) = p (j₀ - 1) + 1 := hpstep (j₀ - 1)
    rw [hj₀_pred, hstep0] at hptr_j₀
    omega
  have hM_eq : M = (I.viewChain (I.tailBase hI + 1)).reverse :=
    I.view_eq_of_prefix_partition hM_ne (Nat.succ_pos _) hM_chain hM_head (by simpa using hM_last)
  have hL_len : (I.viewChain (I.tailBase hI + 1)).reverse.length = j₀ := by
    rw [← hM_eq, hM_len]
  funext k
  by_cases hk : k < (I.viewChain (I.tailBase hI + 1)).reverse.length
  · rw [I.berardiSeq_of_lt hI hk]
    have hget : M[k]'(by rw [hM_eq]; exact hk) = (I.viewChain (I.tailBase hI + 1)).reverse[k] := by
      congr 1
    rw [← hget]
    simp [M]
  · rw [I.berardiSeq_of_ge hI hk]
    have hkeq : k = j₀ + (k - (I.viewChain (I.tailBase hI + 1)).reverse.length) := by omega
    nth_rw 1 [hkeq]
    exact htail_eq _

/-- **Berardi's Theorem**: every well-founded interaction sequence `I` admits a *unique* infinite
view partition `n : ℕ → ℕ` of `ℕ`. -/
theorem existsUnique_isPartition (hI : I.IsWellFounded) :
    ∃! n : ℕ → ℕ, I.IsPartition n :=
  ⟨I.berardiSeq hI, I.berardiSeq_isPartition hI, fun _ hp ↦ I.isPartition_eq_berardiSeq hI hp⟩

end TransfiniteReduction

/-! ### Limit view `V(ω)` and transfinite extension `V(ω + 1)` -/

section LimitAndTransfiniteView

variable (I : InteractionSeq)

/-- The canonical unique infinite view partition `(n_k)_{k ∈ ℕ}` of a well-founded interaction
sequence `I`. -/
noncomputable def limitPartition (hI : I.IsWellFounded) : ℕ → ℕ :=
  Classical.choose (I.existsUnique_isPartition hI).exists

/-- `I.limitPartition hI` is an infinite view partition of `I`. -/
theorem limitPartition_isPartition (hI : I.IsWellFounded) :
    I.IsPartition (I.limitPartition hI) :=
  Classical.choose_spec (I.existsUnique_isPartition hI).exists

/-- Any infinite view partition of `I` coincides with `I.limitPartition hI`. -/
theorem limitPartition_unique (hI : I.IsWellFounded) {n : ℕ → ℕ} (hn : I.IsPartition n) :
    n = I.limitPartition hI :=
  (I.existsUnique_isPartition hI).unique hn (I.limitPartition_isPartition hI)

/-- `I.limitPartition hI` is strictly monotone. -/
theorem limitPartition_strictMono (hI : I.IsWellFounded) :
    StrictMono (I.limitPartition hI) :=
  (I.limitPartition_isPartition hI).1

/-- All moves in `I.limitPartition hI` have the same parity. -/
theorem limitPartition_same_parity (hI : I.IsWellFounded) (i j : ℕ) :
    I.limitPartition hI i % 2 = I.limitPartition hI j % 2 :=
  (I.limitPartition_isPartition hI).same_parity i j

/-- The limit view `V(ω) = {n_k | k ∈ ℕ}` at stage `ω` of a well-founded interaction sequence `I`.
-/
noncomputable def limitView (hI : I.IsWellFounded) : Set ℕ :=
  Set.range (I.limitPartition hI)

/-- Unfolding characterization of `InteractionSeq.limitView`. -/
theorem limitView_def (hI : I.IsWellFounded) :
    I.limitView hI = Set.range (I.limitPartition hI) := by rfl

/-- Membership characterization of `InteractionSeq.limitView`. -/
@[grind =]
theorem mem_limitView_iff (hI : I.IsWellFounded) (x : ℕ) :
    x ∈ I.limitView hI ↔ ∃ k, I.limitPartition hI k = x := by rfl

/-- The limit view `I.limitView hI` is infinite. -/
theorem limitView_infinite (hI : I.IsWellFounded) : (I.limitView hI).Infinite :=
  Set.infinite_range_of_injective (I.limitPartition_strictMono hI).injective

/-- Any two moves in the limit view `I.limitView hI` have the same parity. -/
theorem limitView_same_parity (hI : I.IsWellFounded) {a b : ℕ}
    (ha : a ∈ I.limitView hI) (hb : b ∈ I.limitView hI) :
    a % 2 = b % 2 := by
  rcases ha with ⟨i, rfl⟩
  rcases hb with ⟨j, rfl⟩
  exact I.limitPartition_same_parity hI i j

/-- The segments indexed by the limit view `I.limitView hI` cover `ℕ`. -/
theorem limitView_biUnion_seg (hI : I.IsWellFounded) :
    (⋃ k ∈ I.limitView hI, I.seg k) = Set.univ := by
  rw [I.limitView_def, Set.biUnion_range]
  exact (I.limitPartition_isPartition hI).2.2.1

/-- The segments indexed by the limit view `I.limitView hI` are pairwise disjoint. -/
theorem limitView_pairwiseDisjoint_seg (hI : I.IsWellFounded) :
    (I.limitView hI).PairwiseDisjoint I.seg := by
  rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ hab
  have hij : i ≠ j := fun h ↦ hab (congrArg (I.limitPartition hI) h)
  exact (I.limitPartition_isPartition hI).2.2.2 hij

/-- The transfinite stage-`ω + 1` view `V(ω + 1) = {ω} ∪ V(n_k) ⊆ WithTop ℕ` obtained when the
player responsible at stage `ω` answers move `φ(ω) = n_k ∈ V(ω)` (with `⊤ : WithTop ℕ` denoting
stage `ω`). -/
noncomputable def transfiniteSuccView (hI : I.IsWellFounded) (k : ℕ) : Set (WithTop ℕ) :=
  insert ⊤ ((↑) '' I.view (I.limitPartition hI k))

/-- Unfolding characterization of `InteractionSeq.transfiniteSuccView`. -/
theorem transfiniteSuccView_def (hI : I.IsWellFounded) (k : ℕ) :
    I.transfiniteSuccView hI k = insert ⊤ ((↑) '' I.view (I.limitPartition hI k)) := by rfl

/-- Stage `ω` (represented by `⊤ : WithTop ℕ`) belongs to `I.transfiniteSuccView hI k`. -/
@[simp]
theorem top_mem_transfiniteSuccView (hI : I.IsWellFounded) (k : ℕ) :
    (⊤ : WithTop ℕ) ∈ I.transfiniteSuccView hI k :=
  Set.mem_insert ⊤ _

/-- A finite move `(m : WithTop ℕ)` belongs to `I.transfiniteSuccView hI k` if and only if
`m ∈ I.view (I.limitPartition hI k)`. -/
@[simp, grind =]
theorem coe_mem_transfiniteSuccView_iff (hI : I.IsWellFounded) (k m : ℕ) :
    (m : WithTop ℕ) ∈ I.transfiniteSuccView hI k ↔ m ∈ I.view (I.limitPartition hI k) := by
  rw [I.transfiniteSuccView_def, Set.mem_insert_iff, Set.mem_image]
  constructor
  · rintro (h_top | ⟨x, hx, h_eq⟩)
    · exact absurd h_top (Option.some_ne_none m)
    · cases h_eq
      exact hx
  · intro hm
    exact Or.inr ⟨m, hm, rfl⟩

/-- The segments of the finite moves in `I.transfiniteSuccView hI k` partition
`[0, I.limitPartition hI k)`. -/
theorem biUnion_seg_transfiniteSuccView (hI : I.IsWellFounded) (k : ℕ) :
    (⋃ m ∈ {m : ℕ | (m : WithTop ℕ) ∈ I.transfiniteSuccView hI k}, I.seg m) =
      Set.Iio (I.limitPartition hI k) := by
  simp only [Set.mem_ofPred_eq, I.coe_mem_transfiniteSuccView_iff]
  exact I.biUnion_seg_view (I.limitPartition hI k)

/-- The segments of the finite moves in `I.transfiniteSuccView hI k` are pairwise disjoint. -/
theorem pairwiseDisjoint_seg_transfiniteSuccView (hI : I.IsWellFounded) (k : ℕ) :
    {m : ℕ | (m : WithTop ℕ) ∈ I.transfiniteSuccView hI k}.PairwiseDisjoint I.seg :=
  fun _ ha _ hb hab ↦
    I.pairwiseDisjoint_seg_view (I.limitPartition hI k)
      ((I.coe_mem_transfiniteSuccView_iff hI k _).mp ha)
      ((I.coe_mem_transfiniteSuccView_iff hI k _).mp hb) hab

/-- Every finite move in `I.transfiniteSuccView hI k` has parity opposite to the chosen limit-view
move `I.limitPartition hI k` (hence opposite to all of `I.limitView hI`). -/
theorem transfiniteSuccView_finite_parity_ne (hI : I.IsWellFounded) {k m : ℕ}
    (hm : (m : WithTop ℕ) ∈ I.transfiniteSuccView hI k) :
    m % 2 ≠ I.limitPartition hI k % 2 :=
  I.mem_view_parity ((I.coe_mem_transfiniteSuccView_iff hI k m).mp hm)

end LimitAndTransfiniteView

/-! ### Sharpness without well-foundedness -/

/-- Well-foundedness is essential in Berardi's theorem: the non-well-founded predecessor sequence
`predSeq` admits at least two distinct infinite view partitions (`k ↦ 2 * k` and
`k ↦ 2 * k + 1`). -/
theorem not_existsUnique_isPartition_predSeq :
    ¬ ∃! n : ℕ → ℕ, predSeq.IsPartition n := by
  rintro ⟨n, _, hn_uniq⟩
  have h_even : (fun k ↦ 2 * k) = n := hn_uniq _ isPartition_predSeq_even
  have h_odd : (fun k ↦ 2 * k + 1) = n := hn_uniq _ isPartition_predSeq_odd
  have h0 := congrFun (h_even.trans h_odd.symm) 0
  omega

end InteractionSeq

end PaperLib.GameSemantics
