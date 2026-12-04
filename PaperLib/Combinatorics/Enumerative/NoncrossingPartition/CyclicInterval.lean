module

public import PaperLib.Combinatorics.Matroid.Positroid.CyclicInterval
public import PaperLib.Order.Partition.Noncrossing
public import TauCeti.Combinatorics.NoncrossingPartition.Rotate

/-!
# Cyclic Interval Partitions and Cut-Sign Parameterizations

This module develops *cyclic intervals* inside a finite subset `s` of a linear order, *cyclic
interval partitions* $\mathrm{CI}(s)$, and the cut-sign parameterization $\sigma_\varepsilon$ of
$\mathrm{CI}(n)$ by sign sequences $\varepsilon : \mathrm{Fin}\, n \to \mathrm{Bool}$ (with `false`
denoting a block-opening cut and `true` denoting continuation).

## Main declarations

- `PaperLib.Finpartition.IsCyclicIntervalIn`: cyclic interval predicate on subsets `B ⊆ s`
  forbidding alternating quadruples `a < b < c < d` in `s`, together with
  `PaperLib.Finpartition.isCyclicIntervalIn_iff_convex_or_sdiff`,
  `PaperLib.Finpartition.isCyclicIntervalIn_univ_iff`, and closure under `s \ B`, singletons,
  `univ`, and `∅`.
- `PaperLib.Finpartition.IsCyclicIntervalPartition`: cyclic interval partitions $\mathrm{CI}(s)$ on
  `Finpartition s`, decidability,
  `PaperLib.Finpartition.IsIntervalPartition.isCyclicIntervalPartition`,
  `PaperLib.Finpartition.IsCyclicIntervalPartition.isNoncrossing`, `isCyclicIntervalPartition_bot`,
  `isCyclicIntervalPartition_top`,
  `PaperLib.NoncrossingPartition.isCyclicIntervalPartition_rotate_iff`,
  and `Fin 4` strict-inclusion witnesses.
- `PaperLib.Finpartition.cyclicIntervalCutPartition`: the cut-sign partition $\sigma_\varepsilon$ on
  `Fin n`, together with `isCyclicIntervalPartition_cyclicIntervalCutPartition`,
  `isIntervalPartition_cyclicIntervalCutPartition_of_zero`,
  `card_parts_cyclicIntervalCutPartition`, `cyclicIntervalCutPartition_eq_top_iff`,
  `cyclicIntervalCutPartition_le_iff`, `mem_part_cyclicIntervalCutPartition_iff`,
  `exists_eq_cyclicIntervalCutPartition`, uniqueness on non-top partitions, and the `n + 1` count
  of cut strings realizing `⊤`.
-/

public section

open Finset

namespace PaperLib.Finpartition

open _root_.Finpartition

section CyclicIntervalIn

variable {α : Type*} [LinearOrder α] {s B : Finset α}

/-- A finite subset `B` is a *cyclic interval inside `s`* if `B ⊆ s` and there do not exist
elements `a < b < c < d` in `s` alternating in and out of `B`. -/
@[expose] def IsCyclicIntervalIn (s B : Finset α) : Prop :=
  B ⊆ s ∧ ¬ ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, ∃ d ∈ s,
    a < b ∧ b < c ∧ c < d ∧
      ((a ∈ B ∧ b ∉ B ∧ c ∈ B ∧ d ∉ B) ∨ (a ∉ B ∧ b ∈ B ∧ c ∉ B ∧ d ∈ B))

/-- Definitional characterization of `PaperLib.Finpartition.IsCyclicIntervalIn`. -/
theorem isCyclicIntervalIn_def (s B : Finset α) :
    IsCyclicIntervalIn s B =
      (B ⊆ s ∧ ¬ ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, ∃ d ∈ s,
        a < b ∧ b < c ∧ c < d ∧
          ((a ∈ B ∧ b ∉ B ∧ c ∈ B ∧ d ∉ B) ∨ (a ∉ B ∧ b ∈ B ∧ c ∉ B ∧ d ∈ B))) :=
  rfl

/-- `B` is a cyclic interval inside `s` if and only if `B ⊆ s` and no four elements `a < b < c < d`
in `s` alternate in and out of `B`. -/
@[grind =]
theorem isCyclicIntervalIn_iff (s B : Finset α) :
    IsCyclicIntervalIn s B ↔
      B ⊆ s ∧ ¬ ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, ∃ d ∈ s,
        a < b ∧ b < c ∧ c < d ∧
          ((a ∈ B ∧ b ∉ B ∧ c ∈ B ∧ d ∉ B) ∨ (a ∉ B ∧ b ∈ B ∧ c ∉ B ∧ d ∈ B)) :=
  Iff.rfl

/-- Decidability of `PaperLib.Finpartition.IsCyclicIntervalIn`. -/
instance instDecidableIsCyclicIntervalIn [DecidableEq α] (s B : Finset α) :
    Decidable (IsCyclicIntervalIn s B) :=
  decidable_of_iff _ (isCyclicIntervalIn_iff s B).symm

/-- Every cyclic interval inside `s` is a subset of `s`. -/
theorem IsCyclicIntervalIn.subset (h : IsCyclicIntervalIn s B) : B ⊆ s :=
  h.1

/-- Equivalence between `PaperLib.Finpartition.IsCyclicIntervalIn s B` and order-convexity of
either `B` or its relative complement `s \ B` inside `s`. -/
theorem isCyclicIntervalIn_iff_convex_or_sdiff :
    IsCyclicIntervalIn s B ↔
      B ⊆ s ∧
        ((∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≤ b → b ≤ c → a ∈ B → c ∈ B → b ∈ B) ∨
          (∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s,
            a ≤ b → b ≤ c → a ∈ s \ B → c ∈ s \ B → b ∈ s \ B)) := by
  refine ⟨fun ⟨hBs, hno⟩ ↦ ⟨hBs, ?_⟩, fun ⟨hBs, hconv⟩ ↦ ⟨hBs, ?_⟩⟩
  · by_contra hnot
    rw [not_or] at hnot
    rcases hnot with ⟨hnotB, hnotC⟩
    push Not at hnotB hnotC
    rcases hnotB with ⟨a₁, ha₁, b₁, hb₁, c₁, hc₁, ha₁b₁, hb₁c₁, ha₁B, hc₁B, hb₁B⟩
    rcases hnotC with ⟨a₂, ha₂, b₂, hb₂, c₂, hc₂, ha₂b₂, hb₂c₂, ha₂C, hc₂C, hb₂C⟩
    have ha₂B : a₂ ∉ B := (mem_sdiff.mp ha₂C).2
    have hc₂B : c₂ ∉ B := (mem_sdiff.mp hc₂C).2
    have hb₂B : b₂ ∈ B := by_contra fun h ↦ hb₂C (mem_sdiff.mpr ⟨hb₂, h⟩)
    have ha₁b₁' : a₁ < b₁ := lt_of_le_of_ne ha₁b₁ fun h ↦ hb₁B (h ▸ ha₁B)
    have hb₁c₁' : b₁ < c₁ := lt_of_le_of_ne hb₁c₁ fun h ↦ hb₁B (h.symm ▸ hc₁B)
    have ha₂b₂' : a₂ < b₂ := lt_of_le_of_ne ha₂b₂ fun h ↦ ha₂B (h ▸ hb₂B)
    have hb₂c₂' : b₂ < c₂ := lt_of_le_of_ne hb₂c₂ fun h ↦ hc₂B (h.symm ▸ hb₂B)
    rcases lt_or_ge b₂ b₁ with hb₂b₁ | hb₁b₂
    · rcases lt_or_ge a₂ a₁ with ha₂a₁ | ha₁a₂
      · exact hno ⟨a₂, ha₂, a₁, ha₁, b₁, hb₁, c₁, hc₁,
          ha₂a₁, ha₁b₁', hb₁c₁', Or.inr ⟨ha₂B, ha₁B, hb₁B, hc₁B⟩⟩
      · have ha₁a₂' : a₁ < a₂ := lt_of_le_of_ne ha₁a₂ fun h ↦ ha₂B (h ▸ ha₁B)
        exact hno ⟨a₁, ha₁, a₂, ha₂, b₂, hb₂, b₁, hb₁,
          ha₁a₂', ha₂b₂', hb₂b₁, Or.inl ⟨ha₁B, ha₂B, hb₂B, hb₁B⟩⟩
    · have hb₁b₂' : b₁ < b₂ := lt_of_le_of_ne hb₁b₂ fun h ↦ hb₁B (h ▸ hb₂B)
      rcases le_or_gt c₂ c₁ with hc₂c₁ | hc₁c₂
      · have hc₂c₁' : c₂ < c₁ := lt_of_le_of_ne hc₂c₁ fun h ↦ hc₂B (h ▸ hc₁B)
        exact hno ⟨b₁, hb₁, b₂, hb₂, c₂, hc₂, c₁, hc₁,
          hb₁b₂', hb₂c₂', hc₂c₁', Or.inr ⟨hb₁B, hb₂B, hc₂B, hc₁B⟩⟩
      · exact hno ⟨a₁, ha₁, b₁, hb₁, c₁, hc₁, c₂, hc₂,
          ha₁b₁', hb₁c₁', hc₁c₂, Or.inl ⟨ha₁B, hb₁B, hc₁B, hc₂B⟩⟩
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, hab, hbc, hcd, halt⟩
    rcases hconv with hB | hC
    · rcases halt with ⟨haB, hbB, hcB, -⟩ | ⟨-, hbB, hcB, hdB⟩
      · exact hbB (hB a ha b hb c hc hab.le hbc.le haB hcB)
      · exact hcB (hB b hb c hc d hd hbc.le hcd.le hbB hdB)
    · rcases halt with ⟨-, hbB, hcB, hdB⟩ | ⟨haB, hbB, hcB, -⟩
      · exact (mem_sdiff.mp (hC b hb c hc d hd hbc.le hcd.le
          (mem_sdiff.mpr ⟨hb, hbB⟩) (mem_sdiff.mpr ⟨hd, hdB⟩))).2 hcB
      · exact (mem_sdiff.mp (hC a ha b hb c hc hab.le hbc.le
          (mem_sdiff.mpr ⟨ha, haB⟩) (mem_sdiff.mpr ⟨hc, hcB⟩))).2 hbB

/-- Closure of `PaperLib.Finpartition.IsCyclicIntervalIn` under relative complement `s \ B`. -/
theorem IsCyclicIntervalIn.sdiff (h : IsCyclicIntervalIn s B) :
    IsCyclicIntervalIn s (s \ B) := by
  refine ⟨sdiff_subset, ?_⟩
  rintro ⟨a, ha, b, hb, c, hc, d, hd, hab, hbc, hcd, halt⟩
  apply h.2
  refine ⟨a, ha, b, hb, c, hc, d, hd, hab, hbc, hcd, ?_⟩
  simp only [mem_sdiff, ha, hb, hc, hd, true_and, not_not] at halt
  exact halt.symm

/-- `s \ B` is a cyclic interval inside `s` if and only if `B` is, provided `B ⊆ s`. -/
theorem isCyclicIntervalIn_sdiff_iff (hBs : B ⊆ s) :
    IsCyclicIntervalIn s (s \ B) ↔ IsCyclicIntervalIn s B :=
  ⟨fun h ↦ by
    have hs : s \ (s \ B) = B := Finset.sdiff_sdiff_eq_self hBs
    simpa only [hs] using h.sdiff, IsCyclicIntervalIn.sdiff⟩

/-- The empty set `∅` is a cyclic interval inside any `s : Finset α`. -/
@[simp]
theorem isCyclicIntervalIn_empty (s : Finset α) : IsCyclicIntervalIn s ∅ := by
  refine ⟨empty_subset s, ?_⟩
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨hmem, -⟩ | ⟨-, hmem, -⟩⟩ <;> simp at hmem

/-- Every `s : Finset α` is a cyclic interval inside itself. -/
@[simp]
theorem isCyclicIntervalIn_self (s : Finset α) : IsCyclicIntervalIn s s := by
  classical
  have h := (isCyclicIntervalIn_empty s).sdiff
  rwa [sdiff_empty] at h

/-- On `Finset.univ` over a finite linear order, `Finset.univ` is a cyclic interval inside
itself. -/
theorem isCyclicIntervalIn_univ [Fintype α] :
    IsCyclicIntervalIn (Finset.univ : Finset α) Finset.univ :=
  isCyclicIntervalIn_self Finset.univ

/-- Every singleton `{a}` with `a ∈ s` is a cyclic interval inside `s`. -/
@[simp]
theorem isCyclicIntervalIn_singleton {a : α} (ha : a ∈ s) :
    IsCyclicIntervalIn s {a} := by
  refine isCyclicIntervalIn_iff_convex_or_sdiff.mpr ⟨singleton_subset_iff.mpr ha, Or.inl ?_⟩
  intro x _ y _ z _ hxy hyz hx hz
  rw [mem_singleton] at hx hz ⊢
  exact le_antisymm (hyz.trans_eq hz) (hx ▸ hxy)

/-- On `Fin n` with `s = Finset.univ`, `PaperLib.Finpartition.IsCyclicIntervalIn Finset.univ B`
agrees with `PaperLib.Fin.IsCyclicInterval (B : Set (Fin n))`. -/
theorem isCyclicIntervalIn_univ_iff {n : ℕ} (B : Finset (Fin n)) :
    IsCyclicIntervalIn Finset.univ B ↔ PaperLib.Fin.IsCyclicInterval (B : Set (Fin n)) := by
  rw [isCyclicIntervalIn_iff, PaperLib.Fin.isCyclicInterval_iff_no_alternating]
  simp [subset_univ]

end CyclicIntervalIn

section CyclicIntervalPartition

variable {α : Type*} [LinearOrder α] {s : Finset α}

/-- A partition `π` of a finite linearly ordered set `s` is a *cyclic interval partition*
($\pi \in \mathrm{CI}(s)$) if every block `B ∈ π.parts` is a cyclic interval inside `s`. -/
@[expose] def IsCyclicIntervalPartition (π : Finpartition s) : Prop :=
  ∀ B ∈ π.parts, IsCyclicIntervalIn s B

/-- Definitional characterization of `PaperLib.Finpartition.IsCyclicIntervalPartition`. -/
theorem isCyclicIntervalPartition_def (π : Finpartition s) :
    IsCyclicIntervalPartition π = (∀ B ∈ π.parts, IsCyclicIntervalIn s B) :=
  rfl

/-- `π` is a cyclic interval partition if and only if every block `B ∈ π.parts` is a cyclic
interval inside `s`. -/
@[grind =]
theorem isCyclicIntervalPartition_iff (π : Finpartition s) :
    IsCyclicIntervalPartition π ↔ ∀ B ∈ π.parts, IsCyclicIntervalIn s B :=
  Iff.rfl

/-- Decidability of `PaperLib.Finpartition.IsCyclicIntervalPartition` over a finite linearly
ordered set. -/
instance instDecidablePredIsCyclicIntervalPartition [DecidableEq α] :
    DecidablePred (IsCyclicIntervalPartition (s := s)) :=
  fun π ↦ decidable_of_iff _ (isCyclicIntervalPartition_iff π).symm

/-- Every interval partition $\pi \in \mathrm{Int}(s)$ is a cyclic interval partition
$\pi \in \mathrm{CI}(s)$. -/
theorem IsIntervalPartition.isCyclicIntervalPartition {π : Finpartition s}
    (hπ : π.IsIntervalPartition) : IsCyclicIntervalPartition π := by
  intro B hB
  exact isCyclicIntervalIn_iff_convex_or_sdiff.mpr
    ⟨π.le hB, Or.inl fun a ha b hb c hc hab hbc haB hcB ↦
      (isIntervalPartition_iff π).mp hπ B hB a ha b hb c hc hab hbc haB hcB⟩

/-- Every cyclic interval partition $\pi \in \mathrm{CI}(s)$ is a non-crossing partition
$\pi \in \mathrm{NC}(s)$. -/
theorem IsCyclicIntervalPartition.isNoncrossing {π : Finpartition s}
    (hπ : IsCyclicIntervalPartition π) : π.IsNoncrossing := by
  rw [isNoncrossing_iff]
  intro B hB C hC a ha b hb c hc d hd hab hbc hcd
  by_contra hBC
  have hdisj : Disjoint B C := π.disjoint hB hC hBC
  have hbB : b ∉ B := Finset.disjoint_right.mp hdisj hb
  have hdB : d ∉ B := Finset.disjoint_right.mp hdisj hd
  exact (hπ B hB).2 ⟨a, π.le hB ha, b, π.le hC hb, c, π.le hB hc, d, π.le hC hd,
    hab, hbc, hcd, Or.inl ⟨ha, hbB, hc, hdB⟩⟩

/-- The discrete bottom partition `⊥` of any finite linearly ordered set `s` is a cyclic interval
partition. -/
theorem isCyclicIntervalPartition_bot (s : Finset α) :
    IsCyclicIntervalPartition (⊥ : Finpartition s) :=
  IsIntervalPartition.isCyclicIntervalPartition (isIntervalPartition_bot s)

/-- The indiscrete top partition `⊤` of any finite linearly ordered set `s` is a cyclic interval
partition. -/
theorem isCyclicIntervalPartition_top (s : Finset α) :
    IsCyclicIntervalPartition (⊤ : Finpartition s) :=
  IsIntervalPartition.isCyclicIntervalPartition (isIntervalPartition_top s)

private def twoPartFin4 (A B : Finset (Fin 4)) (hAB : Disjoint A B)
    (hunion : A ∪ B = Finset.univ) (hA : A ≠ ∅) (hB : B ≠ ∅) :
    Finpartition (Finset.univ : Finset (Fin 4)) where
  parts := {A, B}
  supIndep := by
    refine Set.PairwiseDisjoint.supIndep fun x hx y hy hxy ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hAB
    · exact hAB.symm
    · exact (hxy rfl).elim
  sup_parts := by simpa [Finset.sup_insert, Finset.sup_singleton] using hunion
  bot_notMem := by simp [Finset.bot_eq_empty, hA.symm, hB.symm]

/-- Non-interval cyclic interval witness on `Fin 4`: `{{0, 3}, {1, 2}}` is a cyclic interval
partition that is not an interval partition. -/
theorem exists_isCyclicIntervalPartition_and_not_isIntervalPartition :
    ∃ π : Finpartition (Finset.univ : Finset (Fin 4)),
      IsCyclicIntervalPartition π ∧ ¬ π.IsIntervalPartition := by
  let π : Finpartition (Finset.univ : Finset (Fin 4)) :=
    twoPartFin4 {0, 3} {1, 2} (by decide) (by decide) (by decide) (by decide)
  refine ⟨π, ?_, ?_⟩
  · intro B hB
    simp only [π, twoPartFin4, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl
    · refine isCyclicIntervalIn_iff_convex_or_sdiff.mpr ⟨by decide, Or.inr ?_⟩
      decide
    · refine isCyclicIntervalIn_iff_convex_or_sdiff.mpr ⟨by decide, Or.inl ?_⟩
      decide
  · intro hint
    have h1 : (1 : Fin 4) ∈ ({0, 3} : Finset (Fin 4)) :=
      (isIntervalPartition_iff π).mp hint {0, 3} (by simp [π, twoPartFin4])
        0 (by decide) 1 (by decide) 3 (by decide)
        (by decide) (by decide) (by decide) (by decide)
    exact absurd h1 (by decide)

/-- Non-cyclic-interval crossing witness on `Fin 4`: the crossing partition `{{0, 2}, {1, 3}}` is
not a cyclic interval partition. -/
theorem exists_not_isCyclicIntervalPartition :
    ∃ π : Finpartition (Finset.univ : Finset (Fin 4)),
      ¬ IsCyclicIntervalPartition π := by
  let π : Finpartition (Finset.univ : Finset (Fin 4)) :=
    twoPartFin4 {0, 2} {1, 3} (by decide) (by decide) (by decide) (by decide)
  refine ⟨π, fun hcyc ↦ ?_⟩
  exact (hcyc {0, 2} (by simp [π, twoPartFin4])).2
    ⟨0, by decide, 1, by decide, 2, by decide, 3, by decide,
      by decide, by decide, by decide, Or.inl (by decide)⟩

/-- Strict inclusion $\mathrm{CI}(s) \subsetneq \mathrm{NC}(s)$: on `Fin 4`, pairing `{0, 2}`
with singletons `{1}` and `{3}` gives a non-crossing partition that is not a cyclic interval
partition. -/
theorem exists_isNoncrossing_and_not_isCyclicIntervalPartition :
    ∃ π : Finpartition (Finset.univ : Finset (Fin 4)),
      π.IsNoncrossing ∧ ¬ IsCyclicIntervalPartition π := by
  let π := pairPartition (Finset.univ : Finset (Fin 4)) 0 2 (by decide)
  refine ⟨π, isNoncrossing_pairPartition (by decide), fun hcyc ↦ ?_⟩
  have hmem : ({0, 2} : Finset (Fin 4)) ∈ π.parts := by
    change ({0, 2} : Finset (Fin 4)) ∈ (pairPartition Finset.univ 0 2 (by decide)).parts
    rw [_root_.Finpartition.mem_parts_pairPartition]
    exact Or.inl rfl
  exact (hcyc {0, 2} hmem).2
    ⟨0, by decide, 1, by decide, 2, by decide, 3, by decide,
      by decide, by decide, by decide, Or.inl (by decide)⟩

end CyclicIntervalPartition

end PaperLib.Finpartition

namespace PaperLib.NoncrossingPartition

open TauCeti TauCeti.NoncrossingPartition

private lemma isCyclicIntervalIn_map_finRotate_of {n : ℕ} {B : Finset (Fin n)}
    (hB : PaperLib.Finpartition.IsCyclicIntervalIn Finset.univ B) :
    PaperLib.Finpartition.IsCyclicIntervalIn Finset.univ
      (B.map (finRotate n).toEmbedding) := by
  refine ⟨Finset.subset_univ _, ?_⟩
  rintro ⟨a, -, b, -, c, -, d, -, hab, hbc, hcd, halt⟩
  cases n with
  | zero => exact a.elim0
  | succ m =>
    let g := (finRotate (m + 1)).symm
    have hm : ∀ x, x ∈ B.map (finRotate (m + 1)).toEmbedding ↔ g x ∈ B := fun x ↦ by
      simp [g, Finset.mem_map_equiv]
    rw [hm, hm, hm, hm] at halt
    have hb := coe_finRotate_symm_of_ne_zero (a.zero_le.trans_lt hab).ne'
    have hc := coe_finRotate_symm_of_ne_zero (a.zero_le.trans_lt (hab.trans hbc)).ne'
    have hd := coe_finRotate_symm_of_ne_zero (a.zero_le.trans_lt (hab.trans (hbc.trans hcd))).ne'
    rw [Fin.lt_def] at hab hbc hcd
    apply hB.2
    by_cases ha0 : a = 0
    · have hga0 : g a = Fin.last m := by
        rw [ha0]
        exact (finRotate (m + 1)).symm_apply_eq.mpr finRotate_last.symm
      have hbc' : g b < g c := Fin.lt_def.mpr (by rw [hb, hc]; omega)
      have hcd' : g c < g d := Fin.lt_def.mpr (by rw [hc, hd]; omega)
      have hda' : g d < g a := by
        rw [hga0, Fin.lt_def, hd, Fin.val_last]
        have := d.isLt
        omega
      exact ⟨g b, mem_univ _, g c, mem_univ _, g d, mem_univ _, g a, mem_univ _,
        hbc', hcd', hda', by
        rcases halt with ⟨ha, hb', hc', hd'⟩ | ⟨ha, hb', hc', hd'⟩
        · exact Or.inr ⟨hb', hc', hd', ha⟩
        · exact Or.inl ⟨hb', hc', hd', ha⟩⟩
    · have ha' := coe_finRotate_symm_of_ne_zero ha0
      have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun h ↦ ha0 (Fin.ext h)
      have hab' : g a < g b := Fin.lt_def.mpr (by rw [ha', hb]; omega)
      have hbc' : g b < g c := Fin.lt_def.mpr (by rw [hb, hc]; omega)
      have hcd' : g c < g d := Fin.lt_def.mpr (by rw [hc, hd]; omega)
      exact ⟨g a, mem_univ _, g b, mem_univ _, g c, mem_univ _, g d, mem_univ _,
        hab', hbc', hcd', halt⟩

private lemma isCyclicIntervalIn_map_finRotate_symm_of {n : ℕ} {B : Finset (Fin n)}
    (hB : PaperLib.Finpartition.IsCyclicIntervalIn Finset.univ B) :
    PaperLib.Finpartition.IsCyclicIntervalIn Finset.univ
      (B.map (finRotate n).symm.toEmbedding) := by
  refine ⟨Finset.subset_univ _, ?_⟩
  rintro ⟨a, -, b, -, c, -, d, -, hab, hbc, hcd, halt⟩
  cases n with
  | zero => exact a.elim0
  | succ m =>
    let f := finRotate (m + 1)
    have hm : ∀ x, x ∈ B.map (finRotate (m + 1)).symm.toEmbedding ↔ f x ∈ B := fun x ↦ by
      simp [f, Finset.mem_map_equiv]
    rw [hm, hm, hm, hm] at halt
    have ha := coe_finRotate_of_ne_last (Fin.ne_last_of_lt (hab.trans (hbc.trans hcd)))
    have hb := coe_finRotate_of_ne_last (Fin.ne_last_of_lt (hbc.trans hcd))
    have hc := coe_finRotate_of_ne_last (Fin.ne_last_of_lt hcd)
    rw [Fin.lt_def] at hab hbc hcd
    apply hB.2
    by_cases hd : d = Fin.last m
    · subst hd
      have hfd : f (Fin.last m) = 0 := finRotate_last
      have hda' : f (Fin.last m) < f a := by
        rw [hfd, Fin.lt_def, Fin.val_zero, ha]
        omega
      have hab' : f a < f b := Fin.lt_def.mpr (by rw [ha, hb]; omega)
      have hbc' : f b < f c := Fin.lt_def.mpr (by rw [hb, hc]; omega)
      exact ⟨f (Fin.last m), mem_univ _, f a, mem_univ _, f b, mem_univ _, f c, mem_univ _,
        hda', hab', hbc', by
        rcases halt with ⟨ha', hb', hc', hd'⟩ | ⟨ha', hb', hc', hd'⟩
        · exact Or.inr ⟨hd', ha', hb', hc'⟩
        · exact Or.inl ⟨hd', ha', hb', hc'⟩⟩
    · have hd' := coe_finRotate_of_ne_last hd
      have _hdl : d.val < m := Fin.val_lt_last hd
      have hab' : f a < f b := Fin.lt_def.mpr (by rw [ha, hb]; omega)
      have hbc' : f b < f c := Fin.lt_def.mpr (by rw [hb, hc]; omega)
      have hcd' : f c < f d := Fin.lt_def.mpr (by rw [hc, hd']; omega)
      exact ⟨f a, mem_univ _, f b, mem_univ _, f c, mem_univ _, f d, mem_univ _,
        hab', hbc', hcd', halt⟩

/-- Cyclic rotation `rotate n` preserves `PaperLib.Finpartition.IsCyclicIntervalPartition` on
`Finset.univ : Finset (Fin n)`. -/
theorem isCyclicIntervalPartition_rotate_iff {n : ℕ}
    (π : NoncrossingPartition (Finset.univ : Finset (Fin n))) :
    PaperLib.Finpartition.IsCyclicIntervalPartition (rotate n π).1 ↔
      PaperLib.Finpartition.IsCyclicIntervalPartition π.1 := by
  refine ⟨fun h B hB ↦ ?_, fun h C hC ↦ ?_⟩
  · have hrot : B.map (finRotate n).toEmbedding ∈ (rotate n π).1.parts := by
      rw [parts_rotate]
      exact Finset.mem_image_of_mem _ hB
    have hcyc := isCyclicIntervalIn_map_finRotate_symm_of (h _ hrot)
    have hEq : (B.map (finRotate n).toEmbedding).map (finRotate n).symm.toEmbedding = B := by
      ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ by
        rw [← hy, (finRotate n).symm_apply_apply] at hx
        exact hx ▸ hz,
        fun hx ↦ ⟨finRotate n x, ⟨x, hx, rfl⟩, (finRotate n).symm_apply_apply x⟩⟩
    rwa [hEq] at hcyc
  · rw [parts_rotate] at hC
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
    exact isCyclicIntervalIn_map_finRotate_of (h B hB)

end PaperLib.NoncrossingPartition

namespace PaperLib.Finpartition

open _root_.Finpartition

section CutSignParameterization

private def cutIndexSet {n : ℕ} (ε : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun l ↦ ε l = false

private lemma mem_cutIndexSet {n : ℕ} (ε : Fin n → Bool) {l : Fin n} :
    l ∈ cutIndexSet ε ↔ ε l = false := by
  simp [cutIndexSet]

/-- Canonical representative (block-opening cut index) of `x : Fin n` under a sign vector
`ε : Fin n → Bool`: the largest `l ≤ x` with `ε l = false`, or (if no such `l ≤ x` exists)
the largest `l : Fin n` with `ε l = false` (wrapping cyclically past `0`). When no `l` has
`ε l = false`, returns `⟨0, Fin.pos x⟩`, collapsing all elements into one block. -/
private def cutAnchor {n : ℕ} (ε : Fin n → Bool) (x : Fin n) : Fin n :=
  if hle : ((cutIndexSet ε).filter fun l ↦ l ≤ x).Nonempty then
    ((cutIndexSet ε).filter fun l ↦ l ≤ x).max' hle
  else if hall : (cutIndexSet ε).Nonempty then
    (cutIndexSet ε).max' hall
  else
    ⟨0, Fin.pos x⟩

private lemma cutAnchor_eq_of_no_cuts {n : ℕ} {ε : Fin n → Bool}
    (hno : ¬ ∃ l, ε l = false) (x : Fin n) :
    cutAnchor ε x = ⟨0, Fin.pos x⟩ := by
  have hempty : cutIndexSet ε = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro l hl
    exact hno ⟨l, (mem_cutIndexSet ε).mp hl⟩
  simp [cutAnchor, hempty]

private lemma cutAnchor_eq_max'_le {n : ℕ} {ε : Fin n → Bool} {x : Fin n}
    (hle : ((cutIndexSet ε).filter fun l ↦ l ≤ x).Nonempty) :
    cutAnchor ε x = ((cutIndexSet ε).filter fun l ↦ l ≤ x).max' hle := by
  unfold cutAnchor
  split_ifs
  rfl

private lemma cutAnchor_eq_max'_all {n : ℕ} {ε : Fin n → Bool} {x : Fin n}
    (hle : ¬ ((cutIndexSet ε).filter fun l ↦ l ≤ x).Nonempty)
    (hall : (cutIndexSet ε).Nonempty) :
    cutAnchor ε x = (cutIndexSet ε).max' hall := by
  unfold cutAnchor
  split_ifs
  rfl

private lemma cutAnchor_mem_cutIndexSet {n : ℕ} {ε : Fin n → Bool}
    (hcut : ∃ l, ε l = false) (x : Fin n) :
    cutAnchor ε x ∈ cutIndexSet ε := by
  obtain ⟨l₀, hl₀⟩ := hcut
  have hall : (cutIndexSet ε).Nonempty := ⟨l₀, (mem_cutIndexSet ε).mpr hl₀⟩
  by_cases hle : ((cutIndexSet ε).filter fun l ↦ l ≤ x).Nonempty
  · rw [cutAnchor_eq_max'_le hle]
    exact (Finset.mem_filter.mp (Finset.max'_mem _ hle)).1
  · rw [cutAnchor_eq_max'_all hle hall]
    exact Finset.max'_mem _ hall

private lemma cutAnchor_of_eq_false {n : ℕ} {ε : Fin n → Bool} {l : Fin n}
    (hl : ε l = false) :
    cutAnchor ε l = l := by
  have hmem : l ∈ (cutIndexSet ε).filter fun k ↦ k ≤ l :=
    Finset.mem_filter.mpr ⟨(mem_cutIndexSet ε).mpr hl, le_rfl⟩
  have hle : ((cutIndexSet ε).filter fun k ↦ k ≤ l).Nonempty := ⟨l, hmem⟩
  rw [cutAnchor_eq_max'_le hle]
  exact le_antisymm
    (Finset.mem_filter.mp (Finset.max'_mem _ hle)).2
    (Finset.le_max' _ l hmem)

private lemma cutAnchor_eq_of_le_of_forall_true {n : ℕ} {ε : Fin n → Bool}
    {x y : Fin n} (hxy : x ≤ y) (htrue : ∀ k, x < k → k ≤ y → ε k = true) :
    cutAnchor ε x = cutAnchor ε y := by
  by_cases hcut : ∃ l, ε l = false
  · have hfilt_eq : ((cutIndexSet ε).filter fun l ↦ l ≤ y) =
        ((cutIndexSet ε).filter fun l ↦ l ≤ x) := by
      ext l
      simp only [Finset.mem_filter, mem_cutIndexSet]
      refine ⟨fun ⟨hl, hly⟩ ↦ ⟨hl, ?_⟩, fun ⟨hl, hlx⟩ ↦ ⟨hl, hlx.trans hxy⟩⟩
      by_contra hnl
      have := htrue l (lt_of_not_ge hnl) hly
      rw [hl] at this
      cases this
    simp only [cutAnchor, hfilt_eq]
  · rw [cutAnchor_eq_of_no_cuts hcut x, cutAnchor_eq_of_no_cuts hcut y]

private lemma cutAnchor_eq_of_lt_of_forall_true {n : ℕ} {ε : Fin n → Bool}
    {x y : Fin n}
    (htrue_gt : ∀ k, y < k → ε k = true) (htrue_le : ∀ k, k ≤ x → ε k = true) :
    cutAnchor ε x = cutAnchor ε y := by
  by_cases hcut : ∃ l, ε l = false
  · obtain ⟨l₀, hl₀⟩ := hcut
    have hall : (cutIndexSet ε).Nonempty := ⟨l₀, (mem_cutIndexSet ε).mpr hl₀⟩
    have hlex_empty : ((cutIndexSet ε).filter fun l ↦ l ≤ x) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro l hl
      rcases Finset.mem_filter.mp hl with ⟨hlcut, hlx⟩
      have hlfalse : ε l = false := (mem_cutIndexSet ε).mp hlcut
      have := htrue_le l hlx
      rw [hlfalse] at this
      cases this
    have hax : cutAnchor ε x = (cutIndexSet ε).max' hall := by
      simp [cutAnchor, hlex_empty, hall]
    have hfilt : ((cutIndexSet ε).filter fun l ↦ l ≤ y) = cutIndexSet ε := by
      ext l
      simp only [Finset.mem_filter, mem_cutIndexSet, and_iff_left_iff_imp]
      intro hl
      by_contra hnl
      have := htrue_gt l (lt_of_not_ge hnl)
      rw [hl] at this
      cases this
    have hley : ((cutIndexSet ε).filter fun l ↦ l ≤ y).Nonempty := by
      rw [hfilt]; exact hall
    have hay : cutAnchor ε y = (cutIndexSet ε).max' hall := by
      rw [cutAnchor_eq_max'_le hley]
      congr 1
    exact hax.trans hay.symm
  · rw [cutAnchor_eq_of_no_cuts hcut x, cutAnchor_eq_of_no_cuts hcut y]

private lemma cutAnchor_eq_iff_aux {n : ℕ} {ε : Fin n → Bool}
    {x y : Fin n} (hxy : x ≤ y) :
    cutAnchor ε x = cutAnchor ε y ↔
      (∀ k, x < k → k ≤ y → ε k = true) ∨
        ((∀ k, k ≤ x → ε k = true) ∧ (∀ k, y < k → ε k = true)) := by
  by_cases hcut : ∃ l, ε l = false
  · obtain ⟨l₀, hl₀⟩ := hcut
    have hall : (cutIndexSet ε).Nonempty := ⟨l₀, (mem_cutIndexSet ε).mpr hl₀⟩
    constructor
    · intro heq
      by_cases hlex : ((cutIndexSet ε).filter fun l ↦ l ≤ x).Nonempty
      · left
        intro k hxk hky
        by_contra hk
        have hkfalse : ε k = false := Bool.eq_false_iff.mpr hk
        have hky_mem : k ∈ (cutIndexSet ε).filter fun l ↦ l ≤ y :=
          Finset.mem_filter.mpr ⟨(mem_cutIndexSet ε).mpr hkfalse, hky⟩
        have hley : ((cutIndexSet ε).filter fun l ↦ l ≤ y).Nonempty := ⟨k, hky_mem⟩
        have hk_le_ay : k ≤ cutAnchor ε y := by
          rw [cutAnchor_eq_max'_le hley]
          exact Finset.le_max' _ k hky_mem
        have hax_le_x : cutAnchor ε x ≤ x := by
          rw [cutAnchor_eq_max'_le hlex]
          exact (Finset.mem_filter.mp (Finset.max'_mem _ hlex)).2
        exact (not_le_of_gt hxk) ((hk_le_ay.trans_eq heq.symm).trans hax_le_x)
      · have hle_x : ∀ k, k ≤ x → ε k = true := by
          intro k hkx
          by_contra hk
          exact hlex ⟨k, Finset.mem_filter.mpr
            ⟨(mem_cutIndexSet ε).mpr (Bool.eq_false_iff.mpr hk), hkx⟩⟩
        by_cases hley : ((cutIndexSet ε).filter fun l ↦ l ≤ y).Nonempty
        · right
          have hax : cutAnchor ε x = (cutIndexSet ε).max' hall :=
            cutAnchor_eq_max'_all hlex hall
          have hay_eq : cutAnchor ε y = (cutIndexSet ε).max' hall := heq.symm.trans hax
          have hay_le_y : cutAnchor ε y ≤ y := by
            rw [cutAnchor_eq_max'_le hley]
            exact (Finset.mem_filter.mp (Finset.max'_mem _ hley)).2
          refine ⟨hle_x, fun k hyk ↦ ?_⟩
          by_contra hk
          have hkmem : k ∈ cutIndexSet ε :=
            (mem_cutIndexSet ε).mpr (Bool.eq_false_iff.mpr hk)
          have hle_max : k ≤ (cutIndexSet ε).max' hall := Finset.le_max' _ k hkmem
          exact (not_le_of_gt hyk) ((hle_max.trans_eq hay_eq.symm).trans hay_le_y)
        · left
          intro k _ hky
          by_contra hk
          exact hley ⟨k, Finset.mem_filter.mpr
            ⟨(mem_cutIndexSet ε).mpr (Bool.eq_false_iff.mpr hk), hky⟩⟩
    · rintro (htrue | ⟨htrue_le, htrue_gt⟩)
      · exact cutAnchor_eq_of_le_of_forall_true hxy htrue
      · exact cutAnchor_eq_of_lt_of_forall_true htrue_gt htrue_le
  · constructor
    · intro _
      left
      intro k _ _
      by_contra hk
      exact hcut ⟨k, Bool.eq_false_iff.mpr hk⟩
    · intro _
      rw [cutAnchor_eq_of_no_cuts hcut x, cutAnchor_eq_of_no_cuts hcut y]

private lemma cutAnchor_eq_iff {n : ℕ} (ε : Fin n → Bool) (x y : Fin n) :
    cutAnchor ε x = cutAnchor ε y ↔
      (x ≤ y ∧ ((∀ k, x < k → k ≤ y → ε k = true) ∨
        ((∀ k, k ≤ x → ε k = true) ∧ (∀ k, y < k → ε k = true)))) ∨
      (y < x ∧ ((∀ k, y < k → k ≤ x → ε k = true) ∨
        ((∀ k, k ≤ y → ε k = true) ∧ (∀ k, x < k → ε k = true)))) := by
  by_cases hxy : x ≤ y
  · rw [cutAnchor_eq_iff_aux hxy]
    refine ⟨fun h ↦ Or.inl ⟨hxy, h⟩, ?_⟩
    rintro (⟨-, h⟩ | ⟨hyx, -⟩)
    · exact h
    · exact absurd hxy (not_le_of_gt hyx)
  · have hyx : y < x := lt_of_not_ge hxy
    rw [eq_comm, cutAnchor_eq_iff_aux hyx.le]
    refine ⟨fun h ↦ Or.inr ⟨hyx, h⟩, ?_⟩
    rintro (⟨hxy', -⟩ | ⟨-, h⟩)
    · exact absurd hxy' hxy
    · exact h

/-- The cyclic interval partition $\sigma_\varepsilon \in \mathrm{CI}(n)$ determined by a
cut-sign vector `ε : Fin n → Bool`, where `ε l = false` marks the start of a new cyclic
interval block at position `l` (and `ε l = true` continues the preceding block). When
`#{l | ε l = false} ≤ 1`, every position lies in the single block `Finset.univ`, so
`cyclicIntervalCutPartition ε = ⊤`. -/
def cyclicIntervalCutPartition {n : ℕ} (ε : Fin n → Bool) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  let : DecidableRel (Setoid.ker (cutAnchor ε)).r :=
    fun _ _ ↦ inferInstanceAs (Decidable (_ = _))
  Finpartition.ofSetoid (Setoid.ker (cutAnchor ε))

/-- Two positions `x, y : Fin n` lie in the same block of `cyclicIntervalCutPartition ε` if and
only if either `x ≤ y` and no cut lies in `(x, y]` (or no cut lies outside `(x, y]`), or `y < x`
and no cut lies in `(y, x]` (or no cut lies outside `(y, x]`). -/
theorem mem_part_cyclicIntervalCutPartition_iff {n : ℕ} (ε : Fin n → Bool) (x y : Fin n) :
    y ∈ (cyclicIntervalCutPartition ε).part x ↔
      (x ≤ y ∧ ((∀ k, x < k → k ≤ y → ε k = true) ∨
        ((∀ k, k ≤ x → ε k = true) ∧ (∀ k, y < k → ε k = true)))) ∨
      (y < x ∧ ((∀ k, y < k → k ≤ x → ε k = true) ∨
        ((∀ k, k ≤ y → ε k = true) ∧ (∀ k, x < k → ε k = true)))) := by
  let : DecidableRel (Setoid.ker (cutAnchor ε)).r :=
    fun _ _ ↦ inferInstanceAs (Decidable (_ = _))
  change y ∈ (Finpartition.ofSetoid (Setoid.ker (cutAnchor ε))).part x ↔ _
  rw [Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def, cutAnchor_eq_iff]

private lemma mem_part_cyclicIntervalCutPartition_iff_cutAnchor {n : ℕ} (ε : Fin n → Bool)
    (x y : Fin n) :
    y ∈ (cyclicIntervalCutPartition ε).part x ↔ cutAnchor ε x = cutAnchor ε y := by
  let : DecidableRel (Setoid.ker (cutAnchor ε)).r :=
    fun _ _ ↦ inferInstanceAs (Decidable (_ = _))
  change y ∈ (Finpartition.ofSetoid (Setoid.ker (cutAnchor ε))).part x ↔ _
  rw [Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def]

/-- Every cut-sign partition `cyclicIntervalCutPartition ε` is a cyclic interval partition
$\sigma_\varepsilon \in \mathrm{CI}(n)$. -/
theorem isCyclicIntervalPartition_cyclicIntervalCutPartition {n : ℕ} (ε : Fin n → Bool) :
    IsCyclicIntervalPartition (cyclicIntervalCutPartition ε) := by
  intro B hB
  refine ⟨Finset.subset_univ _, ?_⟩
  rintro ⟨a, -, b, -, c, -, d, -, hab, hbc, hcd, halt⟩
  have hB_eq : ∀ x ∈ B, (cyclicIntervalCutPartition ε).part x = B := fun x hx ↦
    ((cyclicIntervalCutPartition ε).part_eq_of_mem hB hx)
  rcases halt with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
  · have hac : cutAnchor ε a = cutAnchor ε c :=
      (mem_part_cyclicIntervalCutPartition_iff_cutAnchor ε a c).mp ((hB_eq a ha) ▸ hc)
    rcases (cutAnchor_eq_iff_aux (hab.trans hbc).le).mp hac with hac_true | ⟨_, hc_gt⟩
    · exact hb ((hB_eq a ha) ▸
        (mem_part_cyclicIntervalCutPartition_iff_cutAnchor ε a b).mpr
          (cutAnchor_eq_of_le_of_forall_true hab.le fun k hak hkb ↦
            hac_true k hak (hkb.trans hbc.le)))
    · exact hd ((hB_eq c hc) ▸
        (mem_part_cyclicIntervalCutPartition_iff_cutAnchor ε c d).mpr
          (cutAnchor_eq_of_le_of_forall_true hcd.le fun k hck _ ↦
            hc_gt k (lt_of_le_of_lt (le_refl c) hck)))
  · have hbd : cutAnchor ε b = cutAnchor ε d :=
      (mem_part_cyclicIntervalCutPartition_iff_cutAnchor ε b d).mp ((hB_eq b hb) ▸ hd)
    rcases (cutAnchor_eq_iff_aux (hbc.trans hcd).le).mp hbd with hbd_true | ⟨hb_le, hd_gt⟩
    · exact hc ((hB_eq b hb) ▸
        (mem_part_cyclicIntervalCutPartition_iff_cutAnchor ε b c).mpr
          (cutAnchor_eq_of_le_of_forall_true hbc.le fun k hbk hkc ↦
            hbd_true k hbk (hkc.trans hcd.le)))
    · exact ha ((hB_eq d hd) ▸
        (mem_part_cyclicIntervalCutPartition_iff_cutAnchor ε d a).mpr
          (cutAnchor_eq_of_lt_of_forall_true hd_gt
            fun k hka ↦ hb_le k (hka.trans hab.le)).symm)

/-- When `n = 0` or `ε 0 = false` (a cut at the initial position `0`),
`cyclicIntervalCutPartition ε` is an interval partition. -/
theorem isIntervalPartition_cyclicIntervalCutPartition_of_zero {n : ℕ} (ε : Fin n → Bool)
    (h0 : ∀ hn : 0 < n, ε ⟨0, hn⟩ = false) :
    (cyclicIntervalCutPartition ε).IsIntervalPartition := by
  rw [isIntervalPartition_iff]
  intro B hB a _ b _ c _ hab hbc haB hcB
  have hB_eq : (cyclicIntervalCutPartition ε).part a = B :=
    (cyclicIntervalCutPartition ε).part_eq_of_mem hB haB
  rw [← hB_eq, mem_part_cyclicIntervalCutPartition_iff_cutAnchor] at hcB ⊢
  rcases n with _ | m
  · exact a.elim0
  · have hε0 : ε 0 = false := h0 (Nat.succ_pos m)
    have hac_true : ∀ k, a < k → k ≤ c → ε k = true := by
      rcases (cutAnchor_eq_iff_aux (hab.trans hbc)).mp hcB with h | ⟨ha_le, -⟩
      · exact h
      · exfalso
        have := ha_le 0 (Fin.zero_le a)
        rw [hε0] at this
        cases this
    exact cutAnchor_eq_of_le_of_forall_true hab fun k hak hkb ↦ hac_true k hak (hkb.trans hbc)

/-- When `ε` has at least one cut (`∃ l, ε l = false`), the number of blocks of
`cyclicIntervalCutPartition ε` equals the number of cut positions `#{l : Fin n | ε l = false}`. -/
theorem card_parts_cyclicIntervalCutPartition {n : ℕ} {ε : Fin n → Bool}
    (hcut : ∃ l, ε l = false) :
    #(cyclicIntervalCutPartition ε).parts = #{l : Fin n | ε l = false} := by
  symm
  refine Finpartition.card_filter_eq_card_parts (P := cyclicIntervalCutPartition ε)
    (p := fun l ↦ ε l = false) (fun B hB ↦ ?_)
  obtain ⟨x, hxB⟩ := (cyclicIntervalCutPartition ε).nonempty_of_mem_parts hB
  let l := cutAnchor ε x
  have hl_cut : ε l = false := (mem_cutIndexSet ε).mp (cutAnchor_mem_cutIndexSet hcut x)
  have hl_anchor : cutAnchor ε l = l := cutAnchor_of_eq_false hl_cut
  have hpartB : (cyclicIntervalCutPartition ε).part x = B :=
    (cyclicIntervalCutPartition ε).part_eq_of_mem hB hxB
  have hlB : l ∈ B := by
    rw [← hpartB, mem_part_cyclicIntervalCutPartition_iff_cutAnchor]
    exact hl_anchor.symm
  refine ⟨l, ⟨hlB, hl_cut⟩, fun k ⟨hkB, hk_cut⟩ ↦ ?_⟩
  have hk_eq_x : cutAnchor ε x = cutAnchor ε k :=
    (mem_part_cyclicIntervalCutPartition_iff_cutAnchor ε x k).mp (hpartB.symm ▸ hkB)
  rw [← cutAnchor_of_eq_false hk_cut, ← hk_eq_x]

/-- For `n ≠ 0`, `cyclicIntervalCutPartition ε = ⊤` if and only if `ε` has at most one cut
(`#{l : Fin n | ε l = false} ≤ 1`). -/
theorem cyclicIntervalCutPartition_eq_top_iff {n : ℕ} (hn : n ≠ 0) (ε : Fin n → Bool) :
    cyclicIntervalCutPartition ε = ⊤ ↔ #{l : Fin n | ε l = false} ≤ 1 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  have huniv_ne : (Finset.univ : Finset (Fin n)) ≠ ∅ := Finset.univ_nonempty.ne_empty
  rw [← Finpartition.card_parts_eq_one_iff huniv_ne]
  by_cases hcut : ∃ l, ε l = false
  · rw [card_parts_cyclicIntervalCutPartition hcut]
    obtain ⟨l, hl⟩ := hcut
    have hpos : 0 < #{l : Fin n | ε l = false} :=
      Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩
    omega
  · have hzero : #{l : Fin n | ε l = false} = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro l hl
      exact hcut ⟨l, (Finset.mem_filter.mp hl).2⟩
    have heq_top : cyclicIntervalCutPartition ε = ⊤ := by
      refine Finpartition.ext_of_part fun a _ ↦ ?_
      rw [Finpartition.part_top (Finset.mem_univ a)]
      ext b
      simp only [mem_part_cyclicIntervalCutPartition_iff_cutAnchor,
        cutAnchor_eq_of_no_cuts hcut, Finset.mem_univ]
    rw [heq_top, Finpartition.parts_top huniv_ne, Finset.card_singleton, hzero]
    simp

/-- When `ε` has at least two cuts (`1 < #{l : Fin n | ε l = false}`, equivalently
`cyclicIntervalCutPartition ε ≠ ⊤`), refinement
`cyclicIntervalCutPartition η ≤ cyclicIntervalCutPartition ε` holds if and only if every cut of `ε`
is also a cut of `η` (`∀ l, ε l = false → η l = false`). -/
theorem cyclicIntervalCutPartition_le_iff {n : ℕ} {ε : Fin n → Bool}
    (hcut : 1 < #{l : Fin n | ε l = false}) (η : Fin n → Bool) :
    cyclicIntervalCutPartition η ≤ cyclicIntervalCutPartition ε ↔
      ∀ l, ε l = false → η l = false := by
  rw [Finpartition.le_iff_forall_part_subset]
  constructor
  · intro hle l hl
    by_contra hηl
    have hη_true : η l = true := Bool.eq_true_of_not_eq_false hηl
    rcases n with _ | m
    · exact l.elim0
    · obtain ⟨l', hl'mem, hl'ne⟩ := Finset.exists_mem_ne hcut l
      have hl' : ε l' = false := (Finset.mem_filter.mp hl'mem).2
      let prev : Fin (m + 1) := (finRotate (m + 1)).symm l
      have hsame_η : l ∈ (cyclicIntervalCutPartition η).part prev := by
        rw [mem_part_cyclicIntervalCutPartition_iff_cutAnchor]
        by_cases hprev : prev < l
        · refine cutAnchor_eq_of_le_of_forall_true hprev.le fun k hpk hkl ↦ ?_
          have hl0 : l ≠ 0 := by
            rintro rfl
            exact absurd hprev (not_lt_of_ge (Fin.zero_le _))
          have hpc := coe_finRotate_symm_of_ne_zero hl0
          rw [Fin.lt_def] at hpk
          rw [Fin.le_def] at hkl
          have hkl_eq : k = l := Fin.ext (by
            have _hprev_val : prev.val = l.val - 1 := hpc
            omega)
          exact hkl_eq ▸ hη_true
        · have hl0 : l = 0 := by
            by_contra hlne
            have hpc := coe_finRotate_symm_of_ne_zero hlne
            have hlpos : 0 < l.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hlne)
            have _hprev_val : prev.val = l.val - 1 := hpc
            exact hprev (Fin.lt_def.mpr (by omega))
          subst hl0
          have hprev_last : prev = Fin.last m :=
            (finRotate (m + 1)).symm_apply_eq.mpr finRotate_last.symm
          rcases eq_or_lt_of_le (Fin.zero_le prev) with h0p | _
          · exact congrArg (cutAnchor η) h0p.symm
          · refine (cutAnchor_eq_of_lt_of_forall_true
              (fun k hk ↦ by
                exfalso
                rw [hprev_last, Fin.lt_def, Fin.val_last] at hk
                have := k.isLt
                omega)
              (fun k hk ↦ by
                have hk0 : k = 0 := Fin.le_zero_iff.mp hk
                exact hk0 ▸ hη_true)).symm
      have hsame_ε : l ∈ (cyclicIntervalCutPartition ε).part prev := hle prev hsame_η
      rw [mem_part_cyclicIntervalCutPartition_iff_cutAnchor] at hsame_ε
      by_cases hprev : prev < l
      · have hl0 : l ≠ 0 := by
          rintro rfl
          exact absurd hprev (not_lt_of_ge (Fin.zero_le _))
        have hpc := coe_finRotate_symm_of_ne_zero hl0
        rcases (cutAnchor_eq_iff_aux hprev.le).mp hsame_ε with h_mid | ⟨h_le, h_gt⟩
        · have := h_mid l hprev le_rfl
          rw [hl] at this
          cases this
        · have hl'_cases : l' < l ∨ l < l' := lt_or_gt_of_ne hl'ne
          rcases hl'_cases with hl'lt | hltl'
          · have hl'le : l' ≤ prev := by
              rw [Fin.le_def]
              have _hprev_val : prev.val = l.val - 1 := hpc
              rw [Fin.lt_def] at hl'lt
              omega
            have := h_le l' hl'le
            rw [hl'] at this
            cases this
          · have := h_gt l' hltl'
            rw [hl'] at this
            cases this
      · have hl0 : l = 0 := by
          by_contra hlne
          have hpc := coe_finRotate_symm_of_ne_zero hlne
          have hlpos : 0 < l.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hlne)
          have _hprev_val : prev.val = l.val - 1 := hpc
          exact hprev (Fin.lt_def.mpr (by omega))
        subst hl0
        have hprev_last : prev = Fin.last m :=
          (finRotate (m + 1)).symm_apply_eq.mpr finRotate_last.symm
        rcases (cutAnchor_eq_iff_aux (Fin.zero_le prev)).mp hsame_ε.symm with
            h_mid | ⟨h_le, -⟩
        · have hl'_pos : (0 : Fin (m + 1)) < l' := Fin.pos_of_ne_zero hl'ne
          have hl'_le : l' ≤ prev := by rw [hprev_last]; exact Fin.le_last l'
          have := h_mid l' hl'_pos hl'_le
          rw [hl'] at this
          cases this
        · have := h_le 0 le_rfl
          rw [hl] at this
          cases this
  · intro hsub x y hy
    rw [mem_part_cyclicIntervalCutPartition_iff_cutAnchor] at hy ⊢
    rcases le_total x y with hxy | hyx
    · rcases (cutAnchor_eq_iff_aux hxy).mp hy with h_mid | ⟨h_le, h_gt⟩
      · exact cutAnchor_eq_of_le_of_forall_true hxy fun k hxk hky ↦
          Bool.eq_true_of_not_eq_false fun hfk ↦ by
            have := h_mid k hxk hky
            rw [hsub k hfk] at this
            cases this
      · exact cutAnchor_eq_of_lt_of_forall_true
          (fun k hyk ↦ Bool.eq_true_of_not_eq_false fun hfk ↦ by
            have := h_gt k hyk
            rw [hsub k hfk] at this
            cases this)
          (fun k hkx ↦ Bool.eq_true_of_not_eq_false fun hfk ↦ by
            have := h_le k hkx
            rw [hsub k hfk] at this
            cases this)
    · rw [eq_comm] at hy ⊢
      rcases (cutAnchor_eq_iff_aux hyx).mp hy with h_mid | ⟨h_le, h_gt⟩
      · exact cutAnchor_eq_of_le_of_forall_true hyx fun k hyk hkx ↦
          Bool.eq_true_of_not_eq_false fun hfk ↦ by
            have := h_mid k hyk hkx
            rw [hsub k hfk] at this
            cases this
      · exact cutAnchor_eq_of_lt_of_forall_true
          (fun k hxk ↦ Bool.eq_true_of_not_eq_false fun hfk ↦ by
            have := h_gt k hxk
            rw [hsub k hfk] at this
            cases this)
          (fun k hky ↦ Bool.eq_true_of_not_eq_false fun hfk ↦ by
            have := h_le k hky
            rw [hsub k hfk] at this
            cases this)

/-- Sharpness witness for `cyclicIntervalCutPartition_le_iff`: when `ε` has only `1` cut (so
`σ_ε = ⊤`), `σ_η ≤ σ_ε` can hold even when `η` omits that cut. -/
theorem exists_cyclicIntervalCutPartition_le_and_not_cut_le :
    ∃ η ε : Fin 4 → Bool, #{l : Fin 4 | ε l = false} = 1 ∧
      cyclicIntervalCutPartition η ≤ cyclicIntervalCutPartition ε ∧
        ¬ (∀ l, ε l = false → η l = false) := by
  refine ⟨fun _ ↦ true, fun l ↦ decide (l ≠ 0), by decide, ?_, ?_⟩
  · have htop : cyclicIntervalCutPartition (fun l : Fin 4 ↦ decide (l ≠ 0)) = ⊤ :=
      (cyclicIntervalCutPartition_eq_top_iff (by decide) _).mpr (by decide)
    rw [htop]
    exact le_top
  · intro h
    have := h 0 (by decide)
    cases this

/-- If `cyclicIntervalCutPartition η = cyclicIntervalCutPartition ε` and
`cyclicIntervalCutPartition ε ≠ ⊤`, then `η = ε`. -/
theorem eq_of_cyclicIntervalCutPartition_eq {n : ℕ} {η ε : Fin n → Bool}
    (h_ne_top : cyclicIntervalCutPartition ε ≠ ⊤)
    (heq : cyclicIntervalCutPartition η = cyclicIntervalCutPartition ε) :
    η = ε := by
  have hn : n ≠ 0 := by
    rintro rfl
    have h1 : (cyclicIntervalCutPartition ε).parts = ∅ :=
      Finpartition.parts_eq_empty_iff.mpr rfl
    have h2 : (⊤ : Finpartition (Finset.univ : Finset (Fin 0))).parts = ∅ :=
      Finpartition.parts_eq_empty_iff.mpr rfl
    exact h_ne_top (Finpartition.ext (h1.trans h2.symm))
  have hcutε : 1 < #{l : Fin n | ε l = false} := by
    by_contra hle
    exact h_ne_top ((cyclicIntervalCutPartition_eq_top_iff hn ε).mpr (Nat.le_of_not_lt hle))
  have hcutη : 1 < #{l : Fin n | η l = false} := by
    by_contra hle
    exact h_ne_top (heq ▸ (cyclicIntervalCutPartition_eq_top_iff hn η).mpr (Nat.le_of_not_lt hle))
  have hsub1 : ∀ l, ε l = false → η l = false :=
    (cyclicIntervalCutPartition_le_iff hcutε η).mp heq.le
  have hsub2 : ∀ l, η l = false → ε l = false :=
    (cyclicIntervalCutPartition_le_iff hcutη ε).mp heq.symm.le
  funext l
  cases h1 : η l <;> cases h2 : ε l
  · rfl
  · have := hsub2 l h1
    rw [h2] at this
    cases this
  · have := hsub1 l h2
    rw [h1] at this
    cases this
  · rfl

private lemma cut_of_cyclicIntervalIn_of_not_mem_prev {m : ℕ} {B : Finset (Fin (m + 1))}
    (hB : IsCyclicIntervalIn Finset.univ B) {l : Fin (m + 1)} (hl : l ∈ B)
    (hprev : (finRotate (m + 1)).symm l ∉ B) :
    ∀ x ∈ B, x = l ∨
      (l ≤ x ∧ ∀ k, l ≤ k → k ≤ x → k ∈ B) ∨
      (x < l ∧ (∀ k, l ≤ k → k ∈ B) ∧ (∀ k, k ≤ x → k ∈ B)) := by
  intro x hx
  rcases lt_trichotomy x l with hxl | rfl | hlx
  · right; right
    refine ⟨hxl, fun k hlk ↦ ?_, fun k hkx ↦ ?_⟩
    · by_contra hkB
      rcases eq_or_lt_of_le hlk with rfl | hlk_lt
      · exact hkB hl
      · let p := (finRotate (m + 1)).symm l
        by_cases hl0 : l = 0
        · subst hl0
          exact absurd hxl (not_lt_of_ge (Fin.zero_le x))
        · have hpc := coe_finRotate_symm_of_ne_zero hl0
          have hp_lt_l : p < l := Fin.lt_def.mpr (by
            have hlpos : 0 < l.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hl0)
            have _hpv : p.val = l.val - 1 := hpc
            omega)
          by_cases hxp : x < p
          · exact hB.2 ⟨x, mem_univ _, p, mem_univ _, l, mem_univ _, k, mem_univ _,
              hxp, hp_lt_l, hlk_lt, Or.inl ⟨hx, hprev, hl, hkB⟩⟩
          · have hpx : p ≤ x := le_of_not_gt hxp
            have hxl' : x.val < l.val := Fin.lt_def.mp hxl
            have hpx' : p.val ≤ x.val := Fin.le_def.mp hpx
            have _hpv : p.val = l.val - 1 := hpc
            have hxp_eq : x = p := Fin.ext (by omega)
            rw [hxp_eq] at hx
            exact hprev hx
    · by_contra hkB
      rcases eq_or_lt_of_le hkx with rfl | hkx_lt
      · exact hkB hx
      · have hl0 : l ≠ 0 := by
          rintro rfl
          exact absurd hxl (not_lt_of_ge (Fin.zero_le x))
        let p := (finRotate (m + 1)).symm l
        have hpc := coe_finRotate_symm_of_ne_zero hl0
        have hlpos : 0 < l.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hl0)
        have hp_lt_l : p < l := Fin.lt_def.mpr (by
          have _hpv : p.val = l.val - 1 := hpc
          omega)
        by_cases hxp : x < p
        · exact hB.2 ⟨k, mem_univ _, x, mem_univ _, p, mem_univ _, l, mem_univ _,
            hkx_lt, hxp, hp_lt_l, Or.inr ⟨hkB, hx, hprev, hl⟩⟩
        · have hpx : p ≤ x := le_of_not_gt hxp
          have hxl' := Fin.lt_def.mp hxl
          have hpx' := Fin.le_def.mp hpx
          have _hpv : p.val = l.val - 1 := hpc
          have hxp_eq : x = p := Fin.ext (by omega)
          rw [hxp_eq] at hx
          exact hprev hx
  · exact Or.inl rfl
  · right; left
    refine ⟨hlx.le, fun k hlk hkx ↦ ?_⟩
    by_contra hkB
    rcases eq_or_lt_of_le hlk with rfl | hlk_lt
    · exact hkB hl
    · rcases eq_or_lt_of_le hkx with rfl | hkx_lt
      · exact hkB hx
      · by_cases hl0 : l = 0
        · subst hl0
          have hp_last : (finRotate (m + 1)).symm 0 = Fin.last m :=
            (finRotate (m + 1)).symm_apply_eq.mpr finRotate_last.symm
          rcases eq_or_lt_of_le (Fin.le_last x) with hxl_eq | hxp
          · rw [hxl_eq] at hx
            exact hprev (hp_last ▸ hx)
          · exact hB.2 ⟨0, mem_univ _, k, mem_univ _, x, mem_univ _, Fin.last m, mem_univ _,
              hlk_lt, hkx_lt, hxp, Or.inl ⟨hl, hkB, hx, hp_last ▸ hprev⟩⟩
        · let p := (finRotate (m + 1)).symm l
          have hpc := coe_finRotate_symm_of_ne_zero hl0
          have hlpos : 0 < l.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hl0)
          have hp_lt_l : p < l := Fin.lt_def.mpr (by
            have _hpv : p.val = l.val - 1 := hpc
            omega)
          exact hB.2 ⟨p, mem_univ _, l, mem_univ _, k, mem_univ _, x, mem_univ _,
            hp_lt_l, hlk_lt, hkx_lt, Or.inr ⟨hprev, hl, hkB, hx⟩⟩

private lemma exists_mem_not_mem_prev_of_ne_univ {m : ℕ} {B : Finset (Fin (m + 1))}
    (hne : B.Nonempty) (hnu : B ≠ Finset.univ) :
    ∃ l ∈ B, (finRotate (m + 1)).symm l ∉ B := by
  by_contra hnone
  push Not at hnone
  obtain ⟨x₀, hx₀⟩ := hne
  have hstep : ∀ k : ℕ, ((finRotate (m + 1)).symm)^[k] x₀ ∈ B := by
    intro k
    induction k with
    | zero => exact hx₀
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hnone _ ih
  have hval : ∀ k : ℕ, k ≤ m →
      (((finRotate (m + 1)).symm)^[k] x₀).val =
        if k ≤ x₀.val then x₀.val - k else x₀.val + (m + 1) - k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply']
      have hk_prev := ih (Nat.le_of_succ_le hk)
      set cur := ((finRotate (m + 1)).symm)^[k] x₀
      have hx₀_lt : x₀.val < m + 1 := x₀.isLt
      by_cases h0 : cur = 0
      · have hcur0 : cur.val = 0 := by simp [h0]
        have hlast : (finRotate (m + 1)).symm cur = Fin.last m := by
          rw [h0]
          exact (finRotate (m + 1)).symm_apply_eq.mpr finRotate_last.symm
        rw [hlast, Fin.val_last]
        split_ifs at hk_prev with hkx
        · split_ifs <;> omega
        · omega
      · have hne0 := coe_finRotate_symm_of_ne_zero h0
        have hpos : 0 < cur.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne h0)
        rw [hne0]
        split_ifs at hk_prev with hkx <;> split_ifs <;> omega
  have hall : ∀ y : Fin (m + 1), y ∈ B := by
    intro y
    let d : ℕ := if y.val ≤ x₀.val then x₀.val - y.val else x₀.val + (m + 1) - y.val
    have hx₀_lt : x₀.val < m + 1 := x₀.isLt
    have hy_lt : y.val < m + 1 := y.isLt
    have hd_le : d ≤ m := by
      dsimp [d]
      split_ifs <;> omega
    have hvd := hval d hd_le
    have hy_eq : (((finRotate (m + 1)).symm)^[d] x₀).val = y.val := by
      rw [hvd]
      dsimp [d]
      split_ifs with h1 h2 <;> omega
    exact (Fin.ext hy_eq) ▸ hstep d
  exact hnu (Finset.eq_univ_iff_forall.mpr hall)

/-- **Parameterization surjectivity**: every cyclic interval partition `σ ∈ CI(n)` is realized
as `cyclicIntervalCutPartition ε` for some cut-sign vector `ε : Fin n → Bool` (defining
`ε l = false` iff `l` and its cyclic predecessor lie in distinct blocks of `σ`, or `σ = ⊤` and
`ε` has no cuts). -/
theorem exists_eq_cyclicIntervalCutPartition {n : ℕ}
    {σ : Finpartition (Finset.univ : Finset (Fin n))}
    (hσ : IsCyclicIntervalPartition σ) :
    ∃ ε : Fin n → Bool, σ = cyclicIntervalCutPartition ε := by
  rcases n with _ | m
  · refine ⟨fun i ↦ i.elim0, ?_⟩
    have h1 : σ.parts = ∅ := Finpartition.parts_eq_empty_iff.mpr rfl
    have h2 : (cyclicIntervalCutPartition (fun i : Fin 0 ↦ i.elim0)).parts = ∅ :=
      Finpartition.parts_eq_empty_iff.mpr rfl
    exact Finpartition.ext (h1.trans h2.symm)
  · by_cases htop : σ = ⊤
    · refine ⟨fun _ ↦ true, ?_⟩
      rw [htop]
      symm
      rw [cyclicIntervalCutPartition_eq_top_iff (Nat.succ_ne_zero m)]
      simp
    · let prev : Fin (m + 1) → Fin (m + 1) := (finRotate (m + 1)).symm
      let ε : Fin (m + 1) → Bool := fun l ↦ decide (prev l ∈ σ.part l)
      refine ⟨ε, Finpartition.ext_of_part fun x _ ↦ ?_⟩
      have hε_false : ∀ l, ε l = false ↔ prev l ∉ σ.part l := fun l ↦ by
        simp [ε]
      have hblock_has_cut : ∀ B ∈ σ.parts, ∃ l ∈ B, prev l ∉ B := by
        intro B hB
        refine exists_mem_not_mem_prev_of_ne_univ (σ.nonempty_of_mem_parts hB) fun heq ↦ ?_
        exact htop (Finpartition.eq_top_of_mem_parts (heq ▸ hB))
      have hcut_unique_in_block : ∀ {B : Finset (Fin (m + 1))}, B ∈ σ.parts →
          ∀ {l₁ l₂ : Fin (m + 1)}, l₁ ∈ B → prev l₁ ∉ B → l₂ ∈ B → prev l₂ ∉ B → l₁ = l₂ := by
        intro B hB l₁ l₂ hl₁ hp₁ hl₂ hp₂
        by_contra hne
        rcases cut_of_cyclicIntervalIn_of_not_mem_prev (hσ B hB) hl₁ hp₁ l₂ hl₂ with
          rfl | ⟨hl₁₂, hconn₁⟩ | ⟨hl₂₁, hconn₂_ge, hconn₂_le⟩
        · exact hne rfl
        · have hl₁₂' : l₁ < l₂ := lt_of_le_of_ne hl₁₂ hne
          have hl₂0 : l₂ ≠ 0 := by
            rintro rfl
            exact absurd hl₁₂' (not_lt_of_ge (Fin.zero_le _))
          have hpc := coe_finRotate_symm_of_ne_zero hl₂0
          have hl₂pos : 0 < l₂.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hl₂0)
          have hpv : (prev l₂).val = l₂.val - 1 := hpc
          have hl₁_le_p : l₁ ≤ prev l₂ := Fin.le_def.mpr (by
            have := Fin.lt_def.mp hl₁₂'; omega)
          have hp_le_l₂ : prev l₂ ≤ l₂ := Fin.le_def.mpr (by omega)
          exact hp₂ (hconn₁ (prev l₂) hl₁_le_p hp_le_l₂)
        · by_cases hl₂0 : l₂ = 0
          · subst hl₂0
            have hp0 : prev 0 = Fin.last m :=
              (finRotate (m + 1)).symm_apply_eq.mpr finRotate_last.symm
            exact hp₂ (hp0 ▸ hconn₂_ge (Fin.last m) (Fin.le_last l₁))
          · have hpc := coe_finRotate_symm_of_ne_zero hl₂0
            have hl₂pos : 0 < l₂.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hl₂0)
            have hpv : (prev l₂).val = l₂.val - 1 := hpc
            have hp_lt_l₂ : prev l₂ < l₂ := Fin.lt_def.mpr (by omega)
            exact hp₂ (hconn₂_le (prev l₂) hp_lt_l₂.le)
      have hcut_mem_part : ∀ z : Fin (m + 1),
          (∃ l, ε l = false) → cutAnchor ε z ∈ σ.part z := by
        intro z hcut
        let az := cutAnchor ε z
        have haz_cut : ε az = false := (mem_cutIndexSet ε).mp (cutAnchor_mem_cutIndexSet hcut z)
        have hstep : ∀ k : Fin (m + 1), ε k = true → prev k ∈ σ.part k := fun k hk ↦
          decide_eq_true_eq.mp hk
        have hstep_same : ∀ k : Fin (m + 1), ε k = true → σ.part (prev k) = σ.part k :=
          fun k hk ↦ σ.part_eq_of_mem (σ.part_mem.mpr (mem_univ k)) (hstep k hk)
        have hwalk_le : ∀ {a b : Fin (m + 1)}, a ≤ b →
            (∀ k, a < k → k ≤ b → ε k = true) → σ.part a = σ.part b := by
          intro a b hab htrue
          suffices ∀ d : ℕ, ∀ a' b' : Fin (m + 1), b'.val - a'.val = d → a' ≤ b' →
              (∀ k, a' < k → k ≤ b' → ε k = true) → σ.part a' = σ.part b' from
            this (b.val - a.val) a b rfl hab htrue
          intro d
          induction d with
          | zero =>
            intro a' b' hd ha'b' _
            have : a' = b' := Fin.ext (by
              have := Fin.le_def.mp ha'b'
              omega)
            rw [this]
          | succ d ih =>
            intro a' b' hd ha'b' ht'
            have ha'b'_le : a'.val ≤ b'.val := Fin.le_def.mp ha'b'
            have hb0 : b' ≠ 0 := by
              rintro rfl
              have h0 : (0 : Fin (m + 1)).val = 0 := rfl
              omega
            have hpb := coe_finRotate_symm_of_ne_zero hb0
            have hbpos : 0 < b'.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hb0)
            have hpbv : (prev b').val = b'.val - 1 := hpb
            have ha_le_pb : a' ≤ prev b' := Fin.le_def.mpr (by omega)
            have hpb_lt_b : prev b' < b' := Fin.lt_def.mpr (by omega)
            have ha_lt_b : a' < b' := lt_of_le_of_lt ha_le_pb hpb_lt_b
            have hpb_diff : (prev b').val - a'.val = d := by omega
            have h1 := ih a' (prev b') hpb_diff ha_le_pb fun k hak hkb ↦
              ht' k hak (hkb.trans hpb_lt_b.le)
            have h2 := hstep_same b' (ht' b' ha_lt_b le_rfl)
            exact h1.trans h2
        have hwalk_wrap : ∀ {a b : Fin (m + 1)}, b < a →
            (∀ k, k ≤ b → ε k = true) → (∀ k, a < k → ε k = true) → σ.part a = σ.part b := by
          intro a b _ hle_b hgt_a
          have h1 : σ.part a = σ.part (Fin.last m) :=
            hwalk_le (Fin.le_last a) fun k hak _ ↦ hgt_a k hak
          have h2 : σ.part (Fin.last m) = σ.part 0 := by
            have hp0 : prev 0 = Fin.last m :=
              (finRotate (m + 1)).symm_apply_eq.mpr finRotate_last.symm
            rw [← hp0]
            exact hstep_same 0 (hle_b 0 (Fin.zero_le _))
          have h3 : σ.part 0 = σ.part b :=
            hwalk_le (Fin.zero_le b) fun k _ hkb ↦ hle_b k hkb
          exact h1.trans (h2.trans h3)
        rcases le_total az z with haz_le | hz_lt
        · have hmid : ∀ k, az < k → k ≤ z → ε k = true := by
            have heq : cutAnchor ε az = cutAnchor ε z := cutAnchor_of_eq_false haz_cut
            rcases (cutAnchor_eq_iff_aux haz_le).mp heq with h | ⟨hle, -⟩
            · exact h
            · exfalso
              have := hle az le_rfl
              rw [haz_cut] at this
              cases this
          have hpart := hwalk_le haz_le hmid
          rw [← hpart]
          exact σ.mem_part_self.mpr (mem_univ az)
        · have heq : cutAnchor ε z = cutAnchor ε az := (cutAnchor_of_eq_false haz_cut).symm
          rcases (cutAnchor_eq_iff_aux hz_lt).mp heq with hmid | ⟨hle_z, hgt_az⟩
          · have hpart := hwalk_le hz_lt hmid
            rw [hpart]
            exact σ.mem_part_self.mpr (mem_univ az)
          · have hz_lt' : z < az := lt_of_le_of_ne hz_lt fun h ↦ by
              rw [← h] at haz_cut
              have := hle_z z le_rfl
              rw [haz_cut] at this
              cases this
            have hpart := hwalk_wrap hz_lt' hle_z hgt_az
            rw [← hpart]
            exact σ.mem_part_self.mpr (mem_univ az)
      have hall_anchor_eq : ∀ w : Fin (m + 1),
          ∀ l ∈ σ.part w, prev l ∉ σ.part w → cutAnchor ε w = l := by
        intro w l hl hlp
        obtain ⟨lw, hlw_mem, hlw_prev⟩ := hblock_has_cut (σ.part w) (σ.part_mem.mpr (mem_univ w))
        have hcut : ∃ l, ε l = false := ⟨lw, (hε_false lw).mpr (by
          rwa [σ.part_eq_of_mem (σ.part_mem.mpr (mem_univ w)) hlw_mem])⟩
        have haz_mem : cutAnchor ε w ∈ σ.part w := hcut_mem_part w hcut
        have haz_cut : ε (cutAnchor ε w) = false :=
          (mem_cutIndexSet ε).mp (cutAnchor_mem_cutIndexSet hcut w)
        have haz_prev : prev (cutAnchor ε w) ∉ σ.part w := by
          have := (hε_false (cutAnchor ε w)).mp haz_cut
          rwa [← σ.part_eq_of_mem (σ.part_mem.mpr (mem_univ w)) haz_mem]
        exact hcut_unique_in_block (σ.part_mem.mpr (mem_univ w)) haz_mem haz_prev hl hlp
      obtain ⟨lx, hlx_mem, hlx_prev⟩ := hblock_has_cut (σ.part x) (σ.part_mem.mpr (mem_univ x))
      have hε_lx : ε lx = false := (hε_false lx).mpr (by
        rwa [σ.part_eq_of_mem (σ.part_mem.mpr (mem_univ x)) hlx_mem])
      ext y
      rw [mem_part_cyclicIntervalCutPartition_iff_cutAnchor]
      constructor
      · intro hy
        have hpart_eq : σ.part x = σ.part y :=
          (σ.part_eq_of_mem (σ.part_mem.mpr (mem_univ x)) hy).symm
        rw [hall_anchor_eq x lx hlx_mem hlx_prev,
          hall_anchor_eq y lx (hpart_eq ▸ hlx_mem) (hpart_eq ▸ hlx_prev)]
      · intro heq
        have hay_mem : cutAnchor ε y ∈ σ.part y := hcut_mem_part y ⟨lx, hε_lx⟩
        have hax_eq : cutAnchor ε x = lx := hall_anchor_eq x lx hlx_mem hlx_prev
        rw [← heq, hax_eq] at hay_mem
        have hpart_eq : σ.part x = σ.part y :=
          σ.eq_of_mem_parts (σ.part_mem.mpr (mem_univ x)) (σ.part_mem.mpr (mem_univ y))
            hlx_mem hay_mem
        rw [hpart_eq]
        exact σ.mem_part_self.mpr (mem_univ y)

/-- For `n ≥ 1`, the number of cut-sign vectors `ε : Fin n → Bool` realizing the indiscrete top
partition `⊤` equals `n + 1` (the `1` all-`true` vector with `0` cuts and the `n` vectors with
exactly `1` cut). -/
theorem card_filter_cyclicIntervalCutPartition_eq_top {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun ε : Fin n → Bool ↦ cyclicIntervalCutPartition ε = ⊤).card =
      n + 1 := by
  have hne : n ≠ 0 := by omega
  have hiff : ∀ ε : Fin n → Bool,
      cyclicIntervalCutPartition ε = ⊤ ↔
        ε = (fun _ ↦ true) ∨ ∃ l : Fin n, ε = fun k ↦ decide (k ≠ l) := by
    intro ε
    rw [cyclicIntervalCutPartition_eq_top_iff hne]
    constructor
    · intro hle
      by_cases h0 : #{l : Fin n | ε l = false} = 0
      · left
        funext k
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at h0
        have hk := h0 k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Bool.eq_true_of_not_eq_false hk
      · have h1 : #{l : Fin n | ε l = false} = 1 := by omega
        obtain ⟨l, hl⟩ := Finset.card_eq_one.mp h1
        right
        refine ⟨l, funext fun k ↦ ?_⟩
        by_cases hkl : k = l
        · subst hkl
          have hkmem : k ∈ Finset.univ.filter fun l ↦ ε l = false := by
            rw [hl]; exact Finset.mem_singleton_self k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkmem
          simp [hkmem]
        · have hknot : k ∉ Finset.univ.filter fun l ↦ ε l = false := by
            rw [hl, Finset.mem_singleton]; exact hkl
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hknot
          simp [Bool.eq_true_of_not_eq_false hknot, hkl]
    · rintro (rfl | ⟨l, rfl⟩)
      · simp
      · have hsub : (Finset.univ.filter fun k : Fin n ↦ decide (k ≠ l) = false) = {l} := by
          ext k
          simp
        rw [hsub, Finset.card_singleton]
  have hset : (Finset.univ.filter fun ε : Fin n → Bool ↦ cyclicIntervalCutPartition ε = ⊤) =
      insert (fun _ ↦ true)
        ((Finset.univ : Finset (Fin n)).image fun l k ↦ decide (k ≠ l)) := by
    ext ε
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image, hiff]
    constructor
    · rintro (rfl | ⟨l, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨l, rfl⟩
    · rintro (rfl | ⟨l, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨l, rfl⟩
  rw [hset, Finset.card_insert_of_notMem, Finset.card_image_of_injective,
    Finset.card_univ, Fintype.card_fin, add_comm]
  · intro l₁ l₂ h
    have h1 := congr_fun h l₁
    simp only [ne_eq, not_true_eq_false, decide_false] at h1
    by_contra hne'
    have : decide (l₁ ≠ l₂) = true := decide_eq_true hne'
    rw [← h1] at this
    cases this
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro l h
    have h1 := congr_fun h l
    simp at h1

end CutSignParameterization

end PaperLib.Finpartition
