module

public import PaperLib.Combinatorics.Matroid.Representable

import Mathlib.RingTheory.Noetherian.Basic

/-!
# Binary Dependence, $OX$/$EX$-Circuits, and $es$-Splitting of Matroids

This module develops finitary `ZMod 2`-linear dependence, minimal zero-sum circuit
characterizations, disjoint circuit decompositions, symmetric-difference dependence, and span
closure in `Matroid.vectorMatroid (ZMod 2) v E` over arbitrary ground types `α` (without
`[Finite α]` hypotheses), introduces $OX$-circuits, $EX$-circuits, and
`PaperLib.Matroid.HasOXCircuit`, and formalizes the $es$-splitting operation
`PaperLib.Matroid.esSplit` via both `PaperLib.Matroid.esSplitVec` and the augmented
`ZMod 2`-matrix `PaperLib.Matroid.esSplitMatrix`.

## Main definitions

- `PaperLib.Matroid.IsOXCircuit`, `PaperLib.Matroid.IsEXCircuit`: circuits of a matroid whose
  intersection with a subset `X` has odd or finite even cardinality, respectively.
- `PaperLib.Matroid.oxCircuits`, `PaperLib.Matroid.exCircuits`: the collections of $OX$- and
  $EX$-circuits of a matroid with respect to `X`.
- `PaperLib.Matroid.HasOXCircuit`: predicate asserting that a subset contains an $OX$-circuit.
- `PaperLib.Matroid.esSplitMatrix`, `PaperLib.Matroid.esSplitVec`,
  `PaperLib.Matroid.esSplitVectorMatroid`, `PaperLib.Matroid.esSplit`: the augmented
  `ZMod 2`-matrix, vector map, vector matroid realization, and canonical $es$-splitting matroid.

## Main results

- `PaperLib.Matroid.linearIndepOn_zmod2_iff_forall_finset_sum_ne_zero`,
  `PaperLib.Matroid.vectorMatroid_zmod2_dep_iff`,
  `PaperLib.Matroid.vectorMatroid_zmod2_isCircuit_coe_iff`,
  `PaperLib.Matroid.vectorMatroid_zmod2_isCircuit_iff`: `ZMod 2` independence, dependence, and
  circuit characterizations.
- `PaperLib.Matroid.exists_finset_circuits_pairwiseDisjoint_biUnion_eq_of_sum_eq_zero`,
  `PaperLib.Matroid.sum_eq_zero_of_pairwiseDisjoint_biUnion_eq`,
  `PaperLib.Matroid.vectorMatroid_zmod2_sum_eq_zero_iff_exists_disjoint_circuits`,
  `PaperLib.Matroid.vectorMatroid_zmod2_sum_eq_zero_iff_of_eq`: disjoint circuit decomposition and
  representation-invariant zero-sum criterion.
- `PaperLib.Matroid.IsBinary.dep_symmDiff_of_isCircuit`,
  `PaperLib.Matroid.mem_vectorMatroid_closure_zmod2_iff`: symmetric difference of binary circuits
  and `ZMod 2` closure characterization.
- `PaperLib.Matroid.vectorMatroid_zmod2_hasOXCircuit_iff`: binary containment characterization for
  $OX$-circuits.
- `PaperLib.Matroid.esSplitVectorMatroid_congr`,
  `PaperLib.Matroid.esSplit_eq_esSplitVectorMatroid_matrix`,
  `PaperLib.Matroid.IsRkFinite.esSplit_union_a_gamma`,
  `PaperLib.Matroid.IsBinary.rankFinite_esSplit`: representation independence, matrix equivalence,
  and finite-rank permanence of $es$-splitting.

## References

- J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011,
  DOI `10.1093/acprof:oso/9780198566946.001.0001`.
- T. T. Raghunathan, M. M. Shikare, and B. N. Waphare, "Splitting in a binary matroid",
  *Discrete Mathematics* 184 (1998), 267–271, DOI `10.1016/s0012-365x(97)00202-1`.
- H. Azanchiler, "Extension of line-splitting operation on binary matroids",
  *Lobachevskii Journal of Mathematics* 24 (2006), 3–12.
- W. T. Tutte, "Connectivity in Matroids", *Canadian Journal of Mathematics* 18 (1966),
  1301–1324, DOI `10.4153/cjm-1966-129-2`.
-/

public section

open Set Function Submodule

namespace PaperLib.Matroid

open _root_.Matroid

/-! ### 1. `ZMod 2` Dependence, Circuits, Disjoint Decomposition, and Closure -/

section ZModTwoCircuits

variable {α V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

private lemma zmod2_eq_one_of_ne_zero {c : ZMod 2} (hc : c ≠ 0) : c = 1 := by
  fin_cases c
  · exact (hc rfl).elim
  · rfl

private lemma add_self_eq_zero_zmod2 (x : V) : x + x = 0 := by
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by rw [one_smul]
    _ = ((1 : ZMod 2) + 1) • x := (add_smul (1 : ZMod 2) 1 x).symm
    _ = (0 : ZMod 2) • x := by rw [show (1 : ZMod 2) + 1 = 0 from by decide]
    _ = 0 := zero_smul _ _

private lemma sum_symmDiff_zmod2 [DecidableEq α] (f : α → V) (s t : Finset α) :
    ∑ x ∈ symmDiff s t, f x = ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have hst : Disjoint (s \ t) (t \ s) := disjoint_sdiff_self_right.mono_left Finset.sdiff_subset
  rw [symmDiff_def, Finset.sum_union hst]
  have hs : ∑ x ∈ s, f x = ∑ x ∈ s \ t, f x + ∑ x ∈ s ∩ t, f x := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter s t), Finset.sdiff_union_inter]
  have ht : ∑ x ∈ t, f x = ∑ x ∈ t \ s, f x + ∑ x ∈ s ∩ t, f x := by
    rw [← Finset.sum_union (by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter t s),
      Finset.inter_comm, Finset.sdiff_union_inter]
  have hzero : ∑ x ∈ s ∩ t, f x + ∑ x ∈ s ∩ t, f x = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun x _ ↦ add_self_eq_zero_zmod2 (f x)
  rw [hs, ht]
  calc ∑ x ∈ s \ t, f x + ∑ x ∈ t \ s, f x
      = (∑ x ∈ s \ t, f x + ∑ x ∈ t \ s, f x) +
          (∑ x ∈ s ∩ t, f x + ∑ x ∈ s ∩ t, f x) := by rw [hzero, add_zero]
    _ = (∑ x ∈ s \ t, f x + ∑ x ∈ s ∩ t, f x) +
          (∑ x ∈ t \ s, f x + ∑ x ∈ s ∩ t, f x) := by abel

private lemma sum_symmDiff_singleton_zmod2 [DecidableEq α] (f : α → V) (s : Finset α)
    (e : α) : ∑ x ∈ symmDiff s {e}, f x = f e + ∑ x ∈ s, f x := by
  rw [sum_symmDiff_zmod2, Finset.sum_singleton, add_comm]

/-- A subset `I : Set α` is `ZMod 2`-linearly independent under `v : α → V` if and only if no
nonempty finite subset `S ⊆ I` has zero sum. -/
theorem linearIndepOn_zmod2_iff_forall_finset_sum_ne_zero {v : α → V} {I : Set α} :
    LinearIndepOn (ZMod 2) v I ↔
      ∀ S : Finset α, (↑S : Set α) ⊆ I → S.Nonempty → ∑ x ∈ S, v x ≠ 0 := by
  constructor
  · intro hli S hSI ⟨x₀, hx₀S⟩ hsum
    let emb : S ↪ I :=
      ⟨fun x ↦ ⟨x.1, hSI x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    let s : Finset I := S.attach.map emb
    have h0 : ∑ x ∈ s, (1 : ZMod 2) • v x = 0 := by
      simp only [s, Finset.sum_map, one_smul]
      exact (Finset.sum_attach S v).trans hsum
    have hx₀s : ⟨x₀, hSI hx₀S⟩ ∈ s :=
      Finset.mem_map.mpr ⟨⟨x₀, hx₀S⟩, Finset.mem_attach _ _, rfl⟩
    exact one_ne_zero
      (linearIndependent_iff'.mp hli s (fun _ ↦ 1) h0 ⟨x₀, hSI hx₀S⟩ hx₀s)
  · intro hforall
    classical
    rw [LinearIndepOn, linearIndependent_iff']
    intro s g hsum x₀ hx₀s
    by_contra hx₀_ne
    let s' : Finset I := s.filter fun x ↦ g x ≠ 0
    have hx₀s' : x₀ ∈ s' := Finset.mem_filter.mpr ⟨hx₀s, hx₀_ne⟩
    have hsum_s' : ∑ x ∈ s', v x = 0 := by
      rw [← hsum, ← Finset.sum_filter_add_sum_filter_not s (fun x ↦ g x ≠ 0)]
      have h0 : ∑ x ∈ s.filter (fun x ↦ ¬ g x ≠ 0), g x • v x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by rw [not_not.mp (Finset.mem_filter.mp hx).2, zero_smul]
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun x hx ↦ by
        rw [zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hx).2, one_smul]
    let S : Finset α := s'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hSI : (↑S : Set α) ⊆ I := by
      rintro x hx; obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx); exact y.2
    exact hforall S hSI ⟨x₀.1, Finset.mem_map.mpr ⟨x₀, hx₀s', rfl⟩⟩
      (by simpa [S, Finset.sum_map] using hsum_s')

/-- A set `D` is dependent in `vectorMatroid (ZMod 2) v E` if and only if `D ⊆ E` and `D`
contains a nonempty finite subset with zero sum under `v`. -/
theorem vectorMatroid_zmod2_dep_iff {v : α → V} {E D : Set α} :
    (vectorMatroid (ZMod 2) v E).Dep D ↔
      D ⊆ E ∧ ∃ S : Finset α, S.Nonempty ∧ (↑S : Set α) ⊆ D ∧ ∑ x ∈ S, v x = 0 := by
  rw [dep_iff, vectorMatroid_ground, vectorMatroid_indep_iff_linearIndepOn, and_comm,
    and_congr_right_iff]
  intro hDE
  rw [and_iff_right hDE, linearIndepOn_zmod2_iff_forall_finset_sum_ne_zero]
  push Not
  exact ⟨fun ⟨S, hSD, hSne, h0⟩ ↦ ⟨S, hSne, hSD, h0⟩,
    fun ⟨S, hSne, hSD, h0⟩ ↦ ⟨S, hSD, hSne, h0⟩⟩

/-- A finite set `S : Finset α` is a circuit of `vectorMatroid (ZMod 2) v E` if and only if
`(↑S : Set α) ⊆ E`, `S` is nonempty, `∑ x ∈ S, v x = 0`, and no nonempty proper subset of `S`
has zero sum. -/
theorem vectorMatroid_zmod2_isCircuit_coe_iff {v : α → V} {E : Set α} {S : Finset α} :
    (vectorMatroid (ZMod 2) v E).IsCircuit (↑S : Set α) ↔
      (↑S : Set α) ⊆ E ∧ S.Nonempty ∧ ∑ x ∈ S, v x = 0 ∧
        ∀ T : Finset α, T ⊂ S → T.Nonempty → ∑ x ∈ T, v x ≠ 0 := by
  rw [isCircuit_iff_forall_ssubset, vectorMatroid_zmod2_dep_iff]
  constructor
  · rintro ⟨⟨hSE, T, hTne, hTS, hTsum⟩, hmin⟩
    have hTS_eq : T = S := by
      by_contra hne
      have hTind := hmin (Finset.coe_ssubset.mpr (ssubset_iff_subset_ne.mpr ⟨hTS, hne⟩))
      rw [vectorMatroid_indep_iff_linearIndepOn,
        linearIndepOn_zmod2_iff_forall_finset_sum_ne_zero] at hTind
      exact hTind.2 T Subset.rfl hTne hTsum
    subst hTS_eq
    refine ⟨hSE, hTne, hTsum, fun U hUS hUne hUsum ↦ ?_⟩
    have hUind := hmin (Finset.coe_ssubset.mpr hUS)
    rw [vectorMatroid_indep_iff_linearIndepOn,
      linearIndepOn_zmod2_iff_forall_finset_sum_ne_zero] at hUind
    exact hUind.2 U Subset.rfl hUne hUsum
  · rintro ⟨hSE, hSne, hSsum, hmin⟩
    refine ⟨⟨hSE, S, hSne, Subset.rfl, hSsum⟩, fun I hIS ↦ ?_⟩
    rw [vectorMatroid_indep_iff_linearIndepOn, linearIndepOn_zmod2_iff_forall_finset_sum_ne_zero]
    exact ⟨hIS.subset.trans hSE,
      fun T hTI hTne ↦ hmin T (Finset.coe_ssubset.mp (lt_of_le_of_lt hTI hIS)) hTne⟩

/-- A set `C : Set α` is a circuit of `vectorMatroid (ZMod 2) v E` if and only if `C ⊆ E` and `C`
is the coercion of a nonempty `Finset α` with zero sum and no nonempty proper zero-sum subset. -/
theorem vectorMatroid_zmod2_isCircuit_iff {v : α → V} {E C : Set α} :
    (vectorMatroid (ZMod 2) v E).IsCircuit C ↔
      C ⊆ E ∧ ∃ S : Finset α, (↑S : Set α) = C ∧ S.Nonempty ∧ ∑ x ∈ S, v x = 0 ∧
        ∀ T : Finset α, T ⊂ S → T.Nonempty → ∑ x ∈ T, v x ≠ 0 := by
  constructor
  · intro hC
    have hCfin : C.Finite := hC.finite
    refine ⟨hC.subset_ground, hCfin.toFinset, hCfin.coe_toFinset, ?_⟩
    have hC' : (vectorMatroid (ZMod 2) v E).IsCircuit (↑hCfin.toFinset : Set α) := by
      rwa [hCfin.coe_toFinset]
    exact (vectorMatroid_zmod2_isCircuit_coe_iff.mp hC').2
  · rintro ⟨hCE, S, rfl, hSne, hSsum, hmin⟩
    exact vectorMatroid_zmod2_isCircuit_coe_iff.mpr ⟨hCE, hSne, hSsum, hmin⟩

/-- Every finite subset `S ⊆ E` with `∑ x ∈ S, v x = 0` partitions into a finite collection of
pairwise disjoint circuits of `vectorMatroid (ZMod 2) v E` (without assuming `[Finite α]`). -/
theorem exists_finset_circuits_pairwiseDisjoint_biUnion_eq_of_sum_eq_zero [DecidableEq α]
    {v : α → V} {E : Set α} {S : Finset α}
    (hSE : (↑S : Set α) ⊆ E) (hsum : ∑ x ∈ S, v x = 0) :
    ∃ 𝒞 : Finset (Finset α),
      (∀ C ∈ 𝒞, (vectorMatroid (ZMod 2) v E).IsCircuit (↑C : Set α)) ∧
        (↑𝒞 : Set (Finset α)).PairwiseDisjoint id ∧ 𝒞.biUnion id = S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨∅, fun _ hC ↦ (Finset.notMem_empty _ hC).elim, by simp, rfl⟩
    · have hdep : (vectorMatroid (ZMod 2) v E).Dep (↑S : Set α) :=
        vectorMatroid_zmod2_dep_iff.mpr ⟨hSE, S, hSne, Subset.rfl, hsum⟩
      obtain ⟨C₀, hC₀S, hC₀⟩ := hdep.exists_isCircuit_subset
      have hC₀fin : C₀.Finite := S.finite_toSet.subset hC₀S
      let C : Finset α := hC₀fin.toFinset
      have hC_coe : (↑C : Set α) = C₀ := hC₀fin.coe_toFinset
      have hC_circ : (vectorMatroid (ZMod 2) v E).IsCircuit (↑C : Set α) := hC_coe ▸ hC₀
      have hCS : C ⊆ S := Finset.coe_subset.mp (hC_coe ▸ hC₀S)
      have hCne : C.Nonempty := Finset.coe_nonempty.mp (hC_coe ▸ hC₀.nonempty)
      have hCsum : ∑ x ∈ C, v x = 0 := (vectorMatroid_zmod2_isCircuit_coe_iff.mp hC_circ).2.2.1
      let S' : Finset α := S \ C
      have hS'card : S'.card < n := hn ▸ Finset.card_lt_card (Finset.sdiff_ssubset hCS hCne)
      have hS'E : (↑S' : Set α) ⊆ E :=
        Subset.trans (Finset.coe_subset.mpr Finset.sdiff_subset) hSE
      have hS'sum : ∑ x ∈ S', v x = 0 := by
        have hsplit := Finset.sum_sdiff hCS (f := v)
        rwa [show S \ C = S' from rfl, hCsum, add_zero, hsum] at hsplit
      obtain ⟨𝒞', h𝒞'circ, h𝒞'disj, h𝒞'union⟩ := ih S'.card hS'card hS'E hS'sum rfl
      have hdisjC : ∀ D ∈ 𝒞', Disjoint C D := fun D hD ↦
        Finset.disjoint_sdiff.mono_right (h𝒞'union ▸ Finset.subset_biUnion_of_mem id hD)
      refine ⟨insert C 𝒞', fun D hD ↦ ?_, ?_, ?_⟩
      · exact (Finset.mem_insert.mp hD).elim (fun h ↦ h ▸ hC_circ) (h𝒞'circ D)
      · rw [Finset.coe_insert]
        exact h𝒞'disj.insert fun D hD _ ↦ hdisjC D (Finset.mem_coe.mp hD)
      · rw [Finset.biUnion_insert, id_eq, h𝒞'union, Finset.union_sdiff_of_subset hCS]

/-- The sum of `v` over a pairwise disjoint union of circuits of `vectorMatroid (ZMod 2) v E`
is zero. -/
theorem sum_eq_zero_of_pairwiseDisjoint_biUnion_eq [DecidableEq α] {v : α → V} {E : Set α}
    {𝒞 : Finset (Finset α)} {S : Finset α}
    (h𝒞 : ∀ C ∈ 𝒞, (vectorMatroid (ZMod 2) v E).IsCircuit (↑C : Set α))
    (hdisj : (↑𝒞 : Set (Finset α)).PairwiseDisjoint id) (hunion : 𝒞.biUnion id = S) :
    ∑ x ∈ S, v x = 0 := by
  rw [← hunion, Finset.sum_biUnion hdisj]
  exact Finset.sum_eq_zero fun C hC ↦
    (vectorMatroid_zmod2_isCircuit_coe_iff.mp (h𝒞 C hC)).2.2.1

/-- For any finite subset `S ⊆ E`, `∑ x ∈ S, v x = 0` holds if and only if `S` partitions into
pairwise disjoint circuits of `vectorMatroid (ZMod 2) v E`. -/
theorem vectorMatroid_zmod2_sum_eq_zero_iff_exists_disjoint_circuits [DecidableEq α] {v : α → V}
    {E : Set α} {S : Finset α} (hSE : (↑S : Set α) ⊆ E) :
    ∑ x ∈ S, v x = 0 ↔
      ∃ 𝒞 : Finset (Finset α),
        (∀ C ∈ 𝒞, (vectorMatroid (ZMod 2) v E).IsCircuit (↑C : Set α)) ∧
          (↑𝒞 : Set (Finset α)).PairwiseDisjoint id ∧ 𝒞.biUnion id = S :=
  ⟨exists_finset_circuits_pairwiseDisjoint_biUnion_eq_of_sum_eq_zero hSE,
    fun ⟨_, h𝒞, hdisj, hunion⟩ ↦
      sum_eq_zero_of_pairwiseDisjoint_biUnion_eq h𝒞 hdisj hunion⟩

/-- Zero-sum equivalence across distinct `ZMod 2`-representations of the same vector matroid:
if `vectorMatroid (ZMod 2) v₁ E = vectorMatroid (ZMod 2) v₂ E`, then `v₁` and `v₂` have the
same zero-sum finite subsets of `E`. -/
theorem vectorMatroid_zmod2_sum_eq_zero_iff_of_eq {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module (ZMod 2) V₁] [AddCommGroup V₂] [Module (ZMod 2) V₂]
    {v₁ : α → V₁} {v₂ : α → V₂} {E : Set α}
    (hv : vectorMatroid (ZMod 2) v₁ E = vectorMatroid (ZMod 2) v₂ E)
    {S : Finset α} (hSE : (↑S : Set α) ⊆ E) :
    ∑ x ∈ S, v₁ x = 0 ↔ ∑ x ∈ S, v₂ x = 0 := by
  classical
  rw [vectorMatroid_zmod2_sum_eq_zero_iff_exists_disjoint_circuits hSE,
    vectorMatroid_zmod2_sum_eq_zero_iff_exists_disjoint_circuits hSE]
  simp only [hv]

/-- In any binary matroid `M`, the symmetric difference of two circuits is dependent whenever it is
nonempty. -/
theorem IsBinary.dep_symmDiff_of_isCircuit {M : Matroid α} {C₁ C₂ : Set α}
    (hM : M.IsBinary) (hC₁ : M.IsCircuit C₁) (hC₂ : M.IsCircuit C₂)
    (hne : (symmDiff C₁ C₂).Nonempty) : M.Dep (symmDiff C₁ C₂) := by
  classical
  obtain ⟨v, hv⟩ := (isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hM)
  have hC₁fin : C₁.Finite := hM.finite_of_isCircuit hC₁
  have hC₂fin : C₂.Finite := hM.finite_of_isCircuit hC₂
  rw [hv] at hC₁ hC₂ ⊢
  let S₁ : Finset α := hC₁fin.toFinset
  let S₂ : Finset α := hC₂fin.toFinset
  have hS₁ : (↑S₁ : Set α) = C₁ := hC₁fin.coe_toFinset
  have hS₂ : (↑S₂ : Set α) = C₂ := hC₂fin.coe_toFinset
  have hsum₁ : ∑ x ∈ S₁, v x = 0 :=
    (vectorMatroid_zmod2_isCircuit_coe_iff.mp (hS₁.symm ▸ hC₁)).2.2.1
  have hsum₂ : ∑ x ∈ S₂, v x = 0 :=
    (vectorMatroid_zmod2_isCircuit_coe_iff.mp (hS₂.symm ▸ hC₂)).2.2.1
  have hcoe : (↑(symmDiff S₁ S₂) : Set α) = symmDiff C₁ C₂ := by
    rw [Finset.coe_symmDiff, hS₁, hS₂]
  refine vectorMatroid_zmod2_dep_iff.mpr ⟨?_, symmDiff S₁ S₂, ?_, hcoe.le, ?_⟩
  · exact symmDiff_subset_union.trans (union_subset hC₁.subset_ground hC₂.subset_ground)
  · exact Finset.coe_nonempty.mp (hcoe.symm ▸ hne)
  · rw [sum_symmDiff_zmod2, hsum₁, hsum₂, add_zero]

/-- In any binary matroid `M`, a nonempty symmetric difference of two circuits contains a circuit
of `M`. -/
theorem IsBinary.exists_isCircuit_subset_symmDiff_of_nonempty {M : Matroid α} {C₁ C₂ : Set α}
    (hM : M.IsBinary) (hC₁ : M.IsCircuit C₁) (hC₂ : M.IsCircuit C₂)
    (hne : (symmDiff C₁ C₂).Nonempty) : ∃ C ⊆ symmDiff C₁ C₂, M.IsCircuit C :=
  (IsBinary.dep_symmDiff_of_isCircuit hM hC₁ hC₂ hne).exists_isCircuit_subset

/-- Closure in `vectorMatroid (ZMod 2) v E` is equality of `v x` with the sum over a finite
subset of `A ∩ E`. -/
theorem mem_vectorMatroid_closure_zmod2_iff {v : α → V} {E A : Set α} {x : α} :
    x ∈ (vectorMatroid (ZMod 2) v E).closure A ↔
      x ∈ E ∧ ∃ S : Finset α, (↑S : Set α) ⊆ A ∩ E ∧ ∑ y ∈ S, v y = v x := by
  rw [mem_vectorMatroid_closure_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨l, hl, hsum⟩ := (Finsupp.mem_span_image_iff_linearCombination (ZMod 2)).mp h
    refine ⟨l.support, hl, ?_⟩
    rw [← hsum, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun y hy ↦ by
      rw [zmod2_eq_one_of_ne_zero (Finsupp.mem_support_iff.mp hy), one_smul]
  · rintro ⟨S, hS, hsum⟩
    exact hsum ▸ Submodule.sum_mem _ fun y hy ↦ Submodule.subset_span (mem_image_of_mem v (hS hy))

end ZModTwoCircuits

/-! ### 2. $OX$-Circuits, $EX$-Circuits, and `HasOXCircuit` -/

section OXEX

variable {α : Type*}

/-- A circuit `C` of `M` is an *$OX$-circuit* with respect to `X : Set α` if `|C ∩ X|` is odd. -/
@[expose] def IsOXCircuit (M : Matroid α) (X C : Set α) : Prop :=
  M.IsCircuit C ∧ Odd (C ∩ X).ncard

/-- Unfolded definition of `PaperLib.Matroid.IsOXCircuit`. -/
theorem isOXCircuit_def (M : Matroid α) (X C : Set α) :
    IsOXCircuit M X C ↔ M.IsCircuit C ∧ Odd (C ∩ X).ncard := Iff.rfl

/-- Characterization of `PaperLib.Matroid.IsOXCircuit`. -/
@[simp, grind =] theorem isOXCircuit_iff {M : Matroid α} {X C : Set α} :
    IsOXCircuit M X C ↔ M.IsCircuit C ∧ Odd (C ∩ X).ncard := Iff.rfl

/-- An $OX$-circuit is a circuit of `M`. -/
lemma IsOXCircuit.isCircuit {M : Matroid α} {X C : Set α} (h : IsOXCircuit M X C) :
    M.IsCircuit C := h.1

/-- An $OX$-circuit has odd intersection cardinality with `X`. -/
lemma IsOXCircuit.odd_ncard_inter {M : Matroid α} {X C : Set α} (h : IsOXCircuit M X C) :
    Odd (C ∩ X).ncard := h.2

/-- An $OX$-circuit meets `X`. -/
lemma IsOXCircuit.inter_nonempty {M : Matroid α} {X C : Set α} (h : IsOXCircuit M X C) :
    (C ∩ X).Nonempty := Set.nonempty_of_ncard_ne_zero h.2.pos.ne'

/-- The intersection of an $OX$-circuit with `X` is finite. -/
lemma IsOXCircuit.inter_finite {M : Matroid α} {X C : Set α} (h : IsOXCircuit M X C) :
    (C ∩ X).Finite := Set.finite_of_ncard_ne_zero h.2.pos.ne'

/-- A circuit `C` of `M` is an *$EX$-circuit* with respect to `X : Set α` if `C ∩ X` is finite
and has even cardinality. -/
@[expose] def IsEXCircuit (M : Matroid α) (X C : Set α) : Prop :=
  M.IsCircuit C ∧ (C ∩ X).Finite ∧ Even (C ∩ X).ncard

/-- Unfolded definition of `PaperLib.Matroid.IsEXCircuit`. -/
theorem isEXCircuit_def (M : Matroid α) (X C : Set α) :
    IsEXCircuit M X C ↔ M.IsCircuit C ∧ (C ∩ X).Finite ∧ Even (C ∩ X).ncard := Iff.rfl

/-- Characterization of `PaperLib.Matroid.IsEXCircuit`. -/
@[grind =] theorem isEXCircuit_iff {M : Matroid α} {X C : Set α} :
    IsEXCircuit M X C ↔ M.IsCircuit C ∧ (C ∩ X).Finite ∧ Even (C ∩ X).ncard := Iff.rfl

/-- An $EX$-circuit is a circuit of `M`. -/
lemma IsEXCircuit.isCircuit {M : Matroid α} {X C : Set α} (h : IsEXCircuit M X C) :
    M.IsCircuit C := h.1

/-- The intersection of an $EX$-circuit with `X` is finite. -/
lemma IsEXCircuit.inter_finite {M : Matroid α} {X C : Set α} (h : IsEXCircuit M X C) :
    (C ∩ X).Finite := h.2.1

/-- An $EX$-circuit has even intersection cardinality with `X`. -/
lemma IsEXCircuit.even_ncard_inter {M : Matroid α} {X C : Set α} (h : IsEXCircuit M X C) :
    Even (C ∩ X).ncard := h.2.2

/-- The collection $\mathcal{C}_{OX}$ of all $OX$-circuits of `M` with respect to `X`. -/
@[expose] def oxCircuits (M : Matroid α) (X : Set α) : Set (Set α) := {C | IsOXCircuit M X C}

/-- Unfolded definition of `PaperLib.Matroid.oxCircuits`. -/
theorem oxCircuits_def (M : Matroid α) (X : Set α) :
    oxCircuits M X = {C | IsOXCircuit M X C} := rfl

/-- Membership in `oxCircuits M X`. -/
@[simp, grind =] theorem mem_oxCircuits_iff {M : Matroid α} {X C : Set α} :
    C ∈ oxCircuits M X ↔ IsOXCircuit M X C := Iff.rfl

/-- The collection $\mathcal{C}_{EX}$ of all $EX$-circuits of `M` with respect to `X`. -/
@[expose] def exCircuits (M : Matroid α) (X : Set α) : Set (Set α) := {C | IsEXCircuit M X C}

/-- Unfolded definition of `PaperLib.Matroid.exCircuits`. -/
theorem exCircuits_def (M : Matroid α) (X : Set α) :
    exCircuits M X = {C | IsEXCircuit M X C} := rfl

/-- Membership in `exCircuits M X`. -/
@[simp, grind =] theorem mem_exCircuits_iff {M : Matroid α} {X C : Set α} :
    C ∈ exCircuits M X ↔ IsEXCircuit M X C := Iff.rfl

/-- `HasOXCircuit M X A` holds when `A` contains an $OX$-circuit of `M` with respect to `X`. -/
@[expose] def HasOXCircuit (M : Matroid α) (X A : Set α) : Prop := ∃ C ⊆ A, IsOXCircuit M X C

/-- Unfolded definition of `PaperLib.Matroid.HasOXCircuit`. -/
theorem hasOXCircuit_def (M : Matroid α) (X A : Set α) :
    HasOXCircuit M X A ↔ ∃ C ⊆ A, IsOXCircuit M X C := Iff.rfl

/-- Characterization of `PaperLib.Matroid.HasOXCircuit`. -/
@[grind =] theorem hasOXCircuit_iff {M : Matroid α} {X A : Set α} :
    HasOXCircuit M X A ↔ ∃ C ⊆ A, IsOXCircuit M X C := Iff.rfl

/-- Monotonicity of `PaperLib.Matroid.HasOXCircuit` in the ambient subset `A`. -/
lemma HasOXCircuit.mono {M : Matroid α} {X A B : Set α} (h : HasOXCircuit M X A)
    (hAB : A ⊆ B) : HasOXCircuit M X B := let ⟨C, hCA, hC⟩ := h; ⟨C, hCA.trans hAB, hC⟩

/-- The empty set contains no $OX$-circuit. -/
theorem not_hasOXCircuit_empty {M : Matroid α} {X : Set α} : ¬ HasOXCircuit M X ∅ := by
  rintro ⟨C, hC, hOX⟩
  rw [subset_empty_iff] at hC
  exact M.empty_not_isCircuit (hC ▸ hOX.isCircuit)

/-- Any set containing an $OX$-circuit is nonempty. -/
lemma HasOXCircuit.nonempty {M : Matroid α} {X A : Set α} (h : HasOXCircuit M X A) :
    A.Nonempty := let ⟨_, hCA, hC⟩ := h; hC.isCircuit.nonempty.mono hCA

/-- A set containing an $OX$-circuit meets `X`. -/
lemma HasOXCircuit.inter_nonempty {M : Matroid α} {X A : Set α} (h : HasOXCircuit M X A) :
    (A ∩ X).Nonempty :=
  let ⟨_, hCA, hC⟩ := h; hC.inter_nonempty.mono (inter_subset_inter_left X hCA)

/-- Every circuit of `M` whose intersection with `X` is finite is either an $OX$-circuit or an
$EX$-circuit with respect to `X`. -/
theorem IsCircuit.isOXCircuit_or_isEXCircuit {M : Matroid α} {X C : Set α}
    (hC : M.IsCircuit C) (hfin : (C ∩ X).Finite) : IsOXCircuit M X C ∨ IsEXCircuit M X C :=
  (Nat.even_or_odd (C ∩ X).ncard).elim (fun h ↦ Or.inr ⟨hC, hfin, h⟩) (fun h ↦ Or.inl ⟨hC, h⟩)

/-- No set can be simultaneously an $OX$-circuit and an $EX$-circuit. -/
theorem not_isOXCircuit_and_isEXCircuit {M : Matroid α} {X C : Set α} :
    ¬ (IsOXCircuit M X C ∧ IsEXCircuit M X C) :=
  fun ⟨hOX, hEX⟩ ↦ Nat.not_odd_iff_even.mpr hEX.even_ncard_inter hOX.odd_ncard_inter

/-- A circuit with finite intersection `C ∩ X` is an $OX$-circuit if and only if it is not an
$EX$-circuit. -/
theorem IsCircuit.isOXCircuit_iff_not_isEXCircuit {M : Matroid α} {X C : Set α}
    (hC : M.IsCircuit C) (hfin : (C ∩ X).Finite) : IsOXCircuit M X C ↔ ¬ IsEXCircuit M X C :=
  ⟨fun hOX hEX ↦ not_isOXCircuit_and_isEXCircuit ⟨hOX, hEX⟩,
    fun hnot ↦ (IsCircuit.isOXCircuit_or_isEXCircuit hC hfin).resolve_right hnot⟩

/-- A circuit with finite intersection `C ∩ X` is an $EX$-circuit if and only if it is not an
$OX$-circuit. -/
theorem IsCircuit.isEXCircuit_iff_not_isOXCircuit {M : Matroid α} {X C : Set α}
    (hC : M.IsCircuit C) (hfin : (C ∩ X).Finite) : IsEXCircuit M X C ↔ ¬ IsOXCircuit M X C :=
  ⟨fun hEX hOX ↦ not_isOXCircuit_and_isEXCircuit ⟨hOX, hEX⟩,
    fun hnot ↦ (IsCircuit.isOXCircuit_or_isEXCircuit hC hfin).resolve_left hnot⟩

/-- In a binary matroid, every circuit is finite and hence either an $OX$-circuit or an
$EX$-circuit with respect to `X`. -/
theorem IsBinary.isOXCircuit_or_isEXCircuit {M : Matroid α} {X C : Set α}
    (hM : M.IsBinary) (hC : M.IsCircuit C) : IsOXCircuit M X C ∨ IsEXCircuit M X C :=
  IsCircuit.isOXCircuit_or_isEXCircuit hC ((hM.finite_of_isCircuit hC).inter_of_left X)

/-- In a binary matroid, a circuit is an $OX$-circuit if and only if it is not an $EX$-circuit. -/
theorem IsBinary.isOXCircuit_iff_not_isEXCircuit {M : Matroid α} {X C : Set α}
    (hM : M.IsBinary) (hC : M.IsCircuit C) : IsOXCircuit M X C ↔ ¬ IsEXCircuit M X C :=
  IsCircuit.isOXCircuit_iff_not_isEXCircuit hC ((hM.finite_of_isCircuit hC).inter_of_left X)

/-- In a binary matroid, a circuit is an $EX$-circuit if and only if it is not an $OX$-circuit. -/
theorem IsBinary.isEXCircuit_iff_not_isOXCircuit {M : Matroid α} {X C : Set α}
    (hM : M.IsBinary) (hC : M.IsCircuit C) : IsEXCircuit M X C ↔ ¬ IsOXCircuit M X C :=
  IsCircuit.isEXCircuit_iff_not_isOXCircuit hC ((hM.finite_of_isCircuit hC).inter_of_left X)

private lemma ncard_inter_biUnion_of_pairwiseDisjoint [DecidableEq α] (𝒞 : Finset (Finset α))
    (hdisj : (↑𝒞 : Set (Finset α)).PairwiseDisjoint id) (X : Set α) :
    ((↑(𝒞.biUnion id) : Set α) ∩ X).ncard = ∑ C ∈ 𝒞, ((↑C : Set α) ∩ X).ncard := by
  induction 𝒞 using Finset.induction with
  | empty => simp
  | @insert C 𝒞' hC ih =>
    rw [Finset.coe_insert] at hdisj
    have hdisj' : (↑𝒞' : Set (Finset α)).PairwiseDisjoint id :=
      hdisj.subset (Set.subset_insert _ _)
    have hdisj_union : Disjoint ((↑C : Set α) ∩ X) ((↑(𝒞'.biUnion id) : Set α) ∩ X) := by
      refine Set.disjoint_left.mpr fun x hxC hxU ↦ ?_
      simp only [Finset.coe_biUnion, id_eq, Set.mem_inter_iff, Set.mem_iUnion,
        Finset.mem_coe] at hxU
      obtain ⟨⟨D, hD, hxD⟩, _⟩ := hxU
      exact Finset.disjoint_left.mp
        (hdisj (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hD) (fun heq ↦ hC (heq ▸ hD)))
        hxC.1 hxD
    rw [Finset.biUnion_insert, id_eq, Finset.coe_union, Set.union_inter_distrib_right,
      Set.ncard_union_eq hdisj_union (C.finite_toSet.inter_of_left X)
        ((𝒞'.biUnion id).finite_toSet.inter_of_left X), Finset.sum_insert hC, ih hdisj']

/-- In `vectorMatroid (ZMod 2) v E` (for arbitrary `α`), a subset `A` contains an $OX$-circuit
if and only if some finite subset `S ⊆ A ∩ E` has zero sum and odd intersection cardinality
with `X`. -/
theorem vectorMatroid_zmod2_hasOXCircuit_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {v : α → V} {E X A : Set α} :
    HasOXCircuit (vectorMatroid (ZMod 2) v E) X A ↔ ∃ S : Finset α,
      (↑S : Set α) ⊆ A ∩ E ∧ ∑ x ∈ S, v x = 0 ∧ Odd ((↑S : Set α) ∩ X).ncard := by
  constructor
  · rintro ⟨C, hCA, hC, hodd⟩
    obtain ⟨hCE, S, rfl, _, hsum, _⟩ := vectorMatroid_zmod2_isCircuit_iff.mp hC
    exact ⟨S, subset_inter hCA hCE, hsum, hodd⟩
  · rintro ⟨S, hSAE, hsum, hodd⟩
    classical
    obtain ⟨𝒞, h𝒞circ, h𝒞disj, h𝒞union⟩ :=
      exists_finset_circuits_pairwiseDisjoint_biUnion_eq_of_sum_eq_zero
        (hSAE.trans inter_subset_right) hsum
    have hcard_sum : ((↑S : Set α) ∩ X).ncard = ∑ C ∈ 𝒞, ((↑C : Set α) ∩ X).ncard := by
      rw [← h𝒞union, ncard_inter_biUnion_of_pairwiseDisjoint 𝒞 h𝒞disj X]
    have hnot_all_even : ¬ ∀ C ∈ 𝒞, Even ((↑C : Set α) ∩ X).ncard := by
      intro hev
      have hsum_even := Finset.even_sum _ fun C hC ↦ hev C hC
      rw [← hcard_sum] at hsum_even
      exact Nat.not_odd_iff_even.mpr hsum_even hodd
    push Not at hnot_all_even
    obtain ⟨C, hC𝒞, hCodd⟩ := hnot_all_even
    have hCS : (↑C : Set α) ⊆ ↑S :=
      Finset.coe_subset.mpr (h𝒞union ▸ Finset.subset_biUnion_of_mem id hC𝒞)
    exact ⟨↑C, hCS.trans (hSAE.trans inter_subset_left), h𝒞circ C hC𝒞, hCodd⟩

/-- Specialization of `vectorMatroid_zmod2_hasOXCircuit_iff` when `A ⊆ E`. -/
theorem vectorMatroid_zmod2_hasOXCircuit_iff_of_subset {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {v : α → V} {E X A : Set α} (hA : A ⊆ E) :
    HasOXCircuit (vectorMatroid (ZMod 2) v E) X A ↔ ∃ S : Finset α,
      (↑S : Set α) ⊆ A ∧ ∑ x ∈ S, v x = 0 ∧ Odd ((↑S : Set α) ∩ X).ncard := by
  rw [vectorMatroid_zmod2_hasOXCircuit_iff, inter_eq_self_of_subset_left hA]

private lemma two_elem_circuit_witness {a b : α} (hab : a ≠ b) :
    let v : α → ZMod 2 := fun _ ↦ 1
    let M := vectorMatroid (ZMod 2) v {a, b}
    M.Nonempty ∧ M.Loopless ∧ M.IsBinary ∧
      M.IsCircuit {a, b} ∧ ∀ C, M.IsCircuit C → C = {a, b} := by
  classical
  intro v M
  have hS_coe : (↑({a, b} : Finset α) : Set α) = {a, b} := by simp
  have hC : M.IsCircuit {a, b} := by
    rw [← hS_coe, vectorMatroid_zmod2_isCircuit_coe_iff]
    refine ⟨hS_coe.le, ⟨a, by simp⟩, ?_, fun T hTS hTne ↦ ?_⟩
    · simp only [v, Finset.sum_pair hab]; decide
    · have hcard_lt : T.card < ({a, b} : Finset α).card := Finset.card_lt_card hTS
      rw [Finset.card_pair hab] at hcard_lt
      have hpos : 0 < T.card := hTne.card_pos
      obtain ⟨y, hy⟩ := (Finset.card_eq_one (s := T)).mp (by omega)
      rw [hy]; simp [v]
  have huniq : ∀ C, M.IsCircuit C → C = {a, b} := fun C hC' ↦
    hC'.eq_of_subset_isCircuit hC hC'.subset_ground
  have hloop : M.Loopless := by
    rw [loopless_iff_forall_isCircuit]
    intro C hC'
    rw [huniq C hC']
    exact ⟨a, mem_insert a _, b, mem_insert_of_mem _ rfl, hab⟩
  exact ⟨⟨⟨a, mem_insert a _⟩⟩, hloop,
    isBinary_iff.mpr (IsRepresentableOver.of_vectorMatroid rfl), hC, huniq⟩

/-- Non-vacuity witness: on any nontrivial carrier `α`, there exists a nonempty loopless binary
matroid admitting an $OX$-circuit (and hence satisfying `HasOXCircuit`). -/
theorem exists_isOXCircuit_and_hasOXCircuit [Nontrivial α] :
    ∃ (M : Matroid α) (X C : Set α), M.Nonempty ∧ M.Loopless ∧ M.IsBinary ∧
      IsOXCircuit M X C ∧ HasOXCircuit M X C := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  obtain ⟨hne, hloop, hbin, hC, _⟩ := two_elem_circuit_witness hab
  have hinter : ({a, b} ∩ {a} : Set α) = {a} := by
    ext x; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]; aesop
  refine ⟨_, {a}, {a, b}, hne, hloop, hbin, ⟨hC, ?_⟩, ⟨{a, b}, Subset.rfl, hC, ?_⟩⟩ <;>
    · rw [hinter]; simp

/-- Negative separation witness: on any nontrivial carrier `α`, there exists a nonempty loopless
binary matroid and a subset `X` with an $EX$-circuit and no $OX$-circuit on the ground set. -/
theorem exists_isEXCircuit_and_not_hasOXCircuit [Nontrivial α] :
    ∃ (M : Matroid α) (X C : Set α), M.Nonempty ∧ M.Loopless ∧ M.IsBinary ∧
      IsEXCircuit M X C ∧ ¬ HasOXCircuit M X M.E := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  obtain ⟨hne, hloop, hbin, hC, huniq⟩ := two_elem_circuit_witness hab
  have hEX : IsEXCircuit (vectorMatroid (ZMod 2) (fun _ ↦ (1 : ZMod 2)) {a, b}) ∅ {a, b} := by
    simp [isEXCircuit_iff, hC]
  refine ⟨_, ∅, {a, b}, hne, hloop, hbin, hEX, ?_⟩
  rintro ⟨C, _, hOX⟩
  exact not_isOXCircuit_and_isEXCircuit ⟨hOX, (huniq C hOX.isCircuit) ▸ hEX⟩

end OXEX

/-! ### 3. $es$-Splitting Matrix, Vector Map, and `PaperLib.Matroid.esSplit` -/

section EsSplitting

variable {α : Type*}

/-- The augmented `ZMod 2`-matrix $A^e_X$ of $es$-splitting on `A : m → α → ZMod 2` with
splitting set `X`, distinguished element `e`, and new elements `a`, `γ`: row `none` is
$\delta_X$ (with `1` at `a` and `1 + \delta_X e` at `γ`), and each row `some i` extends `A i` by
`0` at `a` and `A i e` at `γ`. -/
@[expose] noncomputable def esSplitMatrix {m : Type*} (A : m → α → ZMod 2) (X : Set α)
    (e a γ : α) : Option m → α → ZMod 2
  | none, x =>
      @ite _ (x = a) (Classical.propDecidable _) 1 <|
        @ite _ (x = γ) (Classical.propDecidable _)
          (1 + X.indicator (fun _ ↦ (1 : ZMod 2)) e)
          (X.indicator (fun _ ↦ (1 : ZMod 2)) x)
  | some i, x =>
      @ite _ (x = a) (Classical.propDecidable _) 0 <|
        @ite _ (x = γ) (Classical.propDecidable _) (A i e) (A i x)

/-- Unfolded definition of `PaperLib.Matroid.esSplitMatrix`. -/
theorem esSplitMatrix_def {m : Type*} (A : m → α → ZMod 2) (X : Set α) (e a γ : α)
    (r : Option m) (x : α) :
    esSplitMatrix A X e a γ r x =
      match r with
      | none =>
          @ite _ (x = a) (Classical.propDecidable _) 1 <|
            @ite _ (x = γ) (Classical.propDecidable _)
              (1 + X.indicator (fun _ ↦ (1 : ZMod 2)) e)
              (X.indicator (fun _ ↦ (1 : ZMod 2)) x)
      | some i =>
          @ite _ (x = a) (Classical.propDecidable _) 0 <|
            @ite _ (x = γ) (Classical.propDecidable _) (A i e) (A i x) := by
  cases r <;> rfl

/-- Top-row entry of `esSplitMatrix` at column `a`. -/
@[simp] theorem esSplitMatrix_none_a {m : Type*} (A : m → α → ZMod 2) (X : Set α)
    (e a γ : α) : esSplitMatrix A X e a γ none a = 1 := by simp [esSplitMatrix]

/-- Original-row entry of `esSplitMatrix` at column `a`. -/
@[simp] theorem esSplitMatrix_some_a {m : Type*} (A : m → α → ZMod 2) (X : Set α)
    (e a γ : α) (i : m) : esSplitMatrix A X e a γ (some i) a = 0 := by simp [esSplitMatrix]

/-- Top-row entry of `esSplitMatrix` at column `γ`. -/
@[simp] theorem esSplitMatrix_none_gamma {m : Type*} (A : m → α → ZMod 2) (X : Set α)
    {e a γ : α} (hγa : γ ≠ a) :
    esSplitMatrix A X e a γ none γ = 1 + X.indicator (fun _ ↦ (1 : ZMod 2)) e := by
  simp [esSplitMatrix, hγa]

/-- Top-row entry of `esSplitMatrix` at column `γ` when `e ∈ X`. -/
theorem esSplitMatrix_none_gamma_of_mem {m : Type*} (A : m → α → ZMod 2) {X : Set α}
    {e a γ : α} (hγa : γ ≠ a) (heX : e ∈ X) : esSplitMatrix A X e a γ none γ = 0 := by
  simp only [esSplitMatrix_none_gamma A X hγa, Set.indicator_of_mem heX]; decide

/-- Original-row entry of `esSplitMatrix` at column `γ`. -/
@[simp] theorem esSplitMatrix_some_gamma {m : Type*} (A : m → α → ZMod 2) (X : Set α)
    {e a γ : α} (hγa : γ ≠ a) (i : m) : esSplitMatrix A X e a γ (some i) γ = A i e := by
  simp [esSplitMatrix, hγa]

/-- Top-row entry of `esSplitMatrix` at `x ∈ X` (`x ≠ a, γ`). -/
@[simp] theorem esSplitMatrix_none_of_ne_of_mem {m : Type*} (A : m → α → ZMod 2) {X : Set α}
    {e a γ x : α} (hxa : x ≠ a) (hxγ : x ≠ γ) (hxX : x ∈ X) :
    esSplitMatrix A X e a γ none x = 1 := by
  simp [esSplitMatrix, hxa, hxγ, Set.indicator_of_mem hxX]

/-- Top-row entry of `esSplitMatrix` at `x ∉ X` (`x ≠ a, γ`). -/
@[simp] theorem esSplitMatrix_none_of_ne_of_notMem {m : Type*} (A : m → α → ZMod 2)
    {X : Set α} {e a γ x : α} (hxa : x ≠ a) (hxγ : x ≠ γ) (hxX : x ∉ X) :
    esSplitMatrix A X e a γ none x = 0 := by
  simp [esSplitMatrix, hxa, hxγ, Set.indicator_of_notMem hxX]

/-- Original-row entry of `esSplitMatrix` at `x ≠ a, γ`. -/
@[simp] theorem esSplitMatrix_some_of_ne {m : Type*} (A : m → α → ZMod 2) (X : Set α)
    {e a γ x : α} (hxa : x ≠ a) (hxγ : x ≠ γ) (i : m) :
    esSplitMatrix A X e a γ (some i) x = A i x := by simp [esSplitMatrix, hxa, hxγ]

/-- Column `γ` in `esSplitMatrix` is the `ZMod 2`-sum of columns `a` and `e`. -/
theorem esSplitMatrix_add_e_add_gamma {m : Type*} (A : m → α → ZMod 2) (X : Set α)
    {e a γ : α} (hea : e ≠ a) (heγ : e ≠ γ) (hγa : γ ≠ a) (r : Option m) :
    esSplitMatrix A X e a γ r a + esSplitMatrix A X e a γ r e + esSplitMatrix A X e a γ r γ =
      0 := by
  cases r with
  | none =>
    by_cases heX : e ∈ X
    · simp only [esSplitMatrix_none_a, esSplitMatrix_none_of_ne_of_mem A hea heγ heX,
        esSplitMatrix_none_gamma_of_mem A hγa heX]
      decide
    · simp only [esSplitMatrix_none_a, esSplitMatrix_none_of_ne_of_notMem A hea heγ heX,
        esSplitMatrix_none_gamma A X hγa, Set.indicator_of_notMem heX]
      decide
  | some i =>
    simp only [esSplitMatrix_some_a, esSplitMatrix_some_of_ne A X hea heγ i,
      esSplitMatrix_some_gamma A X hγa i, zero_add]
    exact add_self_eq_zero_zmod2 (A i e)

/-- The vector map `(x ↦ (δ_X x, v x))` modified at `a ↦ (1, 0)` and `γ ↦ (1 + δ_X e, v e)`
in `ZMod 2 × V`, realizing $es$-splitting for any `ZMod 2`-representation `v : α → V`. -/
@[expose] noncomputable def esSplitVec {V : Type*} [Zero V]
    (v : α → V) (X : Set α) (e a γ : α) (x : α) : ZMod 2 × V :=
  @ite _ (x = a) (Classical.propDecidable _) (1, 0) <|
    @ite _ (x = γ) (Classical.propDecidable _)
      (1 + X.indicator (fun _ ↦ (1 : ZMod 2)) e, v e)
      (X.indicator (fun _ ↦ (1 : ZMod 2)) x, v x)

/-- Unfolded definition of `PaperLib.Matroid.esSplitVec`. -/
theorem esSplitVec_def {V : Type*} [Zero V]
    (v : α → V) (X : Set α) (e a γ x : α) :
    esSplitVec v X e a γ x =
      @ite _ (x = a) (Classical.propDecidable _) (1, 0)
        (@ite _ (x = γ) (Classical.propDecidable _)
          (1 + X.indicator (fun _ ↦ (1 : ZMod 2)) e, v e)
          (X.indicator (fun _ ↦ (1 : ZMod 2)) x, v x)) := rfl

section EsSplitVecSimp

variable {V : Type*} [Zero V]

/-- Value of `esSplitVec` at the new element `a`. -/
@[simp] theorem esSplitVec_a (v : α → V) (X : Set α) (e a γ : α) :
    esSplitVec v X e a γ a = (1, 0) := by simp [esSplitVec]

/-- Value of `esSplitVec` at the new element `γ`. -/
@[simp] theorem esSplitVec_gamma (v : α → V) (X : Set α) {e a γ : α} (hγa : γ ≠ a) :
    esSplitVec v X e a γ γ = (1 + X.indicator (fun _ ↦ (1 : ZMod 2)) e, v e) := by
  simp [esSplitVec, hγa]

/-- Value of `esSplitVec` at `γ` when `e ∈ X`. -/
theorem esSplitVec_gamma_of_mem (v : α → V) {X : Set α} {e a γ : α}
    (hγa : γ ≠ a) (heX : e ∈ X) : esSplitVec v X e a γ γ = (0, v e) := by
  simp [hγa, Set.indicator_of_mem heX, show (1 : ZMod 2) + 1 = 0 from by decide]

/-- Value of `esSplitVec` at `γ` when `e ∉ X`. -/
theorem esSplitVec_gamma_of_notMem (v : α → V) {X : Set α} {e a γ : α}
    (hγa : γ ≠ a) (heX : e ∉ X) : esSplitVec v X e a γ γ = (1, v e) := by
  simp [hγa, Set.indicator_of_notMem heX]

/-- Value of `esSplitVec` at `x ∈ X` (`x ≠ a, γ`). -/
@[simp] theorem esSplitVec_of_ne_of_mem (v : α → V) {X : Set α} {e a γ x : α}
    (hxa : x ≠ a) (hxγ : x ≠ γ) (hxX : x ∈ X) : esSplitVec v X e a γ x = (1, v x) := by
  simp [esSplitVec, hxa, hxγ, Set.indicator_of_mem hxX]

/-- Value of `esSplitVec` at `x ∉ X` (`x ≠ a, γ`). -/
@[simp] theorem esSplitVec_of_ne_of_notMem (v : α → V) {X : Set α} {e a γ x : α}
    (hxa : x ≠ a) (hxγ : x ≠ γ) (hxX : x ∉ X) : esSplitVec v X e a γ x = (0, v x) := by
  simp [esSplitVec, hxa, hxγ, Set.indicator_of_notMem hxX]

/-- Second coordinate of `esSplitVec` at `x ≠ a, γ`. -/
@[simp] theorem esSplitVec_snd_of_ne (v : α → V) (X : Set α) {e a γ x : α}
    (hxa : x ≠ a) (hxγ : x ≠ γ) : (esSplitVec v X e a γ x).2 = v x := by
  simp [esSplitVec, hxa, hxγ]

end EsSplitVecSimp

/-- In `esSplitVec`, the vectors at `a`, `e`, and `γ` sum to zero whenever `e, a, γ` are
distinct. -/
theorem esSplitVec_add_e_add_gamma {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (v : α → V) (X : Set α) {e a γ : α} (hea : e ≠ a) (heγ : e ≠ γ) (hγa : γ ≠ a) :
    esSplitVec v X e a γ a + esSplitVec v X e a γ e + esSplitVec v X e a γ γ = 0 := by
  ext
  · by_cases heX : e ∈ X
    · simp only [esSplitVec_a, esSplitVec_of_ne_of_mem v hea heγ heX,
        esSplitVec_gamma_of_mem v hγa heX, Prod.fst_add, Prod.fst_zero]
      decide
    · simp only [esSplitVec_a, esSplitVec_of_ne_of_notMem v hea heγ heX,
        esSplitVec_gamma_of_notMem v hγa heX, Prod.fst_add, Prod.fst_zero]
      decide
  · simp [hea, heγ, hγa, add_self_eq_zero_zmod2]

/-- The vector matroid of `esSplitVec v X e a γ` on ground set `E ∪ {a, γ}`. -/
@[expose] noncomputable def esSplitVectorMatroid {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (v : α → V) (E X : Set α) (e a γ : α) : Matroid α :=
  vectorMatroid (ZMod 2) (esSplitVec v X e a γ) (E ∪ {a, γ})

/-- Unfolded definition of `PaperLib.Matroid.esSplitVectorMatroid`. -/
theorem esSplitVectorMatroid_def {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (v : α → V) (E X : Set α) (e a γ : α) :
    esSplitVectorMatroid v E X e a γ =
      vectorMatroid (ZMod 2) (esSplitVec v X e a γ) (E ∪ {a, γ}) := rfl

/-- The ground set of `esSplitVectorMatroid v E X e a γ` is `E ∪ {a, γ}`. -/
@[simp, grind =] theorem esSplitVectorMatroid_ground {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] (v : α → V) (E X : Set α) (e a γ : α) :
    (esSplitVectorMatroid v E X e a γ).E = E ∪ {a, γ} := rfl

/-- Independence in `esSplitVectorMatroid v E X e a γ`. -/
@[simp, grind =] theorem esSplitVectorMatroid_indep_iff {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] (v : α → V) (E X : Set α) (e a γ : α) {I : Set α} :
    (esSplitVectorMatroid v E X e a γ).Indep I ↔
      I ⊆ E ∪ {a, γ} ∧ LinearIndependent (ZMod 2) (fun x : I ↦ esSplitVec v X e a γ x) :=
  Iff.rfl

/-- Every `esSplitVectorMatroid` is binary. -/
theorem esSplitVectorMatroid_isBinary {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (v : α → V) (E X : Set α) (e a γ : α) :
    (esSplitVectorMatroid v E X e a γ).IsBinary :=
  isBinary_iff.mpr (IsRepresentableOver.of_vectorMatroid rfl)

/-- Every `esSplitVectorMatroid` is finitary. -/
theorem esSplitVectorMatroid_finitary {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (v : α → V) (E X : Set α) (e a γ : α) :
    (esSplitVectorMatroid v E X e a γ).Finitary :=
  (esSplitVectorMatroid_isBinary v E X e a γ).finitary

private lemma esSplitVec_snd_sum_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [DecidableEq α] (v : α → V) (X : Set α) (e a γ : α) (haγ : a ≠ γ) (S : Finset α) :
    ∑ x ∈ S, (esSplitVec v X e a γ x).2 =
      if γ ∈ S then ∑ x ∈ symmDiff ((S.erase a).erase γ) {e}, v x
      else ∑ x ∈ (S.erase a).erase γ, v x := by
  have ha_step : ∑ x ∈ S, (esSplitVec v X e a γ x).2 =
      ∑ x ∈ S.erase a, (esSplitVec v X e a γ x).2 := by
    by_cases haS : a ∈ S
    · rw [← Finset.add_sum_erase S (fun x ↦ (esSplitVec v X e a γ x).2) haS,
        esSplitVec_a, zero_add]
    · rw [Finset.erase_eq_of_notMem haS]
  rw [ha_step]
  have hγ_mem : γ ∈ S.erase a ↔ γ ∈ S := Finset.mem_erase.trans (and_iff_right haγ.symm)
  by_cases hγS : γ ∈ S
  · have hγS' : γ ∈ S.erase a := hγ_mem.mpr hγS
    simp only [hγS, ↓reduceIte]
    rw [← Finset.add_sum_erase (S.erase a) (fun x ↦ (esSplitVec v X e a γ x).2) hγS',
      esSplitVec_gamma v X haγ.symm, sum_symmDiff_singleton_zmod2]
    congr 1
    exact Finset.sum_congr rfl fun x hx ↦ esSplitVec_snd_of_ne v X
      (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1
  · have hγS' : γ ∉ S.erase a := hγ_mem.not.mpr hγS
    simp only [hγS, ↓reduceIte, Finset.erase_eq_of_notMem hγS']
    exact Finset.sum_congr rfl fun x hx ↦
      esSplitVec_snd_of_ne v X (Finset.mem_erase.mp hx).1 fun hxeq ↦ hγS' (hxeq ▸ hx)

/-- **Representation independence of $es$-splitting**: if `v₁` and `v₂` induce the same binary
vector matroid on `E`, and `e ∈ E`, `a ≠ γ`, then they induce the same `esSplitVectorMatroid`. -/
theorem esSplitVectorMatroid_congr {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module (ZMod 2) V₁] [AddCommGroup V₂] [Module (ZMod 2) V₂]
    {v₁ : α → V₁} {v₂ : α → V₂} {E X : Set α} {e a γ : α}
    (hv : vectorMatroid (ZMod 2) v₁ E = vectorMatroid (ZMod 2) v₂ E)
    (heE : e ∈ E) (haγ : a ≠ γ) :
    esSplitVectorMatroid v₁ E X e a γ = esSplitVectorMatroid v₂ E X e a γ := by
  classical
  refine ext_indep rfl fun I hIE ↦ ?_
  rw [esSplitVectorMatroid_ground] at hIE
  rw [esSplitVectorMatroid_indep_iff, esSplitVectorMatroid_indep_iff,
    and_iff_right hIE, and_iff_right hIE]
  change LinearIndepOn (ZMod 2) (esSplitVec v₁ X e a γ) I ↔
    LinearIndepOn (ZMod 2) (esSplitVec v₂ X e a γ) I
  rw [linearIndepOn_zmod2_iff_forall_finset_sum_ne_zero,
    linearIndepOn_zmod2_iff_forall_finset_sum_ne_zero]
  refine forall_congr' fun S ↦ forall_congr' fun hSI ↦ forall_congr' fun _ ↦ not_congr ?_
  have hSE : (↑((S.erase a).erase γ) : Set α) ⊆ E := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_erase] at hx
    rcases hIE (hSI hx.2.2) with hxE | (rfl | rfl)
    · exact hxE
    · exact (hx.2.1 rfl).elim
    · exact (hx.1 rfl).elim
  have hS_symm_E : (↑(symmDiff ((S.erase a).erase γ) {e}) : Set α) ⊆ E := by
    rw [Finset.coe_symmDiff, Finset.coe_singleton]
    exact symmDiff_subset_union.trans (union_subset hSE (singleton_subset_iff.mpr heE))
  have hfst :
      ∑ x ∈ S, (esSplitVec v₁ X e a γ x).1 = ∑ x ∈ S, (esSplitVec v₂ X e a γ x).1 :=
    Finset.sum_congr rfl fun x _ ↦ by
      by_cases hxa : x = a
      · subst hxa; simp
      · by_cases hxγ : x = γ
        · subst hxγ; simp [esSplitVec, hxa]
        · simp [esSplitVec, hxa, hxγ]
  have hsnd_iff : ∑ x ∈ S, (esSplitVec v₁ X e a γ x).2 = 0 ↔
      ∑ x ∈ S, (esSplitVec v₂ X e a γ x).2 = 0 := by
    rw [esSplitVec_snd_sum_eq v₁ X e a γ haγ S, esSplitVec_snd_sum_eq v₂ X e a γ haγ S]
    split_ifs
    · exact vectorMatroid_zmod2_sum_eq_zero_iff_of_eq hv hS_symm_E
    · exact vectorMatroid_zmod2_sum_eq_zero_iff_of_eq hv hSE
  simp_rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero, hfst,
    hsnd_iff]

/-- The $es$-splitting matroid $M^e_X$ of a matroid `M` with respect to `X : Set α`, splitting
element `e`, and new elements `a, γ`: when `M` is binary, it chooses any `ZMod 2`-representation
of `M` and forms `esSplitVectorMatroid` (independent of the chosen representation whenever
`e ∈ M.E` and `a ≠ γ`); otherwise it falls back to `freeOn (M.E ∪ {a, γ})`. -/
@[expose] noncomputable def esSplit (M : Matroid α) (X : Set α) (e a γ : α) : Matroid α :=
  @dite _ M.IsBinary (Classical.propDecidable _)
    (fun hM ↦
      esSplitVectorMatroid
        (Classical.choose ((isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hM)))
        M.E X e a γ)
    (fun _ ↦ freeOn (M.E ∪ {a, γ}))

/-- Unfolded definition of `PaperLib.Matroid.esSplit`. -/
theorem esSplit_def (M : Matroid α) (X : Set α) (e a γ : α) :
    esSplit M X e a γ =
      @dite _ M.IsBinary (Classical.propDecidable _)
        (fun hM ↦
          esSplitVectorMatroid
            (Classical.choose ((isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hM)))
            M.E X e a γ)
        (fun _ ↦ freeOn (M.E ∪ {a, γ})) := rfl

/-- The ground set of `esSplit M X e a γ` is `M.E ∪ {a, γ}`. -/
@[simp, grind =] theorem esSplit_ground (M : Matroid α) (X : Set α) (e a γ : α) :
    (esSplit M X e a γ).E = M.E ∪ {a, γ} := by rw [esSplit_def]; split_ifs <;> simp

/-- `esSplit M X e a γ` is always binary. -/
theorem esSplit_isBinary (M : Matroid α) (X : Set α) (e a γ : α) :
    (esSplit M X e a γ).IsBinary := by
  rw [esSplit_def]; split_ifs
  · exact esSplitVectorMatroid_isBinary _ _ _ _ _ _
  · exact isBinary_freeOn _

/-- `esSplit M X e a γ` is always finitary. -/
theorem esSplit_finitary (M : Matroid α) (X : Set α) (e a γ : α) :
    (esSplit M X e a γ).Finitary := (esSplit_isBinary M X e a γ).finitary

/-- If `M = vectorMatroid (ZMod 2) v M.E`, `e ∈ M.E`, and `a ≠ γ`, then
`esSplit M X e a γ = esSplitVectorMatroid v M.E X e a γ`. -/
theorem esSplit_eq_esSplitVectorMatroid {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {M : Matroid α} {v : α → V} {X : Set α} {e a γ : α}
    (hM : M = vectorMatroid (ZMod 2) v M.E) (heE : e ∈ M.E) (haγ : a ≠ γ) :
    esSplit M X e a γ = esSplitVectorMatroid v M.E X e a γ := by
  have hbin : M.IsBinary := isBinary_iff.mpr (IsRepresentableOver.of_vectorMatroid hM)
  rw [esSplit_def, dite_eq_left_of_eq_true (eq_true hbin)]
  have hv₀ : M = vectorMatroid (ZMod 2)
      (Classical.choose ((isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hbin))) M.E :=
    Classical.choose_spec ((isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hbin))
  exact esSplitVectorMatroid_congr (hv₀.symm.trans hM) heE haγ

/-- Equivalence between `esSplitVectorMatroid` for column vectors of `A : m → α → ZMod 2` and
the vector matroid of `esSplitMatrix A X e a γ`. -/
theorem esSplitVectorMatroid_eq_vectorMatroid_matrix {m : Type*} (A : m → α → ZMod 2)
    (E X : Set α) (e a γ : α) :
    esSplitVectorMatroid (fun x i ↦ A i x) E X e a γ =
      vectorMatroid (ZMod 2) (fun x r ↦ esSplitMatrix A X e a γ r x) (E ∪ {a, γ}) := by
  let φ : (Option m → ZMod 2) →ₗ[ZMod 2] ZMod 2 × (m → ZMod 2) :=
    { toFun := fun f ↦ (f none, fun i ↦ f (some i))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hφ_inj : Injective φ := fun f g h ↦ funext fun r ↦ by
    cases r with
    | none => exact congrArg Prod.fst h
    | some i => exact congrFun (congrArg Prod.snd h) i
  have hcomp : φ ∘ (fun x r ↦ esSplitMatrix A X e a γ r x) =
      esSplitVec (fun x i ↦ A i x) X e a γ := by
    ext x
    · by_cases hxa : x = a
      · subst hxa; simp [φ]
      · by_cases hxγ : x = γ
        · subst hxγ; simp [φ, hxa]
        · by_cases hxX : x ∈ X <;> simp [φ, hxa, hxγ, hxX]
    · by_cases hxa : x = a
      · subst hxa; simp [φ]
      · by_cases hxγ : x = γ
        · subst hxγ; simp [φ, hxa]
        · simp [φ, hxa, hxγ]
  rw [esSplitVectorMatroid_def, ← hcomp, vectorMatroid_comp_of_injective φ hφ_inj]

/-- Matrix characterization of `PaperLib.Matroid.esSplit`: if `M` is represented over `ZMod 2` by
columns of `A : m → α → ZMod 2`, `e ∈ M.E`, and `a ≠ γ`, then `esSplit M X e a γ` is the vector
matroid of `esSplitMatrix A X e a γ` on `M.E ∪ {a, γ}`. -/
theorem esSplit_eq_esSplitVectorMatroid_matrix {m : Type*} {M : Matroid α}
    {A : m → α → ZMod 2} {X : Set α} {e a γ : α}
    (hM : M = vectorMatroid (ZMod 2) (fun x i ↦ A i x) M.E) (heE : e ∈ M.E) (haγ : a ≠ γ) :
    esSplit M X e a γ =
      vectorMatroid (ZMod 2) (fun x r ↦ esSplitMatrix A X e a γ r x) (M.E ∪ {a, γ}) :=
  (esSplit_eq_esSplitVectorMatroid hM heE haγ).trans
    (esSplitVectorMatroid_eq_vectorMatroid_matrix A M.E X e a γ)

/-- In a binary matroid `M`, `esSplit` preserves `IsRkFinite` even after adjoining `{a, γ}`. -/
theorem IsRkFinite.esSplit_union_a_gamma {M : Matroid α} {A : Set α} (hA : M.IsRkFinite A)
    (hM : M.IsBinary) (X : Set α) (e a γ : α) :
    (esSplit M X e a γ).IsRkFinite (A ∪ {a, γ}) := by
  rw [esSplit_def, dite_eq_left_of_eq_true (eq_true hM), esSplitVectorMatroid_def]
  let v := Classical.choose ((isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hM))
  have hv : M = vectorMatroid (ZMod 2) v M.E :=
    Classical.choose_spec ((isRepresentableOver_def (ZMod 2) M).mp (isBinary_iff.mp hM))
  obtain ⟨I, hI, hIfin⟩ := hA.exists_finite_isBasis'
  let S₁ : Submodule (ZMod 2) (ZMod 2 × (M.E →₀ ZMod 2)) :=
    (⊤ : Submodule (ZMod 2) (ZMod 2)).map (LinearMap.inl (ZMod 2) (ZMod 2) (M.E →₀ ZMod 2))
  let S₂ : Submodule (ZMod 2) (ZMod 2 × (M.E →₀ ZMod 2)) :=
    (span (ZMod 2) (v '' Set.insert e I)).map (LinearMap.inr (ZMod 2) (ZMod 2) (M.E →₀ ZMod 2))
  have hfin₂ : Module.Finite (ZMod 2) (span (ZMod 2) (v '' Set.insert e I)) :=
    Module.Finite.span_of_finite (ZMod 2) ((hIfin.insert e).image v)
  have hfin_sup : Module.Finite (ZMod 2) ↥(S₁ ⊔ S₂) := inferInstance
  have hle : span (ZMod 2) (esSplitVec v X e a γ '' ((A ∪ {a, γ}) ∩ (M.E ∪ {a, γ}))) ≤
      S₁ ⊔ S₂ := by
    refine span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe]
    have hsplit (p : ZMod 2 × (M.E →₀ ZMod 2))
        (hp : p.2 ∈ span (ZMod 2) (v '' Set.insert e I)) : p ∈ S₁ ⊔ S₂ := by
      have hp1 : (p.1, (0 : M.E →₀ ZMod 2)) ∈ S₁ := ⟨p.1, trivial, rfl⟩
      have hp2 : ((0 : ZMod 2), p.2) ∈ S₂ := ⟨p.2, hp, rfl⟩
      have heq : p = (p.1, (0 : M.E →₀ ZMod 2)) + ((0 : ZMod 2), p.2) := by ext <;> simp
      exact heq ▸ Submodule.add_mem _ (Submodule.mem_sup_left hp1) (Submodule.mem_sup_right hp2)
    refine hsplit _ ?_
    by_cases hxa : x = a
    · subst hxa; simp [zero_mem]
    · by_cases hxγ : x = γ
      · subst hxγ; rw [esSplitVec_gamma v X hxa]
        exact subset_span (mem_image_of_mem v (mem_insert e I))
      · have hxAE : x ∈ A ∩ M.E := by
          rcases hx.1 with hxA | (rfl | rfl)
          · rcases hx.2 with hxE | (rfl | rfl)
            · exact ⟨hxA, hxE⟩
            · exact (hxa rfl).elim
            · exact (hxγ rfl).elim
          · exact (hxa rfl).elim
          · exact (hxγ rfl).elim
        have hxcl : x ∈ (vectorMatroid (ZMod 2) v M.E).closure I := by
          rw [← hv]; exact hI.isBasis_inter_ground.subset_closure hxAE
        rw [mem_vectorMatroid_closure_iff] at hxcl
        rw [esSplitVec_snd_of_ne v X hxa hxγ]
        exact span_mono (image_mono (inter_subset_left.trans (subset_insert e I))) hxcl.2
  have hfin_span :
      Module.Finite (ZMod 2)
        ↥(span (ZMod 2) (esSplitVec v X e a γ '' ((A ∪ {a, γ}) ∩ (M.E ∪ {a, γ})))) :=
    Module.Finite.of_fg (Submodule.FG.of_le (Submodule.FG.of_finite (N := S₁ ⊔ S₂)) hle)
  exact vectorMatroid_isRkFinite (ZMod 2) (esSplitVec v X e a γ) (M.E ∪ {a, γ}) (A ∪ {a, γ})

/-- In a binary matroid `M`, `esSplit` preserves `IsRkFinite` on `A`. -/
theorem IsRkFinite.esSplit {M : Matroid α} {A : Set α} (hA : M.IsRkFinite A) (hM : M.IsBinary)
    (X : Set α) (e a γ : α) : (esSplit M X e a γ).IsRkFinite A :=
  (IsRkFinite.esSplit_union_a_gamma hA hM X e a γ).subset subset_union_left

/-- In a binary matroid `M`, `esSplit` preserves `IsRkFinite` on `A ∪ {a}`. -/
theorem IsRkFinite.esSplit_union_a {M : Matroid α} {A : Set α} (hA : M.IsRkFinite A)
    (hM : M.IsBinary) (X : Set α) (e a γ : α) :
    (PaperLib.Matroid.esSplit M X e a γ).IsRkFinite (A ∪ {a}) :=
  (IsRkFinite.esSplit_union_a_gamma hA hM X e a γ).subset (union_subset subset_union_left
    (subset_union_of_subset_right (singleton_subset_iff.mpr (Or.inl rfl)) _))

/-- In a binary matroid `M`, `esSplit` preserves `IsRkFinite` on `A ∪ {γ}`. -/
theorem IsRkFinite.esSplit_union_gamma {M : Matroid α} {A : Set α} (hA : M.IsRkFinite A)
    (hM : M.IsBinary) (X : Set α) (e a γ : α) :
    (PaperLib.Matroid.esSplit M X e a γ).IsRkFinite (A ∪ {γ}) :=
  (IsRkFinite.esSplit_union_a_gamma hA hM X e a γ).subset (union_subset subset_union_left
    (subset_union_of_subset_right (singleton_subset_iff.mpr (Or.inr rfl)) _))

/-- The $es$-splitting of a finite-rank binary matroid has finite rank. -/
theorem IsBinary.rankFinite_esSplit {M : Matroid α} [RankFinite M] (hM : M.IsBinary)
    (X : Set α) (e a γ : α) : RankFinite (esSplit M X e a γ) := by
  rw [← isRkFinite_ground_iff_rankFinite, esSplit_ground]
  exact IsRkFinite.esSplit_union_a_gamma M.isRkFinite_ground hM X e a γ

/-- Non-vacuity witness: on any nontrivial carrier `α`, there exists a nonempty finite-rank binary
matroid whose `esSplit` strictly enlarges the ground set and remains nonempty, finite-rank, and
binary. -/
theorem exists_esSplit_nonempty_isBinary_and_ne [Nontrivial α] :
    ∃ (M : Matroid α) (X : Set α) (e a γ : α),
      M.Nonempty ∧ M.IsBinary ∧ (esSplit M X e a γ).Nonempty ∧
        (esSplit M X e a γ).IsBinary ∧ RankFinite (esSplit M X e a γ) ∧
        esSplit M X e a γ ≠ M := by
  obtain ⟨e, a, hea⟩ := exists_pair_ne α
  let M : Matroid α := freeOn {e}
  have hMbin : M.IsBinary := isBinary_freeOn {e}
  have hMrf : RankFinite M :=
    isRkFinite_ground_iff_rankFinite.mp (M.isRkFinite_of_finite (finite_singleton e))
  have hne_eq : esSplit M {e} e a a ≠ M := fun heq ↦ by
    have hE := congrArg _root_.Matroid.E heq
    rw [esSplit_ground, freeOn_ground] at hE
    have ha_in : a ∈ ({e} : Set α) := hE ▸ Or.inr (Or.inl rfl)
    exact hea.symm (mem_singleton_iff.mp ha_in)
  exact ⟨M, {e}, e, a, a, ⟨⟨e, mem_singleton e⟩⟩, hMbin,
    ⟨⟨e, by rw [esSplit_ground, freeOn_ground]; exact Or.inl rfl⟩⟩,
    esSplit_isBinary M {e} e a a, IsBinary.rankFinite_esSplit hMbin {e} e a a, hne_eq⟩

end EsSplitting

end PaperLib.Matroid
