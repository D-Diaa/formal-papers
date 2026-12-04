module

public import PaperLib.Combinatorics.Hypergraph.Cut
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Weighted Hypergraph Partition Uncrossing and Terminal-Cut Recovery

This module develops the weighted hypergraph partition uncrossing theorem and the suboptimal
terminal-cut recovery theorem for finite edge-indexed multi-hypergraphs `MultiHypergraph V E`.

## Main declarations

- `MultiHypergraph.uncrossingW`, `MultiHypergraph.uncrossingZ`: high-multiplicity overlap and
  zero-multiplicity complement sets for a family of vertex subsets.
- `MultiHypergraph.exists_isKPartition_cutVal_le_uncrossing`,
  `MultiHypergraph.exists_isKPartition_cutVal_lt_uncrossing`: weighted hypergraph partition
  uncrossing (weak and strict versions) over any `[AddCommMonoid K] [LinearOrder K]
  [IsOrderedCancelAddMonoid K]`, with unit-weight `cutCard` and real-valued `/ 2` corollaries.
- `MultiHypergraph.exists_source_terminal_unique_isMinTerminalCut_of_lt`,
  `MultiHypergraph.exists_terminal_pair_unique_isMinTerminalCut_of_lt`,
  `MultiHypergraph.exists_terminal_pair_unique_isMinTerminalCut_of_lt_optKCutVal`: recovery of any
  `2`-partition strictly cheaper than the minimum `k`-cut value as the unique minimum
  `(S ∪ {s}, T ∪ {t})`-terminal cut for small terminal sets `|S|, |T| ≤ 2k - 3`.
- `MultiHypergraph.pathFourWitness`, `MultiHypergraph.spanningFourWitness`,
  `MultiHypergraph.pathFourWitness_subopt_terminal_recovery_active`,
  `MultiHypergraph.spanningFourWitness_eq_optKCutVal_not_unique`: concrete `[Nontrivial]`
  non-vacuity and sharpness witnesses on `Fin 4`.
-/

@[expose] public section

open scoped Finset

namespace MultiHypergraph

/-! ### Weighted hypergraph partition uncrossing -/

section Uncrossing

variable {V E K : Type*}

/-- The set `W` of vertices belonging to at least two of the cuts `{A u | u ∈ S}`. -/
def uncrossingW [DecidableEq V] (S : Finset V) (A : V → Finset V) : Finset V :=
  S.offDiag.biUnion fun p ↦ A p.1 ∩ A p.2

/-- Definitional unfolding of `uncrossingW S A`. -/
lemma uncrossingW_def [DecidableEq V] (S : Finset V) (A : V → Finset V) :
    uncrossingW S A = S.offDiag.biUnion fun p ↦ A p.1 ∩ A p.2 := rfl

/-- Membership characterization of `uncrossingW S A`. -/
@[simp, grind =] lemma mem_uncrossingW_iff [DecidableEq V] {S : Finset V} {A : V → Finset V}
    {v : V} : v ∈ uncrossingW S A ↔ ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ v ∈ A u ∧ v ∈ A w := by
  simp only [uncrossingW_def, Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_inter]
  exact ⟨fun ⟨⟨u, w⟩, ⟨hu, hw, hne⟩, hvu, hvw⟩ ↦ ⟨u, hu, w, hw, hne, hvu, hvw⟩,
    fun ⟨u, hu, w, hw, hne, hvu, hvw⟩ ↦ ⟨(u, w), ⟨hu, hw, hne⟩, hvu, hvw⟩⟩

/-- The set `Z` of vertices of `H` lying outside `⋃ u ∈ S, A u`. -/
def uncrossingZ [DecidableEq V] (H : MultiHypergraph V E) (S : Finset V)
    (A : V → Finset V) : Finset V :=
  H.verts \ S.biUnion A

/-- Definitional unfolding of `uncrossingZ H S A`. -/
lemma uncrossingZ_def [DecidableEq V] (H : MultiHypergraph V E) (S : Finset V)
    (A : V → Finset V) : uncrossingZ H S A = H.verts \ S.biUnion A := rfl

/-- Membership characterization of `uncrossingZ H S A`. -/
@[simp, grind =] lemma mem_uncrossingZ_iff [DecidableEq V] {H : MultiHypergraph V E}
    {S : Finset V} {A : V → Finset V} {v : V} :
    v ∈ uncrossingZ H S A ↔ v ∈ H.verts ∧ ∀ u ∈ S, v ∉ A u := by
  simp only [uncrossingZ_def, Finset.mem_sdiff, Finset.mem_biUnion, not_exists, not_and]

private noncomputable def ind (P : Prop) : ℕ := @ite _ P (Classical.dec _) 1 0

private lemma ind_eq_one {P : Prop} (h : P) : ind P = 1 := by
  classical
  change @ite _ P (Classical.dec _) 1 0 = 1
  rw [Subsingleton.elim (Classical.dec P) inferInstance]
  exact ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)

private lemma ind_eq_zero {P : Prop} (h : ¬ P) : ind P = 0 := by
  classical
  change @ite _ P (Classical.dec _) 1 0 = 0
  rw [Subsingleton.elim (Classical.dec P) inferInstance]
  exact ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp)

private lemma ind_le_one (P : Prop) : ind P ≤ 1 := by
  by_cases h : P <;> simp [ind_eq_one, ind_eq_zero, h]

private lemma ind_nsmul [AddCommMonoid K] (P : Prop) (x : K) :
    ind P • x = @ite _ P (Classical.dec _) x 0 := by
  classical
  rw [Subsingleton.elim (Classical.dec P) inferInstance]
  by_cases h : P
  · rw [ind_eq_one h, one_nsmul, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)]
  · rw [ind_eq_zero h, zero_nsmul, ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp)]

private lemma sum_nsmul_right {ι : Type*} [AddCommMonoid K] (s : Finset ι) (f : ι → ℕ) (x : K) :
    (∑ i ∈ s, f i) • x = ∑ i ∈ s, f i • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_nsmul, ih, Finset.sum_insert ha]

private def mult [DecidableEq V] (S : Finset V) (A : V → Finset V) (v : V) : ℕ :=
  #(S.filter fun u ↦ v ∈ A u)

private def levelSet [DecidableEq V] (H : MultiHypergraph V E) (S : Finset V)
    (A : V → Finset V) (r : ℕ) : Finset V :=
  H.verts.filter fun v ↦ r ≤ mult S A v

private lemma mem_levelSet_iff [DecidableEq V] {H : MultiHypergraph V E} {S : Finset V}
    {A : V → Finset V} {r : ℕ} {v : V} :
    v ∈ levelSet H S A r ↔ v ∈ H.verts ∧ r ≤ mult S A v := Finset.mem_filter

private lemma mem_uncrossingW_iff_two_le_mult [DecidableEq V] {S : Finset V}
    {A : V → Finset V} {v : V} : v ∈ uncrossingW S A ↔ 2 ≤ mult S A v := by
  rw [mem_uncrossingW_iff, mult, Nat.succ_le_iff, Finset.one_lt_card]
  constructor
  · rintro ⟨u, hu, w, hw, hne, hvu, hvw⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, hvu⟩, w, Finset.mem_filter.mpr ⟨hw, hvw⟩, hne⟩
  · rintro ⟨u, hu, w, hw, hne⟩
    rw [Finset.mem_filter] at hu hw
    exact ⟨u, hu.1, w, hw.1, hne, hu.2, hw.2⟩

private lemma mem_uncrossingZ_iff_mult_eq_zero [DecidableEq V] {H : MultiHypergraph V E}
    {S : Finset V} {A : V → Finset V} {v : V} :
    v ∈ uncrossingZ H S A ↔ v ∈ H.verts ∧ mult S A v = 0 := by
  rw [mem_uncrossingZ_iff, mult, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

private lemma mult_eq_one_of_mem_sdiff_uncrossingW [DecidableEq V] {S : Finset V}
    {A : V → Finset V} {u v : V} (hu : u ∈ S) (hv : v ∈ A u \ uncrossingW S A) :
    mult S A v = 1 ∧ ∀ w ∈ S, w ≠ u → v ∉ A w := by
  rw [Finset.mem_sdiff, mem_uncrossingW_iff_two_le_mult, not_le] at hv
  have hge : 1 ≤ mult S A v := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hv.1⟩⟩
  refine ⟨by omega, fun w hw hne hvw ↦ ?_⟩
  have h2 : 2 ≤ mult S A v := mem_uncrossingW_iff_two_le_mult.mp
    (mem_uncrossingW_iff.mpr ⟨u, hu, w, hw, hne.symm, hv.1, hvw⟩)
  omega

private lemma exists_mem_sdiff_uncrossingW_of_mult_eq_one [DecidableEq V] {S : Finset V}
    {A : V → Finset V} {v : V} (hm : mult S A v = 1) :
    ∃ u ∈ S, v ∈ A u \ uncrossingW S A := by
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [← mult, hm]; omega : 0 < #(S.filter fun u ↦ v ∈ A u))
  rw [Finset.mem_filter] at hu
  exact ⟨u, hu.1, Finset.mem_sdiff.mpr ⟨hu.2, fun hW ↦ by
    have h2 := mem_uncrossingW_iff_two_le_mult.mp hW; omega⟩⟩

private lemma cutVal_eq_sum_edges_ite [AddCommMonoid K] (H : MultiHypergraph V E) (c : E → K)
    (U : Finset V) :
    H.cutVal c U = ∑ e ∈ H.edges, @ite _ (e ∈ H.cutEdges U) (Classical.dec _) (c e) 0 := by
  classical
  have hsub : H.edges.filter (· ∈ H.cutEdges U) = H.cutEdges U := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (H.cutEdges_subset_edges U)]
  rw [H.cutVal_def, ← hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Subsingleton.elim (Classical.dec _) inferInstance]
  simp only [Finset.mem_filter, and_iff_right_of_imp (fun h ↦ H.cutEdges_subset_edges U h)]

private lemma partitionCutVal_eq_sum_edges_ite [AddCommMonoid K] (H : MultiHypergraph V E)
    (c : E → K) {k : ℕ} (P : Fin k → Finset V) :
    H.partitionCutVal c P =
      ∑ e ∈ H.edges, @ite _ (e ∈ H.partitionCutEdges P) (Classical.dec _) (c e) 0 := by
  classical
  have hsub : H.edges.filter (· ∈ H.partitionCutEdges P) = H.partitionCutEdges P := by
    rw [Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (H.partitionCutEdges_subset_edges P)]
  rw [H.partitionCutVal_def, ← hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Subsingleton.elim (Classical.dec _) inferInstance]
  simp only [Finset.mem_filter,
    and_iff_right_of_imp (fun h ↦ H.partitionCutEdges_subset_edges P h)]

private lemma cutVal_le_levelSet [DecidableEq V] [AddCommMonoid K] [Preorder K]
    {H : MultiHypergraph V E} {c : E → K} {R U S : Finset V} (hSU : S ⊆ U \ R)
    {A : V → Finset V}
    (hAmin : ∀ u ∈ S, H.IsMinTerminalCut c (H.verts \ U) ((S ∪ R) \ {u}) (A u))
    (huniq : ∀ u ∈ S, u ∈ A u ∧ ∀ v ∈ S, v ≠ u → u ∉ A v)
    {r : ℕ} (hr2 : 2 ≤ r) (hrS : r ≤ #S) {u : V} (hu : u ∈ S) :
    H.cutVal c (A u) ≤ H.cutVal c (levelSet H S A r) := by
  refine (hAmin u hu).le ⟨Finset.filter_subset _ _, fun v hv ↦ ?_, Finset.disjoint_left.mpr ?_⟩
  · rw [mem_levelSet_iff]
    refine ⟨(Finset.mem_sdiff.mp hv).1, hrS.trans ?_⟩
    rw [← Finset.card_filter_eq_iff.mpr (fun w hw ↦ (hAmin w hw).1.2.1 hv)]
    exact le_rfl
  · intro v hvL hvSR
    rw [mem_levelSet_iff] at hvL
    have hvS : v ∈ S := by
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hvSR).1 with hvS | hvR
      · exact hvS
      · exfalso
        have h1 : mult S A v = 0 := by
          rw [mult, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w hw hvw
          have hmem : v ∈ (S ∪ R) \ {w} :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hvR, fun h ↦ by
              rw [Finset.mem_singleton.mp h] at hvR; exact (Finset.mem_sdiff.mp (hSU hw)).2 hvR⟩
          exact Finset.disjoint_left.mp (hAmin w hw).1.2.2 hvw hmem
        omega
    have hle1 : mult S A v ≤ 1 := by
      have hsub : (S.filter fun w ↦ v ∈ A w) ⊆ {v} := fun w hw ↦ by
        rw [Finset.mem_filter] at hw
        exact Finset.mem_singleton.mpr (by_contra fun hne ↦ (huniq v hvS).2 w hw.1 hne hw.2)
      exact (Finset.card_le_card hsub).trans (by simp)
    omega

private noncomputable def uncrossPart [DecidableEq V] (H : MultiHypergraph V E) {k : ℕ}
    (S : Finset V) (A : V → Finset V) {K : Finset V} (hKcard : #K = k - 1) :
    Fin k → Finset V :=
  let eK : Fin (k - 1) ≃ K := (K.equivFin.trans (finCongr hKcard)).symm
  fun i ↦ if hi : i.1 < k - 1 then A (eK ⟨i.1, hi⟩).1 \ uncrossingW S A
    else H.verts \ K.biUnion fun u ↦ A u \ uncrossingW S A

private lemma uncrossPart_last [DecidableEq V] (H : MultiHypergraph V E) {k : ℕ} (hk : 2 ≤ k)
    (S : Finset V) (A : V → Finset V) {K : Finset V} (hKcard : #K = k - 1) :
    uncrossPart H S A hKcard ⟨k - 1, by omega⟩ =
      H.verts \ K.biUnion fun u ↦ A u \ uncrossingW S A := by
  simp [uncrossPart]

private lemma isKPartition_uncrossPart [DecidableEq V] [AddCommMonoid K] [Preorder K]
    {H : MultiHypergraph V E} {c : E → K} {k : ℕ} (hk : 2 ≤ k) {R U : Finset V}
    (hR_ne : R.Nonempty) (hRU : R ⊂ U) (hUV : U ⊂ H.verts) {S : Finset V}
    (hSU : S ⊆ U \ R) (hkS : 2 ≤ #S) {A : V → Finset V}
    (hAmin : ∀ u ∈ S, H.IsMinTerminalCut c (H.verts \ U) ((S ∪ R) \ {u}) (A u))
    (huniq : ∀ u ∈ S, u ∈ A u ∧ ∀ v ∈ S, v ≠ u → u ∉ A v)
    {Ks : Finset V} (hKs : Ks ⊆ S) (hKcard : #Ks = k - 1) :
    H.IsKPartition (uncrossPart H S A hKcard) ∧
      H.verts \ U ⊂ uncrossPart H S A hKcard ⟨k - 1, by omega⟩ := by
  let eK : Fin (k - 1) ≃ Ks := (Ks.equivFin.trans (finCongr hKcard)).symm
  let Y : V → Finset V := fun u ↦ A u \ uncrossingW S A
  have hY_sub_verts : ∀ u ∈ S, Y u ⊆ H.verts := fun u hu ↦
    Finset.sdiff_subset.trans (hAmin u hu).1.1
  have hY_disj : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → Disjoint (Y u) (Y w) := by
    intro u hu w hw hne; rw [Finset.disjoint_left]; intro v hvu hvw
    rw [Finset.mem_sdiff] at hvu hvw
    exact hvu.2 (mem_uncrossingW_iff.mpr ⟨u, hu, w, hw, hne, hvu.1, hvw.1⟩)
  have hlast_eq : uncrossPart H S A hKcard ⟨k - 1, by omega⟩ = H.verts \ Ks.biUnion Y :=
    uncrossPart_last H hk S A hKcard
  have hsub_last : H.verts \ U ⊂ uncrossPart H S A hKcard ⟨k - 1, by omega⟩ := by
    rw [hlast_eq, Finset.ssubset_iff_of_subset]
    · obtain ⟨r, hrR⟩ := hR_ne
      refine ⟨r, Finset.mem_sdiff.mpr ⟨hUV.1 (hRU.1 hrR), ?_⟩,
        fun h ↦ (Finset.mem_sdiff.mp h).2 (hRU.1 hrR)⟩
      rw [Finset.mem_biUnion]; rintro ⟨u, huK, hru⟩
      have huS := hKs huK
      have hrS : r ∉ S := fun hr ↦ (Finset.mem_sdiff.mp (hSU hr)).2 hrR
      have hmem : r ∈ (S ∪ R) \ {u} :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hrR, fun h ↦ by
          rw [Finset.mem_singleton] at h; subst h; exact hrS huS⟩
      exact Finset.disjoint_left.mp (hAmin u huS).1.2.2 (Finset.mem_sdiff.mp hru).1 hmem
    · intro v hv
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1, ?_⟩
      rw [Finset.mem_biUnion]; rintro ⟨u, huK, hvu⟩
      have huS := hKs huK
      obtain ⟨a, haS, b, hbS, hab⟩ := Finset.one_lt_card.mp hkS
      obtain ⟨w, hwS, hne⟩ : ∃ w ∈ S, w ≠ u :=
        if hua : u = a then ⟨b, hbS, hua ▸ hab.symm⟩ else ⟨a, haS, fun h ↦ hua h.symm⟩
      exact (Finset.mem_sdiff.mp hvu).2 (mem_uncrossingW_iff.mpr
        ⟨u, huS, w, hwS, hne.symm, (hAmin u huS).1.2.1 hv, (hAmin w hwS).1.2.1 hv⟩)
  have hP : H.IsKPartition (uncrossPart H S A hKcard) := by
    rw [H.isKPartition_iff]; refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · by_cases hi : i.1 < k - 1
      · simp only [uncrossPart, hi, ↓reduceDIte]
        let u := (eK ⟨i.1, hi⟩).1
        have huS : u ∈ S := hKs (eK ⟨i.1, hi⟩).2
        refine ⟨u, Finset.mem_sdiff.mpr ⟨(huniq u huS).1, fun hW ↦ ?_⟩⟩
        rw [mem_uncrossingW_iff] at hW; rcases hW with ⟨a, ha, b, hb, hne, hua, hub⟩
        by_cases hau : a = u
        · exact (huniq u huS).2 b hb (hau ▸ hne.symm) hub
        · exact (huniq u huS).2 a ha hau hua
      · have hi_lt := i.isLt
        have heq : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]
        obtain ⟨v, hv, _⟩ := (Finset.ssubset_iff_of_subset hsub_last.subset).mp hsub_last
        exact ⟨v, hv⟩
    · dsimp only [Function.onFun]
      by_cases hi : i.1 < k - 1 <;> by_cases hj : j.1 < k - 1
      · simp only [uncrossPart, hi, hj, ↓reduceDIte]
        have hne : eK ⟨i.1, hi⟩ ≠ eK ⟨j.1, hj⟩ := fun h ↦
          hij (Fin.ext (congrArg Fin.val (eK.injective h) : (⟨i.1, hi⟩ : Fin (k - 1)).1 = j.1))
        exact hY_disj _ (hKs (eK ⟨i.1, hi⟩).2) _ (hKs (eK ⟨j.1, hj⟩).2)
          (Subtype.coe_ne_coe.mpr hne)
      · simp only [uncrossPart, hi, hj, ↓reduceDIte]
        exact disjoint_sdiff_self_right.mono_left
          (Finset.subset_biUnion_of_mem Y (eK ⟨i.1, hi⟩).2)
      · simp only [uncrossPart, hi, hj, ↓reduceDIte]
        exact disjoint_sdiff_self_left.mono_right
          (Finset.subset_biUnion_of_mem Y (eK ⟨j.1, hj⟩).2)
      · have hi_lt := i.isLt; have hj_lt := j.isLt
        exact False.elim (hij (Fin.ext (by omega)))
    · classical
      rw [Subsingleton.elim (Classical.decEq V) inferInstance]
      ext v; rw [Finset.mem_biUnion]; constructor
      · rintro ⟨i, _, hv⟩
        by_cases hi : i.1 < k - 1
        · simp only [uncrossPart, hi, ↓reduceDIte] at hv
          exact hY_sub_verts _ (hKs (eK ⟨i.1, hi⟩).2) hv
        · simp only [uncrossPart, hi, ↓reduceDIte] at hv
          exact (Finset.mem_sdiff.mp hv).1
      · intro hv
        by_cases hvU : v ∈ Ks.biUnion Y
        · rw [Finset.mem_biUnion] at hvU; rcases hvU with ⟨u, huK, hvu⟩
          let idx := eK.symm ⟨u, huK⟩
          refine ⟨⟨idx.1, by omega⟩, Finset.mem_univ _, ?_⟩
          simp only [uncrossPart, idx.isLt, ↓reduceDIte]
          have heq : (eK ⟨idx.1, idx.isLt⟩).1 = u := congrArg Subtype.val (eK.apply_symm_apply _)
          rwa [heq]
        · refine ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
          rw [hlast_eq]; exact Finset.mem_sdiff.mpr ⟨hv, hvU⟩
  exact ⟨hP, hsub_last⟩

private lemma mem_partitionCutEdges_uncrossPart_iff [DecidableEq V] {H : MultiHypergraph V E}
    {k : ℕ} (hk : 2 ≤ k) {S : Finset V} {A : V → Finset V} {Ks : Finset V}
    (hKcard : #Ks = k - 1) (hP : H.IsKPartition (uncrossPart H S A hKcard)) {e : E} :
    e ∈ H.partitionCutEdges (uncrossPart H S A hKcard) ↔
      ∃ u ∈ Ks, e ∈ H.cutEdges (A u \ uncrossingW S A) := by
  let eK : Fin (k - 1) ≃ Ks := (Ks.equivFin.trans (finCongr hKcard)).symm
  rw [H.mem_partitionCutEdges_iff_exists_mem_cutEdges hP]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hlt : i.1 < k - 1
    · simp only [uncrossPart, hlt, ↓reduceDIte] at hi
      exact ⟨(eK ⟨i.1, hlt⟩).1, (eK ⟨i.1, hlt⟩).2, hi⟩
    · have hi_lt := i.isLt
      have heq : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq, uncrossPart_last H hk S A hKcard, H.cutEdges_sdiff_verts] at hi
      rw [mem_cutEdges_iff] at hi
      rcases hi with ⟨he, ⟨x, hx, hxU⟩, ⟨y, hy, hyU⟩⟩
      rw [Finset.mem_biUnion] at hxU hyU; push Not at hyU
      rcases hxU with ⟨u, huK, hxu⟩
      exact ⟨u, huK, mem_cutEdges_iff.mpr ⟨he, ⟨x, hx, hxu⟩, ⟨y, hy, hyU u huK⟩⟩⟩
  · rintro ⟨u, huK, hu⟩
    let idx := eK.symm ⟨u, huK⟩
    refine ⟨⟨idx.1, by omega⟩, ?_⟩
    simp only [uncrossPart, idx.isLt, ↓reduceDIte]
    have heq : (eK ⟨idx.1, idx.isLt⟩).1 = u := congrArg Subtype.val (eK.apply_symm_apply _)
    rwa [heq]

private lemma sum_cutEdges_levelSet_eq [DecidableEq V] {H : MultiHypergraph V E}
    {S : Finset V} {A : V → Finset V} {e : E} (he : e ∈ H.edges)
    (hne : (H.inc e).Nonempty) :
    (∑ r ∈ Finset.Icc 3 #S, ind (e ∈ H.cutEdges (levelSet H S A r))) =
      (H.inc e).sup' hne (mult S A) - max 2 ((H.inc e).inf' hne (mult S A)) := by
  classical
  let M := (H.inc e).sup' hne (mult S A)
  let μ := (H.inc e).inf' hne (mult S A)
  have hM_le_S : M ≤ #S := Finset.sup'_le hne _ fun v _ ↦ Finset.card_filter_le S _
  have hfilter : (Finset.Icc 3 #S).filter (fun r ↦ e ∈ H.cutEdges (levelSet H S A r)) =
      Finset.Icc (max 2 μ + 1) M := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, mem_cutEdges_iff, mem_levelSet_iff]
    constructor
    · rintro ⟨⟨hr3, _⟩, _, ⟨v, hv, _, hvr⟩, ⟨w, hw, hwnot⟩⟩
      have hvw : mult S A w < r := by
        by_contra hle; exact hwnot ⟨H.inc_subset_verts he hw, le_of_not_gt hle⟩
      have hμ_le : μ ≤ mult S A w := Finset.inf'_le (mult S A) hw
      have hv_le : mult S A v ≤ M := Finset.le_sup' (mult S A) hv
      omega
    · rintro ⟨hr_lo, hr_hi⟩
      obtain ⟨v, hv, hvM⟩ := Finset.exists_mem_eq_sup' hne (mult S A)
      obtain ⟨w, hw, hwμ⟩ := Finset.exists_mem_eq_inf' hne (mult S A)
      refine ⟨⟨by omega, hr_hi.trans hM_le_S⟩, he,
        ⟨v, hv, H.inc_subset_verts he hv, by omega⟩, ⟨w, hw, fun h ↦ by omega⟩⟩
  have hsum : (∑ r ∈ Finset.Icc 3 #S, ind (e ∈ H.cutEdges (levelSet H S A r))) =
      #((Finset.Icc 3 #S).filter (fun r ↦ e ∈ H.cutEdges (levelSet H S A r))) := by
    rw [Finset.card_filter]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases h : e ∈ H.cutEdges (levelSet H S A r) <;> simp [ind_eq_one, ind_eq_zero, h]
  rw [hsum, hfilter, Nat.card_Icc]; omega

private lemma card_sdiff_ge_sub [DecidableEq V] (A B : Finset V) : #A - #B ≤ #(A \ B) := by
  have hle : #A ≤ #(A \ B ∪ B) := Finset.card_le_card fun x hx ↦
    if hxB : x ∈ B then Finset.mem_union_right _ hxB
    else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxB⟩)
  have hle2 := hle.trans (Finset.card_union_le (A \ B) B)
  omega

private lemma edgewise_case_zero [DecidableEq V] {H : MultiHypergraph V E} {S : Finset V}
    {A : V → Finset V} {k : ℕ} (hk : 2 ≤ k) {I J : Finset V} (hIS : I ⊆ S) (hJS : J ⊆ S)
    (hIcard : #I = k - 1) (hJcard : #J = k - 1)
    (hPI : H.IsKPartition (uncrossPart H S A hIcard))
    (hPJ : H.IsKPartition (uncrossPart H S A hJcard)) {e : E} (he : e ∈ H.edges)
    (hne : (H.inc e).Nonempty)
    (hT0 : S.filter (fun u ↦ (H.inc e ∩ (A u \ uncrossingW S A)).Nonempty) = ∅) :
    ((H.inc e).sup' hne (mult S A) - max 2 ((H.inc e).inf' hne (mult S A))) +
        ind (e ∈ H.partitionCutEdges (uncrossPart H S A hIcard)) +
        ind (e ∈ H.partitionCutEdges (uncrossPart H S A hJcard)) +
        2 * ind ((H.inc e ∩ uncrossingW S A).Nonempty ∧ (H.inc e ∩ uncrossingZ H S A).Nonempty ∧
          H.inc e ⊆ uncrossingW S A ∪ uncrossingZ H S A) ≤
      ∑ u ∈ S, ind (e ∈ H.cutEdges (A u)) := by
  classical
  have hsum_A : (∑ u ∈ S, ind (e ∈ H.cutEdges (A u))) =
      #(S.filter fun u ↦ e ∈ H.cutEdges (A u)) := by
    rw [Finset.card_filter]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h : e ∈ H.cutEdges (A u) <;> simp [ind_eq_one, ind_eq_zero, h]
  rw [hsum_A]
  let M := (H.inc e).sup' hne (mult S A)
  let μ := (H.inc e).inf' hne (mult S A)
  obtain ⟨vMax, hvMax, hvMax_eq⟩ := Finset.exists_mem_eq_sup' hne (mult S A)
  obtain ⟨vMin, hvMin, hvMin_eq⟩ := Finset.exists_mem_eq_inf' hne (mult S A)
  let KMax := S.filter fun u ↦ vMax ∈ A u
  let KMin := S.filter fun u ↦ vMin ∈ A u
  have hKMax : #KMax = M := hvMax_eq.symm
  have hKMin : #KMin = μ := hvMin_eq.symm
  have hcut_Y_mem : ∀ u ∈ S, e ∈ H.cutEdges (A u \ uncrossingW S A) → False := fun u hu hcut ↦ by
    rcases (mem_cutEdges_iff.mp hcut).2.1 with ⟨x, hx, hxu⟩
    have hmem : u ∈ S.filter fun u ↦ (H.inc e ∩ (A u \ uncrossingW S A)).Nonempty :=
      Finset.mem_filter.mpr ⟨hu, ⟨x, Finset.mem_inter.mpr ⟨hx, hxu⟩⟩⟩
    rw [hT0] at hmem; exact Finset.notMem_empty _ hmem
  have hPI_not : e ∉ H.partitionCutEdges (uncrossPart H S A hIcard) := fun h ↦ by
    obtain ⟨u, huI, hcut⟩ := (mem_partitionCutEdges_uncrossPart_iff hk hIcard hPI).mp h
    exact hcut_Y_mem u (hIS huI) hcut
  have hPJ_not : e ∉ H.partitionCutEdges (uncrossPart H S A hJcard) := fun h ↦ by
    obtain ⟨u, huJ, hcut⟩ := (mem_partitionCutEdges_uncrossPart_iff hk hJcard hPJ).mp h
    exact hcut_Y_mem u (hJS huJ) hcut
  rw [ind_eq_zero hPI_not, ind_eq_zero hPJ_not, add_zero, add_zero]
  have hnot1 : ∀ v ∈ H.inc e, mult S A v ≠ 1 := fun v hv hm ↦ by
    obtain ⟨u, huS, hvu⟩ := exists_mem_sdiff_uncrossingW_of_mult_eq_one hm
    have hmem : u ∈ S.filter fun u ↦ (H.inc e ∩ (A u \ uncrossingW S A)).Nonempty :=
      Finset.mem_filter.mpr ⟨huS, ⟨v, Finset.mem_inter.mpr ⟨hv, hvu⟩⟩⟩
    rw [hT0] at hmem; exact Finset.notMem_empty _ hmem
  by_cases hμ0 : μ = 0
  · have hvMin_not : ∀ u ∈ S, vMin ∉ A u := fun u hu hmem ↦ by
      have : 1 ≤ mult S A vMin := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hmem⟩⟩
      omega
    have hsub : KMax ⊆ S.filter fun u ↦ e ∈ H.cutEdges (A u) := fun u hu ↦ by
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, mem_cutEdges_iff.mpr ⟨he, ⟨vMax, hvMax, hu.2⟩, ⟨vMin, hvMin, hvMin_not u hu.1⟩⟩⟩
    have hle_M : M ≤ #(S.filter fun u ↦ e ∈ H.cutEdges (A u)) :=
      hKMax ▸ Finset.card_le_card hsub
    by_cases hex : (H.inc e ∩ uncrossingW S A).Nonempty ∧
        (H.inc e ∩ uncrossingZ H S A).Nonempty ∧ H.inc e ⊆ uncrossingW S A ∪ uncrossingZ H S A
    · obtain ⟨w, hw⟩ := hex.1
      rw [Finset.mem_inter, mem_uncrossingW_iff_two_le_mult] at hw
      have h2M : 2 ≤ M := hw.2.trans (Finset.le_sup' (mult S A) hw.1)
      rw [ind_eq_one hex]; omega
    · rw [ind_eq_zero hex]; omega
  · have h1 : μ ≠ 1 := by
      change (H.inc e).inf' hne (mult S A) ≠ 1; rw [hvMin_eq]; exact hnot1 vMin hvMin
    have hμ2 : 2 ≤ μ := by omega
    have hno_Z : ¬ (H.inc e ∩ uncrossingZ H S A).Nonempty := by
      rintro ⟨z, hz⟩
      rw [Finset.mem_inter, mem_uncrossingZ_iff_mult_eq_zero] at hz
      have hle : μ ≤ mult S A z := Finset.inf'_le (mult S A) hz.1
      omega
    have hex_false : ¬ ((H.inc e ∩ uncrossingW S A).Nonempty ∧
        (H.inc e ∩ uncrossingZ H S A).Nonempty ∧ H.inc e ⊆ uncrossingW S A ∪ uncrossingZ H S A) :=
      fun h ↦ hno_Z h.2.1
    rw [ind_eq_zero hex_false, mul_zero, add_zero]
    have hsub : KMax \ KMin ⊆ S.filter fun u ↦ e ∈ H.cutEdges (A u) := fun u hu ↦ by
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hu
      exact Finset.mem_filter.mpr ⟨hu.1.1, mem_cutEdges_iff.mpr
        ⟨he, ⟨vMax, hvMax, hu.1.2⟩, ⟨vMin, hvMin, fun h ↦ hu.2 ⟨hu.1.1, h⟩⟩⟩⟩
    have hcard : M - μ ≤ #(KMax \ KMin) := by
      rw [← hKMax, ← hKMin]; exact card_sdiff_ge_sub KMax KMin
    have hcard2 := hcard.trans (Finset.card_le_card hsub)
    omega

private lemma edgewise_uncrossing_ineq [DecidableEq V] {H : MultiHypergraph V E}
    {S : Finset V} {A : V → Finset V} {k : ℕ} (hk : 2 ≤ k) {I J : Finset V}
    (hIS : I ⊆ S) (hJS : J ⊆ S) (hIJ : Disjoint I J) (hIcard : #I = k - 1)
    (hJcard : #J = k - 1) (hPI : H.IsKPartition (uncrossPart H S A hIcard))
    (hPJ : H.IsKPartition (uncrossPart H S A hJcard)) {e : E} (he : e ∈ H.edges) :
    (∑ r ∈ Finset.Icc 3 #S, ind (e ∈ H.cutEdges (levelSet H S A r))) +
        ind (e ∈ H.partitionCutEdges (uncrossPart H S A hIcard)) +
        ind (e ∈ H.partitionCutEdges (uncrossPart H S A hJcard)) +
        2 * ind ((H.inc e ∩ uncrossingW S A).Nonempty ∧
          (H.inc e ∩ uncrossingZ H S A).Nonempty ∧
          H.inc e ⊆ uncrossingW S A ∪ uncrossingZ H S A) ≤
      ∑ u ∈ S, ind (e ∈ H.cutEdges (A u)) := by
  classical
  let W := uncrossingW S A
  let Z := uncrossingZ H S A
  let Y : V → Finset V := fun u ↦ A u \ W
  have hsum_A : (∑ u ∈ S, ind (e ∈ H.cutEdges (A u))) =
      #(S.filter fun u ↦ e ∈ H.cutEdges (A u)) := by
    rw [Finset.card_filter]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h : e ∈ H.cutEdges (A u) <;> simp [ind_eq_one, ind_eq_zero, h]
  have hcut_A : ∀ u, ∀ x ∈ H.inc e, x ∈ A u → ∀ y ∈ H.inc e, y ∉ A u →
      e ∈ H.cutEdges (A u) :=
    fun u x hx hxu y hy hyu ↦ mem_cutEdges_iff.mpr ⟨he, ⟨x, hx, hxu⟩, ⟨y, hy, hyu⟩⟩
  by_cases hne : (H.inc e).Nonempty
  · rw [sum_cutEdges_levelSet_eq he hne]
    let T₁ := S.filter fun u ↦ (H.inc e ∩ Y u).Nonempty
    by_cases hT0 : T₁ = ∅
    · exact edgewise_case_zero hk hIS hJS hIcard hJcard hPI hPJ he hne hT0
    · rw [hsum_A]
      let M := (H.inc e).sup' hne (mult S A)
      let μ := (H.inc e).inf' hne (mult S A)
      obtain ⟨vMax, hvMax, hvMax_eq⟩ := Finset.exists_mem_eq_sup' hne (mult S A)
      let KMax := S.filter fun u ↦ vMax ∈ A u
      have hKMax : #KMax = M := hvMax_eq.symm
      obtain ⟨u₀, hu₀T⟩ := Finset.nonempty_iff_ne_empty.mpr hT0
      have hu₀_mem := Finset.mem_filter.mp hu₀T
      obtain ⟨w₀, hw₀⟩ := hu₀_mem.2
      rw [Finset.mem_inter] at hw₀
      have hw₀_mult := (mult_eq_one_of_mem_sdiff_uncrossingW hu₀_mem.1 hw₀.2).1
      have hw₀_not := (mult_eq_one_of_mem_sdiff_uncrossingW hu₀_mem.1 hw₀.2).2
      have hμ_le : μ ≤ 1 := by have := Finset.inf'_le (mult S A) hw₀.1; omega
      have hex_false : ¬ ((H.inc e ∩ W).Nonempty ∧ (H.inc e ∩ Z).Nonempty ∧ H.inc e ⊆ W ∪ Z) := by
        rintro ⟨_, _, hsub⟩
        rcases Finset.mem_union.mp (hsub hw₀.1) with hW | hZ
        · exact (Finset.mem_sdiff.mp hw₀.2).2 hW
        · have := (mem_uncrossingZ_iff_mult_eq_zero.mp hZ).2; omega
      rw [ind_eq_zero hex_false, mul_zero, add_zero]
      have hPI_iff := mem_partitionCutEdges_uncrossPart_iff hk hIcard hPI (e := e)
      have hPJ_iff := mem_partitionCutEdges_uncrossPart_iff hk hJcard hPJ (e := e)
      have hcut_Y_mem_T1 : ∀ u ∈ S, e ∈ H.cutEdges (Y u) → u ∈ T₁ := fun u hu hcut ↦ by
        rcases (mem_cutEdges_iff.mp hcut).2.1 with ⟨x, hx, hxu⟩
        exact Finset.mem_filter.mpr ⟨hu, ⟨x, Finset.mem_inter.mpr ⟨hx, hxu⟩⟩⟩
      by_cases hT1 : #T₁ = 1
      · obtain ⟨u₁, hu₁⟩ := Finset.card_eq_one.mp hT1
        have hu₀_eq : u₀ = u₁ := Finset.mem_singleton.mp (hu₁ ▸ hu₀T)
        subst hu₀_eq
        have hpart_le : ind (e ∈ H.partitionCutEdges (uncrossPart H S A hIcard)) +
            ind (e ∈ H.partitionCutEdges (uncrossPart H S A hJcard)) ≤ 1 := by
          by_contra hgt
          have hI : e ∈ H.partitionCutEdges (uncrossPart H S A hIcard) := by
            by_contra hni; rw [ind_eq_zero hni] at hgt
            have := ind_le_one (e ∈ H.partitionCutEdges (uncrossPart H S A hJcard)); omega
          have hJ : e ∈ H.partitionCutEdges (uncrossPart H S A hJcard) := by
            by_contra hnj; rw [ind_eq_zero hnj] at hgt
            have := ind_le_one (e ∈ H.partitionCutEdges (uncrossPart H S A hIcard)); omega
          obtain ⟨a, haI, ha⟩ := hPI_iff.mp hI
          obtain ⟨b, hbJ, hb⟩ := hPJ_iff.mp hJ
          have ha_eq : a = u₀ := Finset.mem_singleton.mp (hu₁ ▸ hcut_Y_mem_T1 a (hIS haI) ha)
          have hb_eq : b = u₀ := Finset.mem_singleton.mp (hu₁ ▸ hcut_Y_mem_T1 b (hJS hbJ) hb)
          exact Finset.disjoint_left.mp hIJ (ha_eq ▸ haI) (hb_eq ▸ hbJ)
        have hsub : KMax \ {u₀} ⊆ S.filter fun u ↦ e ∈ H.cutEdges (A u) := fun u hu ↦ by
          rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_filter] at hu
          exact Finset.mem_filter.mpr
            ⟨hu.1.1, hcut_A u vMax hvMax hu.1.2 w₀ hw₀.1 (hw₀_not u hu.1.1 hu.2)⟩
        have hK_ge : M - 1 ≤ #(S.filter fun u ↦ e ∈ H.cutEdges (A u)) := by
          have hcard : M - 1 ≤ #(KMax \ {u₀}) := by
            rw [← hKMax, ← Finset.card_singleton u₀]; exact card_sdiff_ge_sub KMax {u₀}
          exact hcard.trans (Finset.card_le_card hsub)
        by_cases hM2 : 2 ≤ M
        · omega
        · have hM1 : M = 1 := by have : 1 ≤ M := hw₀_mult ▸ Finset.le_sup' (mult S A) hw₀.1; omega
          by_cases hpart0 : ind (e ∈ H.partitionCutEdges (uncrossPart H S A hIcard)) +
              ind (e ∈ H.partitionCutEdges (uncrossPart H S A hJcard)) = 0
          · omega
          · have hdisj_or : e ∈ H.partitionCutEdges (uncrossPart H S A hIcard) ∨
                e ∈ H.partitionCutEdges (uncrossPart H S A hJcard) := by
              by_contra hnot; push Not at hnot
              rw [ind_eq_zero hnot.1, ind_eq_zero hnot.2] at hpart0; omega
            have hex_cut : e ∈ H.cutEdges (Y u₀) := by
              rcases hdisj_or with hI | hJ
              · obtain ⟨a, haI, ha⟩ := hPI_iff.mp hI
                exact (Finset.mem_singleton.mp (hu₁ ▸ hcut_Y_mem_T1 a (hIS haI) ha)) ▸ ha
              · obtain ⟨b, hbJ, hb⟩ := hPJ_iff.mp hJ
                exact (Finset.mem_singleton.mp (hu₁ ▸ hcut_Y_mem_T1 b (hJS hbJ) hb)) ▸ hb
            obtain ⟨y, hy, hy_not⟩ := (mem_cutEdges_iff.mp hex_cut).2.2
            have hyW : y ∉ W := fun hW ↦ by
              have h2 := mem_uncrossingW_iff_two_le_mult.mp hW
              have hle : mult S A y ≤ M := Finset.le_sup' (mult S A) hy
              omega
            have hyA : y ∉ A u₀ := fun hA ↦ hy_not (Finset.mem_sdiff.mpr ⟨hA, hyW⟩)
            have h1_le : 1 ≤ #(S.filter fun u ↦ e ∈ H.cutEdges (A u)) :=
              Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr
                ⟨hu₀_mem.1, hcut_A u₀ w₀ hw₀.1 (Finset.mem_sdiff.mp hw₀.2).1 y hy hyA⟩⟩
            omega
      · have hT2 : 2 ≤ #T₁ := by have : 1 ≤ #T₁ := Finset.card_pos.mpr ⟨u₀, hu₀T⟩; omega
        have huT_cut : ∀ u ∈ T₁, e ∈ H.cutEdges (A u) := fun u huT ↦ by
          have huS := (Finset.mem_filter.mp huT).1
          obtain ⟨x, hx⟩ := (Finset.mem_filter.mp huT).2; rw [Finset.mem_inter] at hx
          obtain ⟨a, haT, b, hbT, hab⟩ := Finset.one_lt_card.mp hT2
          obtain ⟨u', hu'T, hne⟩ : ∃ u' ∈ T₁, u' ≠ u :=
            if hua : u = a then ⟨b, hbT, hua ▸ hab.symm⟩ else ⟨a, haT, fun h ↦ hua h.symm⟩
          obtain ⟨x', hx'⟩ := (Finset.mem_filter.mp hu'T).2; rw [Finset.mem_inter] at hx'
          have hx'_not := (mult_eq_one_of_mem_sdiff_uncrossingW
            (Finset.mem_filter.mp hu'T).1 hx'.2).2 u huS hne.symm
          exact hcut_A u x hx.1 (Finset.mem_sdiff.mp hx.2).1 x' hx'.1 hx'_not
        have hsub : T₁ ∪ KMax ⊆ S.filter fun u ↦ e ∈ H.cutEdges (A u) := fun u hu ↦ by
          rcases Finset.mem_union.mp hu with huT | huK
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp huT).1, huT_cut u huT⟩
          · have huS := (Finset.mem_filter.mp huK).1
            by_cases huT : u ∈ T₁
            · exact Finset.mem_filter.mpr ⟨huS, huT_cut u huT⟩
            · obtain ⟨u', hu'T⟩ := Finset.card_pos.mp (by omega : 0 < #T₁)
              obtain ⟨x', hx'⟩ := (Finset.mem_filter.mp hu'T).2; rw [Finset.mem_inter] at hx'
              have hx'_not := (mult_eq_one_of_mem_sdiff_uncrossingW
                (Finset.mem_filter.mp hu'T).1 hx'.2).2 u huS (fun h ↦ huT (h ▸ hu'T))
              exact Finset.mem_filter.mpr
                ⟨huS, hcut_A u vMax hvMax (Finset.mem_filter.mp huK).2 x' hx'.1 hx'_not⟩
        have h2_le : 2 ≤ #(S.filter fun u ↦ e ∈ H.cutEdges (A u)) :=
          hT2.trans (Finset.card_le_card (Finset.subset_union_left.trans hsub))
        have hM_le : M ≤ #(S.filter fun u ↦ e ∈ H.cutEdges (A u)) :=
          hKMax ▸ Finset.card_le_card (Finset.subset_union_right.trans hsub)
        have hI1 := ind_le_one (e ∈ H.partitionCutEdges (uncrossPart H S A hIcard))
        have hJ1 := ind_le_one (e ∈ H.partitionCutEdges (uncrossPart H S A hJcard))
        omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hnot_cut : ∀ X, e ∉ H.cutEdges X := fun X h ↦ by
      rcases (mem_cutEdges_iff.mp h).2.1 with ⟨v, hv, _⟩
      rw [hne] at hv; exact Finset.notMem_empty _ hv
    have hnot_part : ∀ {m : ℕ} (P : Fin m → Finset V), e ∉ H.partitionCutEdges P :=
      fun P h ↦ by
        rcases (mem_partitionCutEdges_iff.mp h).2 with ⟨_, _, _, ⟨v, hv, _⟩, _⟩
        rw [hne] at hv; exact Finset.notMem_empty _ hv
    have hnot_ex : ¬ ((H.inc e ∩ uncrossingW S A).Nonempty ∧
        (H.inc e ∩ uncrossingZ H S A).Nonempty ∧
        H.inc e ⊆ uncrossingW S A ∪ uncrossingZ H S A) := by
      rintro ⟨⟨v, hv⟩, _⟩; rw [Finset.mem_inter, hne] at hv; exact Finset.notMem_empty _ hv.1
    have hsumL : (∑ r ∈ Finset.Icc 3 #S, ind (e ∈ H.cutEdges (levelSet H S A r))) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ ind_eq_zero (hnot_cut _)
    have hsumR : (∑ u ∈ S, ind (e ∈ H.cutEdges (A u))) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ ind_eq_zero (hnot_cut _)
    rw [hsumL, hsumR, ind_eq_zero (hnot_part _), ind_eq_zero (hnot_part _), ind_eq_zero hnot_ex]

private lemma exists_two_partitions_uncrossing [DecidableEq V] [AddCommMonoid K] [LinearOrder K]
    [IsOrderedCancelAddMonoid K] (H : MultiHypergraph V E) {c : E → K}
    (hc : ∀ e ∈ H.edges, 0 ≤ c e) {k : ℕ} (hk : 2 ≤ k) {R U : Finset V}
    (hR_ne : R.Nonempty) (hRU : R ⊂ U) (hUV : U ⊂ H.verts) {S : Finset V}
    (hSU : S ⊆ U \ R) (hkS : 2 * k - 2 ≤ #S) {A : V → Finset V}
    (hAmin : ∀ u ∈ S, H.IsMinTerminalCut c (H.verts \ U) ((S ∪ R) \ {u}) (A u))
    (huniq : ∀ u ∈ S, u ∈ A u ∧ ∀ v ∈ S, v ≠ u → u ∉ A v) :
    ∃ P₁ P₂ : Fin k → Finset V,
      H.IsKPartition P₁ ∧ H.IsKPartition P₂ ∧
      H.verts \ U ⊂ P₁ ⟨k - 1, by omega⟩ ∧
      H.verts \ U ⊂ P₂ ⟨k - 1, by omega⟩ ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b →
        H.partitionCutVal c P₁ + H.partitionCutVal c P₂ +
          (∑ e ∈ H.edges,
            @ite _ ((H.inc e ∩ uncrossingW S A).Nonempty ∧
                (H.inc e ∩ uncrossingZ H S A).Nonempty ∧
                H.inc e ⊆ uncrossingW S A ∪ uncrossingZ H S A)
              (Classical.dec _) (2 • c e) 0) ≤
          H.cutVal c (A a) + H.cutVal c (A b)) := by
  classical
  have hk1_le : k - 1 ≤ #S := by omega
  obtain ⟨I, hIS, hIcard⟩ := Finset.exists_subset_card_eq hk1_le
  have hk1_sdiff : k - 1 ≤ #(S \ I) := by rw [Finset.card_sdiff_of_subset hIS, hIcard]; omega
  obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hk1_sdiff
  have hJS : J ⊆ S := hJsub.trans Finset.sdiff_subset
  have hIJ : Disjoint I J := disjoint_sdiff_self_right.mono_right hJsub
  let P₁ := uncrossPart H S A hIcard
  let P₂ := uncrossPart H S A hJcard
  have h2S : 2 ≤ #S := by omega
  obtain ⟨hP₁, hsub₁⟩ := isKPartition_uncrossPart hk hR_ne hRU hUV hSU h2S hAmin huniq hIS hIcard
  obtain ⟨hP₂, hsub₂⟩ := isKPartition_uncrossPart hk hR_ne hRU hUV hSU h2S hAmin huniq hJS hJcard
  refine ⟨P₁, P₂, hP₁, hP₂, hsub₁, hsub₂, fun a ha b hb hab ↦ ?_⟩
  have hedge : ∀ e ∈ H.edges,
      (∑ r ∈ Finset.Icc 3 #S,
          @ite _ (e ∈ H.cutEdges (levelSet H S A r)) (Classical.dec _) (c e) 0) +
        (@ite _ (e ∈ H.partitionCutEdges P₁) (Classical.dec _) (c e) 0) +
        (@ite _ (e ∈ H.partitionCutEdges P₂) (Classical.dec _) (c e) 0) +
        (@ite _ ((H.inc e ∩ uncrossingW S A).Nonempty ∧
            (H.inc e ∩ uncrossingZ H S A).Nonempty ∧
            H.inc e ⊆ uncrossingW S A ∪ uncrossingZ H S A)
          (Classical.dec _) (2 • c e) 0) ≤
        ∑ u ∈ S, @ite _ (e ∈ H.cutEdges (A u)) (Classical.dec _) (c e) 0 := by
    intro e he
    have hnsmul := nsmul_le_nsmul_left (hc e he)
      (edgewise_uncrossing_ineq hk hIS hJS hIJ hIcard hJcard hP₁ hP₂ he)
    simp only [add_nsmul, sum_nsmul_right, ind_nsmul] at hnsmul
    have hex_eq : (2 * ind ((H.inc e ∩ uncrossingW S A).Nonempty ∧
          (H.inc e ∩ uncrossingZ H S A).Nonempty ∧
          H.inc e ⊆ uncrossingW S A ∪ uncrossingZ H S A)) • c e =
        @ite _ ((H.inc e ∩ uncrossingW S A).Nonempty ∧
          (H.inc e ∩ uncrossingZ H S A).Nonempty ∧
          H.inc e ⊆ uncrossingW S A ∪ uncrossingZ H S A) (Classical.dec _) (2 • c e) 0 := by
      rw [Subsingleton.elim (Classical.dec _) inferInstance]
      by_cases hex : (H.inc e ∩ uncrossingW S A).Nonempty ∧
          (H.inc e ∩ uncrossingZ H S A).Nonempty ∧
          H.inc e ⊆ uncrossingW S A ∪ uncrossingZ H S A
      · rw [ind_eq_one hex, mul_one, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hex)]
      · rw [ind_eq_zero hex, mul_zero, zero_nsmul,
          ite_eq_right_iff.mpr fun hp ↦ False.elim (hex hp)]
    rwa [hex_eq] at hnsmul
  have hsum := Finset.sum_le_sum hedge
  simp only [Finset.sum_add_distrib] at hsum
  rw [Finset.sum_comm (s := H.edges) (t := Finset.Icc 3 #S),
    Finset.sum_comm (s := H.edges) (t := S)] at hsum
  simp_rw [← cutVal_eq_sum_edges_ite, ← partitionCutVal_eq_sum_edges_ite] at hsum
  have hS_ab : #{a, b} = 2 := Finset.card_pair hab
  have hab_sub : {a, b} ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
  have hL_ge : ∑ u ∈ S \ {a, b}, H.cutVal c (A u) ≤
      ∑ r ∈ Finset.Icc 3 #S, H.cutVal c (levelSet H S A r) := by
    by_cases hSab : (S \ {a, b}).Nonempty
    · let M := (S \ {a, b}).sup' hSab fun u ↦ H.cutVal c (A u)
      have hcard_eq : #(S \ {a, b}) = #(Finset.Icc 3 #S) := by
        rw [Finset.card_sdiff_of_subset hab_sub, hS_ab, Nat.card_Icc]; omega
      have h1 : ∑ u ∈ S \ {a, b}, H.cutVal c (A u) ≤ #(S \ {a, b}) • M :=
        Finset.sum_le_card_nsmul _ _ _ fun u hu ↦
          Finset.le_sup' (fun w ↦ H.cutVal c (A w)) hu
      have h2 : #(Finset.Icc 3 #S) • M ≤
          ∑ r ∈ Finset.Icc 3 #S, H.cutVal c (levelSet H S A r) := by
        refine Finset.card_nsmul_le_sum _ _ _ fun r hr ↦ ?_
        rw [Finset.mem_Icc] at hr
        exact Finset.sup'_le hSab _ fun u hu ↦
          cutVal_le_levelSet hSU hAmin huniq (by omega) hr.2 (Finset.sdiff_subset hu)
      exact h1.trans (hcard_eq ▸ h2)
    · rw [Finset.not_nonempty_iff_eq_empty] at hSab
      have hcard0 : #(S \ {a, b}) = 0 := by rw [hSab, Finset.card_empty]
      rw [Finset.card_sdiff_of_subset hab_sub, hS_ab] at hcard0
      have hIcc0 : Finset.Icc 3 #S = ∅ := Finset.Icc_eq_empty (by omega)
      simp [hSab, hIcc0]
  have hsplit : ∑ u ∈ S, H.cutVal c (A u) =
      (∑ u ∈ S \ {a, b}, H.cutVal c (A u)) + (H.cutVal c (A a) + H.cutVal c (A b)) := by
    rw [← Finset.sum_sdiff hab_sub, Finset.sum_pair hab, add_comm]
  rw [hsplit] at hsum
  have hsum2 : (∑ u ∈ S \ {a, b}, H.cutVal c (A u)) +
      (H.partitionCutVal c P₁ + H.partitionCutVal c P₂ +
        ∑ e ∈ H.edges, @ite _ ((H.inc e ∩ uncrossingW S A).Nonempty ∧
          (H.inc e ∩ uncrossingZ H S A).Nonempty ∧
          H.inc e ⊆ uncrossingW S A ∪ uncrossingZ H S A) (Classical.dec _) (2 • c e) 0) ≤
      (∑ u ∈ S \ {a, b}, H.cutVal c (A u)) + (H.cutVal c (A a) + H.cutVal c (A b)) :=
    (add_le_add_left hL_ge _).trans (by simpa only [add_assoc] using hsum)
  exact le_of_add_le_add_left hsum2

/-- **Weighted Hypergraph Partition Uncrossing.** Given `2k - 2 ≤ #S` minimum terminal cuts
`A u` isolating distinct vertices `u ∈ S ⊆ U \ R` from `(S ∪ R) \ {u}`, there exists a
`k`-partition `P` with `H.verts \ U ⊂ P (k - 1)` whose doubled cut weight is at most
`H.cutVal c (A a) + H.cutVal c (A b)` for every distinct `a, b ∈ S`. -/
theorem exists_isKPartition_cutVal_le_uncrossing [DecidableEq V] [AddCommMonoid K]
    [LinearOrder K] [IsOrderedCancelAddMonoid K] (H : MultiHypergraph V E) {c : E → K}
    (hc : ∀ e ∈ H.edges, 0 ≤ c e) {k : ℕ} (hk : 2 ≤ k) {R U : Finset V}
    (hR_ne : R.Nonempty) (hRU : R ⊂ U) (hUV : U ⊂ H.verts) {S : Finset V}
    (hSU : S ⊆ U \ R) (hkS : 2 * k - 2 ≤ #S) {A : V → Finset V}
    (hAmin : ∀ u ∈ S, H.IsMinTerminalCut c (H.verts \ U) ((S ∪ R) \ {u}) (A u))
    (huniq : ∀ u ∈ S, u ∈ A u ∧ ∀ v ∈ S, v ≠ u → u ∉ A v) :
    ∃ P : Fin k → Finset V,
      H.IsKPartition P ∧
      H.verts \ U ⊂ P ⟨k - 1, by omega⟩ ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
        H.partitionCutVal c P + H.partitionCutVal c P ≤ H.cutVal c (A a) + H.cutVal c (A b) := by
  obtain ⟨P₁, P₂, hP₁, hP₂, hsub₁, hsub₂, hbound⟩ :=
    exists_two_partitions_uncrossing H hc hk hR_ne hRU hUV hSU hkS hAmin huniq
  have hnonneg : 0 ≤ ∑ e ∈ H.edges,
      @ite _ ((H.inc e ∩ uncrossingW S A).Nonempty ∧
        (H.inc e ∩ uncrossingZ H S A).Nonempty ∧
        H.inc e ⊆ uncrossingW S A ∪ uncrossingZ H S A) (Classical.dec _) (2 • c e) 0 := by
    refine Finset.sum_nonneg fun e he ↦ ?_
    split_ifs
    · exact nsmul_nonneg (hc e he) 2
    · exact le_rfl
  by_cases hle : H.partitionCutVal c P₁ ≤ H.partitionCutVal c P₂
  · refine ⟨P₁, hP₁, hsub₁, fun a ha b hb hab ↦ ?_⟩
    calc H.partitionCutVal c P₁ + H.partitionCutVal c P₁
        ≤ H.partitionCutVal c P₁ + H.partitionCutVal c P₂ := add_le_add_right hle _
      _ ≤ H.partitionCutVal c P₁ + H.partitionCutVal c P₂ + _ := le_add_of_nonneg_right hnonneg
      _ ≤ H.cutVal c (A a) + H.cutVal c (A b) := hbound a ha b hb hab
  · refine ⟨P₂, hP₂, hsub₂, fun a ha b hb hab ↦ ?_⟩
    have hlt := lt_of_not_ge hle
    calc H.partitionCutVal c P₂ + H.partitionCutVal c P₂
        ≤ H.partitionCutVal c P₁ + H.partitionCutVal c P₂ := add_le_add_left hlt.le _
      _ ≤ H.partitionCutVal c P₁ + H.partitionCutVal c P₂ + _ := le_add_of_nonneg_right hnonneg
      _ ≤ H.cutVal c (A a) + H.cutVal c (A b) := hbound a ha b hb hab

/-- **Strict Weighted Hypergraph Partition Uncrossing.** Under the hypotheses of
`exists_isKPartition_cutVal_le_uncrossing`, if some positive-weight hyperedge crosses between
`uncrossingW S A` and `uncrossingZ H S A` inside `uncrossingW S A ∪ uncrossingZ H S A`, then
the partition uncrossing inequality is strict. -/
theorem exists_isKPartition_cutVal_lt_uncrossing [DecidableEq V] [AddCommMonoid K]
    [LinearOrder K] [IsOrderedCancelAddMonoid K] (H : MultiHypergraph V E) {c : E → K}
    (hc : ∀ e ∈ H.edges, 0 ≤ c e) {k : ℕ} (hk : 2 ≤ k) {R U : Finset V}
    (hR_ne : R.Nonempty) (hRU : R ⊂ U) (hUV : U ⊂ H.verts) {S : Finset V}
    (hSU : S ⊆ U \ R) (hkS : 2 * k - 2 ≤ #S) {A : V → Finset V}
    (hAmin : ∀ u ∈ S, H.IsMinTerminalCut c (H.verts \ U) ((S ∪ R) \ {u}) (A u))
    (huniq : ∀ u ∈ S, u ∈ A u ∧ ∀ v ∈ S, v ≠ u → u ∉ A v)
    (hex : ∃ e ∈ H.edges, 0 < c e ∧ (H.inc e ∩ uncrossingW S A).Nonempty ∧
      (H.inc e ∩ uncrossingZ H S A).Nonempty ∧
      H.inc e ⊆ uncrossingW S A ∪ uncrossingZ H S A) :
    ∃ P : Fin k → Finset V,
      H.IsKPartition P ∧
      H.verts \ U ⊂ P ⟨k - 1, by omega⟩ ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
        H.partitionCutVal c P + H.partitionCutVal c P < H.cutVal c (A a) + H.cutVal c (A b) := by
  classical
  obtain ⟨P₁, P₂, hP₁, hP₂, hsub₁, hsub₂, hbound⟩ :=
    exists_two_partitions_uncrossing H hc hk hR_ne hRU hUV hSU hkS hAmin huniq
  obtain ⟨e₀, he₀, hc₀, hW₀, hZ₀, hWZ₀⟩ := hex
  let extra := ∑ e ∈ H.edges,
    @ite _ ((H.inc e ∩ uncrossingW S A).Nonempty ∧
      (H.inc e ∩ uncrossingZ H S A).Nonempty ∧
      H.inc e ⊆ uncrossingW S A ∪ uncrossingZ H S A) (Classical.dec _) (2 • c e) 0
  have hpos : 0 < extra := by
    refine Finset.sum_pos' (fun e he ↦ ?_) ⟨e₀, he₀, ?_⟩
    · rw [Subsingleton.elim (Classical.dec _) inferInstance]
      split_ifs
      · exact nsmul_nonneg (hc e he) 2
      · exact le_rfl
    · rw [Subsingleton.elim (Classical.dec _) inferInstance,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hW₀, hZ₀, hWZ₀⟩), two_nsmul]
      exact add_pos hc₀ hc₀
  by_cases hle : H.partitionCutVal c P₁ ≤ H.partitionCutVal c P₂
  · refine ⟨P₁, hP₁, hsub₁, fun a ha b hb hab ↦ ?_⟩
    calc H.partitionCutVal c P₁ + H.partitionCutVal c P₁
        ≤ H.partitionCutVal c P₁ + H.partitionCutVal c P₂ := add_le_add_right hle _
      _ < H.partitionCutVal c P₁ + H.partitionCutVal c P₂ + extra := lt_add_of_pos_right _ hpos
      _ ≤ H.cutVal c (A a) + H.cutVal c (A b) := hbound a ha b hb hab
  · refine ⟨P₂, hP₂, hsub₂, fun a ha b hb hab ↦ ?_⟩
    have hlt := lt_of_not_ge hle
    calc H.partitionCutVal c P₂ + H.partitionCutVal c P₂
        ≤ H.partitionCutVal c P₁ + H.partitionCutVal c P₂ := add_le_add_left hlt.le _
      _ < H.partitionCutVal c P₁ + H.partitionCutVal c P₂ + extra := lt_add_of_pos_right _ hpos
      _ ≤ H.cutVal c (A a) + H.cutVal c (A b) := hbound a ha b hb hab

/-- Unit-weight cardinality specialization of `exists_isKPartition_cutVal_le_uncrossing`. -/
theorem exists_isKPartition_cutCard_le_uncrossing [DecidableEq V] (H : MultiHypergraph V E)
    {k : ℕ} (hk : 2 ≤ k) {R U : Finset V} (hR_ne : R.Nonempty) (hRU : R ⊂ U)
    (hUV : U ⊂ H.verts) {S : Finset V} (hSU : S ⊆ U \ R) (hkS : 2 * k - 2 ≤ #S)
    {A : V → Finset V}
    (hAmin : ∀ u ∈ S,
      H.IsMinTerminalCut (fun _ ↦ (1 : ℕ)) (H.verts \ U) ((S ∪ R) \ {u}) (A u))
    (huniq : ∀ u ∈ S, u ∈ A u ∧ ∀ v ∈ S, v ≠ u → u ∉ A v) :
    ∃ P : Fin k → Finset V,
      H.IsKPartition P ∧
      H.verts \ U ⊂ P ⟨k - 1, by omega⟩ ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
        H.partitionCutCard P + H.partitionCutCard P ≤ H.cutCard (A a) + H.cutCard (A b) := by
  simpa only [H.partitionCutVal_one_eq_partitionCutCard, H.cutVal_one_eq_cutCard] using
    H.exists_isKPartition_cutVal_le_uncrossing (c := fun _ ↦ (1 : ℕ)) (fun _ _ ↦ Nat.zero_le _)
      hk hR_ne hRU hUV hSU hkS hAmin huniq

/-- Unit-weight cardinality specialization of `exists_isKPartition_cutVal_lt_uncrossing`. -/
theorem exists_isKPartition_cutCard_lt_uncrossing [DecidableEq V] (H : MultiHypergraph V E)
    {k : ℕ} (hk : 2 ≤ k) {R U : Finset V} (hR_ne : R.Nonempty) (hRU : R ⊂ U)
    (hUV : U ⊂ H.verts) {S : Finset V} (hSU : S ⊆ U \ R) (hkS : 2 * k - 2 ≤ #S)
    {A : V → Finset V}
    (hAmin : ∀ u ∈ S,
      H.IsMinTerminalCut (fun _ ↦ (1 : ℕ)) (H.verts \ U) ((S ∪ R) \ {u}) (A u))
    (huniq : ∀ u ∈ S, u ∈ A u ∧ ∀ v ∈ S, v ≠ u → u ∉ A v)
    (hex : ∃ e ∈ H.edges, (H.inc e ∩ uncrossingW S A).Nonempty ∧
      (H.inc e ∩ uncrossingZ H S A).Nonempty ∧
      H.inc e ⊆ uncrossingW S A ∪ uncrossingZ H S A) :
    ∃ P : Fin k → Finset V,
      H.IsKPartition P ∧
      H.verts \ U ⊂ P ⟨k - 1, by omega⟩ ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
        H.partitionCutCard P + H.partitionCutCard P < H.cutCard (A a) + H.cutCard (A b) := by
  obtain ⟨e, he, hW, hZ, hWZ⟩ := hex
  simpa only [H.partitionCutVal_one_eq_partitionCutCard, H.cutVal_one_eq_cutCard] using
    H.exists_isKPartition_cutVal_lt_uncrossing (c := fun _ ↦ (1 : ℕ)) (fun _ _ ↦ Nat.zero_le _)
      hk hR_ne hRU hUV hSU hkS hAmin huniq ⟨e, he, Nat.zero_lt_one, hW, hZ, hWZ⟩

/-- Real-valued `/ 2` specialization of `exists_isKPartition_cutVal_le_uncrossing`. -/
theorem exists_isKPartition_cutVal_le_div_two_uncrossing [DecidableEq V]
    (H : MultiHypergraph V E) {c : E → ℝ} (hc : ∀ e ∈ H.edges, 0 ≤ c e) {k : ℕ}
    (hk : 2 ≤ k) {R U : Finset V} (hR_ne : R.Nonempty) (hRU : R ⊂ U) (hUV : U ⊂ H.verts)
    {S : Finset V} (hSU : S ⊆ U \ R) (hkS : 2 * k - 2 ≤ #S) {A : V → Finset V}
    (hAmin : ∀ u ∈ S, H.IsMinTerminalCut c (H.verts \ U) ((S ∪ R) \ {u}) (A u))
    (huniq : ∀ u ∈ S, u ∈ A u ∧ ∀ v ∈ S, v ≠ u → u ∉ A v) :
    ∃ P : Fin k → Finset V,
      H.IsKPartition P ∧
      H.verts \ U ⊂ P ⟨k - 1, by omega⟩ ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
        H.partitionCutVal c P ≤ (H.cutVal c (A a) + H.cutVal c (A b)) / 2 := by
  obtain ⟨P, hP, hsub, hle⟩ :=
    H.exists_isKPartition_cutVal_le_uncrossing hc hk hR_ne hRU hUV hSU hkS hAmin huniq
  exact ⟨P, hP, hsub, fun a ha b hb hab ↦ by have := hle a ha b hb hab; linarith⟩

/-- Real-valued `/ 2` specialization of `exists_isKPartition_cutVal_lt_uncrossing`. -/
theorem exists_isKPartition_cutVal_lt_div_two_uncrossing [DecidableEq V]
    (H : MultiHypergraph V E) {c : E → ℝ} (hc : ∀ e ∈ H.edges, 0 ≤ c e) {k : ℕ}
    (hk : 2 ≤ k) {R U : Finset V} (hR_ne : R.Nonempty) (hRU : R ⊂ U) (hUV : U ⊂ H.verts)
    {S : Finset V} (hSU : S ⊆ U \ R) (hkS : 2 * k - 2 ≤ #S) {A : V → Finset V}
    (hAmin : ∀ u ∈ S, H.IsMinTerminalCut c (H.verts \ U) ((S ∪ R) \ {u}) (A u))
    (huniq : ∀ u ∈ S, u ∈ A u ∧ ∀ v ∈ S, v ≠ u → u ∉ A v)
    (hex : ∃ e ∈ H.edges, 0 < c e ∧ (H.inc e ∩ uncrossingW S A).Nonempty ∧
      (H.inc e ∩ uncrossingZ H S A).Nonempty ∧
      H.inc e ⊆ uncrossingW S A ∪ uncrossingZ H S A) :
    ∃ P : Fin k → Finset V,
      H.IsKPartition P ∧
      H.verts \ U ⊂ P ⟨k - 1, by omega⟩ ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
        H.partitionCutVal c P < (H.cutVal c (A a) + H.cutVal c (A b)) / 2 := by
  obtain ⟨P, hP, hsub, hlt⟩ :=
    H.exists_isKPartition_cutVal_lt_uncrossing hc hk hR_ne hRU hUV hSU hkS hAmin huniq hex
  exact ⟨P, hP, hsub, fun a ha b hb hab ↦ by have := hlt a ha b hb hab; linarith⟩

end Uncrossing

/-! ### Terminal-cut recovery below optimum -/

section TerminalRecovery

variable {V E K : Type*}

/-- One-sided terminal-cut recovery: for any `U ⊂ H.verts` strictly cheaper than every
`k`-partition (`2 ≤ k`) and any `s ∈ U`, there exists `S ⊆ U \ {s}` with `#S ≤ 2 * k - 3` such
that `U` is the unique minimum `(insert s S, H.verts \ U)`-terminal cut. -/
theorem exists_source_terminal_unique_isMinTerminalCut_of_lt [DecidableEq V] [AddCommMonoid K]
    [LinearOrder K] [IsOrderedCancelAddMonoid K] (H : MultiHypergraph V E) {c : E → K}
    (hc : ∀ e ∈ H.edges, 0 ≤ c e) {k : ℕ} (hk : 2 ≤ k) {U : Finset V} (hUV : U ⊂ H.verts)
    (hlt : ∀ Q : Fin k → Finset V, H.IsKPartition Q → H.cutVal c U < H.partitionCutVal c Q)
    {s : V} (hs : s ∈ U) :
    ∃ S ⊆ U \ {s}, #S ≤ 2 * k - 3 ∧
      ∀ A, H.IsMinTerminalCut c (insert s S) (H.verts \ U) A → A = U := by
  classical
  let C : Finset (Finset V) :=
    H.verts.powerset.filter fun Q ↦ H.verts \ U ⊂ Q ∧ s ∉ Q ∧ H.cutVal c Q ≤ H.cutVal c U
  let T : Finset (Finset V) :=
    (U \ {s}).powerset.filter fun S ↦ ∀ Q ∈ C, (S ∩ Q).Nonempty
  have hU_mem_T : U \ {s} ∈ T := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.Subset.rfl, fun Q hQ ↦ ?_⟩
    rw [Finset.mem_filter, Finset.mem_powerset] at hQ
    obtain ⟨v, hvQ, hvnot⟩ := Finset.exists_of_ssubset hQ.2.1
    have hvU : v ∈ U := by_contra fun hvU' ↦ hvnot (Finset.mem_sdiff.mpr ⟨hQ.1 hvQ, hvU'⟩)
    have hvs : v ≠ s := fun h ↦ hQ.2.2.1 (h ▸ hvQ)
    exact ⟨v, Finset.mem_inter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hvU, fun h ↦ hvs (Finset.mem_singleton.mp h)⟩, hvQ⟩⟩
  obtain ⟨S, hST, hSmin⟩ := T.exists_min_image Finset.card ⟨U \ {s}, hU_mem_T⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hST
  have hS_sub_U : S ⊆ U := hST.1.trans Finset.sdiff_subset
  have hS_disj : Disjoint (insert s S) (H.verts \ U) :=
    disjoint_sdiff_self_right.mono_left (Finset.insert_subset_iff.mpr ⟨hs, hS_sub_U⟩)
  have hS_term : H.IsTerminalCut (insert s S) (H.verts \ U) U := by
    rw [H.isTerminalCut_iff]
    exact ⟨hUV.subset, Finset.insert_subset_iff.mpr ⟨hs, hS_sub_U⟩, disjoint_sdiff_self_right⟩
  have huniq_S : ∀ A, H.IsMinTerminalCut c (insert s S) (H.verts \ U) A → A = U := by
    intro A hA; by_contra hne
    have hA_le : H.cutVal c A ≤ H.cutVal c U := hA.le hS_term
    have hsA : s ∈ A := hA.1.2.1 (Finset.mem_insert_self s S)
    have hsub_compl : H.verts \ U ⊂ H.verts \ A := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun v hv ↦ Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp hv).1, Finset.disjoint_right.mp hA.1.2.2 hv⟩, fun heq ↦ ?_⟩
      have h1 : H.verts \ (H.verts \ U) = H.verts \ (H.verts \ A) := congrArg (H.verts \ ·) heq
      rw [Finset.sdiff_sdiff_eq_self hUV.subset, Finset.sdiff_sdiff_eq_self hA.1.1] at h1
      exact hne h1.symm
    have hmemC : H.verts \ A ∈ C := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.sdiff_subset, hsub_compl, fun h ↦ (Finset.mem_sdiff.mp h).2 hsA,
        (H.cutVal_sdiff_verts c A).symm ▸ hA_le⟩
    obtain ⟨v, hv⟩ := hST.2 (H.verts \ A) hmemC
    rw [Finset.mem_inter, Finset.mem_sdiff] at hv
    exact hv.2.2 (hA.1.2.1 (Finset.mem_insert_of_mem hv.1))
  have hU_min : H.IsMinTerminalCut c (insert s S) (H.verts \ U) U := by
    obtain ⟨A₀, hA₀⟩ := H.exists_isMinTerminalCut c
      (Finset.insert_subset_iff.mpr ⟨hUV.1 hs, hS_sub_U.trans hUV.1⟩) hS_disj
    rwa [huniq_S A₀ hA₀] at hA₀
  have hcard : #S ≤ 2 * k - 3 := by
    by_contra hgt
    have hkS : 2 * k - 2 ≤ #S := by omega
    have hS2 : 2 ≤ #S := by omega
    have hB_ex : ∀ u ∈ S, ∃ B ∈ C, S ∩ B = {u} := fun u hu ↦ by
      have hsub_ne : S \ {u} ∉ T := fun hmem ↦ by
        have := hSmin (S \ {u}) hmem
        have hlt_card : #(S \ {u}) < #S := by
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hu),
            Finset.card_singleton]; omega
        omega
      rw [Finset.mem_filter, Finset.mem_powerset] at hsub_ne
      push Not at hsub_ne
      obtain ⟨B, hBC, hdisj⟩ := hsub_ne (Finset.sdiff_subset.trans hST.1)
      rw [Finset.eq_empty_iff_forall_notMem] at hdisj
      obtain ⟨w, hw⟩ := hST.2 B hBC; rw [Finset.mem_inter] at hw
      have hwu : w = u := by_contra fun hne ↦ hdisj w (Finset.mem_inter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hw.1, fun h ↦ hne (Finset.mem_singleton.mp h)⟩, hw.2⟩)
      refine ⟨B, hBC, Finset.Subset.antisymm (fun x hx ↦ ?_)
          (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hu, hwu ▸ hw.2⟩))⟩
      rw [Finset.mem_inter] at hx
      exact Finset.mem_singleton.mpr (by_contra fun hne ↦ hdisj x (Finset.mem_inter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hx.1, fun h ↦ hne (Finset.mem_singleton.mp h)⟩, hx.2⟩))
    let R : Finset V := {s}
    have hR_ne : R.Nonempty := Finset.singleton_nonempty s
    have hRU : R ⊂ U := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.singleton_subset_iff.mpr hs, fun heq ↦ ?_⟩
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #S)
      have := hST.1 hu; rw [← heq, Finset.sdiff_self] at this
      exact Finset.notMem_empty _ this
    have hSR_sub : ∀ u ∈ S, (S ∪ R) \ {u} ⊆ H.verts := fun u _ v hv ↦
      hUV.subset (Finset.union_subset hS_sub_U (Finset.singleton_subset_iff.mpr hs)
        (Finset.sdiff_subset hv))
    have hSR_disj : ∀ u ∈ S, Disjoint ((S ∪ R) \ {u}) (H.verts \ U) := fun u _ ↦
      disjoint_sdiff_self_right.mono_left (Finset.sdiff_subset.trans
        (Finset.union_subset hS_sub_U (Finset.singleton_subset_iff.mpr hs)))
    let Hmin : V → Finset V := fun u ↦
      if hu : u ∈ S then H.sourceMinimalMinTerminalCut c hc (hSR_disj u hu) else ∅
    let A : V → Finset V := fun u ↦ H.verts \ Hmin u
    have hHmin_min : ∀ u ∈ S, H.IsMinTerminalCut c ((S ∪ R) \ {u}) (H.verts \ U) (Hmin u) := by
      intro u hu; simp only [Hmin, hu, ↓reduceDIte]
      exact H.isMinTerminalCut_sourceMinimalMinTerminalCut c hc (hSR_sub u hu) (hSR_disj u hu)
    have hAmin : ∀ u ∈ S, H.IsMinTerminalCut c (H.verts \ U) ((S ∪ R) \ {u}) (A u) :=
      fun u hu ↦ (hHmin_min u hu).sdiff_verts Finset.sdiff_subset
    have huniq : ∀ u ∈ S, u ∈ A u ∧ ∀ v ∈ S, v ≠ u → u ∉ A v := by
      intro u hu; refine ⟨?_, fun v hv hne huA ↦ ?_⟩
      · obtain ⟨B, hBC, hSB⟩ := hB_ex u hu
        rw [Finset.mem_filter, Finset.mem_powerset] at hBC
        have hB_term : H.IsTerminalCut ((S ∪ R) \ {u}) (H.verts \ U) (H.verts \ B) := by
          rw [H.isTerminalCut_iff]
          refine ⟨Finset.sdiff_subset, fun x hx ↦ Finset.mem_sdiff.mpr
            ⟨hSR_sub u hu hx, fun hxB ↦ ?_⟩, Finset.disjoint_left.mpr fun x hxB hxU ↦
              (Finset.mem_sdiff.mp hxB).2 (hBC.2.1.subset hxU)⟩
          rw [Finset.mem_sdiff, Finset.mem_union] at hx
          rcases hx.1 with hxS | hxR
          · have : x ∈ S ∩ B := Finset.mem_inter.mpr ⟨hxS, hxB⟩
            rw [hSB] at this; exact hx.2 this
          · rw [Finset.mem_singleton.mp hxR] at hxB; exact hBC.2.2.1 hxB
        have hH_le : H.cutVal c (Hmin u) ≤ H.cutVal c U :=
          ((hHmin_min u hu).le hB_term).trans ((H.cutVal_sdiff_verts c B).symm ▸ hBC.2.2.2)
        refine Finset.mem_sdiff.mpr ⟨hUV.subset (hS_sub_U hu), fun huH ↦ ?_⟩
        have hH_term : H.IsTerminalCut (insert s S) (H.verts \ U) (Hmin u) := by
          rw [H.isTerminalCut_iff]
          refine ⟨(hHmin_min u hu).1.1, fun x hx ↦ ?_, (hHmin_min u hu).1.2.2⟩
          rcases Finset.mem_insert.mp hx with hxs | hxS
          · exact hxs ▸ (hHmin_min u hu).1.2.1 (Finset.mem_sdiff.mpr
              ⟨Finset.mem_union_right _ (Finset.mem_singleton_self s), fun hmem ↦
                (Finset.mem_sdiff.mp (hST.1 hu)).2
                  (Finset.mem_singleton.mp hmem ▸ Finset.mem_singleton_self s)⟩)
          · by_cases hxu : x = u
            · exact hxu ▸ huH
            · exact (hHmin_min u hu).1.2.1 (Finset.mem_sdiff.mpr
                ⟨Finset.mem_union_left _ hxS, fun h ↦ hxu (Finset.mem_singleton.mp h)⟩)
        have hH_minS : H.IsMinTerminalCut c (insert s S) (H.verts \ U) (Hmin u) :=
          ⟨hH_term, fun C hC ↦ hH_le.trans (hU_min.le hC)⟩
        have hHU : Hmin u = U := huniq_S (Hmin u) hH_minS
        have hB_min : H.IsMinTerminalCut c ((S ∪ R) \ {u}) (H.verts \ U) (H.verts \ B) :=
          ⟨hB_term, fun C hC ↦
            ((H.cutVal_sdiff_verts c B).symm ▸ hBC.2.2.2).trans (hHU ▸ (hHmin_min u hu).le hC)⟩
        have hsub_min :=
          H.sourceMinimalMinTerminalCut_subset hc (hSR_sub u hu) (hSR_disj u hu) hB_min
        have hHmin_eq : Hmin u = H.sourceMinimalMinTerminalCut c hc (hSR_disj u hu) := by
          simp only [Hmin, hu, ↓reduceDIte]
        rw [← hHmin_eq, hHU] at hsub_min
        exact hBC.2.1.not_subset fun x hxB ↦
          Finset.mem_sdiff.mpr ⟨hBC.1 hxB, fun hxU ↦ (Finset.mem_sdiff.mp (hsub_min hxU)).2 hxB⟩
      · exact (Finset.mem_sdiff.mp huA).2 ((hHmin_min v hv).1.2.1 (Finset.mem_sdiff.mpr
          ⟨Finset.mem_union_left _ hu, fun h ↦ hne (Finset.mem_singleton.mp h).symm⟩))
    obtain ⟨P, hP, _, hbound⟩ :=
      H.exists_isKPartition_cutVal_le_uncrossing hc hk hR_ne hRU hUV hST.1 hkS hAmin huniq
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hS2
    have hP_le : ∀ x ∈ S, H.cutVal c (A x) ≤ H.cutVal c U := fun x hx ↦ by
      have hx_le := (hAmin x hx).le ⟨Finset.sdiff_subset, fun v hv ↦ hv,
        Finset.disjoint_left.mpr fun v hv hvSR ↦ (Finset.mem_sdiff.mp hv).2 <| by
          rcases Finset.mem_union.mp (Finset.sdiff_subset hvSR) with hvS | hvR
          · exact hS_sub_U hvS
          · exact hRU.1 hvR⟩
      exact hx_le.trans (H.cutVal_sdiff_verts c U).le
    have hle_sum : H.partitionCutVal c P + H.partitionCutVal c P ≤ H.cutVal c U + H.cutVal c U :=
      (hbound a ha b hb hab).trans (add_le_add (hP_le a ha) (hP_le b hb))
    exact (lt_of_lt_of_le (add_lt_add (hlt P hP) (hlt P hP)) hle_sum).false
  exact ⟨S, hST.1, hcard, huniq_S⟩

/-- **Terminal-Cut Recovery Below Optimum.** For any `2`-partition `(U, H.verts \ U)` strictly
cheaper than every `k`-partition (`2 ≤ k`), and any `s ∈ U`, `t ∈ H.verts \ U`, there exist
subsets `S ⊆ U \ {s}` and `T ⊆ (H.verts \ U) \ {t}` with `#S ≤ 2 * k - 3` and `#T ≤ 2 * k - 3`
such that `U` is the unique minimum `(insert s S, insert t T)`-terminal cut. -/
theorem exists_terminal_pair_unique_isMinTerminalCut_of_lt [DecidableEq V] [AddCommMonoid K]
    [LinearOrder K] [IsOrderedCancelAddMonoid K] (H : MultiHypergraph V E) {c : E → K}
    (hc : ∀ e ∈ H.edges, 0 ≤ c e) {k : ℕ} (hk : 2 ≤ k) {U : Finset V} (hUne : U.Nonempty)
    (hUV : U ⊂ H.verts)
    (hlt : ∀ Q : Fin k → Finset V, H.IsKPartition Q → H.cutVal c U < H.partitionCutVal c Q)
    {s t : V} (hs : s ∈ U) (ht : t ∈ H.verts \ U) :
    ∃ S ⊆ U \ {s}, ∃ T ⊆ (H.verts \ U) \ {t},
      #S ≤ 2 * k - 3 ∧ #T ≤ 2 * k - 3 ∧
      H.IsMinTerminalCut c (insert s S) (insert t T) U ∧
      ∀ A, H.IsMinTerminalCut c (insert s S) (insert t T) A → A = U := by
  obtain ⟨S, hSU, hScard, huniqS⟩ :=
    H.exists_source_terminal_unique_isMinTerminalCut_of_lt hc hk hUV hlt hs
  have hVU_ssub : H.verts \ U ⊂ H.verts := by
    rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
    obtain ⟨u, hu⟩ := hUne
    exact ⟨u, hUV.1 hu, fun h ↦ (Finset.mem_sdiff.mp h).2 hu⟩
  have hlt' : ∀ Q : Fin k → Finset V, H.IsKPartition Q →
      H.cutVal c (H.verts \ U) < H.partitionCutVal c Q := by
    intro Q hQ; rw [H.cutVal_sdiff_verts]; exact hlt Q hQ
  obtain ⟨T, hTVU, hTcard, huniqT⟩ :=
    H.exists_source_terminal_unique_isMinTerminalCut_of_lt hc hk hVU_ssub hlt' ht
  have hS_sub_U : insert s S ⊆ U := Finset.insert_subset_iff.mpr ⟨hs, hSU.trans Finset.sdiff_subset⟩
  have hT_sub_VU : insert t T ⊆ H.verts \ U :=
    Finset.insert_subset_iff.mpr ⟨ht, hTVU.trans Finset.sdiff_subset⟩
  have hU_minS : H.IsMinTerminalCut c (insert s S) (H.verts \ U) U := by
    have hdisj : Disjoint (insert s S) (H.verts \ U) :=
      disjoint_sdiff_self_right.mono_left hS_sub_U
    obtain ⟨A₀, hA₀⟩ := H.exists_isMinTerminalCut c (hS_sub_U.trans hUV.1) hdisj
    rwa [huniqS A₀ hA₀] at hA₀
  have hVU_minT : H.IsMinTerminalCut c (insert t T) U (H.verts \ U) := by
    have hcompl : H.verts \ (H.verts \ U) = U := Finset.sdiff_sdiff_eq_self hUV.1
    rw [hcompl] at huniqT
    have hdisj : Disjoint (insert t T) U := disjoint_sdiff_self_left.mono_left hT_sub_VU
    obtain ⟨B₀, hB₀⟩ := H.exists_isMinTerminalCut c (hT_sub_VU.trans Finset.sdiff_subset) hdisj
    rwa [huniqT B₀ hB₀] at hB₀
  have hU_term : H.IsTerminalCut (insert s S) (insert t T) U := by
    rw [H.isTerminalCut_iff]
    exact ⟨hUV.1, hS_sub_U, disjoint_sdiff_self_right.mono_right hT_sub_VU⟩
  have huniq_all : ∀ A, H.IsTerminalCut (insert s S) (insert t T) A →
      H.cutVal c A ≤ H.cutVal c U → A = U := by
    intro A hA hAle
    have hAU_term : H.IsTerminalCut (insert s S) (H.verts \ U) (A ∩ U) := by
      rw [H.isTerminalCut_iff]
      exact ⟨Finset.inter_subset_right.trans hUV.1, Finset.subset_inter hA.2.1 hS_sub_U,
        disjoint_sdiff_self_right.mono_left Finset.inter_subset_right⟩
    have hVAU_term : H.IsTerminalCut (insert t T) U (H.verts \ (A ∪ U)) := by
      rw [H.isTerminalCut_iff]
      refine ⟨Finset.sdiff_subset, fun v hv ↦ Finset.mem_sdiff.mpr
        ⟨Finset.sdiff_subset (hT_sub_VU hv), fun hvAU ↦ ?_⟩,
        Finset.disjoint_left.mpr fun v hv1 hv2 ↦ (Finset.mem_sdiff.mp hv1).2
          (Finset.mem_union_right A hv2)⟩
      rcases Finset.mem_union.mp hvAU with hvA | hvU
      · exact Finset.disjoint_right.mp hA.2.2 hv hvA
      · exact (Finset.mem_sdiff.mp (hT_sub_VU hv)).2 hvU
    have hle1 : H.cutVal c U ≤ H.cutVal c (A ∩ U) := hU_minS.le hAU_term
    have hle2 : H.cutVal c U ≤ H.cutVal c (A ∪ U) := by
      rw [← H.cutVal_sdiff_verts c U, ← H.cutVal_sdiff_verts c (A ∪ U)]
      exact hVU_minT.le hVAU_term
    have hsub : H.cutVal c (A ∪ U) + H.cutVal c (A ∩ U) ≤ H.cutVal c U + H.cutVal c U :=
      (H.cutVal_union_add_cutVal_inter_le hc A U).trans (add_le_add_left hAle _)
    have heq1 : H.cutVal c (A ∩ U) = H.cutVal c U :=
      le_antisymm (le_of_add_le_add_left ((add_le_add_left hle2 _).trans hsub)) hle1
    have heq2 : H.cutVal c (A ∪ U) = H.cutVal c U :=
      le_antisymm (le_of_add_le_add_right ((add_le_add_right hle1 _).trans hsub)) hle2
    have hAU_min : H.IsMinTerminalCut c (insert s S) (H.verts \ U) (A ∩ U) :=
      ⟨hAU_term, fun C hC ↦ heq1.symm ▸ hU_minS.le hC⟩
    have hVAU_min : H.IsMinTerminalCut c (insert t T) U (H.verts \ (A ∪ U)) := by
      refine ⟨hVAU_term, fun C hC ↦ ?_⟩
      rw [H.cutVal_sdiff_verts, heq2, ← H.cutVal_sdiff_verts c U]
      exact hVU_minT.le hC
    have hAU_eq : A ∩ U = U := huniqS (A ∩ U) hAU_min
    have hVAU_eq : H.verts \ (A ∪ U) = H.verts \ U :=
      huniqT (H.verts \ (A ∪ U)) (by rwa [Finset.sdiff_sdiff_eq_self hUV.1])
    have hA_cup_U : A ∪ U = U := by
      have h1 := congrArg (H.verts \ ·) hVAU_eq
      rwa [Finset.sdiff_sdiff_eq_self (Finset.union_subset hA.1 hUV.1),
        Finset.sdiff_sdiff_eq_self hUV.1] at h1
    exact Finset.Subset.antisymm (Finset.subset_union_left.trans hA_cup_U.le)
      (hAU_eq ▸ Finset.inter_subset_left)
  have hU_min : H.IsMinTerminalCut c (insert s S) (insert t T) U := by
    have hdisj : Disjoint (insert s S) (insert t T) :=
      disjoint_sdiff_self_right.mono hS_sub_U hT_sub_VU
    obtain ⟨A₀, hA₀⟩ := H.exists_isMinTerminalCut c (hS_sub_U.trans hUV.1) hdisj
    rwa [huniq_all A₀ hA₀.1 (hA₀.le hU_term)] at hA₀
  exact ⟨S, hSU, T, hTVU, hScard, hTcard, hU_min,
    fun A hA ↦ huniq_all A hA.1 (hA.le hU_term)⟩

/-- `optKCutVal` formulation of `exists_terminal_pair_unique_isMinTerminalCut_of_lt` over a
`[ConditionallyCompleteLinearOrder K]` guarded by `k ≤ #H.verts`. -/
theorem exists_terminal_pair_unique_isMinTerminalCut_of_lt_optKCutVal [DecidableEq V]
    [AddCommMonoid K] [ConditionallyCompleteLinearOrder K] [IsOrderedCancelAddMonoid K]
    (H : MultiHypergraph V E) {c : E → K} (hc : ∀ e ∈ H.edges, 0 ≤ c e) {k : ℕ}
    (hk : 2 ≤ k) (hkV : k ≤ #H.verts) {U : Finset V} (hUne : U.Nonempty) (hUV : U ⊂ H.verts)
    (hlt : H.cutVal c U < H.optKCutVal c k) {s t : V} (hs : s ∈ U) (ht : t ∈ H.verts \ U) :
    ∃ S ⊆ U \ {s}, ∃ T ⊆ (H.verts \ U) \ {t},
      #S ≤ 2 * k - 3 ∧ #T ≤ 2 * k - 3 ∧
      H.IsMinTerminalCut c (insert s S) (insert t T) U ∧
      ∀ A, H.IsMinTerminalCut c (insert s S) (insert t T) A → A = U := by
  obtain ⟨Popt, hPopt⟩ := H.exists_isOptKCutPartition c (by omega) hkV
  have hopt_eq : H.partitionCutVal c Popt = H.optKCutVal c k :=
    (isOptKCutPartition_iff_partitionCutVal_eq_optKCutVal.mp hPopt).2
  exact H.exists_terminal_pair_unique_isMinTerminalCut_of_lt hc hk hUne hUV
    (fun Q hQ ↦ hlt.trans_le (hopt_eq ▸ hPopt.2 Q hQ)) hs ht

end TerminalRecovery

/-! ### Concrete `[Nontrivial]` non-vacuity and sharpness witnesses on `Fin 4` -/

section Witnesses

/-- Concrete `4`-vertex path multi-hypergraph on `Fin 4` with edges `{0, 1}`, `{1, 2}`, `{2, 3}`.
-/
def pathFourWitness : MultiHypergraph (Fin 4) (Fin 3) where
  verts := Finset.univ
  edges := Finset.univ
  inc | 0 => {0, 1} | 1 => {1, 2} | 2 => {2, 3}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

lemma pathFourWitness_def :
    pathFourWitness.verts = Finset.univ ∧ pathFourWitness.edges = Finset.univ ∧
      pathFourWitness.inc 0 = {0, 1} ∧ pathFourWitness.inc 1 = {1, 2} ∧
      pathFourWitness.inc 2 = {2, 3} := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Concrete `4`-vertex single-spanning-edge multi-hypergraph on `Fin 4` with edge `{0, 1, 2, 3}`.
-/
def spanningFourWitness : MultiHypergraph (Fin 4) (Fin 1) where
  verts := Finset.univ
  edges := Finset.univ
  inc _ := Finset.univ
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

lemma spanningFourWitness_def :
    spanningFourWitness.verts = Finset.univ ∧ spanningFourWitness.edges = Finset.univ ∧
      spanningFourWitness.inc 0 = Finset.univ := ⟨rfl, rfl, rfl⟩

private lemma cutEdges_eq_of_iff {E V : Type*} {H : MultiHypergraph V E} {U : Finset V}
    {S : Finset E} (h : ∀ e, (e ∈ H.edges ∧ (∃ v ∈ H.inc e, v ∈ U) ∧ ∃ v ∈ H.inc e, v ∉ U) ↔
      e ∈ S) : H.cutEdges U = S :=
  Finset.ext fun e ↦ mem_cutEdges_iff.trans (h e)

private lemma pathFourWitness_two_le_partitionCutCard {Q : Fin 3 → Finset (Fin 4)}
    (hQ : pathFourWitness.IsKPartition Q) : 2 ≤ pathFourWitness.partitionCutCard Q := by
  by_contra hlt
  rw [partitionCutCard_def] at hlt
  let F := pathFourWitness.partitionCutEdges Q
  have hpart_same : ∀ (e : Fin 3) (u v : Fin 4), e ∉ F →
      u ∈ pathFourWitness.inc e → v ∈ pathFourWitness.inc e →
      ∀ i : Fin 3, u ∈ Q i → v ∈ Q i := fun e u v he hu hv i hui ↦ by
    have hvV : v ∈ pathFourWitness.verts := Finset.mem_univ v
    rw [← hQ.2.2, Subsingleton.elim (Classical.decEq (Fin 4)) inferInstance,
      Finset.mem_biUnion] at hvV
    rcases hvV with ⟨j, _, hvj⟩
    by_cases hij : i = j
    · exact hij ▸ hvj
    · exact False.elim (he (mem_partitionCutEdges_iff.mpr
        ⟨Finset.mem_univ e, i, j, hij, ⟨u, hu, hui⟩, ⟨v, hv, hvj⟩⟩))
  have get_part : ∀ x : Fin 4, ∃ i, x ∈ Q i := fun x ↦ by
    have hxV : x ∈ pathFourWitness.verts := Finset.mem_univ x
    rw [← hQ.2.2, Subsingleton.elim (Classical.decEq (Fin 4)) inferInstance,
      Finset.mem_biUnion] at hxV
    rcases hxV with ⟨i, _, hxi⟩; exact ⟨i, hxi⟩
  have hF_lt : #F < 2 := Nat.lt_of_not_le hlt
  have htwo_not : ∃ i j : Fin 3, ∀ x : Fin 4, x ∈ Q i ∨ x ∈ Q j := by
    have h01 : (0 : Fin 3) ∉ F → ∀ i, (0 : Fin 4) ∈ Q i → (1 : Fin 4) ∈ Q i :=
      fun h ↦ hpart_same 0 0 1 h (by decide) (by decide)
    have h12 : (1 : Fin 3) ∉ F → ∀ i, (1 : Fin 4) ∈ Q i → (2 : Fin 4) ∈ Q i :=
      fun h ↦ hpart_same 1 1 2 h (by decide) (by decide)
    have h23 : (2 : Fin 3) ∉ F → ∀ i, (2 : Fin 4) ∈ Q i → (3 : Fin 4) ∈ Q i :=
      fun h ↦ hpart_same 2 2 3 h (by decide) (by decide)
    by_cases h0 : (0 : Fin 3) ∈ F
    · have h1 : (1 : Fin 3) ∉ F := fun h1 ↦
        absurd (Finset.one_lt_card.mpr ⟨0, h0, 1, h1, by decide⟩) (by omega)
      have h2 : (2 : Fin 3) ∉ F := fun h2 ↦
        absurd (Finset.one_lt_card.mpr ⟨0, h0, 2, h2, by decide⟩) (by omega)
      obtain ⟨i, hi1⟩ := get_part 1; obtain ⟨j, hj0⟩ := get_part 0
      refine ⟨i, j, fun x ↦ ?_⟩
      fin_cases x <;> [exact Or.inr hj0; exact Or.inl hi1; exact Or.inl (h12 h1 i hi1);
        exact Or.inl (h23 h2 i (h12 h1 i hi1))]
    · by_cases h1 : (1 : Fin 3) ∈ F
      · have h2 : (2 : Fin 3) ∉ F := fun h2 ↦
          absurd (Finset.one_lt_card.mpr ⟨1, h1, 2, h2, by decide⟩) (by omega)
        obtain ⟨i, hi0⟩ := get_part 0; obtain ⟨j, hj2⟩ := get_part 2
        refine ⟨i, j, fun x ↦ ?_⟩
        fin_cases x <;> [exact Or.inl hi0; exact Or.inl (h01 h0 i hi0); exact Or.inr hj2;
          exact Or.inr (h23 h2 j hj2)]
      · obtain ⟨i, hi0⟩ := get_part 0; obtain ⟨j, hj3⟩ := get_part 3
        refine ⟨i, j, fun x ↦ ?_⟩
        fin_cases x <;> [exact Or.inl hi0; exact Or.inl (h01 h0 i hi0);
          exact Or.inl (h12 h1 i (h01 h0 i hi0)); exact Or.inr hj3]
  obtain ⟨i, j, hij⟩ := htwo_not
  obtain ⟨m, hmi, hmj⟩ : ∃ m : Fin 3, m ≠ i ∧ m ≠ j := by fin_cases i <;> fin_cases j <;> decide
  obtain ⟨x, hxm⟩ := hQ.1 m
  rcases hij x with hxi | hxj
  · exact Finset.disjoint_left.mp (hQ.2.1 hmi) hxm hxi
  · exact Finset.disjoint_left.mp (hQ.2.1 hmj) hxm hxj

/-- Active non-vacuity witness on `Fin 4`: `pathFourWitness` satisfies all hypotheses of
`exists_terminal_pair_unique_isMinTerminalCut_of_lt_optKCutVal` for `k = 3`, `U = {0, 1}`,
`s = 0`, `t = 3` (with `cutVal = 1 < 2 = optKCutVal`), and recovers `U` uniquely via
`S = {1}` and `T = {2}`. -/
theorem pathFourWitness_subopt_terminal_recovery_active :
    let c : Fin 3 → ℕ := fun _ ↦ 1
    let U : Finset (Fin 4) := {0, 1}
    U.Nonempty ∧ U ⊂ pathFourWitness.verts ∧ 3 ≤ #pathFourWitness.verts ∧
      pathFourWitness.cutVal c U = 1 ∧ pathFourWitness.optKCutVal c 3 = 2 ∧
      pathFourWitness.cutVal c U < pathFourWitness.optKCutVal c 3 ∧
      (0 : Fin 4) ∈ U ∧ (3 : Fin 4) ∈ pathFourWitness.verts \ U ∧
      ({1} : Finset (Fin 4)) ⊆ U \ {0} ∧
      ({2} : Finset (Fin 4)) ⊆ (pathFourWitness.verts \ U) \ {3} ∧
      #({1} : Finset (Fin 4)) ≤ 2 * 3 - 3 ∧ #({2} : Finset (Fin 4)) ≤ 2 * 3 - 3 ∧
      pathFourWitness.IsMinTerminalCut c {0, 1} {2, 3} U ∧
      ∀ A, pathFourWitness.IsMinTerminalCut c {0, 1} {2, 3} A → A = U := by
  let c : Fin 3 → ℕ := fun _ ↦ 1
  let U : Finset (Fin 4) := {0, 1}
  have hcutU : pathFourWitness.cutEdges U = {1} :=
    cutEdges_eq_of_iff fun e ↦ by fin_cases e <;> decide
  have hvalU : pathFourWitness.cutVal c U = 1 := by
    simp [c, pathFourWitness.cutVal_one_eq_cutCard, pathFourWitness.cutCard_def, hcutU]
  let P3 : Fin 3 → Finset (Fin 4) := fun i ↦ match i with | 0 => {0} | 1 => {1, 2} | 2 => {3}
  have hP3 : pathFourWitness.IsKPartition P3 := by
    rw [pathFourWitness.isKPartition_iff]
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun i j hij ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
    · classical
      rw [Subsingleton.elim (Classical.decEq (Fin 4)) inferInstance]
      ext x; rw [Finset.mem_biUnion]
      fin_cases x
      · exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ⟨0, Finset.mem_univ _, by decide⟩⟩
      · exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ⟨1, Finset.mem_univ _, by decide⟩⟩
      · exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ⟨1, Finset.mem_univ _, by decide⟩⟩
      · exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ⟨2, Finset.mem_univ _, by decide⟩⟩
  have hcutP3 : pathFourWitness.partitionCutEdges P3 = {0, 2} := by
    ext e; rw [mem_partitionCutEdges_iff]; fin_cases e <;> decide
  have hoptP3 : pathFourWitness.IsOptKCutPartition c P3 := by
    refine ⟨hP3, fun Q hQ ↦ ?_⟩
    rw [pathFourWitness.partitionCutVal_one_eq_partitionCutCard,
      pathFourWitness.partitionCutVal_one_eq_partitionCutCard,
      pathFourWitness.partitionCutCard_def, hcutP3]
    simpa [pathFourWitness.partitionCutCard_def] using pathFourWitness_two_le_partitionCutCard hQ
  have hopt3 : pathFourWitness.optKCutVal c 3 = 2 := by
    have heq := (isOptKCutPartition_iff_partitionCutVal_eq_optKCutVal.mp hoptP3).2
    simpa [c, pathFourWitness.partitionCutVal_one_eq_partitionCutCard,
      pathFourWitness.partitionCutCard_def, hcutP3] using heq.symm
  have huniq : ∀ A, pathFourWitness.IsMinTerminalCut c {0, 1} {2, 3} A → A = U := by
    intro A hA
    have h0 : (0 : Fin 4) ∈ A := hA.1.2.1 (by decide)
    have h1 : (1 : Fin 4) ∈ A := hA.1.2.1 (by decide)
    have h2 : (2 : Fin 4) ∉ A := Finset.disjoint_right.mp hA.1.2.2 (by decide)
    have h3 : (3 : Fin 4) ∉ A := Finset.disjoint_right.mp hA.1.2.2 (by decide)
    ext x; fin_cases x <;> simp [U, h0, h1, h2, h3]
  have hUmin : pathFourWitness.IsMinTerminalCut c {0, 1} {2, 3} U := by
    obtain ⟨A₀, hA₀⟩ :=
      pathFourWitness.exists_isMinTerminalCut c (S := {0, 1}) (T := {2, 3}) (by decide) (by decide)
    rwa [huniq A₀ hA₀] at hA₀
  have hlt_opt : pathFourWitness.cutVal c U < pathFourWitness.optKCutVal c 3 := by
    dsimp only [c, U] at hvalU hopt3 ⊢; rw [hvalU, hopt3]; decide
  exact ⟨by decide, by decide, by decide, hvalU, hopt3, hlt_opt, by decide, by decide,
    by decide, by decide, by decide, by decide, hUmin, huniq⟩

/-- Sharpness witness on `Fin 4`: in `spanningFourWitness`, `U = {0, 1, 2}` has
`cutVal c U = 1 = optKCutVal c 2` (`k = 2`), and for every `S ⊆ U \ {0}` with `#S ≤ 2 * 2 - 3`
and `T ⊆ (verts \ U) \ {3}`, there exists a distinct minimum `(insert 0 S, insert 3 T)`-terminal
cut, showing strict inequality `<` cannot be relaxed to `≤` in
`exists_terminal_pair_unique_isMinTerminalCut_of_lt`. -/
theorem spanningFourWitness_eq_optKCutVal_not_unique :
    let c : Fin 1 → ℕ := fun _ ↦ 1
    let U : Finset (Fin 4) := {0, 1, 2}
    U.Nonempty ∧ U ⊂ spanningFourWitness.verts ∧ 2 ≤ #spanningFourWitness.verts ∧
      spanningFourWitness.cutVal c U = 1 ∧ spanningFourWitness.optKCutVal c 2 = 1 ∧
      (0 : Fin 4) ∈ U ∧ (3 : Fin 4) ∈ spanningFourWitness.verts \ U ∧
      ¬ ∃ S ⊆ U \ {0}, ∃ T ⊆ (spanningFourWitness.verts \ U) \ {3},
        #S ≤ 2 * 2 - 3 ∧ #T ≤ 2 * 2 - 3 ∧
        ∀ A, spanningFourWitness.IsMinTerminalCut c (insert 0 S) (insert 3 T) A → A = U := by
  let c : Fin 1 → ℕ := fun _ ↦ 1
  let U : Finset (Fin 4) := {0, 1, 2}
  have hcut_any : ∀ A : Finset (Fin 4), A.Nonempty → A ⊂ spanningFourWitness.verts →
      spanningFourWitness.cutVal c A = 1 := fun A hAne hAssub ↦ by
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨b, hb, hbA⟩ := (Finset.ssubset_iff_of_subset hAssub.subset).mp hAssub
    have hce : spanningFourWitness.cutEdges A = {0} :=
      cutEdges_eq_of_iff fun e ↦ by
        have he0 : e = 0 := Subsingleton.elim e 0; subst he0
        simp only [Finset.mem_singleton, iff_true]
        exact ⟨Finset.mem_univ 0, ⟨a, Finset.mem_univ a, ha⟩, ⟨b, Finset.mem_univ b, hbA⟩⟩
    simp [c, spanningFourWitness.cutVal_one_eq_cutCard, spanningFourWitness.cutCard_def, hce]
  have hvalU : spanningFourWitness.cutVal c U = 1 := hcut_any U (by decide) (by decide)
  let P2 : Fin 2 → Finset (Fin 4) := fun i ↦ if i = 0 then U else {3}
  have hP2 : spanningFourWitness.IsKPartition P2 :=
    isKPartition_two_iff.mpr ⟨by decide, by decide, by decide, by decide⟩
  have hoptP2 : spanningFourWitness.IsOptKCutPartition c P2 := by
    refine ⟨hP2, fun Q hQ ↦ ?_⟩
    have hQ2 := (isKPartition_two_iff.mp hQ).2
    rw [spanningFourWitness.partitionCutVal_two_eq_cutVal c hP2,
      spanningFourWitness.partitionCutVal_two_eq_cutVal c hQ,
      hcut_any (P2 0) (by decide) (by decide),
      hcut_any (Q 0) (isKPartition_two_iff.mp hQ).1 hQ2.2.1]
  have hopt2 : spanningFourWitness.optKCutVal c 2 = 1 := by
    have heq := (isOptKCutPartition_iff_partitionCutVal_eq_optKCutVal.mp hoptP2).2
    rw [spanningFourWitness.partitionCutVal_two_eq_cutVal c hP2] at heq
    exact heq.symm.trans (hcut_any (P2 0) (by decide) (by decide))
  have hnot : ¬ ∃ S ⊆ U \ {0}, ∃ T ⊆ (spanningFourWitness.verts \ U) \ {3},
      #S ≤ 2 * 2 - 3 ∧ #T ≤ 2 * 2 - 3 ∧
      ∀ A, spanningFourWitness.IsMinTerminalCut c (insert 0 S) (insert 3 T) A → A = U := by
    rintro ⟨S, hSU, T, hTVU, hScard, _, huniq⟩
    have hS_sub : S ⊆ ({1, 2} : Finset (Fin 4)) := fun y hy ↦ by
      have := hSU hy; fin_cases y <;> simp_all [U]
    have hT_empty : T = ∅ := Finset.eq_empty_of_forall_notMem fun y hy ↦ by
      have := hTVU hy; fin_cases y <;> simp_all [U, spanningFourWitness]
    have hdiff_ne : (({1, 2} : Finset (Fin 4)) \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hS_sub]
      have : #({1, 2} : Finset (Fin 4)) = 2 := by decide
      omega
    obtain ⟨x, hx⟩ := hdiff_ne
    rw [Finset.mem_sdiff] at hx
    have hxU : x ∈ U := by fin_cases x <;> simp_all [U]
    have hx0 : x ≠ 0 := by fin_cases x <;> simp_all
    let A := U \ {x}
    have hAne : A.Nonempty := ⟨0, Finset.mem_sdiff.mpr
      ⟨by decide, fun h ↦ hx0 (Finset.mem_singleton.mp h).symm⟩⟩
    have hAssub : A ⊂ spanningFourWitness.verts :=
      Finset.sdiff_subset.trans_ssubset (by decide : U ⊂ spanningFourWitness.verts)
    have hA_term : spanningFourWitness.IsTerminalCut (insert 0 S) (insert 3 T) A := by
      rw [spanningFourWitness.isTerminalCut_iff, hT_empty]
      refine ⟨Finset.Subset.trans Finset.sdiff_subset (by decide), fun y hy ↦ ?_,
        Finset.disjoint_singleton_right.mpr fun h ↦
          (by decide : (3 : Fin 4) ∉ U) (Finset.mem_sdiff.mp h).1⟩
      rcases Finset.mem_insert.mp hy with rfl | hyS
      · exact Finset.mem_sdiff.mpr ⟨by decide, fun h ↦ hx0 (Finset.mem_singleton.mp h).symm⟩
      · have hyU : y ∈ U := (Finset.mem_sdiff.mp (hSU hyS)).1
        have hyx : y ≠ x := fun h ↦ hx.2 (h ▸ hyS)
        exact Finset.mem_sdiff.mpr ⟨hyU, fun h ↦ hyx (Finset.mem_singleton.mp h)⟩
    have hA_min : spanningFourWitness.IsMinTerminalCut c (insert 0 S) (insert 3 T) A := by
      refine ⟨hA_term, fun B hB ↦ ?_⟩
      have hBne : B.Nonempty := ⟨0, hB.2.1 (Finset.mem_insert_self 0 S)⟩
      have hBssub : B ⊂ spanningFourWitness.verts :=
        (Finset.ssubset_iff_of_subset hB.1).mpr
          ⟨3, Finset.mem_univ 3, Finset.disjoint_right.mp hB.2.2 (Finset.mem_insert_self 3 T)⟩
      rw [hcut_any A hAne hAssub, hcut_any B hBne hBssub]
    have hAU := huniq A hA_min
    have hxA : x ∉ A := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self x)
    exact hxA (hAU.symm ▸ hxU)
  exact ⟨by decide, by decide, by decide, hvalU, hopt2, by decide, by decide, hnot⟩

end Witnesses

end MultiHypergraph
