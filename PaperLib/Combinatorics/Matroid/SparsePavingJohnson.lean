module

public import PaperLib.Combinatorics.Matroid.Paving
public import PaperLib.Combinatorics.Matroid.SparsePaving
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.FractionalColoring.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Combinatorics.Matroid.Dual
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Data.Finset.Card

/-!
# Sparse Paving Matroid Structure, Johnson-Graph Bijection, and Asymptotic Conjecture

This module develops structural characterizations of finite sparse paving matroids
(circuit-hyperplane coincidence, hyperplane cardinality bounds, and the exact rank formula), the
Bansal–Pendavingh–van der Pol bijection between finite sparse paving matroids of rank `k` and
independent sets of the Johnson graph `J(V, k)`, the Mayhew–Newman–Welsh–Whittle asymptotic sparse
paving conjecture (`Matroid.MayhewNewmanWelshWhittleConjecture`), and concrete separation witnesses.

## Main declarations

- `Matroid.IsSparsePaving.indep_of_encard_lt_eRank`,
  `Matroid.IsSparsePaving.indep_of_ncard_lt_rank`,
  `Matroid.IsSparsePaving.ncard_le_rank_of_isHyperplane`,
  `Matroid.IsSparsePaving.isHyperplane_and_isCircuit_of_dep`,
  `Matroid.IsSparsePaving.ncard_inter_le_rank_sub_two_of_dep`,
  `Matroid.IsSparsePaving.rk_eq_rank_sub_one_of_dep`,
  `Matroid.IsSparsePaving.rk_eq_rank_of_rank_add_one_le`,
  `Matroid.IsSparsePaving.rk_eq_of_isSparsePaving`:
  circuit-hyperplane coincidence, intersection bound, and exact rank formula.
- `Matroid.dependentRankSubsets`, `Matroid.dependentRankSubsets_def`,
  `Matroid.mem_dependentRankSubsets_iff`, `Matroid.dependentRankSubsets_eq_filter`,
  `Matroid.IsSparsePaving.dependentRankSubsets_isIndepSet_johnsonGraph`,
  `Matroid.IsSparsePaving.dependentRankSubsets_mem_indepSets`,
  `Matroid.dependentRankSubsets_dual_eq`,
  `Matroid.IsSparsePaving.dependentRankSubsets_dual`,
  `Matroid.sparsePavingOfJohnsonIndep`, `Matroid.sparsePavingOfJohnsonIndep_ground`,
  `Matroid.sparsePavingOfJohnsonIndep_indep_iff`, `Matroid.sparsePavingOfJohnsonIndep_rank`,
  `Matroid.sparsePavingOfJohnsonIndep_isSparsePaving`,
  `Matroid.sparsePavingOfJohnsonIndep_dependentRankSubsets`,
  `Matroid.sparsePavingJohnsonEquiv`, `Matroid.sparsePavingJohnsonEquiv_apply`,
  `Matroid.sparsePavingJohnsonEquiv_symm_apply`,
  `Matroid.card_sparsePaving_eq_card_indepSets`:
  the Bansal–Pendavingh–van der Pol correspondence with independent sets of `johnsonGraph V k`.
- `Matroid.MayhewNewmanWelshWhittleConjecture`,
  `Matroid.mayhewNewmanWelshWhittleConjecture_def`,
  `Matroid.mayhewNewmanWelshWhittleConjecture_iff`:
  the Mayhew–Newman–Welsh–Whittle conjecture on the asymptotic proportion of sparse paving
  matroids.
- `Matroid.exists_isSparsePaving_ne_unif`, `Matroid.exists_isPaving_not_isSparsePaving`:
  concrete separation witnesses on `Fin 4`.
-/

public section

open Set

namespace Matroid

/-! ### 1. Structural Properties of Finite Sparse Paving Matroids -/

section Structure

variable {α : Type*} {M : Matroid α} {I D H X D₁ D₂ : Set α}

/-- In a sparse paving matroid `M`, every subset `I ⊆ M.E` with `I.encard < M.eRank` is
independent. -/
lemma IsSparsePaving.indep_of_encard_lt_eRank (hSP : M.IsSparsePaving) (hIE : I ⊆ M.E)
    (hlt : I.encard < M.eRank) : M.Indep I :=
  hSP.isPaving.indep_of_encard_lt_eRank hIE hlt

/-- In a finite-rank sparse paving matroid `M`, every finite subset `I ⊆ M.E` with
`I.ncard < M.rank` is independent. -/
lemma IsSparsePaving.indep_of_ncard_lt_rank [RankFinite M] (hSP : M.IsSparsePaving)
    (hIE : I ⊆ M.E) (hIfin : I.Finite) (hlt : I.ncard < M.rank) : M.Indep I :=
  hSP.isPaving.indep_of_ncard_lt_rank hIE hIfin hlt

/-- In a finite sparse paving matroid `M`, every hyperplane `H` has cardinality at most
`M.rank`. -/
theorem IsSparsePaving.ncard_le_rank_of_isHyperplane [M.Finite] (hSP : M.IsSparsePaving)
    (hH : M.IsHyperplane H) : H.ncard ≤ M.rank := by
  have hK : M✶.IsCircuit (M.E \ H) := (isHyperplane_iff_compl_isCocircuit.mp hH).1.isCircuit
  have hKcard : M✶.rank ≤ (M.E \ H).ncard :=
    (isPaving_iff_forall_ncard_ge_rank.mp hSP.2) _ hK
  have hHfin : H.Finite := M.set_finite H hH.subset_ground
  have hsumE : H.ncard + (M.E \ H).ncard = M.E.ncard := by
    rw [← ncard_union_eq disjoint_sdiff_right hHfin M.ground_finite.sdiff,
      union_sdiff_cancel hH.subset_ground]
  have hsumR := M.rank_add_dual_rank
  omega

/-- In a finite sparse paving matroid `M`, every dependent subset `D` of cardinality `M.rank` is
both a hyperplane and a circuit of `M`. -/
theorem IsSparsePaving.isHyperplane_and_isCircuit_of_dep [M.Finite] (hSP : M.IsSparsePaving)
    (hD : M.Dep D) (hDcard : D.ncard = M.rank) : M.IsHyperplane D ∧ M.IsCircuit D := by
  obtain ⟨hHyp, _, _⟩ := hSP.isPaving.isHyperplane_closure_of_dep_finite hD hDcard
  have hcl_le : (M.closure D).ncard ≤ M.rank := hSP.ncard_le_rank_of_isHyperplane hHyp
  have hcl_fin : (M.closure D).Finite := M.set_finite _ (M.closure_subset_ground D)
  have hDeq : D = M.closure D :=
    eq_of_subset_of_ncard_le (M.subset_closure D hD.subset_ground) (by omega) hcl_fin
  refine ⟨hDeq ▸ hHyp, ?_⟩
  rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
  refine ⟨hD, fun e heD ↦ ?_⟩
  have hDfin : D.Finite := M.set_finite D hD.subset_ground
  have hsub_card := ncard_sdiff_singleton_add_one heD hDfin
  exact hSP.indep_of_ncard_lt_rank (sdiff_subset.trans hD.subset_ground)
    (hDfin.subset sdiff_subset) (by omega)

/-- In a finite sparse paving matroid `M`, any two distinct dependent sets `D₁ ≠ D₂` of
cardinality `M.rank` satisfy `(D₁ ∩ D₂).ncard + 2 ≤ M.rank`. -/
theorem IsSparsePaving.ncard_inter_le_rank_sub_two_of_dep [M.Finite] (hSP : M.IsSparsePaving)
    (hD₁ : M.Dep D₁) (hD₁card : D₁.ncard = M.rank)
    (hD₂ : M.Dep D₂) (hD₂card : D₂.ncard = M.rank) (hne : D₁ ≠ D₂) :
    (D₁ ∩ D₂).ncard + 2 ≤ M.rank :=
  hSP.isPaving.ncard_inter_le_rank_sub_two
    (hSP.isHyperplane_and_isCircuit_of_dep hD₁ hD₁card).1
    (hSP.isHyperplane_and_isCircuit_of_dep hD₂ hD₂card).1 hne

/-- In a finite sparse paving matroid `M`, any dependent subset `D` of cardinality `M.rank` has
rank `M.rank - 1`. -/
theorem IsSparsePaving.rk_eq_rank_sub_one_of_dep [M.Finite] (hSP : M.IsSparsePaving)
    (hD : M.Dep D) (hDcard : D.ncard = M.rank) : M.rk D = M.rank - 1 := by
  have hH := (hSP.isHyperplane_and_isCircuit_of_dep hD hDcard).1
  have hrk := (isHyperplane_iff_rk_add_one_eq_rank.mp hH).2
  omega

/-- In a finite sparse paving matroid `M`, every subset `X ⊆ M.E` of cardinality at least
`M.rank + 1` is spanning (`M.rk X = M.rank`). -/
theorem IsSparsePaving.rk_eq_rank_of_rank_add_one_le [M.Finite] (hSP : M.IsSparsePaving)
    (hXE : X ⊆ M.E) (hXcard : M.rank + 1 ≤ X.ncard) : M.rk X = M.rank := by
  rw [hSP.isPaving.rk_eq_of_isPaving hXE]
  split_ifs with h
  · obtain ⟨H, hH, _, hXH, _⟩ := h
    have hHfin := M.set_finite H hH.subset_ground
    have hle1 : X.ncard ≤ H.ncard := ncard_le_ncard hXH hHfin
    have hle2 := hSP.ncard_le_rank_of_isHyperplane hH
    omega
  · exact min_eq_right (by omega)

/-- Exact rank formula for any subset `X ⊆ M.E` of a finite sparse paving matroid `M`:
`M.rk X = M.rank - 1` when `X` is dependent of cardinality `M.rank`, and
`M.rk X = min X.ncard M.rank` otherwise. -/
theorem IsSparsePaving.rk_eq_of_isSparsePaving [M.Finite] (hSP : M.IsSparsePaving)
    (hXE : X ⊆ M.E) :
    M.rk X =
      @ite ℕ (M.Dep X ∧ X.ncard = M.rank) (Classical.propDecidable _)
        (M.rank - 1) (min X.ncard M.rank) := by
  have hXfin : X.Finite := M.set_finite X hXE
  split_ifs with h
  · exact hSP.rk_eq_rank_sub_one_of_dep h.1 h.2
  · by_cases hlt : X.ncard < M.rank
    · rw [(hSP.indep_of_ncard_lt_rank hXE hXfin hlt).rk_eq_ncard, min_eq_left hlt.le]
    · by_cases heq : X.ncard = M.rank
      · have hI : M.Indep X := (not_dep_iff hXE).mp fun hD ↦ h ⟨hD, heq⟩
        rw [hI.rk_eq_ncard, heq, min_self]
      · rw [hSP.rk_eq_rank_of_rank_add_one_le hXE (by omega), min_eq_right (by omega)]

end Structure

/-! ### 2. Bansal–Pendavingh–van der Pol Johnson-Graph Bijection -/

section JohnsonBijection

/-- The finset of all `k`-element subsets of `V` that are dependent in `M`. -/
noncomputable def dependentRankSubsets {V : Type*} [Fintype V]
    (M : Matroid V) (k : ℕ) : Finset {s : Finset V // s.card = k} :=
  @Finset.filter {s : Finset V // s.card = k} (fun s ↦ M.Dep (s.1 : Set V))
    (Classical.decPred _) Finset.univ

/-- Unfolded definition of `Matroid.dependentRankSubsets`. -/
theorem dependentRankSubsets_def {V : Type*} [Fintype V] (M : Matroid V) (k : ℕ) :
    M.dependentRankSubsets k =
      @Finset.filter {s : Finset V // s.card = k} (fun s ↦ M.Dep (s.1 : Set V))
        (Classical.decPred _) Finset.univ := by
  rfl

/-- Membership characterization for `Matroid.dependentRankSubsets`. -/
@[simp, grind =]
theorem mem_dependentRankSubsets_iff {V : Type*} [Fintype V] (M : Matroid V) (k : ℕ)
    (s : {s : Finset V // s.card = k}) :
    s ∈ M.dependentRankSubsets k ↔ M.Dep (s.1 : Set V) := by
  simp [dependentRankSubsets]

/-- Filter presentation of `Matroid.dependentRankSubsets` for any decidability instance. -/
theorem dependentRankSubsets_eq_filter {V : Type*} [Fintype V] (M : Matroid V) (k : ℕ)
    [DecidablePred fun s : {s : Finset V // s.card = k} ↦ M.Dep (s.1 : Set V)] :
    M.dependentRankSubsets k = Finset.univ.filter fun s ↦ M.Dep (s.1 : Set V) := by
  ext s
  simp

/-- For any finite sparse paving matroid `M` of rank `k`, the dependent `k`-subsets form an
independent set in the Johnson graph `SimpleGraph.johnsonGraph V k`. -/
theorem IsSparsePaving.dependentRankSubsets_isIndepSet_johnsonGraph {V : Type*}
    [Fintype V] [DecidableEq V] {M : Matroid V} {k : ℕ}
    (hSP : M.IsSparsePaving) (hrank : M.rank = k) :
    (SimpleGraph.johnsonGraph V k).IsIndepSet (M.dependentRankSubsets k : Set _) := by
  intro s₁ hs₁ s₂ hs₂ hne hadj
  rw [Finset.mem_coe, mem_dependentRankSubsets_iff] at hs₁ hs₂
  rw [SimpleGraph.johnsonGraph_adj] at hadj
  have hs₁card : (s₁.1 : Set V).ncard = M.rank := by simp [s₁.2, hrank]
  have hs₂card : (s₂.1 : Set V).ncard = M.rank := by simp [s₂.2, hrank]
  have hne' : (s₁.1 : Set V) ≠ (s₂.1 : Set V) := by
    intro heq
    exact hne (Subtype.ext (Finset.coe_inj.mp heq))
  have hinter := hSP.ncard_inter_le_rank_sub_two_of_dep hs₁ hs₁card hs₂ hs₂card hne'
  have hinter_card : ((s₁.1 : Set V) ∩ (s₂.1 : Set V)).ncard = (s₁.1 ∩ s₂.1).card := by
    rw [← Finset.coe_inter, Set.ncard_coe_finset]
  omega

/-- Bundled membership of `M.dependentRankSubsets k` in `(SimpleGraph.johnsonGraph V k).indepSets`
for a finite sparse paving matroid `M` of rank `k`. -/
lemma IsSparsePaving.dependentRankSubsets_mem_indepSets {V : Type*}
    [Fintype V] [DecidableEq V] {M : Matroid V} {k : ℕ}
    (hSP : M.IsSparsePaving) (hrank : M.rank = k) :
    M.dependentRankSubsets k ∈ (SimpleGraph.johnsonGraph V k).indepSets :=
  SimpleGraph.mem_indepSets_iff.mpr (hSP.dependentRankSubsets_isIndepSet_johnsonGraph hrank)

/-- Duality for `dependentRankSubsets`: when `M.E = Set.univ` and `M.rank = k`, the dependent
`(Fintype.card V - k)`-subsets of `M✶` are the complements of `M.dependentRankSubsets k`. -/
theorem dependentRankSubsets_dual_eq {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matroid V} {k : ℕ} (hE : M.E = Set.univ) (hrank : M.rank = k) :
    M✶.dependentRankSubsets (Fintype.card V - k) =
      (M.dependentRankSubsets k).image
        (fun s ↦ ⟨s.1ᶜ, by rw [Finset.card_compl, s.2]⟩) := by
  have hsum : M.rank + M✶.rank = Fintype.card V := by
    have h := M.rank_add_dual_rank
    rwa [hE, Set.ncard_univ, Nat.card_eq_fintype_card] at h
  have hkn : k ≤ Fintype.card V := by omega
  have hdrank : M✶.rank = Fintype.card V - k := by omega
  have dep_dual_iff : ∀ t : {t : Finset V // t.card = Fintype.card V - k},
      M✶.Dep (t.1 : Set V) ↔ M.Dep ((t.1ᶜ : Finset V) : Set V) := by
    intro t
    have htE' : (t.1 : Set V) ⊆ M.E := by rw [hE]; exact subset_univ _
    have htE : (t.1 : Set V) ⊆ M✶.E := by rwa [dual_ground]
    have htcE : ((t.1ᶜ : Finset V) : Set V) ⊆ M.E := by rw [hE]; exact subset_univ _
    have htcard : (t.1 : Set V).ncard = M✶.rank := by simp [t.2, hdrank]
    have htccard : ((t.1ᶜ : Finset V) : Set V).ncard = M.rank := by
      rw [Set.ncard_coe_finset, Finset.card_compl, t.2]
      omega
    have hind_iff : M✶.Indep (t.1 : Set V) ↔ M✶.IsBase (t.1 : Set V) := by
      refine ⟨fun hI ↦ hI.isBase_of_eRk_ge (t.1 : Set V).toFinite ?_, IsBase.indep⟩
      rw [hI.eRk_eq_encard, ← M✶.cast_rank_eq, ← htcard, (t.1 : Set V).toFinite.cast_ncard_eq]
    have hindc_iff : M.Indep ((t.1ᶜ : Finset V) : Set V) ↔
        M.IsBase ((t.1ᶜ : Finset V) : Set V) := by
      refine ⟨fun hI ↦ hI.isBase_of_eRk_ge ((t.1ᶜ : Finset V) : Set V).toFinite ?_, IsBase.indep⟩
      rw [hI.eRk_eq_encard, ← M.cast_rank_eq, ← htccard,
        ((t.1ᶜ : Finset V) : Set V).toFinite.cast_ncard_eq]
    have hcomp_eq : M.E \ (t.1 : Set V) = ((t.1ᶜ : Finset V) : Set V) := by
      rw [hE, Finset.coe_compl, compl_eq_univ_sdiff]
    rw [dep_iff, dep_iff, and_iff_left htE, and_iff_left htcE, hind_iff, hindc_iff,
      dual_isBase_iff htE', hcomp_eq]
  ext t
  simp only [mem_dependentRankSubsets_iff, Finset.mem_image]
  constructor
  · intro ht
    refine ⟨⟨t.1ᶜ, by rw [Finset.card_compl, t.2]; omega⟩, ?_, ?_⟩
    · exact (dep_dual_iff t).mp ht
    · exact Subtype.ext (compl_compl t.1)
  · rintro ⟨s, hs, hst⟩
    have hs_eq : t.1ᶜ = s.1 := by
      have := congrArg (fun u : {u : Finset V // u.card = Fintype.card V - k} ↦ u.1ᶜ) hst
      simpa using this.symm
    exact (dep_dual_iff t).mpr (by rwa [hs_eq])

/-- For a finite sparse paving matroid `M` on `Set.univ` of rank `k`, `M✶.dependentRankSubsets
(Fintype.card V - k)` equals the complement image of `M.dependentRankSubsets k` and forms an
independent set in `SimpleGraph.johnsonGraph V (Fintype.card V - k)`. -/
theorem IsSparsePaving.dependentRankSubsets_dual {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matroid V} {k : ℕ} (hSP : M.IsSparsePaving) (hE : M.E = Set.univ)
    (hrank : M.rank = k) :
    M✶.dependentRankSubsets (Fintype.card V - k) =
      (M.dependentRankSubsets k).image
        (fun s ↦ ⟨s.1ᶜ, by rw [Finset.card_compl, s.2]⟩) ∧
    (SimpleGraph.johnsonGraph V (Fintype.card V - k)).IsIndepSet
      (M✶.dependentRankSubsets (Fintype.card V - k) : Set _) := by
  have hsum : M.rank + M✶.rank = Fintype.card V := by
    have h := M.rank_add_dual_rank
    rwa [hE, Set.ncard_univ, Nat.card_eq_fintype_card] at h
  have hdrank : M✶.rank = Fintype.card V - k := by omega
  exact ⟨dependentRankSubsets_dual_eq hE hrank,
    hSP.dual.dependentRankSubsets_isIndepSet_johnsonGraph hdrank⟩

private lemma exists_subset_notMem_johnsonIndep {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk1 : 1 ≤ k) (A : (SimpleGraph.johnsonGraph V k).indepSets)
    {T : Finset V} (hT : k + 1 ≤ T.card) :
    ∃ s : {s : Finset V // s.card = k}, s.1 ⊆ T ∧ s ∉ A.1 := by
  obtain ⟨U, hUT, hUcard⟩ := Finset.exists_subset_card_eq hT
  have hU1 : 1 < U.card := by omega
  obtain ⟨x, hxU, y, hyU, hxy⟩ := Finset.one_lt_card.mp hU1
  let s₁ : {s : Finset V // s.card = k} :=
    ⟨U.erase x, by rw [Finset.card_erase_of_mem hxU, hUcard]; omega⟩
  let s₂ : {s : Finset V // s.card = k} :=
    ⟨U.erase y, by rw [Finset.card_erase_of_mem hyU, hUcard]; omega⟩
  have hadj : (SimpleGraph.johnsonGraph V k).Adj s₁ s₂ := by
    rw [SimpleGraph.johnsonGraph_adj]
    have hinter : s₁.1 ∩ s₂.1 = (U.erase x).erase y := by
      ext z
      simp only [s₁, s₂, Finset.mem_inter, Finset.mem_erase]
      tauto
    have hy_mem : y ∈ U.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyU⟩
    rw [hinter, Finset.card_erase_of_mem hy_mem, Finset.card_erase_of_mem hxU, hUcard]
    omega
  have hAindep := SimpleGraph.mem_indepSets_iff.mp A.2
  by_cases hs₁ : s₁ ∈ A.1
  · refine ⟨s₂, (Finset.erase_subset y U).trans hUT, fun hs₂ ↦ ?_⟩
    exact hAindep hs₁ hs₂ (fun heq ↦ hadj.ne heq) hadj
  · exact ⟨s₁, (Finset.erase_subset x U).trans hUT, hs₁⟩

/-- The sparse paving matroid on `V` associated to an independent set `A` of the Johnson graph
`SimpleGraph.johnsonGraph V k` (for `1 ≤ k`): its independent sets are the subsets of `V` of
cardinality at most `k` that do not belong to `A`. -/
noncomputable def sparsePavingOfJohnsonIndep {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk1 : 1 ≤ k) (A : (SimpleGraph.johnsonGraph V k).indepSets) : Matroid V :=
  let Ind : Set V → Prop := fun I ↦ I.encard ≤ k ∧ ∀ h ∈ A.1, (h.1 : Set V) ≠ I
  (IndepMatroid.ofBddAugment Set.univ Ind
    ⟨by simp, fun h _ heq ↦ by
      have hc : h.1.card = 0 := by simp [← Set.ncard_coe_finset, heq]
      omega⟩
    (fun I J hJ hIJ ↦ by
      refine ⟨(encard_mono hIJ).trans hJ.1, fun h hhA heq ↦ ?_⟩
      have hJfin : J.Finite := J.toFinite
      have hJcard_le : J.ncard ≤ k := by
        have h1 := hJ.1
        rwa [← hJfin.cast_ncard_eq, Nat.cast_le] at h1
      have hIcard_eq : I.ncard = k := by
        rw [← heq, Set.ncard_coe_finset, h.2]
      have hIJ_eq : I = J := eq_of_subset_of_ncard_le hIJ (by omega) hJfin
      exact hJ.2 h hhA (heq.trans hIJ_eq))
    (fun {I J} hI hJ hlt ↦ by
      classical
      have hIfin : I.Finite := I.toFinite
      have hJfin : J.Finite := J.toFinite
      have hlt_nat : I.ncard < J.ncard := by
        rwa [← hIfin.cast_ncard_eq, ← hJfin.cast_ncard_eq, Nat.cast_lt] at hlt
      have hJ_le : J.ncard ≤ k := by
        have h1 := hJ.1
        rwa [← hJfin.cast_ncard_eq, Nat.cast_le] at h1
      by_cases hIlt : I.ncard + 1 < k
      · obtain ⟨e, heJ, heI⟩ := Set.not_subset.mp fun hsub ↦
          hlt_nat.not_ge (ncard_le_ncard hsub hIfin)
        refine ⟨e, heJ, heI, ?_, fun h hhA heq ↦ ?_⟩
        · rw [encard_insert_of_notMem heI, ← hIfin.cast_ncard_eq]
          exact_mod_cast (by omega : I.ncard + 1 ≤ k)
        · have hcard := congrArg Set.ncard heq
          rw [Set.ncard_coe_finset, h.2, ncard_insert_of_notMem heI hIfin] at hcard
          omega
      · have hIcard : I.ncard + 1 = k := by omega
        have hJcard : J.ncard = k := by omega
        by_cases hsdiff : (J \ I).ncard ≤ 1
        · have hpos : 0 < (J \ I).ncard := by
            by_contra h0
            have hemp : J \ I = ∅ := (ncard_eq_zero hJfin.sdiff).mp (by omega)
            have hJI : J ⊆ I := sdiff_eq_empty.mp hemp
            exact hlt_nat.not_ge (ncard_le_ncard hJI hIfin)
          have h1 : (J \ I).ncard = 1 := by omega
          obtain ⟨e, he_eq⟩ := Set.ncard_eq_one.mp h1
          have heJI : e ∈ J \ I := he_eq ▸ rfl
          have hsum : (J ∩ I).ncard + (J \ I).ncard = J.ncard := by
            have hdj : Disjoint (J ∩ I) (J \ I) :=
              disjoint_sdiff_right.mono_left inter_subset_right
            rw [← ncard_union_eq hdj (hJfin.subset inter_subset_left) hJfin.sdiff,
              inter_union_sdiff]
          have hIJ_sub : I ⊆ J :=
            (eq_of_subset_of_ncard_le inter_subset_right (by omega) hIfin).symm.trans_subset
              inter_subset_left
          have hJ_eq : insert e I = J := by
            ext x
            by_cases hxe : x = e
            · subst hxe; simp [heJI.1]
            · simp only [mem_insert_iff, hxe, false_or]
              exact ⟨fun hx ↦ hIJ_sub hx, fun hx ↦ by_contra fun hxI ↦
                hxe (by simpa [he_eq] using show x ∈ J \ I from ⟨hx, hxI⟩)⟩
          exact ⟨e, heJI.1, heJI.2, hJ_eq ▸ hJ⟩
        · have hsdiff2 : 1 < (J \ I).ncard := by omega
          obtain ⟨e₁, e₂, he₁, he₂, hene⟩ := (one_lt_ncard_iff hJfin.sdiff).mp hsdiff2
          have hIfin_card : hIfin.toFinset.card = I.ncard :=
            (Set.ncard_eq_toFinset_card I hIfin).symm
          let S₁ : {s : Finset V // s.card = k} :=
            ⟨insert e₁ hIfin.toFinset, by
              rw [Finset.card_insert_of_notMem (by simpa using he₁.2), hIfin_card]
              omega⟩
          let S₂ : {s : Finset V // s.card = k} :=
            ⟨insert e₂ hIfin.toFinset, by
              rw [Finset.card_insert_of_notMem (by simpa using he₂.2), hIfin_card]
              omega⟩
          have hadj : (SimpleGraph.johnsonGraph V k).Adj S₁ S₂ := by
            rw [SimpleGraph.johnsonGraph_adj]
            have hinter : S₁.1 ∩ S₂.1 = hIfin.toFinset := by
              ext z
              simp only [S₁, S₂, Finset.mem_inter, Finset.mem_insert,
                Set.Finite.mem_toFinset]
              refine ⟨?_, fun hz ↦ ⟨Or.inr hz, Or.inr hz⟩⟩
              rintro ⟨rfl | hz, rfl | hz'⟩
              · exact absurd rfl hene
              · exact hz'
              · exact hz
              · exact hz
            rw [hinter, hIfin_card]
            omega
          have hAindep := SimpleGraph.mem_indepSets_iff.mp A.2
          have hins_ind : ∀ (e : V) (heI : e ∉ I)
              (hscard : (insert e hIfin.toFinset : Finset V).card = k),
              (⟨insert e hIfin.toFinset, hscard⟩ : {s : Finset V // s.card = k}) ∉ A.1 →
                Ind (insert e I) := by
            intro e heI hscard hsnot
            refine ⟨?_, fun h hhA heq ↦ hsnot ?_⟩
            · rw [encard_insert_of_notMem heI, ← hIfin.cast_ncard_eq]
              exact_mod_cast (by omega : I.ncard + 1 ≤ k)
            · have hsub : h = ⟨insert e hIfin.toFinset, hscard⟩ := by
                apply Subtype.ext
                ext z
                have hz := congrArg (z ∈ ·) heq
                simpa using hz
              exact hsub ▸ hhA
          by_cases hs₁ : S₁ ∈ A.1
          · have hs₂ : S₂ ∉ A.1 := fun hs₂ ↦ hAindep hs₁ hs₂ (fun heq ↦ hadj.ne heq) hadj
            exact ⟨e₂, he₂.1, he₂.2, hins_ind e₂ he₂.2 S₂.2 hs₂⟩
          · exact ⟨e₁, he₁.1, he₁.2, hins_ind e₁ he₁.2 S₁.2 hs₁⟩)
    ⟨k, fun _ hI ↦ hI.1⟩
    (fun _ _ ↦ Set.subset_univ _)).matroid

/-- The ground set of `sparsePavingOfJohnsonIndep hk1 A` is `Set.univ`. -/
@[simp]
theorem sparsePavingOfJohnsonIndep_ground {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk1 : 1 ≤ k) (A : (SimpleGraph.johnsonGraph V k).indepSets) :
    (sparsePavingOfJohnsonIndep hk1 A).E = Set.univ := by
  rfl

/-- Characterization of independent sets in `sparsePavingOfJohnsonIndep hk1 A`. -/
@[simp]
theorem sparsePavingOfJohnsonIndep_indep_iff {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk1 : 1 ≤ k) (A : (SimpleGraph.johnsonGraph V k).indepSets) (I : Set V) :
    (sparsePavingOfJohnsonIndep hk1 A).Indep I ↔
      I.encard ≤ k ∧ ∀ h ∈ A.1, (h.1 : Set V) ≠ I := by
  rfl

/-- For `1 ≤ k ≤ Fintype.card V - 1`, `sparsePavingOfJohnsonIndep hk1 A` has rank `k`. -/
theorem sparsePavingOfJohnsonIndep_rank {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1)
    (A : (SimpleGraph.johnsonGraph V k).indepSets) :
    (sparsePavingOfJohnsonIndep hk1 A).rank = k := by
  let M := sparsePavingOfJohnsonIndep hk1 A
  have hk_lt : k + 1 ≤ (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]
    omega
  obtain ⟨s, -, hsnot⟩ := exists_subset_notMem_johnsonIndep hk1 A hk_lt
  have hs_ind : M.Indep (s.1 : Set V) := by
    rw [sparsePavingOfJohnsonIndep_indep_iff]
    refine ⟨?_, fun h hhA heq ↦ hsnot ?_⟩
    · rw [← (s.1 : Set V).toFinite.cast_ncard_eq, Set.ncard_coe_finset, s.2]
    · exact Subtype.ext (Finset.coe_inj.mp heq) ▸ hhA
  have hle : M.rank ≤ k := by
    obtain ⟨B, hB⟩ := M.exists_isBase
    have hB_le := (sparsePavingOfJohnsonIndep_indep_iff hk1 A B).mp hB.indep |>.1
    rw [← hB.finite.cast_ncard_eq, hB.ncard_eq_rank, Nat.cast_le] at hB_le
    exact hB_le
  have hge : k ≤ M.rank := by
    have h1 : (s.1 : Set V).encard ≤ M.eRank := hs_ind.encard_le_eRank
    rw [← M.cast_rank_eq, ← (s.1 : Set V).toFinite.cast_ncard_eq,
      Set.ncard_coe_finset, s.2, Nat.cast_le] at h1
    exact h1
  exact le_antisymm hle hge

/-- For every `1 ≤ k` and every independent set `A` of `SimpleGraph.johnsonGraph V k`, the
matroid `sparsePavingOfJohnsonIndep hk1 A` is sparse paving. -/
theorem sparsePavingOfJohnsonIndep_isSparsePaving {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk1 : 1 ≤ k) (A : (SimpleGraph.johnsonGraph V k).indepSets) :
    (sparsePavingOfJohnsonIndep hk1 A).IsSparsePaving := by
  let M := sparsePavingOfJohnsonIndep hk1 A
  have hP : M.IsPaving := by
    rw [isPaving_iff_forall_indep]
    intro I _ hlt
    obtain ⟨B, hB⟩ := M.exists_isBase
    have hB_le : M.eRank ≤ k := by
      rw [← hB.encard_eq_eRank]
      exact (sparsePavingOfJohnsonIndep_indep_iff hk1 A B).mp hB.indep |>.1
    have hIlt : I.encard < k := hlt.trans_le hB_le
    rw [sparsePavingOfJohnsonIndep_indep_iff]
    refine ⟨hIlt.le, fun h _ heq ↦ ?_⟩
    rw [← heq, ← (h.1 : Set V).toFinite.cast_ncard_eq, Set.ncard_coe_finset, h.2] at hIlt
    exact lt_irrefl _ hIlt
  refine ⟨hP, ?_⟩
  rw [isPaving_iff_forall_indep]
  intro I hIE hlt
  rw [dual_ground, sparsePavingOfJohnsonIndep_ground] at hIE
  by_cases hkn : k ≤ Fintype.card V - 1
  · have hMrk : M.rank = k := sparsePavingOfJohnsonIndep_rank hk1 hkn A
    have hsum : M.rank + M✶.rank = Fintype.card V := by
      have h := M.rank_add_dual_rank
      rwa [sparsePavingOfJohnsonIndep_ground, Set.ncard_univ,
        Nat.card_eq_fintype_card] at h
    have hIlt_nat : I.ncard < Fintype.card V - k := by
      rw [← M✶.cast_rank_eq, ← I.toFinite.cast_ncard_eq, Nat.cast_lt] at hlt
      omega
    let T : Finset V := Finset.univ \ I.toFinite.toFinset
    have hIfin_card : I.toFinite.toFinset.card = I.ncard :=
      (Set.ncard_eq_toFinset_card I I.toFinite).symm
    have hTcard : k + 1 ≤ T.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hIfin_card]
      omega
    obtain ⟨s, hsT, hsnot⟩ := exists_subset_notMem_johnsonIndep hk1 A hTcard
    have hs_ind : M.Indep (s.1 : Set V) := by
      rw [sparsePavingOfJohnsonIndep_indep_iff]
      refine ⟨?_, fun h hhA heq ↦ hsnot ?_⟩
      · rw [← (s.1 : Set V).toFinite.cast_ncard_eq, Set.ncard_coe_finset, s.2]
      · exact Subtype.ext (Finset.coe_inj.mp heq) ▸ hhA
    have hs_base : M.IsBase (s.1 : Set V) := by
      refine hs_ind.isBase_of_eRk_ge (s.1 : Set V).toFinite ?_
      rw [hs_ind.eRk_eq_encard, ← M.cast_rank_eq,
        ← (s.1 : Set V).toFinite.cast_ncard_eq, Set.ncard_coe_finset, s.2, hMrk]
    have hdj : Disjoint I (s.1 : Set V) := by
      refine Set.disjoint_left.mpr fun x hxI hxs ↦ ?_
      have hxT := Finset.mem_sdiff.mp (hsT hxs)
      exact hxT.2 ((I.toFinite.mem_toFinset).mpr hxI)
    exact (dual_indep_iff_exists hIE).mpr ⟨(s.1 : Set V), hs_base, hdj⟩
  · have hn_le_k : Fintype.card V ≤ k := by omega
    have hM_ge : Fintype.card V - 1 ≤ M.rank := by
      by_cases hn0 : Fintype.card V = 0
      · simp [hn0]
      · have hle : ((Fintype.card V - 1 : ℕ) : ℕ∞) ≤ (Set.univ : Set V).encard := by
          simp
        obtain ⟨J, -, hJcard⟩ := exists_subset_encard_eq hle
        have hJ_ind : M.Indep J := by
          rw [sparsePavingOfJohnsonIndep_indep_iff]
          have hJlt : J.encard < k := by
            rw [hJcard]
            exact_mod_cast (by omega : Fintype.card V - 1 < k)
          refine ⟨hJlt.le, fun h _ heq ↦ ?_⟩
          rw [← heq, ← (h.1 : Set V).toFinite.cast_ncard_eq,
            Set.ncard_coe_finset, h.2] at hJlt
          exact lt_irrefl _ hJlt
        have h1 := hJ_ind.encard_le_eRank
        rw [hJcard, ← M.cast_rank_eq, Nat.cast_le] at h1
        exact h1
    have hsum : M.rank + M✶.rank = Fintype.card V := by
      have h := M.rank_add_dual_rank
      rwa [sparsePavingOfJohnsonIndep_ground, Set.ncard_univ,
        Nat.card_eq_fintype_card] at h
    have hdual_le : M✶.rank ≤ 1 := by omega
    have hI0 : I.encard = 0 := by
      rw [← M✶.cast_rank_eq] at hlt
      have hle : M✶.rank ≤ 1 := hdual_le
      have hlt' : I.ncard < M✶.rank := by
        rwa [← I.toFinite.cast_ncard_eq, Nat.cast_lt] at hlt
      have hnc : I.ncard = 0 := by omega
      rw [← I.toFinite.cast_ncard_eq, hnc, Nat.cast_zero]
    rw [encard_eq_zero.mp hI0]
    exact M✶.empty_indep

/-- Recovering the Johnson-graph independent set `A` as the dependent `k`-subsets of
`sparsePavingOfJohnsonIndep hk1 A`. -/
@[simp]
theorem sparsePavingOfJohnsonIndep_dependentRankSubsets {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk1 : 1 ≤ k) (A : (SimpleGraph.johnsonGraph V k).indepSets) :
    (sparsePavingOfJohnsonIndep hk1 A).dependentRankSubsets k = A.1 := by
  ext s
  simp only [mem_dependentRankSubsets_iff, dep_iff, sparsePavingOfJohnsonIndep_ground,
    subset_univ, and_true, sparsePavingOfJohnsonIndep_indep_iff]
  have hcard : (s.1 : Set V).encard ≤ k := by
    rw [← (s.1 : Set V).toFinite.cast_ncard_eq, Set.ncard_coe_finset, s.2]
  simp only [hcard, true_and, not_forall, not_not]
  constructor
  · rintro ⟨h, hhA, heq⟩
    have hs_eq : h = s := Subtype.ext (Finset.coe_inj.mp heq)
    exact hs_eq ▸ hhA
  · intro hsA
    exact ⟨s, hsA, rfl⟩

/-- The **Bansal–Pendavingh–van der Pol bijection**: for `1 ≤ k ≤ Fintype.card V - 1`, sparse
paving matroids on ground set `Set.univ : Set V` of rank `k` are in canonical bijection with
independent sets of the Johnson graph `SimpleGraph.johnsonGraph V k`. -/
noncomputable def sparsePavingJohnsonEquiv {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) :
    {M : Matroid V // M.E = Set.univ ∧ M.rank = k ∧ M.IsSparsePaving} ≃
      (SimpleGraph.johnsonGraph V k).indepSets where
  toFun M := ⟨M.1.dependentRankSubsets k,
    M.2.2.2.dependentRankSubsets_mem_indepSets M.2.2.1⟩
  invFun A := ⟨sparsePavingOfJohnsonIndep hk1 A,
    sparsePavingOfJohnsonIndep_ground hk1 A,
    sparsePavingOfJohnsonIndep_rank hk1 hkn A,
    sparsePavingOfJohnsonIndep_isSparsePaving hk1 A⟩
  left_inv M := by
    obtain ⟨M, hE, hrank, hSP⟩ := M
    apply Subtype.ext
    refine ext_indep (by simp [hE]) fun I _ ↦ ?_
    change (sparsePavingOfJohnsonIndep hk1 _).Indep I ↔ M.Indep I
    rw [sparsePavingOfJohnsonIndep_indep_iff]
    constructor
    · rintro ⟨hIcard, hnot⟩
      have hIfin : I.Finite := I.toFinite
      have hI_le : I.ncard ≤ k := by
        rwa [← hIfin.cast_ncard_eq, Nat.cast_le] at hIcard
      by_cases hlt : I.ncard < k
      · exact hSP.indep_of_ncard_lt_rank (hE ▸ subset_univ I) hIfin (hrank.symm ▸ hlt)
      · have hIeq : I.ncard = k := by omega
        refine (not_dep_iff (hE ▸ subset_univ I)).mp fun hD ↦ ?_
        have hIfin_card : hIfin.toFinset.card = I.ncard :=
          (Set.ncard_eq_toFinset_card I hIfin).symm
        let s : {s : Finset V // s.card = k} :=
          ⟨hIfin.toFinset, by rw [hIfin_card, hIeq]⟩
        have hsA : s ∈ M.dependentRankSubsets k := by
          rw [mem_dependentRankSubsets_iff]
          simpa [s] using hD
        exact hnot s hsA (by simp [s])
    · intro hI
      have hIcard : I.encard ≤ k := by
        have h := hI.encard_le_eRank
        rwa [← M.cast_rank_eq, hrank] at h
      refine ⟨hIcard, fun h hhA heq ↦ ?_⟩
      change h ∈ M.dependentRankSubsets k at hhA
      rw [mem_dependentRankSubsets_iff, heq] at hhA
      exact hhA.not_indep hI
  right_inv A := Subtype.ext (sparsePavingOfJohnsonIndep_dependentRankSubsets hk1 A)

/-- Evaluation of `sparsePavingJohnsonEquiv` on a sparse paving matroid. -/
@[simp]
theorem sparsePavingJohnsonEquiv_apply {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1)
    (M : {M : Matroid V // M.E = Set.univ ∧ M.rank = k ∧ M.IsSparsePaving}) :
    (sparsePavingJohnsonEquiv hk1 hkn M).1 = M.1.dependentRankSubsets k := by
  rfl

/-- Evaluation of `(sparsePavingJohnsonEquiv hk1 hkn).symm` on a Johnson independent set. -/
@[simp]
theorem sparsePavingJohnsonEquiv_symm_apply {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1)
    (A : (SimpleGraph.johnsonGraph V k).indepSets) :
    ((sparsePavingJohnsonEquiv hk1 hkn).symm A).1 = sparsePavingOfJohnsonIndep hk1 A := by
  rfl

/-- Exact counting identity: for `1 ≤ k ≤ Fintype.card V - 1`, the number of sparse paving
matroids on `Set.univ : Set V` of rank `k` equals `(SimpleGraph.johnsonGraph V k).indepSets.card`.
-/
theorem card_sparsePaving_eq_card_indepSets {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) :
    Nat.card {M : Matroid V // M.E = Set.univ ∧ M.rank = k ∧ M.IsSparsePaving} =
      (SimpleGraph.johnsonGraph V k).indepSets.card := by
  rw [Nat.card_congr (sparsePavingJohnsonEquiv hk1 hkn), Nat.card_eq_fintype_card,
    Fintype.card_coe]

end JohnsonBijection

/-! ### 3. The Mayhew–Newman–Welsh–Whittle Conjecture -/

section AsymptoticConjecture

open scoped Topology

/-- **Mayhew–Newman–Welsh–Whittle Conjecture** (Mayhew, Newman, Welsh, and Whittle, *On the
asymptotic proportion of connected matroids*, European J. Combin. 32 (2011), no. 6, 882–890,
Conjecture 1.6): asymptotically almost every labeled matroid on `Fin n` is sparse paving, i.e. the
ratio of the number of sparse paving matroids on `Set.univ : Set (Fin n)` to the total number of
matroids on `Set.univ : Set (Fin n)` tends to `1` as `n → ∞`. -/
def MayhewNewmanWelshWhittleConjecture : Prop :=
  Filter.Tendsto
    (fun n : ℕ ↦
      (Nat.card {M : Matroid (Fin n) // M.E = Set.univ ∧ M.IsSparsePaving} : ℝ) /
        (Nat.card {M : Matroid (Fin n) // M.E = Set.univ} : ℝ))
    Filter.atTop (nhds (1 : ℝ))

/-- Definitional unfolding of `Matroid.MayhewNewmanWelshWhittleConjecture`. -/
theorem mayhewNewmanWelshWhittleConjecture_def :
    MayhewNewmanWelshWhittleConjecture =
      Filter.Tendsto
        (fun n : ℕ ↦
          (Nat.card {M : Matroid (Fin n) // M.E = Set.univ ∧ M.IsSparsePaving} : ℝ) /
            (Nat.card {M : Matroid (Fin n) // M.E = Set.univ} : ℝ))
        Filter.atTop (nhds (1 : ℝ)) := by
  rfl

/-- Logical equivalence unfolding `Matroid.MayhewNewmanWelshWhittleConjecture`. -/
@[simp, grind =]
theorem mayhewNewmanWelshWhittleConjecture_iff :
    MayhewNewmanWelshWhittleConjecture ↔
      Filter.Tendsto
        (fun n : ℕ ↦
          (Nat.card {M : Matroid (Fin n) // M.E = Set.univ ∧ M.IsSparsePaving} : ℝ) /
            (Nat.card {M : Matroid (Fin n) // M.E = Set.univ} : ℝ))
        Filter.atTop (nhds (1 : ℝ)) := by
  rfl

end AsymptoticConjecture

/-! ### 4. Concrete Separation Witnesses -/

section Witnesses

/-- Non-uniformity witness: on `Fin 4`, there exists a sparse paving matroid on `Set.univ` of
rank `2` that is not equal to any uniform matroid `unifOn E k` (and in particular not equal to
`unif 2 4`). -/
theorem exists_isSparsePaving_ne_unif :
    ∃ M : Matroid (Fin 4), M.E = Set.univ ∧ M.rank = 2 ∧ M.IsSparsePaving ∧
      ∀ E k, M ≠ unifOn E k := by
  let s : {s : Finset (Fin 4) // s.card = 2} := ⟨{0, 1}, by decide⟩
  let A_set : Finset {s : Finset (Fin 4) // s.card = 2} := {s}
  have hA_indep : (SimpleGraph.johnsonGraph (Fin 4) 2).IsIndepSet (A_set : Set _) := by
    intro a ha b hb hne _
    simp only [A_set, Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    exact hne (ha.trans hb.symm)
  let A : (SimpleGraph.johnsonGraph (Fin 4) 2).indepSets :=
    ⟨A_set, SimpleGraph.mem_indepSets_iff.mpr hA_indep⟩
  let M := sparsePavingOfJohnsonIndep (k := 2) (by omega) A
  refine ⟨M, sparsePavingOfJohnsonIndep_ground (by omega) A,
    sparsePavingOfJohnsonIndep_rank (by omega) (by decide) A,
    sparsePavingOfJohnsonIndep_isSparsePaving (by omega) A, fun E k hEq ↦ ?_⟩
  have hE : E = Set.univ := by
    have h := congrArg Matroid.E hEq
    simpa [M] using h.symm
  subst hE
  have h02 : M.Indep ({0, 2} : Set (Fin 4)) := by
    rw [sparsePavingOfJohnsonIndep_indep_iff]
    refine ⟨by rw [Set.encard_pair (by decide)]; decide, fun h hhA heq ↦ ?_⟩
    have hhs : h = s := Finset.mem_singleton.mp hhA
    rw [hhs] at heq
    have h1 : (1 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) := by simp
    have h1_in : (1 : Fin 4) ∈ ({0, 2} : Set (Fin 4)) := by
      have heq' : ({0, 1} : Set (Fin 4)) = {0, 2} := by simpa [s] using heq
      exact heq' ▸ h1
    revert h1_in; decide
  have hk2 : 2 ≤ k := by
    rw [hEq, unifOn_indep_iff, Set.encard_pair (by decide)] at h02
    exact Nat.cast_le.mp h02.2
  have h01_unif : (unifOn Set.univ k).Indep ({0, 1} : Set (Fin 4)) := by
    rw [unifOn_indep_iff, Set.encard_pair (by decide)]
    exact ⟨Set.subset_univ _, Nat.cast_le.mpr hk2⟩
  rw [← hEq, sparsePavingOfJohnsonIndep_indep_iff] at h01_unif
  exact h01_unif.2 s (Finset.mem_singleton_self s) (by simp [s])

/-- Non-equivalence witness: on `Fin 4`, there exists a paving matroid on `Set.univ` of rank `2`
that is not sparse paving (`{0, 1, 2}` of rank `1` plus coloop `3`, whose dual has loop `3`
and rank `2`). -/
theorem exists_isPaving_not_isSparsePaving :
    ∃ M : Matroid (Fin 4), M.E = Set.univ ∧ M.rank = 2 ∧ M.IsPaving ∧ ¬ M.IsSparsePaving := by
  let S : Set (Fin 4) := ({0, 1, 2} : Finset (Fin 4))
  let T : Set (Fin 4) := ({3} : Finset (Fin 4))
  have hST : S ∪ T = Set.univ := by
    ext x
    fin_cases x <;> simp [S, T]
  have hdj : Disjoint (unifOn S 1).E (freeOn T).E := by
    rw [unifOn_ground, freeOn_ground]
    refine Set.disjoint_left.mpr fun x hxS hxT ↦ ?_
    simp only [T, Finset.coe_singleton, Set.mem_singleton_iff] at hxT
    subst hxT
    revert hxS; decide
  let M := (unifOn S 1).disjointSum (freeOn T) hdj
  have hME : M.E = Set.univ := by
    rw [disjointSum_ground_eq, unifOn_ground, freeOn_ground, hST]
  have hSenc : S.encard = 3 := by
    rw [← S.toFinite.cast_ncard_eq, show S.ncard = 3 by simp [S]]
    rfl
  have hMrank : M.rank = 2 := by
    rw [disjointSum_rank _ _ hdj, rank_def, unifOn_eRank_eq, hSenc,
      rank_def, eRank_freeOn, show T.encard = 1 by simp [T]]
    decide
  have hMeRank : M.eRank = 2 := by
    rw [← M.cast_rank_eq, hMrank]
    rfl
  have hMpaving : M.IsPaving := by
    rw [isPaving_iff_forall_indep]
    intro I _ hlt
    rw [hMeRank] at hlt
    have hIle : I.encard ≤ 1 := Order.le_of_lt_add_one hlt
    rw [disjointSum_indep_iff, unifOn_indep_iff, freeOn_indep_iff, unifOn_ground, freeOn_ground,
      hST]
    exact ⟨⟨inter_subset_right, (encard_mono inter_subset_left).trans hIle⟩,
      inter_subset_right, subset_univ I⟩
  refine ⟨M, hME, hMrank, hMpaving, fun hSP ↦ ?_⟩
  have h3_loop : M✶.IsLoop 3 := by
    rw [← singleton_dep, dep_iff, dual_ground, hME, and_iff_left (subset_univ _),
      dual_indep_iff_exists (hME ▸ subset_univ _)]
    rintro ⟨B, hB, hdj3⟩
    have hB3_ind : M.Indep (insert 3 B) := by
      change ((unifOn S 1).disjointSum (freeOn T) hdj).Indep (insert 3 B)
      rw [disjointSum_indep_iff, unifOn_indep_iff, freeOn_indep_iff, unifOn_ground, freeOn_ground,
        hST]
      have hB_ind := disjointSum_indep_iff.mp hB.indep
      have hS_eq : insert (3 : Fin 4) B ∩ S = B ∩ S := by
        have h3notS : (3 : Fin 4) ∉ S := by simp [S]
        ext x
        simp only [mem_inter_iff, mem_insert_iff]
        exact ⟨fun ⟨hx, hxS⟩ ↦ ⟨hx.elim (fun h ↦ absurd (h ▸ hxS) h3notS) id, hxS⟩,
          fun ⟨hxB, hxS⟩ ↦ ⟨Or.inr hxB, hxS⟩⟩
      rw [hS_eq]
      exact ⟨unifOn_indep_iff.mp hB_ind.1, inter_subset_right, subset_univ _⟩
    have h3B := hB.mem_of_insert_indep hB3_ind
    exact Set.disjoint_left.mp hdj3 rfl h3B
  have hdual_le := hSP.2.rank_le_one_of_isLoop h3_loop
  have hsum := M.rank_add_dual_rank
  rw [hME, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, hMrank] at hsum
  omega

end Witnesses

end Matroid
