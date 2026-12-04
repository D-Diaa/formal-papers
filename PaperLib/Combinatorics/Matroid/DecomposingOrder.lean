module

public import PaperLib.AlgebraicTopology.SimplicialComplex.PureShelling
public import PaperLib.Combinatorics.Matroid.IndepComplex

/-!
# Matroid Decomposing Orders

This module develops reverse-lexicographic decomposing orders for matroid independence complexes:
ground-set fullness and revlex-minimization characterizations for `Matroid.indepComplex`, the
bridge to single-basis vertex decomposability via deletion fullness, the matroid decomposing-order
theorem for linear orderings whose initial `M.rank` elements form a base (including ground-set
bijection orderings), the vertex-decomposable single-step revlex extension corollary, and concrete
`Fin 4` and `Fin 5` witnesses.

## Main declarations

- **Fullness and revlex-minimization bridge**: `Matroid.isFullOn_indepComplex_iff`,
  `Matroid.isFullOn_deletion_indepComplex_iff`, `Matroid.isRevlexMinMissing_indepComplex_iff`,
  `Matroid.isVertexDecomposable_sup_simplex_of_deletion_isFullOn`.
- **Matroid decomposing orders**: `Matroid.linearOrderOfGroundEquiv`,
  `Matroid.linearOrderOfGroundEquiv_def`, `Matroid.linearOrderOfGroundEquiv_coe_le_iff`,
  `Matroid.linearOrderOfGroundEquiv_coe_lt_iff`, `Matroid.isDecomposingOrder_of_isBase_lt`,
  `Matroid.isDecomposingOrder_of_indep_init`, `Matroid.isDecomposingOrder_of_indep_init_equiv`,
  `Matroid.isVertexDecomposable_sup_simplex_revlexMinMissing`.
- **Concrete witnesses**: `Matroid.isDecomposingOrder_unif_two_four`,
  `Matroid.isDecomposingOrder_schweigNonexampleMatroid`,
  `Matroid.isVertexDecomposable_schweigNonexampleMatroid_sup_simplex`,
  `Matroid.exists_not_isDecomposingOrder_fin_four`.
-/

@[expose] public section

open Set

namespace Matroid

/-! ### Private helpers -/

private lemma one_le_rank_of_rankPos {α : Type*} (M : Matroid α) [M.RankFinite] [M.RankPos] :
    1 ≤ M.rank := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  rw [← hB.ncard_eq_rank]
  exact Nat.succ_le_of_lt ((ncard_pos hB.finite).mpr hB.nonempty)

private lemma isBase_of_indep_of_card_eq_rank {α : Type*} {M : Matroid α} [M.RankFinite]
    {A : Finset α} (hA : M.Indep (A : Set α)) (hcard : A.card = M.rank) :
    M.IsBase (A : Set α) := by
  obtain ⟨B, hB, hAB⟩ := hA.exists_isBase_superset
  have hnc : B.ncard ≤ (A : Set α).ncard := by
    rw [ncard_coe_finset, hcard, hB.ncard_eq_rank]
  rwa [Set.eq_of_subset_of_ncard_le hAB hnc hB.finite]

private lemma indepComplex_le_simplex_of_eq_ground {α : Type*} {M : Matroid α} {V : Finset α}
    (hV : (V : Set α) = M.E) :
    M.indepComplex ≤ PreAbstractSimplicialComplex.simplex V := fun _ hσ ↦ by
  obtain ⟨hσne, hσI⟩ := mem_indepComplex_iff.mp hσ
  exact PreAbstractSimplicialComplex.mem_simplex.mpr
    ⟨hσne, fun x hx ↦ Finset.mem_coe.mp (hV ▸ hσI.subset_ground hx)⟩

private lemma deletion_indepComplex_eq_of_not_isNonloop {α : Type*} {M : Matroid α} {v : α}
    (hv : ¬ M.IsNonloop v) :
    PreAbstractSimplicialComplex.deletion M.indepComplex {v} = M.indepComplex := by
  refine SetLike.ext fun σ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_deletion, Finset.singleton_subset_iff]
  refine ⟨And.left, fun hσ ↦ ⟨hσ, fun hvσ ↦ hv ?_⟩⟩
  exact (mem_indepComplex_iff.mp hσ).2.isNonloop_of_mem hvσ

private lemma colex_lt_of_mem_sdiff_lt {α : Type*} [LinearOrder α] {F G : Finset α} {q : α}
    (hqF : q ∈ F) (hqG : q ∉ G) (hlt : ∀ a ∈ G, a ∉ F → a < q) :
    toColex G < toColex F := by
  refine lt_of_le_of_ne ?_ fun h ↦ hqG (toColex.injective h ▸ hqF)
  exact Finset.Colex.toColex_le_toColex.mpr fun a haG haF ↦ ⟨q, hqF, hqG, (hlt a haG haF).le⟩

/-! ### 1. Fullness & Revlex Minimization Bridge for Matroids -/

section FullnessBridge

variable {α : Type*}

/-- The independence complex `M.indepComplex` of a finite positive-rank matroid on `V` is full
on `V` in dimension `M.rank - 1` iff every `M.rank`-subset of `V` is a base of `M`. -/
theorem isFullOn_indepComplex_iff {M : Matroid α} [M.Finite] [M.RankPos]
    {V : Finset α} (hV : (V : Set α) = M.E) :
    M.indepComplex.IsFullOn V (M.rank - 1) ↔
      ∀ A : Finset α, A ⊆ V → A.card = M.rank → M.IsBase (A : Set α) := by
  have hrpos : 1 ≤ M.rank := one_le_rank_of_rankPos M
  have hr : (M.rank - 1) + 1 = M.rank := Nat.sub_add_cancel hrpos
  rw [PreAbstractSimplicialComplex.isFullOn_iff_forall_mem_of_isPure
    (indepComplex_le_simplex_of_eq_ground hV) (indepComplex_isPure M) (indepComplex_ne_bot M), hr]
  exact ⟨fun hall A hAV hAc ↦ isBase_of_indep_of_card_eq_rank
      (mem_indepComplex_iff.mp (hall A hAV hAc)).2 hAc,
    fun hall A hAV hAc ↦ mem_indepComplex_iff.mpr
      ⟨Finset.card_pos.mp (by omega), (hall A hAV hAc).indep⟩⟩

/-- Deleting `v` from `M.indepComplex` is full on `V.erase v` in dimension `M.rank - 1` iff
every `M.rank`-subset of `V.erase v` is a base of `M`. -/
theorem isFullOn_deletion_indepComplex_iff [DecidableEq α] {M : Matroid α} [M.Finite] [M.RankPos]
    {V : Finset α} (hV : (V : Set α) = M.E) (v : α) :
    (PreAbstractSimplicialComplex.deletion M.indepComplex {v}).IsFullOn (V.erase v)
        (M.rank - 1) ↔
      ∀ A : Finset α, A ⊆ V.erase v → A.card = M.rank → M.IsBase (A : Set α) := by
  have hrpos : 1 ≤ M.rank := one_le_rank_of_rankPos M
  obtain ⟨B₀, hB₀⟩ := M.exists_isBase
  have hB₀fin := M.set_finite B₀ hB₀.subset_ground
  have hB₀V : hB₀fin.toFinset ⊆ V := fun _ hx ↦
    Finset.mem_coe.mp (hV ▸ hB₀.subset_ground (hB₀fin.mem_toFinset.mp hx))
  have hB₀card : hB₀fin.toFinset.card = M.rank := by
    rw [← ncard_coe_finset, hB₀fin.coe_toFinset, hB₀.ncard_eq_rank]
  have hrank_le_V : M.rank ≤ V.card := hB₀card ▸ Finset.card_le_card hB₀V
  by_cases hcard_le : M.rank ≤ (V.erase v).card
  · refine ⟨fun hfull A hAV hAc ↦ ?_, fun hall ↦ ?_⟩
    · rw [PreAbstractSimplicialComplex.isFullOn_iff] at hfull
      have hmem : A ∈ PreAbstractSimplicialComplex.deletion M.indepComplex {v} :=
        hfull ▸ PreAbstractSimplicialComplex.mem_skeleton.mpr
          ⟨PreAbstractSimplicialComplex.mem_simplex.mpr
            ⟨Finset.card_pos.mp (by omega), hAV⟩, by omega⟩
      exact isBase_of_indep_of_card_eq_rank
        (mem_indepComplex_iff.mp (PreAbstractSimplicialComplex.deletion_le hmem)).2 hAc
    · obtain ⟨A₀, hA₀V, hA₀c⟩ := Finset.exists_subset_card_eq hcard_le
      have hA₀base : M.IsBase (A₀ : Set α) := hall A₀ hA₀V hA₀c
      have hv_not_col : ¬ M.IsColoop v := fun hcol ↦
        Finset.notMem_erase v V (hA₀V (hcol.mem_of_isBase hA₀base))
      have hA₀del : (M ＼ {v}).IsBase (A₀ : Set α) := by
        rw [delete_isBase_iff]
        exact hA₀base.indep.isBasis_of_subset_of_subset_closure
          (by rw [← hV, ← Finset.coe_erase]; exact Finset.coe_subset.mpr hA₀V)
          (by rw [hA₀base.closure_eq]; exact sdiff_subset)
      have _ : (M ＼ {v}).RankPos := ⟨fun h0 ↦
        M.empty_not_isBase ((h0.eq_of_subset_isBase hA₀del (empty_subset _)).symm ▸ hA₀base)⟩
      have hdel_rank : (M ＼ {v}).rank = M.rank := deleteElem_rank_eq_of_not_isColoop hv_not_col
      rw [indepComplex_deletion_singleton, ← hdel_rank,
        isFullOn_indepComplex_iff (M := M ＼ {v}) (by rw [Finset.coe_erase, hV, delete_ground]),
        hdel_rank]
      exact fun A hAV hAc ↦ isBase_of_indep_of_card_eq_rank (M := M ＼ {v})
        (deleteElem_indep_iff.mpr ⟨(hall A hAV hAc).indep,
          fun hvA ↦ Finset.notMem_erase v V (hAV hvA)⟩) (hAc.trans hdel_rank.symm)
  · have hlt : (V.erase v).card < M.rank := lt_of_not_ge hcard_le
    have hvV : v ∈ V := by
      by_contra hvnot; rw [Finset.erase_eq_of_notMem hvnot] at hlt; omega
    have hVcard : V.card = M.rank := by have := Finset.card_erase_of_mem hvV; omega
    have hVer_card : (V.erase v).card = M.rank - 1 := by
      rw [Finset.card_erase_of_mem hvV, hVcard]
    have hVind : M.Indep (V : Set α) := by
      have heq := Finset.eq_of_subset_of_card_le hB₀V (by omega)
      simpa [← heq, hB₀fin.coe_toFinset] using hB₀.indep
    have hdel_eq : PreAbstractSimplicialComplex.deletion M.indepComplex {v} =
        PreAbstractSimplicialComplex.simplex (V.erase v) := SetLike.ext fun σ ↦ by
      rw [PreAbstractSimplicialComplex.mem_deletion, mem_indepComplex_iff,
        PreAbstractSimplicialComplex.mem_simplex, Finset.singleton_subset_iff]
      exact ⟨fun ⟨⟨hσne, hσI⟩, hvσ⟩ ↦ ⟨hσne, Finset.subset_erase.mpr
          ⟨fun _ hx ↦ Finset.mem_coe.mp (hV ▸ hσI.subset_ground hx), hvσ⟩⟩,
        fun ⟨hσne, hσer⟩ ↦ ⟨⟨hσne, hVind.subset (Finset.coe_subset.mpr
          (hσer.trans (Finset.erase_subset v V)))⟩, fun hvσ ↦ Finset.notMem_erase v V (hσer hvσ)⟩⟩
    have hfull : (PreAbstractSimplicialComplex.deletion M.indepComplex {v}).IsFullOn
        (V.erase v) (M.rank - 1) := by
      rw [PreAbstractSimplicialComplex.isFullOn_iff, hdel_eq, eq_comm,
        PreAbstractSimplicialComplex.skeleton_eq_self_iff]
      exact fun σ hσ ↦
        (Finset.card_le_card (PreAbstractSimplicialComplex.mem_simplex.mp hσ).2).trans (by omega)
    exact iff_of_true hfull fun _ hAV _ ↦ by
      have := (Finset.card_le_card hAV).trans_lt hlt; omega

/-- Characterization of revlex-minimal missing `M.rank`-subsets of `M.indepComplex` in terms of
`M.IsBase`. -/
theorem isRevlexMinMissing_indepComplex_iff [LinearOrder α] {M : Matroid α} [M.Finite] [M.RankPos]
    {V F : Finset α} :
    M.indepComplex.IsRevlexMinMissing V (M.rank - 1) F ↔
      F ⊆ V ∧ F.card = M.rank ∧ ¬ M.IsBase (F : Set α) ∧
        ∀ G : Finset α, G ⊆ V → G.card = M.rank → ¬ M.IsBase (G : Set α) →
          toColex F ≤ toColex G := by
  have hrpos : 1 ≤ M.rank := one_le_rank_of_rankPos M
  have hr : (M.rank - 1) + 1 = M.rank := Nat.sub_add_cancel hrpos
  have hmem_iff : ∀ G : Finset α, G.card = M.rank → (G ∈ M.indepComplex ↔ M.IsBase (G : Set α)) :=
    fun G hGc ↦ ⟨fun hG ↦ isBase_of_indep_of_card_eq_rank (mem_indepComplex_iff.mp hG).2 hGc,
      fun hG ↦ mem_indepComplex_iff.mpr ⟨Finset.card_pos.mp (by omega), hG.indep⟩⟩
  rw [PreAbstractSimplicialComplex.isRevlexMinMissing_iff, hr]
  constructor
  · rintro ⟨hFV, hFc, hFnot, hmin⟩
    refine ⟨hFV, hFc, (hmem_iff F hFc).not.mp hFnot, fun G hGV hGc hGnot ↦
      hmin G hGV hGc ((hmem_iff G hGc).not.mpr hGnot)⟩
  · rintro ⟨hFV, hFc, hFnot, hmin⟩
    refine ⟨hFV, hFc, (hmem_iff F hFc).not.mpr hFnot, fun G hGV hGc hGnot ↦
      hmin G hGV hGc ((hmem_iff G hGc).not.mp hGnot)⟩

/-- Bridge from `(deletion M.indepComplex {v}).IsFullOn (V.erase v) (M.rank - 1)` to
`Matroid.isVertexDecomposable_sup_simplex_of_forall_delete_isBase`. -/
theorem isVertexDecomposable_sup_simplex_of_deletion_isFullOn [DecidableEq α]
    {M : Matroid α} [M.Finite] [M.RankPos] {V : Finset α} (hV : (V : Set α) = M.E)
    {v : α} (hv : M.IsNonloop v)
    (hfull : (PreAbstractSimplicialComplex.deletion M.indepComplex {v}).IsFullOn
      (V.erase v) (M.rank - 1))
    {F : Finset α} (hFV : F ⊆ V) (hFcard : F.card = M.rank) (hvF : v ∈ F)
    (hFnot : ¬ M.IsBase (F : Set α)) :
    (M.indepComplex ⊔ PreAbstractSimplicialComplex.simplex F).IsVertexDecomposable :=
  isVertexDecomposable_sup_simplex_of_forall_delete_isBase hV hv
    ((isFullOn_deletion_indepComplex_iff hV v).mp hfull) hFV hFcard hvF hFnot

end FullnessBridge

/-! ### 2. Matroid Decomposing Orders -/

section GroundEquivOrder

variable {α : Type*}

/-- Linear order on `α` induced on `M.E` by a bijection `v : Fin n ≃ M.E`, placing every
element of `M.E` strictly below every element outside `M.E`. -/
@[instance_reducible]
noncomputable def linearOrderOfGroundEquiv (M : Matroid α) {n : ℕ} (v : Fin n ≃ M.E) :
    LinearOrder α := by
  classical
  let _ : LinearOrder α := linearOrderOfSTO WellOrderingRel
  exact LinearOrder.lift'
    (fun x : α ↦ toLex (if hx : x ∈ M.E then (v.symm ⟨x, hx⟩ : WithTop (Fin n)) else ⊤, x))
    fun _ _ h ↦ congrArg Prod.snd (toLex.injective h)

/-- Definitional formula for `Matroid.linearOrderOfGroundEquiv`. -/
theorem linearOrderOfGroundEquiv_def (M : Matroid α) {n : ℕ} (v : Fin n ≃ M.E) :
    M.linearOrderOfGroundEquiv v = by
      classical
      let _ : LinearOrder α := linearOrderOfSTO WellOrderingRel
      exact LinearOrder.lift'
        (fun x : α ↦ toLex (if hx : x ∈ M.E then (v.symm ⟨x, hx⟩ : WithTop (Fin n)) else ⊤, x))
        fun _ _ h ↦ congrArg Prod.snd (toLex.injective h) := rfl

/-- On elements of `M.E`, `M.linearOrderOfGroundEquiv v` compares indices in `Fin n` via `≤`. -/
theorem linearOrderOfGroundEquiv_coe_le_iff (M : Matroid α) {n : ℕ} (v : Fin n ≃ M.E)
    (i j : Fin n) :
    @LE.le α (M.linearOrderOfGroundEquiv v).toLE (v i).1 (v j).1 ↔ i ≤ j := by
  classical
  let _ : LinearOrder α := linearOrderOfSTO WellOrderingRel
  change toLex (if hx : (v i).1 ∈ M.E then (v.symm ⟨(v i).1, hx⟩ : WithTop (Fin n)) else ⊤,
      (v i).1) ≤
    toLex (if hy : (v j).1 ∈ M.E then (v.symm ⟨(v j).1, hy⟩ : WithTop (Fin n)) else ⊤,
      (v j).1) ↔ i ≤ j
  simp only [(v i).2, (v j).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
  rw [Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (hlt | ⟨heq, -⟩)
    · exact (WithTop.coe_lt_coe.mp hlt).le
    · exact (WithTop.coe_inj.mp heq).le
  · intro hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact Or.inr ⟨rfl, le_rfl⟩
    · exact Or.inl (WithTop.coe_lt_coe.mpr hlt)

/-- On elements of `M.E`, `M.linearOrderOfGroundEquiv v` compares indices in `Fin n` via `<`. -/
theorem linearOrderOfGroundEquiv_coe_lt_iff (M : Matroid α) {n : ℕ} (v : Fin n ≃ M.E)
    (i j : Fin n) :
    @LT.lt α (M.linearOrderOfGroundEquiv v).toLT (v i).1 (v j).1 ↔ i < j := by
  let _ : LinearOrder α := M.linearOrderOfGroundEquiv v
  rw [← not_le, ← not_le, linearOrderOfGroundEquiv_coe_le_iff]

end GroundEquivOrder

section DecomposingOrder

variable {α : Type*}

private lemma minor_isBase_and_rank_of_sdiff_eq [DecidableEq α] {M : Matroid α} [M.Finite]
    {F F' U : Finset α} (hFcard : F.card = M.rank)
    (hF'base : M.IsBase (F' : Set α)) (hF'card : F'.card = M.rank)
    (hsdiff : F' \ U = F \ U) (hF'U_ne : (F' ∩ U).Nonempty) :
    let N : Matroid α := (M ／ ((F \ U : Finset α) : Set α)) ↾ (U : Set α)
    N.Finite ∧ N.RankPos ∧ N.rank = (F ∩ U).card ∧
      N.IsBase ((F' ∩ U : Finset α) : Set α) ∧
      (∀ A : Finset α, A ⊆ U → A.card = N.rank →
        (N.IsBase (A : Set α) ↔ M.IsBase ((A ∪ (F \ U) : Finset α) : Set α))) := by
  intro N
  have hFU_ind : M.Indep ((F \ U : Finset α) : Set α) :=
    hF'base.indep.subset (Finset.coe_subset.mpr fun _ hx ↦ (Finset.mem_sdiff.mp (hsdiff ▸ hx)).1)
  have hdisj_F' : Disjoint (F' ∩ U) (F \ U) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hunion_F' : (F' ∩ U) ∪ (F \ U) = F' := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun h ↦ h.elim And.left fun ⟨hxF, hxU⟩ ↦
        (Finset.mem_sdiff.mp (hsdiff ▸ Finset.mem_sdiff.mpr ⟨hxF, hxU⟩)).1,
      fun hxF' ↦ if hxU : x ∈ U then Or.inl ⟨hxF', hxU⟩ else
        Or.inr (Finset.mem_sdiff.mp (hsdiff ▸ Finset.mem_sdiff.mpr ⟨hxF', hxU⟩))⟩
  have hbase_con : (M ／ ((F \ U : Finset α) : Set α)).IsBase ((F' ∩ U : Finset α) : Set α) := by
    rw [hFU_ind.contract_isBase_iff]
    exact ⟨by rwa [← Finset.coe_union, hunion_F'], Finset.disjoint_coe.mpr hdisj_F'⟩
  have hN_base : N.IsBase ((F' ∩ U : Finset α) : Set α) := by
    rw [isBase_restrict_iff']
    exact ⟨⟨hbase_con.indep, Finset.coe_subset.mpr Finset.inter_subset_right⟩,
      fun _ ⟨hK, _⟩ hsub ↦ (hbase_con.eq_of_subset_indep hK hsub).symm.le⟩
  have hN_rp : N.RankPos := ⟨fun h0 ↦ hF'U_ne.ne_empty
    (Finset.coe_eq_empty.mp (h0.eq_of_subset_isBase hN_base (empty_subset _)).symm)⟩
  have hF'U_card : (F' ∩ U).card = (F ∩ U).card := by
    have h1 := Finset.card_inter_add_card_sdiff F' U
    have h2 := Finset.card_inter_add_card_sdiff F U
    rw [hsdiff, hF'card, ← hFcard] at h1; omega
  have hN_rank : N.rank = (F ∩ U).card := by
    rw [← hN_base.ncard_eq_rank, ncard_coe_finset, hF'U_card]
  refine ⟨restrict_finite U.finite_toSet, hN_rp, hN_rank, hN_base, fun A hAU hAc ↦ ?_⟩
  have hdisj_A : Disjoint A (F \ U) :=
    Finset.disjoint_left.mpr fun _ ha h2 ↦ (Finset.mem_sdiff.mp h2).2 (hAU ha)
  have hunion_card : (A ∪ (F \ U)).card = M.rank := by
    rw [Finset.card_union_of_disjoint hdisj_A, hAc, hN_rank, Finset.card_inter_add_card_sdiff,
      hFcard]
  exact ⟨fun hAbase ↦ isBase_of_indep_of_card_eq_rank (by
      rw [Finset.coe_union]; exact (hFU_ind.contract_indep_iff.mp hAbase.indep.of_restrict).2)
      hunion_card,
    fun hAU_base ↦ isBase_of_indep_of_card_eq_rank (by
      rw [restrict_indep_iff, and_iff_left (Finset.coe_subset.mpr hAU), hFU_ind.contract_indep_iff,
        and_iff_right (Finset.disjoint_coe.mpr hdisj_A), ← Finset.coe_union]
      exact hAU_base.indep) hAc⟩

private lemma minor_deletion_isFullOn [LinearOrder α] {M : Matroid α}
    {V F U : Finset α} (hFV : F ⊆ V) (hFcard : F.card = M.rank)
    (hFmin : ∀ G : Finset α, G ⊆ V → G.card = M.rank → ¬ M.IsBase (G : Set α) →
      toColex F ≤ toColex G) (hUV : U ⊆ V)
    (hN_rp : ((M ／ ((F \ U : Finset α) : Set α)) ↾ (U : Set α)).RankPos)
    (hN_rank : ((M ／ ((F \ U : Finset α) : Set α)) ↾ (U : Set α)).rank = (F ∩ U).card)
    (hN_base_iff : ∀ A : Finset α, A ⊆ U →
      A.card = ((M ／ ((F \ U : Finset α) : Set α)) ↾ (U : Set α)).rank →
      (((M ／ ((F \ U : Finset α) : Set α)) ↾ (U : Set α)).IsBase (A : Set α) ↔
        M.IsBase ((A ∪ (F \ U) : Finset α) : Set α)))
    {q₀ : α} (hq₀F : q₀ ∈ F) (hq₀U : q₀ ∈ U) (hq₀max : ∀ a ∈ U, a ≤ q₀) :
    let N : Matroid α := (M ／ ((F \ U : Finset α) : Set α)) ↾ (U : Set α)
    (PreAbstractSimplicialComplex.deletion N.indepComplex {q₀}).IsFullOn (U.erase q₀)
      (N.rank - 1) := by
  intro N
  have _ : N.Finite := restrict_finite U.finite_toSet
  rw [isFullOn_deletion_indepComplex_iff (M := N) restrict_ground_eq.symm q₀]
  intro A hAU' hAc
  rw [hN_base_iff A (hAU'.trans (Finset.erase_subset q₀ U)) hAc]
  by_contra hnot
  have hlt := colex_lt_of_mem_sdiff_lt (G := A ∪ (F \ U)) hq₀F
    (fun h ↦ (Finset.mem_union.mp h).elim
      (fun hA ↦ Finset.notMem_erase q₀ U (hAU' hA)) fun h2 ↦ (Finset.mem_sdiff.mp h2).2 hq₀U)
    fun a haG haF ↦ by
      have haU' := Finset.mem_erase.mp (hAU' ((Finset.mem_union.mp haG).resolve_right
        fun h2 ↦ haF (Finset.mem_sdiff.mp h2).1))
      exact lt_of_le_of_ne (hq₀max a haU'.2) haU'.1
  have hdisj : Disjoint A (F \ U) := Finset.disjoint_left.mpr fun _ ha h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.erase_subset q₀ U (hAU' ha))
  have hGc : (A ∪ (F \ U)).card = M.rank := by
    rw [Finset.card_union_of_disjoint hdisj, hAc, hN_rank, Finset.card_inter_add_card_sdiff, hFcard]
  exact hlt.not_ge (hFmin _ (Finset.union_subset (hAU'.trans ((Finset.erase_subset q₀ U).trans hUV))
    (Finset.sdiff_subset.trans hFV)) hGc hnot)

private lemma isDecomposingOrder_minor_base [LinearOrder α] {M : Matroid α} [M.Finite]
    {V F : Finset α} (hFV : F ⊆ V) (hFcard : F.card = M.rank)
    (hFmin : ∀ G : Finset α, G ⊆ V → G.card = M.rank → ¬ M.IsBase (G : Set α) →
      toColex F ≤ toColex G)
    {q : α} (hqF : q ∈ F) :
    let V_q : Finset α := V.filter (· ≤ q)
    let N : Matroid α := (M ／ ((F \ V_q : Finset α) : Set α)) ↾ (V_q : Set α)
    ∀ [N.Finite] [N.RankPos], N.rank = (F ∩ V_q).card →
      (∀ A : Finset α, A ⊆ V_q → A.card = N.rank →
        (N.IsBase (A : Set α) ↔ M.IsBase ((A ∪ (F \ V_q) : Finset α) : Set α))) →
      N.indepComplex.IsDecomposingOrder V_q (N.rank - 1) := by
  intro V_q N _ _ hN_rank hN_base_iff
  have hqVq : q ∈ V_q := Finset.mem_filter.mpr ⟨hFV hqF, le_rfl⟩
  have hdel_full := minor_deletion_isFullOn hFV hFcard hFmin (Finset.filter_subset _ V)
    ‹N.RankPos› hN_rank hN_base_iff hqF hqVq fun x hx ↦ (Finset.mem_filter.mp hx).2
  by_cases hqnl : N.IsNonloop q
  · rw [PreAbstractSimplicialComplex.isDecomposingOrder_iff]; intro G hG
    obtain ⟨hGVq, hGc, hGnot, _⟩ :=
      (isRevlexMinMissing_indepComplex_iff (M := N) (V := V_q)).mp hG
    have hqG : q ∈ G := by
      by_contra hqnot
      exact hGnot ((isFullOn_deletion_indepComplex_iff (M := N) restrict_ground_eq.symm q).mp
        hdel_full G (Finset.subset_erase.mpr ⟨hGVq, hqnot⟩) hGc)
    exact isVertexDecomposable_sup_simplex_of_deletion_isFullOn restrict_ground_eq.symm hqnl
      hdel_full hGVq hGc hqG hGnot
  · have hqloop : ({q} : Finset α) ∉ N.indepComplex := fun hmem ↦
      hqnl (by simpa [mem_indepComplex_iff, indep_singleton] using hmem)
    exact PreAbstractSimplicialComplex.isDecomposingOrder_of_loop_max
      (indepComplex_le_simplex_of_eq_ground restrict_ground_eq.symm)
      (indepComplex_ne_bot N) (indepComplex_isPure N) hqVq
      (fun x hx ↦ (Finset.mem_filter.mp hx).2) hqloop
      (PreAbstractSimplicialComplex.isDecomposingOrder_of_isFullOn <| by
        rwa [← deletion_indepComplex_eq_of_not_isNonloop hqnl])

private lemma isDecomposingOrder_minor_step_mem [LinearOrder α] {M : Matroid α} [M.Finite]
    {V F F' U : Finset α} (hFV : F ⊆ V) (hFcard : F.card = M.rank)
    (hFmin : ∀ G : Finset α, G ⊆ V → G.card = M.rank → ¬ M.IsBase (G : Set α) →
      toColex F ≤ toColex G)
    (hUV : U ⊆ V) {p q v : α} (hpF : p ∉ F) (hpq : p < q) (hqv : q < v)
    (hF'eq : F' = insert p (F.erase q)) (hvU : v ∈ U) (hpU' : p ∈ U.erase v)
    (hvmax : ∀ x ∈ U, x ≤ v) (hvF : v ∈ F) :
    let U' : Finset α := U.erase v
    let N : Matroid α := (M ／ ((F \ U : Finset α) : Set α)) ↾ (U : Set α)
    let N' : Matroid α := (M ／ ((F \ U' : Finset α) : Set α)) ↾ (U' : Set α)
    ∀ [N.Finite] [N.RankPos] [N'.Finite] [N'.RankPos],
      N.rank = (F ∩ U).card → N.IsBase ((F' ∩ U : Finset α) : Set α) →
      (∀ A : Finset α, A ⊆ U → A.card = N.rank →
        (N.IsBase (A : Set α) ↔ M.IsBase ((A ∪ (F \ U) : Finset α) : Set α))) →
      N'.indepComplex.IsDecomposingOrder U' (N'.rank - 1) →
      N.indepComplex.IsDecomposingOrder U (N.rank - 1) := by
  intro U' N N' _ _ _ _ hN_rank hN_base hN_base_iff hih
  have hFU'_eq : ((F \ U' : Finset α) : Set α) = ((F \ U : Finset α) : Set α) ∪ {v} := by
    ext x; simp only [U', Finset.mem_coe, Finset.mem_sdiff, Finset.mem_erase, mem_union,
      mem_singleton_iff]
    by_cases hxv : x = v <;> simp [hxv, hvF]
  have hN_con_eq : N ／ ({v} : Set α) = N' := by
    have hvU_sub : ({v} : Set α) ⊆ (U : Set α) := singleton_subset_iff.mpr (Finset.mem_coe.mpr hvU)
    dsimp only [N, N']
    rw [restrict_contract_eq_contract_restrict _ hvU_sub, contract_contract, ← hFU'_eq,
      ← Finset.coe_erase]
  have hvF' : v ∈ F' ∩ U := Finset.mem_inter.mpr
    ⟨hF'eq ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hqv.ne', hvF⟩), hvU⟩
  have hv_nl : N.IsNonloop v := indep_singleton.mp
    (hN_base.indep.subset (singleton_subset_iff.mpr (Finset.mem_coe.mpr hvF')))
  have hv_notcol : ¬ N.IsColoop v := by
    let B_v : Finset α := insert p ((F ∩ U).erase v)
    have hp_not_er : p ∉ (F ∩ U).erase v := fun h ↦
      hpF (Finset.mem_inter.mp (Finset.mem_erase.mp h).2).1
    have hBvU' : B_v ⊆ U' := Finset.insert_subset hpU' fun _ hx ↦ Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hx).1, (Finset.mem_inter.mp (Finset.mem_erase.mp hx).2).2⟩
    have hBv_card : B_v.card = N.rank := by
      rw [Finset.card_insert_of_notMem hp_not_er,
        Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hvF, hvU⟩), hN_rank]
      have := Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hvF, hvU⟩⟩; omega
    have hBv_union : B_v ∪ (F \ U) = insert p (F.erase v) := by
      ext x
      simp only [B_v, Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff]
      by_cases hxv : x = v <;> by_cases hxU : x ∈ U <;> simp [hxv, hxU, hvU]
    have hlt : toColex (B_v ∪ (F \ U)) < toColex F := by
      rw [hBv_union]
      exact colex_lt_of_mem_sdiff_lt hvF
        (fun h ↦ (Finset.mem_insert.mp h).elim
          (fun hpv ↦ hpF (hpv ▸ hvF)) (Finset.notMem_erase v F))
        fun a ha haF ↦ (Finset.mem_insert.mp ha).elim
          (fun hap ↦ hap ▸ hpq.trans hqv) fun ha_er ↦ absurd (Finset.erase_subset v F ha_er) haF
    have hdisj : Disjoint B_v (F \ U) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.erase_subset v U (hBvU' h1))
    have hUc : (B_v ∪ (F \ U)).card = M.rank := by
      rw [Finset.card_union_of_disjoint hdisj, hBv_card, hN_rank,
        Finset.card_inter_add_card_sdiff, hFcard]
    have hBv_M : M.IsBase ((B_v ∪ (F \ U) : Finset α) : Set α) := by
      by_contra hnot
      exact hlt.not_ge (hFmin _ (Finset.union_subset (hBvU'.trans ((Finset.erase_subset v U).trans
        hUV)) (Finset.sdiff_subset.trans hFV)) hUc hnot)
    exact fun hcol ↦ Finset.notMem_erase v U (hBvU' (hcol.mem_of_isBase
      ((hN_base_iff B_v (hBvU'.trans (Finset.erase_subset v U)) hBv_card).mpr hBv_M)))
  have hdel_full := minor_deletion_isFullOn hFV hFcard hFmin hUV
    ‹N.RankPos› hN_rank hN_base_iff hvF hvU hvmax
  have hN_rank_eq : N'.rank + 1 = N.rank := by
    rw [← hN_con_eq]; exact hv_nl.contractElem_rank_add_one_eq
  have hN'_rp1 : 1 ≤ N'.rank := one_le_rank_of_rankPos N'
  refine PreAbstractSimplicialComplex.isDecomposingOrder_of_deletion_isFullOn
    (indepComplex_le_simplex_of_eq_ground restrict_ground_eq.symm)
    (indepComplex_ne_bot N) (indepComplex_isPure N) hvU
    (hv_nl.isDecomposingVertex_indepComplex hv_notcol) hdel_full fun d' hd' ↦ ?_
  rw [show d' = N'.rank - 1 by omega, indepComplex_link_singleton hv_nl, hN_con_eq]; exact hih

private lemma isDecomposingOrder_minor_step_notMem [LinearOrder α] {M : Matroid α} [M.Finite]
    {F F' U : Finset α} (hFnot : ¬ M.IsBase (F : Set α)) {p q v : α} (hvp_ne : v ≠ p)
    (hF'eq : F' = insert p (F.erase q)) (hvU : v ∈ U) (hvmax : ∀ x ∈ U, x ≤ v) (hvF : v ∉ F) :
    let U' : Finset α := U.erase v
    let N : Matroid α := (M ／ ((F \ U : Finset α) : Set α)) ↾ (U : Set α)
    let N' : Matroid α := (M ／ ((F \ U' : Finset α) : Set α)) ↾ (U' : Set α)
    ∀ [N.Finite] [N.RankPos] [N'.Finite] [N'.RankPos],
      N.rank = (F ∩ U).card → N'.rank = (F ∩ U').card →
      N.IsBase ((F' ∩ U : Finset α) : Set α) →
      (∀ A : Finset α, A ⊆ U' → A.card = N'.rank →
        (N'.IsBase (A : Set α) ↔ M.IsBase ((A ∪ (F \ U') : Finset α) : Set α))) →
      N'.indepComplex.IsDecomposingOrder U' (N'.rank - 1) →
      N.indepComplex.IsDecomposingOrder U (N.rank - 1) := by
  intro U' N N' _ _ _ _ hN_rank hN'_rank hN_base hN'_base_iff hih
  have hFU'_eq : F \ U' = F \ U := by
    ext x; simp only [U', Finset.mem_sdiff, Finset.mem_erase]
    exact ⟨fun ⟨hxF, h⟩ ↦ ⟨hxF, fun hxU ↦ h ⟨fun hxv ↦ hvF (hxv ▸ hxF), hxU⟩⟩,
      fun ⟨hxF, hxU⟩ ↦ ⟨hxF, fun h ↦ hxU h.2⟩⟩
  have hN_del_eq : N ＼ {v} = N' := by
    dsimp only [N, N']
    rw [delete_eq_restrict, restrict_restrict_eq _ (by simp [sdiff_subset]),
      restrict_ground_eq, ← Finset.coe_erase, hFU'_eq]
  have hN_rank_eq : N'.rank = N.rank := by
    have hFU_eq : F ∩ U' = F ∩ U := by
      ext x; simp only [U', Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨hxF, hx⟩ ↦ ⟨hxF, hx.2⟩,
        fun ⟨hxF, hxU⟩ ↦ ⟨hxF, fun hxv ↦ hvF (hxv ▸ hxF), hxU⟩⟩
    rw [hN'_rank, hN_rank, hFU_eq]
  by_cases hv_nl : N.IsNonloop v
  · have hv_notcol : ¬ N.IsColoop v := fun hcol ↦ by
      have hvF' := (Finset.mem_inter.mp (hcol.mem_of_isBase hN_base)).1
      rw [hF'eq] at hvF'
      exact (Finset.mem_insert.mp hvF').elim (fun h ↦ hvp_ne h)
        fun hv_er ↦ hvF (Finset.erase_subset q F hv_er)
    have hnot_full : ¬ (PreAbstractSimplicialComplex.deletion N.indepComplex {v}).IsFullOn
        U' (N.rank - 1) := fun hfull ↦ by
      have hmem : F ∩ U' ∈ PreAbstractSimplicialComplex.deletion N.indepComplex {v} := by
        rw [PreAbstractSimplicialComplex.isFullOn_iff] at hfull
        have hcard : (F ∩ U').card = N.rank := by rw [← hN_rank_eq, hN'_rank]
        have hrpos : 1 ≤ N.rank := one_le_rank_of_rankPos N
        exact hfull ▸ PreAbstractSimplicialComplex.mem_skeleton.mpr
          ⟨PreAbstractSimplicialComplex.mem_simplex.mpr
            ⟨Finset.card_pos.mp (by omega), Finset.inter_subset_right⟩, by omega⟩
      rw [indepComplex_deletion_singleton, hN_del_eq] at hmem
      have hbase_N' :=
        isBase_of_indep_of_card_eq_rank (mem_indepComplex_iff.mp hmem).2 hN'_rank.symm
      have hunion : (F ∩ U') ∪ (F \ U') = F := by ext x; simp
      exact hFnot (hunion ▸ (hN'_base_iff (F ∩ U') Finset.inter_subset_right hN'_rank.symm).mp
        hbase_N')
    refine PreAbstractSimplicialComplex.isDecomposingOrder_of_deletion_not_isFullOn
      (indepComplex_le_simplex_of_eq_ground restrict_ground_eq.symm)
      (indepComplex_isPure N) hvmax (hv_nl.isDecomposingVertex_indepComplex hv_notcol)
      hnot_full ?_
    rw [indepComplex_deletion_singleton, hN_del_eq, ← hN_rank_eq]; exact hih
  · have hvloop : ({v} : Finset α) ∉ N.indepComplex := fun hmem ↦
      hv_nl (by simpa [mem_indepComplex_iff, indep_singleton] using hmem)
    have hN_ic_eq : N'.indepComplex = N.indepComplex := by
      rw [← hN_del_eq, ← indepComplex_deletion_singleton]
      exact deletion_indepComplex_eq_of_not_isNonloop hv_nl
    refine PreAbstractSimplicialComplex.isDecomposingOrder_of_loop_max
      (indepComplex_le_simplex_of_eq_ground restrict_ground_eq.symm)
      (indepComplex_ne_bot N) (indepComplex_isPure N) hvU hvmax hvloop ?_
    rw [← hN_ic_eq, ← hN_rank_eq]; exact hih

private lemma isDecomposingOrder_minor_climb [LinearOrder α] {M : Matroid α} [M.Finite]
    {V F F' : Finset α} (hFV : F ⊆ V) (hFcard : F.card = M.rank)
    (hFnot : ¬ M.IsBase (F : Set α))
    (hFmin : ∀ G : Finset α, G ⊆ V → G.card = M.rank → ¬ M.IsBase (G : Set α) →
      toColex F ≤ toColex G)
    (hF'base : M.IsBase (F' : Set α)) (hF'card : F'.card = M.rank)
    {p q : α} (hpV : p ∈ V) (hpF : p ∉ F) (hqF : q ∈ F) (hpq : p < q)
    (hF'eq : F' = insert p (F.erase q)) :
    ∀ k : ℕ, ∀ U : Finset α, V.filter (· ≤ q) ⊆ U → U ⊆ V →
      (U \ V.filter (· ≤ q)).card ≤ k →
      let N : Matroid α := (M ／ ((F \ U : Finset α) : Set α)) ↾ (U : Set α)
      N.indepComplex.IsDecomposingOrder U (N.rank - 1) := by
  let V_q : Finset α := V.filter (· ≤ q)
  have hpVq : p ∈ V_q := Finset.mem_filter.mpr ⟨hpV, hpq.le⟩
  have hqVq : q ∈ V_q := Finset.mem_filter.mpr ⟨hFV hqF, le_rfl⟩
  have hsdiff_eq : ∀ U : Finset α, V_q ⊆ U → F' \ U = F \ U := fun U hVqU ↦ by
    ext x; simp only [hF'eq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun ⟨h, hxU⟩ ↦ ⟨h.elim (fun hxp ↦ absurd (hVqU (hxp ▸ hpVq)) hxU) And.right, hxU⟩,
      fun ⟨hxF, hxU⟩ ↦ ⟨Or.inr ⟨fun hxq ↦ hxU (hVqU (hxq ▸ hqVq)), hxF⟩, hxU⟩⟩
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro U hVqU hUV hk
    let N : Matroid α := (M ／ ((F \ U : Finset α) : Set α)) ↾ (U : Set α)
    have hF'U : (F' ∩ U).Nonempty :=
      ⟨p, Finset.mem_inter.mpr ⟨hF'eq ▸ Finset.mem_insert_self p _, hVqU hpVq⟩⟩
    obtain ⟨_, _, hN_rank, hN_base, hN_base_iff⟩ :=
      minor_isBase_and_rank_of_sdiff_eq hFcard hF'base hF'card (hsdiff_eq U hVqU) hF'U
    change N.indepComplex.IsDecomposingOrder U (N.rank - 1)
    by_cases hUVq : U = V_q
    · subst U; exact isDecomposingOrder_minor_base hFV hFcard hFmin hqF hN_rank hN_base_iff
    · have hdiff_ne : (U \ V_q).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦
        hUVq (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h) hVqU)
      have hUne : U.Nonempty := hdiff_ne.mono Finset.sdiff_subset
      let v : α := U.max' hUne
      have hvU : v ∈ U := Finset.max'_mem U hUne
      have hvmax : ∀ x ∈ U, x ≤ v := fun x hx ↦ Finset.le_max' U x hx
      have hqv : q < v := let ⟨u, hu⟩ := hdiff_ne; lt_of_lt_of_le (lt_of_not_ge fun hle ↦
        (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨hUV (Finset.mem_sdiff.mp hu).1, hle⟩))
        (hvmax u (Finset.mem_sdiff.mp hu).1)
      have hvVq : v ∉ V_q := fun h ↦ hqv.not_ge (Finset.mem_filter.mp h).2
      let U' : Finset α := U.erase v
      have hVqU' : V_q ⊆ U' := Finset.subset_erase.mpr ⟨hVqU, hvVq⟩
      have hlt_k : (U' \ V_q).card < k := by
        have hsub : U' \ V_q = (U \ V_q).erase v := by
          ext z; simp only [U', Finset.mem_sdiff, Finset.mem_erase]; tauto
        have hvdiff : v ∈ U \ V_q := Finset.mem_sdiff.mpr ⟨hvU, hvVq⟩
        change (U \ V_q).card ≤ k at hk; rw [hsub, Finset.card_erase_of_mem hvdiff]
        have := Finset.card_pos.mpr ⟨v, hvdiff⟩; omega
      let N' : Matroid α := (M ／ ((F \ U' : Finset α) : Set α)) ↾ (U' : Set α)
      obtain ⟨_, _, hN'_rank, _, hN'_base_iff⟩ := minor_isBase_and_rank_of_sdiff_eq hFcard hF'base
        hF'card (hsdiff_eq U' hVqU')
        ⟨p, Finset.mem_inter.mpr ⟨hF'eq ▸ Finset.mem_insert_self p _, hVqU' hpVq⟩⟩
      have hih : N'.indepComplex.IsDecomposingOrder U' (N'.rank - 1) :=
        ih (U' \ V_q).card hlt_k U' hVqU' ((Finset.erase_subset v U).trans hUV) le_rfl
      by_cases hvF : v ∈ F
      · exact isDecomposingOrder_minor_step_mem hFV hFcard hFmin hUV hpF hpq hqv hF'eq hvU
          (hVqU' hpVq) hvmax hvF hN_rank hN_base hN_base_iff hih
      · exact isDecomposingOrder_minor_step_notMem hFnot (hpq.trans hqv).ne' hF'eq
          hvU hvmax hvF hN_rank hN'_rank hN_base hN'_base_iff hih

/-- **Matroid decomposing orders**: if `M` is a finite positive-rank
matroid on ground set `V` and `<` is a linear order on `α` placing a base `B` strictly below
`V \ B`, then `<` is a decomposing order for `M.indepComplex` on `V` in dimension `M.rank - 1`.
-/
theorem isDecomposingOrder_of_isBase_lt [LinearOrder α] (M : Matroid α) [M.Finite] [M.RankPos]
    {V : Finset α} (hV : (V : Set α) = M.E) {B : Finset α} (hB : M.IsBase (B : Set α))
    (hinit : ∀ x ∈ B, ∀ y ∈ V \ B, x < y) :
    M.indepComplex.IsDecomposingOrder V (M.rank - 1) := by
  rw [PreAbstractSimplicialComplex.isDecomposingOrder_iff]; intro F hF
  obtain ⟨hFV, hFcard, hFnot, hFmin⟩ := isRevlexMinMissing_indepComplex_iff.mp hF
  have hBV : B ⊆ V := fun _ hx ↦ Finset.mem_coe.mp (hV ▸ hB.subset_ground hx)
  have hBcard : B.card = M.rank := by rw [← ncard_coe_finset, hB.ncard_eq_rank]
  have hFB_ne : F ≠ B := fun heq ↦ hFnot (heq ▸ hB)
  obtain ⟨p, hpBF⟩ := Finset.sdiff_nonempty.mpr fun hsub ↦
    hFB_ne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  obtain ⟨q, hqFB⟩ := Finset.sdiff_nonempty.mpr fun hsub ↦
    hFB_ne (Finset.eq_of_subset_of_card_le hsub (by omega))
  obtain ⟨hpB, hpF⟩ := Finset.mem_sdiff.mp hpBF
  obtain ⟨hqF, hqB⟩ := Finset.mem_sdiff.mp hqFB
  have hpq : p < q := hinit p hpB q (Finset.mem_sdiff.mpr ⟨hFV hqF, hqB⟩)
  let F' : Finset α := insert p (F.erase q)
  have hF'card : F'.card = M.rank := by
    rw [Finset.card_insert_of_notMem (fun h ↦ hpF (Finset.erase_subset q F h)),
      Finset.card_erase_of_mem hqF, hFcard]
    have := one_le_rank_of_rankPos M; omega
  have hF'lt : toColex F' < toColex F := by
    calc toColex F' = toColex (insert p (F.erase q)) := rfl
      _ < toColex (insert q (F.erase q)) := (Finset.Colex.insert_lt_insert
          (fun h ↦ hpF (Finset.erase_subset q F h)) (Finset.notMem_erase q F)).mpr hpq
      _ = toColex F := by rw [Finset.insert_erase hqF]
  have hF'base : M.IsBase (F' : Set α) := by
    by_contra hnot
    exact hF'lt.not_ge (hFmin F' (Finset.insert_subset (hBV hpB)
      ((Finset.erase_subset q F).trans hFV)) hF'card hnot)
  have hclimb := isDecomposingOrder_minor_climb hFV hFcard hFnot hFmin hF'base hF'card
    (hBV hpB) hpF hqF hpq rfl (V \ V.filter (· ≤ q)).card V (Finset.filter_subset _ V)
    Finset.Subset.rfl le_rfl
  have hM_eq : (M ／ ((F \ V : Finset α) : Set α)) ↾ (V : Set α) = M := by
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hFV, Finset.coe_empty, contract_empty, hV,
      restrict_ground_eq_self]
  dsimp only at hclimb; rw [hM_eq] at hclimb
  exact PreAbstractSimplicialComplex.isDecomposingOrder_iff.mp hclimb F hF

/-- If a bijection `v : Fin n ≃ M.E` is monotone with respect to a linear order on `α` and the
first `M.rank` elements form an independent set of `M`, then `<` is a decomposing order for
`M.indepComplex` on `V`. -/
theorem isDecomposingOrder_of_indep_init [LinearOrder α] (M : Matroid α) [M.Finite] [M.RankPos]
    {V : Finset α} (hV : (V : Set α) = M.E) {n : ℕ} (v : Fin n ≃ M.E)
    (hord : ∀ i j : Fin n, i < j → (v i : α) < (v j : α))
    (hinit : M.Indep ((fun i : Fin n ↦ (v i : α)) '' {i : Fin n | i.1 < M.rank})) :
    M.indepComplex.IsDecomposingOrder V (M.rank - 1) := by
  classical
  let f : Fin n ↪ α := ⟨fun i ↦ (v i : α), Subtype.val_injective.comp v.injective⟩
  let B : Finset α := (Finset.univ.filter fun i : Fin n ↦ i.1 < M.rank).map f
  have hB_coe : (B : Set α) = (fun i : Fin n ↦ (v i : α)) '' {i : Fin n | i.1 < M.rank} := by
    ext x; simp [B, f]
  have hVn : V.card = n := by
    have heq : (V : Set α).ncard = n := by
      rw [hV, ← Nat.card_coe_set_eq, Nat.card_congr v.symm, Nat.card_fin]
    rwa [ncard_coe_finset] at heq
  have hrank_le : M.rank ≤ n := by
    obtain ⟨B₀, hB₀⟩ := M.exists_isBase
    have hB₀fin := M.set_finite B₀ hB₀.subset_ground
    rw [← hB₀.ncard_eq_rank, ← hB₀fin.coe_toFinset, ncard_coe_finset, ← hVn]
    exact Finset.card_le_card fun _ hx ↦
      Finset.mem_coe.mp (hV ▸ hB₀.subset_ground (hB₀fin.mem_toFinset.mp hx))
  have hBcard : B.card = M.rank := by
    dsimp [B]; rw [Finset.card_map]
    have himg : (Finset.univ.filter fun i : Fin n ↦ i.1 < M.rank) =
        (Finset.range M.rank).attach.map
          ⟨fun k ↦ ⟨k.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp k.2) hrank_le⟩,
            fun _ _ h ↦ Subtype.ext (Fin.ext_iff.mp h)⟩ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun hi ↦ ⟨i.1, hi, Fin.ext rfl⟩, fun ⟨k, hk, hki⟩ ↦ hki ▸ hk⟩
    rw [himg, Finset.card_map, Finset.card_attach, Finset.card_range]
  refine M.isDecomposingOrder_of_isBase_lt hV
    (isBase_of_indep_of_card_eq_rank (hB_coe ▸ hinit) hBcard) fun x hxB y hyVB ↦ ?_
  obtain ⟨hyV, hyB⟩ := Finset.mem_sdiff.mp hyVB
  have hyE : y ∈ M.E := hV ▸ Finset.mem_coe.mpr hyV
  obtain ⟨i, hi_flt, rfl⟩ := by simpa [B, f] using hxB
  let j : Fin n := v.symm ⟨y, hyE⟩
  have hy_eq : (v j : α) = y := congrArg Subtype.val (v.apply_symm_apply ⟨y, hyE⟩)
  have hj_ge : M.rank ≤ j.1 := by
    by_contra hj_lt; push Not at hj_lt
    exact hyB (hy_eq ▸ Finset.mem_map.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_lt⟩, rfl⟩)
  exact hy_eq ▸ hord i j (Fin.lt_def.mpr (lt_of_lt_of_le hi_flt hj_ge))

/-- **Matroid decomposing order from a ground-set bijection**: for any
`v : Fin n ≃ M.E` whose initial `M.rank` elements are independent in `M`, the induced linear
order `M.linearOrderOfGroundEquiv v` is a decomposing order for `M.indepComplex` on `V`. -/
theorem isDecomposingOrder_of_indep_init_equiv (M : Matroid α) [M.RankPos]
    {V : Finset α} (hV : (V : Set α) = M.E) {n : ℕ} (v : Fin n ≃ M.E)
    (hinit : M.Indep ((fun i : Fin n ↦ (v i : α)) '' {i : Fin n | i.1 < M.rank})) :
    @PreAbstractSimplicialComplex.IsDecomposingOrder α (M.linearOrderOfGroundEquiv v)
      M.indepComplex V (M.rank - 1) := by
  let _ : LinearOrder α := M.linearOrderOfGroundEquiv v
  have _ : M.Finite := ⟨hV ▸ V.finite_toSet⟩
  exact M.isDecomposingOrder_of_indep_init hV v
    (fun i j hij ↦ (M.linearOrderOfGroundEquiv_coe_lt_iff v i j).mpr hij) hinit

/-- **Single-step revlex extension**: under the hypotheses of
`Matroid.isDecomposingOrder_of_isBase_lt`, adjoining the revlex-smallest missing `M.rank`-subset
`F` of `V` to `M.indepComplex` yields a vertex-decomposable simplicial precomplex. -/
theorem isVertexDecomposable_sup_simplex_revlexMinMissing [LinearOrder α]
    (M : Matroid α) [M.Finite] [M.RankPos] {V : Finset α} (hV : (V : Set α) = M.E)
    {B : Finset α} (hB : M.IsBase (B : Set α)) (hinit : ∀ x ∈ B, ∀ y ∈ V \ B, x < y)
    {F : Finset α} (hF : M.indepComplex.IsRevlexMinMissing V (M.rank - 1) F) :
    (M.indepComplex ⊔ PreAbstractSimplicialComplex.simplex F).IsVertexDecomposable :=
  (PreAbstractSimplicialComplex.isDecomposingOrder_iff.mp
    (M.isDecomposingOrder_of_isBase_lt hV hB hinit)) F hF

end DecomposingOrder

/-! ### 3. Concrete Witnesses -/

section Witnesses

/-- Positive witness: the natural order on `Fin 4` is a decomposing order for `U_{2, 4}`. -/
theorem isDecomposingOrder_unif_two_four :
    (Matroid.unif 2 4).indepComplex.IsDecomposingOrder Finset.univ 1 := by
  have hrank : (Matroid.unif 2 4).rank = 2 := by rw [unif_rank_eq]; decide
  have _ : (Matroid.unif 2 4).RankPos := ⟨fun h0 ↦ by
    have := h0.ncard_eq_rank; rw [ncard_empty, hrank] at this; omega⟩
  have hB : (Matroid.unif 2 4).IsBase (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
    rw [unif_isBase_iff (by omega), ← (Set.toFinite _).cast_ncard_eq, ncard_coe_finset]; simp
  have hdo := (Matroid.unif 2 4).isDecomposingOrder_of_isBase_lt (V := Finset.univ)
    (by simp [unif_ground]) hB fun x hx y hy ↦ by
      fin_cases x <;> first | exact absurd hx (by decide) |
        (fin_cases y <;> first | exact absurd hy (by decide) | decide)
  rwa [hrank] at hdo

private lemma schweig_init_lt {x y : Fin 5} (hx : x ∈ ({0, 1, 2} : Finset (Fin 5)))
    (hy : y ∈ Finset.univ \ ({0, 1, 2} : Finset (Fin 5))) : x < y := by
  fin_cases x <;> first | exact absurd hx (by decide) |
    (fin_cases y <;> first | exact absurd hy (by decide) | decide)

/-- Positive witness: the natural order on `Fin 5` is a decomposing order for
`schweigNonexampleMatroid` (even though adjoining its revlex-minimal missing `3`-subset destroys
the matroid property). -/
theorem isDecomposingOrder_schweigNonexampleMatroid :
    schweigNonexampleMatroid.indepComplex.IsDecomposingOrder Finset.univ 2 := by
  have hB : schweigNonexampleMatroid.IsBase (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)) :=
    schweigNonexampleMatroid_isBase_mem_iff.mpr (Or.inl (by simp))
  have hdo := schweigNonexampleMatroid.isDecomposingOrder_of_isBase_lt
    (by simp [schweigNonexampleMatroid_ground]) hB fun _ hx _ hy ↦ schweig_init_lt hx hy
  rwa [schweigNonexampleMatroid_rank] at hdo

/-- Positive extension witness on `schweigNonexampleMatroid`: `{1, 2, 3}` is the revlex-smallest
missing `3`-subset of `Fin 5`, and `schweigNonexampleMatroid.indepComplex ⊔ simplex {1, 2, 3}`
is vertex decomposable (contrast `not_isMatroidComplex_schweigNonexampleMatroid_sup_simplex`). -/
theorem isVertexDecomposable_schweigNonexampleMatroid_sup_simplex :
    (schweigNonexampleMatroid.indepComplex ⊔
      PreAbstractSimplicialComplex.simplex ({1, 2, 3} : Finset (Fin 5))).IsVertexDecomposable := by
  have hB : schweigNonexampleMatroid.IsBase (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)) :=
    schweigNonexampleMatroid_isBase_mem_iff.mpr (Or.inl (by simp))
  have hF : schweigNonexampleMatroid.indepComplex.IsRevlexMinMissing Finset.univ
      (schweigNonexampleMatroid.rank - 1) ({1, 2, 3} : Finset (Fin 5)) := by
    rw [isRevlexMinMissing_indepComplex_iff, schweigNonexampleMatroid_rank]
    refine ⟨Finset.subset_univ _, by decide, fun h0 ↦ ?_, fun G _ hGc hGnot ↦ ?_⟩
    · exact (by decide : (0 : Fin 5) ∉ ({1, 2, 3} : Finset (Fin 5)))
        ((schweigNonexampleMatroid_isBase_iff.mp h0).1)
    · have h0notG : (0 : Fin 5) ∉ G := fun h0 ↦ hGnot (schweigNonexampleMatroid_isBase_iff.mpr
        ⟨h0, by rw [← (Set.toFinite _).cast_ncard_eq, ncard_coe_finset, hGc]; rfl⟩)
      by_cases h4G : (4 : Fin 5) ∈ G
      · exact Finset.Colex.toColex_le_toColex.mpr fun a ha _ ↦ ⟨4, h4G, by decide, by
          fin_cases a <;> first | exact absurd ha (by decide) | decide⟩
      · have hGsub : G ⊆ ({1, 2, 3} : Finset (Fin 5)) := fun z hz ↦ by
          fin_cases z <;> first | exact absurd hz h0notG | exact absurd hz h4G | decide
        rw [Finset.eq_of_subset_of_card_le hGsub (by rw [hGc]; decide)]
  exact schweigNonexampleMatroid.isVertexDecomposable_sup_simplex_revlexMinMissing
    (by simp [schweigNonexampleMatroid_ground]) hB (fun _ hx _ hy ↦ schweig_init_lt hx hy) hF

/-- Negative sharpness witness on `Fin 4`: the rank-`2` matroid
`freeOn {2, 3} ⊕ loopyOn {0, 1}` fails `IsDecomposingOrder` under the standard order
`0 < 1 < 2 < 3` (since `{0, 1}` is not a base and adjoining `{0, 1}` yields `disjointTwoEdges`),
while admitting a decomposing order when `{2, 3}` is ordered before `{0, 1}`. -/
theorem exists_not_isDecomposingOrder_fin_four :
    ∃ M : Matroid (Fin 4),
      M.Finite ∧ M.RankPos ∧ M.E = Set.univ ∧
        ¬ M.indepComplex.IsDecomposingOrder Finset.univ (M.rank - 1) ∧
        ∃ ord : LinearOrder (Fin 4),
          @PreAbstractSimplicialComplex.IsDecomposingOrder (Fin 4) ord M.indepComplex
            Finset.univ (M.rank - 1) := by
  let M : Matroid (Fin 4) :=
    (freeOn ({2, 3} : Set (Fin 4))).disjointSum (loopyOn ({0, 1} : Set (Fin 4))) (by
      rw [freeOn_ground, loopyOn_ground, Set.disjoint_left]
      rintro x (rfl | rfl) <;> simp)
  have hME : M.E = Set.univ := by
    rw [disjointSum_ground_eq, freeOn_ground, loopyOn_ground]
    ext x; fin_cases x <;> simp
  let B : Finset (Fin 4) := {2, 3}
  have hB : M.IsBase (B : Set (Fin 4)) := by
    rw [disjointSum_isBase_iff, freeOn_ground, loopyOn_ground, freeOn_isBase_iff,
      loopyOn_isBase_iff]
    refine ⟨by ext x; simp [B], ?_, fun x hx ↦ Or.inl (by simpa [B] using hx)⟩
    ext x; simp only [B, mem_inter_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
      mem_insert_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
    rintro (rfl | rfl) <;> simp
  have _ : M.RankPos := ⟨fun h0 ↦ (Finset.Nonempty.ne_empty (⟨2, by decide⟩ : B.Nonempty))
    (Finset.coe_eq_empty.mp (h0.eq_of_subset_isBase hB (empty_subset _)).symm)⟩
  have hrank : M.rank = 2 := by rw [← hB.ncard_eq_rank, ncard_coe_finset]; decide
  have hic : M.indepComplex = PreAbstractSimplicialComplex.simplex B := SetLike.ext fun σ ↦ by
    rw [mem_indepComplex_iff, PreAbstractSimplicialComplex.mem_simplex, disjointSum_indep_iff,
      freeOn_ground, loopyOn_ground, freeOn_indep_iff, loopyOn_indep_iff]
    refine and_congr_right fun _ ↦ ⟨fun ⟨_, h01, hsub⟩ x hx ↦
      (hsub hx).elim (fun h ↦ Finset.mem_coe.mp (by simpa [B] using h))
        (fun h ↦ False.elim ((Set.ext_iff.mp h01 x).mp ⟨hx, h⟩)),
      fun hsub ↦ ⟨inter_subset_right, ?_, fun x hx ↦ Or.inl (by simpa [B] using hsub hx)⟩⟩
    ext x; simp only [mem_inter_iff, Finset.mem_coe, mem_insert_iff, mem_singleton_iff,
      mem_empty_iff_false, iff_false, not_and]
    intro hx; rcases (by simpa [B] using hsub hx : x = 2 ∨ x = 3) with rfl | rfl <;> simp
  have hnot_do : ¬ M.indepComplex.IsDecomposingOrder Finset.univ (M.rank - 1) := by
    intro hdo; rw [hrank, hic] at hdo
    have hmin : (PreAbstractSimplicialComplex.simplex B).IsRevlexMinMissing
        Finset.univ 1 {0, 1} := by
      refine PreAbstractSimplicialComplex.isRevlexMinMissing_iff.mpr
        ⟨Finset.subset_univ _, by decide, ?_, fun G _ hGc _ ↦ ?_⟩
      · rw [PreAbstractSimplicialComplex.mem_simplex]
        exact fun h ↦ (by decide : (0 : Fin 4) ∉ B) (h.2 (by decide))
      · refine Finset.Colex.toColex_le_toColex.mpr fun a ha haG ↦ ?_
        have hnot : ¬ G ⊆ ({0, 1} : Finset (Fin 4)) := fun hsub ↦
          haG ((Finset.eq_of_subset_of_card_le hsub (by rw [hGc]; decide)).symm ▸ ha)
        obtain ⟨b, hbG, hb01⟩ := Finset.not_subset.mp hnot
        have ha1 : a ≤ 1 := by fin_cases a <;> first | exact absurd ha (by decide) | decide
        have hb2 : 2 ≤ b := by fin_cases b <;> first | exact absurd (by decide) hb01 | decide
        exact ⟨b, hbG, hb01, (lt_of_le_of_lt ha1 hb2).le⟩
    have hdisj : PreAbstractSimplicialComplex.simplex B ⊔
        PreAbstractSimplicialComplex.simplex {0, 1} =
        PreAbstractSimplicialComplex.disjointTwoEdges := by
      rw [PreAbstractSimplicialComplex.disjointTwoEdges_def, sup_comm]
    exact PreAbstractSimplicialComplex.not_isVertexDecomposable_disjointTwoEdges
      (hdisj ▸ (PreAbstractSimplicialComplex.isDecomposingOrder_iff.mp hdo) {0, 1} hmin)
  let ord : LinearOrder (Fin 4) :=
    PreAbstractSimplicialComplex.orderPartitionTop ({0, 1} : Finset (Fin 4)) inferInstance
  have hord_do : @PreAbstractSimplicialComplex.IsDecomposingOrder (Fin 4) ord M.indepComplex
      Finset.univ (M.rank - 1) := by
    refine @isDecomposingOrder_of_isBase_lt (Fin 4) ord M inferInstance inferInstance
      Finset.univ (by simp [hME]) B hB fun x hx y hy ↦ ?_
    rw [PreAbstractSimplicialComplex.orderPartitionTop_lt_iff]
    exact Or.inl ⟨by fin_cases x <;> first | exact absurd hx (by decide) | decide,
      by have hy0 := ((@Finset.mem_sdiff (Fin 4) ord.toDecidableEq Finset.univ B y).mp hy).2
         fin_cases y <;> first | exact absurd (by decide) hy0 | decide⟩
  exact ⟨M, inferInstance, ‹M.RankPos›, hME, hnot_do, ord, hord_do⟩

end Witnesses

end Matroid
