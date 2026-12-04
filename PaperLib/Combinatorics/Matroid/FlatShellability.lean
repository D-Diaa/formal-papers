module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability
public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Combinatorics.Matroid.InfiniteUniform
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex

/-!
# Uniform Matroid Characterizations and Björner Shellability of Proper Flat Order Complexes

Extends `Matroid.IsUniform` (from `PaperLib.Combinatorics.Matroid.InfiniteUniform`) with the
finite-rank identification `M.IsUniform ↔ M = unifOn M.E M.rank`, Oxley's circuit–cocircuit
intersection criterion, non-uniform rank bounds, and covering hyperplane pairs; and proves purity,
dimension, and Björner's 1980 edge-lexicographic (EL) shellability theorem for the order complex
of proper non-bottom flats `Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat)` of any finite matroid `M` with
`2 ≤ M.rank`.

## Main declarations

- `Matroid.isUniform_iff_eq_unifOn`: finite-rank identification
  `M.IsUniform ↔ M = unifOn M.E M.rank`.
- `Matroid.isUniform_iff_forall_isCircuit_isCocircuit_nonempty`: Oxley's circuit–cocircuit
  intersection characterization of uniformity.
- `Matroid.two_le_rank_of_not_isUniform`, `Matroid.two_le_dual_rank_of_not_isUniform`,
  `Matroid.four_le_ncard_ground_of_not_isUniform`,
  `Matroid.exists_isHyperplane_union_eq_ground_of_not_isUniform`,
  `Matroid.not_isUniform_iff_exists_isHyperplane_union_eq_ground`,
  `Matroid.nonUniformFinFour`, `Matroid.nonUniformFinFour_not_isUniform`,
  `Matroid.exists_loopless_coloopless_not_isUniform`: rank/cardinality bounds, covering hyperplane
  pairs, and concrete non-uniform loopless coloopless inhabitant on `Fin 4`.
- `Matroid.Flat.coe_bot_eq_empty`, `Matroid.Flat.mem_Ioo_bot_top_iff`,
  `Matroid.Flat.mem_Ioo_bot_top_iff_of_loopless`, `Matroid.nonempty_properFlats_iff`:
  proper non-bottom flat interval characterizations and rank-`≥ 2` nonemptiness criterion.
- `Matroid.isPure_orderComplex_properFlats`, `Matroid.dimension_orderComplex_properFlats`,
  `Matroid.maximal_mem_orderComplex_properFlats_iff`,
  `Matroid.card_eq_of_maximal_mem_orderComplex_properFlats`,
  `Matroid.isShellable_orderComplex_properFlats`: purity, simplicial dimension `M.rank - 2`,
  maximal-chain cardinality `M.rank - 1`, and Björner's EL-shellability theorem for
  `TauCeti.AbstractSimplicialComplex.orderComplex (Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat))`.
-/

public section

open Set

namespace Matroid

/-! ### 1. Finite-Rank Uniform Identification, Oxley's Criterion, and Non-Uniform Bounds -/

section IsUniformCharacterizations

variable {α : Type*} {M : Matroid α}

/-- A finite-rank matroid `M` is uniform if and only if `M = unifOn M.E M.rank`. -/
theorem isUniform_iff_eq_unifOn [RankFinite M] : M.IsUniform ↔ M = unifOn M.E M.rank where
  mp hU := ext_indep rfl fun X hXE ↦ by
    rw [unifOn_indep_iff, and_iff_right hXE]
    refine ⟨fun hI ↦ hI.eRk_eq_encard ▸ (M.eRk_le_eRank X).trans_eq M.cast_rank_eq.symm,
      fun hle ↦ (hU.indep_or_spanning hXE).elim id fun hSp ↦ ?_⟩
    have hXfin : X.Finite := finite_of_encard_le_coe hle
    have hXle : X.ncard ≤ M.rank := by rwa [← hXfin.cast_ncard_eq, Nat.cast_le] at hle
    have h0 : M.corank X = 0 := (corank_eq_zero_iff_spanning hXE).mpr hSp
    have hadd := M.rk_add_corank X
    exact (nullity_eq_zero_iff_indep hXE hXfin).mp
      (by rw [nullity_def, inter_eq_self_of_subset_left hXE]; omega)
  mpr hEq := hEq ▸ isUniform_unifOn M.E M.rank

/-- **Oxley's circuit–cocircuit intersection criterion**: a matroid `M` is uniform if and only if
every circuit `C` of `M` and every cocircuit `K` of `M` have nonempty intersection. -/
theorem isUniform_iff_forall_isCircuit_isCocircuit_nonempty :
    M.IsUniform ↔ ∀ ⦃C K : Set α⦄, M.IsCircuit C → M.IsCocircuit K → (C ∩ K).Nonempty where
  mp hU C K hC hK := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    refine (hU.indep_or_spanning hC.subset_ground).elim hC.not_indep fun hSp ↦ hK.not_indep ?_
    refine (coindep_iff_compl_spanning hK.subset_ground).mpr (hSp.superset ?_ sdiff_subset)
    exact fun x hxC ↦ ⟨hC.subset_ground hxC, fun hxK ↦ notMem_empty x (hne ▸ ⟨hxC, hxK⟩)⟩
  mpr hCK := isUniform_iff_indep_or_spanning.mpr fun X hXE ↦ by
    rw [or_iff_not_imp_left]
    intro hnotI
    by_contra hnotSp
    obtain ⟨C, hCX, hC⟩ := ((not_indep_iff hXE).mp hnotI).exists_isCircuit_subset
    have hnotCo : ¬ M✶.Indep (M.E \ X) := by
      rwa [← coindep_def, coindep_iff_compl_spanning sdiff_subset, sdiff_sdiff_cancel_left hXE]
    obtain ⟨K, hKX, hK⟩ :=
      ((not_indep_iff (show M.E \ X ⊆ M✶.E from sdiff_subset)).mp hnotCo).exists_isCircuit_subset
    obtain ⟨x, hxC, hxK⟩ := hCK hC hK
    exact (hKX hxK).2 (hCX hxC)

/-- Every finite-rank loopless non-uniform matroid has rank at least `2`. -/
theorem two_le_rank_of_not_isUniform [RankFinite M] [M.Loopless] (h : ¬ M.IsUniform) :
    2 ≤ M.rank := by
  by_contra hlt
  refine h <| isUniform_iff_indep_or_spanning.mpr fun X hXE ↦
    X.eq_empty_or_nonempty.elim (fun h0 ↦ Or.inl (h0 ▸ empty_indep M)) ?_
  rintro ⟨e, heX⟩
  have hrk1 : 1 ≤ M.rk X := by
    have h1 : M.rk {e} = 1 := by
      rw [((M.isNonloop_of_loopless (hXE heX)).indep).rk_eq_ncard, ncard_singleton]
    exact h1 ▸ M.rk_mono (singleton_subset_iff.mpr heX)
  have hrkle := M.rk_le_rank X
  exact Or.inr ((corank_eq_zero_iff_spanning hXE).mp (by rw [corank_def]; omega))

/-- Every finite-corank coloopless non-uniform matroid has dual rank `M✶.rank` at least `2`. -/
theorem two_le_dual_rank_of_not_isUniform [RankFinite M✶] [M✶.Loopless] (h : ¬ M.IsUniform) :
    2 ≤ M✶.rank :=
  two_le_rank_of_not_isUniform (mt dual_isUniform_iff.mp h)

/-- Every finite loopless coloopless non-uniform matroid has at least `4` ground-set elements. -/
theorem four_le_ncard_ground_of_not_isUniform [M.Finite] [M.Loopless] [M✶.Loopless]
    (h : ¬ M.IsUniform) : 4 ≤ M.E.ncard := by
  have hr := two_le_rank_of_not_isUniform h
  have hdr := two_le_dual_rank_of_not_isUniform h
  have hsum := M.rank_add_dual_rank
  omega

/-- A matroid `M` is not uniform if and only if there exist a hyperplane `F` of `M` and a
hyperplane `G` of `M✶` covering the ground set (`F ∪ G = M.E`). -/
theorem not_isUniform_iff_exists_isHyperplane_union_eq_ground :
    ¬ M.IsUniform ↔ ∃ F G : Set α, M.IsHyperplane F ∧ M✶.IsHyperplane G ∧ F ∪ G = M.E := by
  rw [isUniform_iff_forall_isCircuit_isCocircuit_nonempty]
  push Not
  constructor
  · rintro ⟨C, K, hC, hK, hempty⟩
    have hF : M.IsHyperplane (M.E \ K) := (isCocircuit_iff_compl_isHyperplane.mp hK).1
    have hCK_dual : M✶.IsCocircuit C := by rwa [isCocircuit_def, dual_dual]
    have hG : M✶.IsHyperplane (M.E \ C) := by
      simpa only [dual_ground] using (M✶.isCocircuit_iff_compl_isHyperplane.mp hCK_dual).1
    refine ⟨M.E \ K, M.E \ C, hF, hG, Subset.antisymm (union_subset sdiff_subset sdiff_subset) ?_⟩
    exact fun e heE ↦ by_cases (fun heK : e ∈ K ↦ Or.inr ⟨heE, fun heC ↦
      notMem_empty e (hempty ▸ ⟨heC, heK⟩)⟩) (fun heK ↦ Or.inl ⟨heE, heK⟩)
  · rintro ⟨F, G, hF, hG, hunion⟩
    have hK : M.IsCocircuit (M.E \ F) := (isHyperplane_iff_compl_isCocircuit.mp hF).1
    have hC_dual : M✶.IsCocircuit (M.E \ G) := by
      simpa only [dual_ground] using (M✶.isHyperplane_iff_compl_isCocircuit.mp hG).1
    have hC : M.IsCircuit (M.E \ G) := by rwa [isCocircuit_def, dual_dual] at hC_dual
    refine ⟨M.E \ G, M.E \ F, hC, hK, Set.ext fun e ↦ ?_⟩
    simp only [mem_inter_iff, mem_sdiff, mem_empty_iff_false, iff_false]
    exact fun ⟨⟨heE, heG⟩, _, heF⟩ ↦ (hunion.symm ▸ heE : e ∈ F ∪ G).elim heF heG

/-- For any non-uniform matroid `M`, there exist a hyperplane `F` of `M` and a hyperplane `G` of
`M✶` whose union equals `M.E`. -/
theorem exists_isHyperplane_union_eq_ground_of_not_isUniform (h : ¬ M.IsUniform) :
    ∃ F G : Set α, M.IsHyperplane F ∧ M✶.IsHyperplane G ∧ F ∪ G = M.E :=
  not_isUniform_iff_exists_isHyperplane_union_eq_ground.mp h

/-- Concrete non-uniform loopless coloopless finite matroid on `Fin 4`: the direct sum
`U_{1,{0,1}} ⊕ U_{1,{2,3}}`. -/
def nonUniformFinFour : Matroid (Fin 4) :=
  (unifOn ({0, 1} : Set (Fin 4)) 1).disjointSum (unifOn ({2, 3} : Set (Fin 4)) 1)
    (by rw [unifOn_ground, unifOn_ground, Set.disjoint_left]
        rintro x (rfl | rfl) (h | h) <;> exact absurd h (by decide))

/-- Definitional unfolding of `Matroid.nonUniformFinFour`. -/
theorem nonUniformFinFour_def :
    nonUniformFinFour =
      (unifOn ({0, 1} : Set (Fin 4)) 1).disjointSum (unifOn ({2, 3} : Set (Fin 4)) 1)
        (by rw [unifOn_ground, unifOn_ground, Set.disjoint_left]
            rintro x (rfl | rfl) (h | h) <;> exact absurd h (by decide)) := by rfl

/-- The ground set of `nonUniformFinFour` is `Set.univ : Set (Fin 4)`. -/
@[simp]
theorem nonUniformFinFour_ground : nonUniformFinFour.E = univ := by
  rw [nonUniformFinFour_def, disjointSum_ground_eq, unifOn_ground, unifOn_ground]
  ext x; fin_cases x <;> simp

/-- The rank of `nonUniformFinFour` is `2`. -/
@[simp]
theorem nonUniformFinFour_rank : nonUniformFinFour.rank = 2 := by
  rw [nonUniformFinFour_def, disjointSum_rank, rank_def, rank_def, unifOn_eRank_eq, unifOn_eRank_eq,
    encard_pair (by decide), encard_pair (by decide)]
  decide

/-- `nonUniformFinFour` is a finite matroid. -/
instance instFiniteNonUniformFinFour : nonUniformFinFour.Finite := inferInstance

/-- `nonUniformFinFour` is loopless. -/
instance instLooplessNonUniformFinFour : nonUniformFinFour.Loopless := by
  rw [loopless_iff_forall_isNonloop]
  intro x _
  rw [← indep_singleton, nonUniformFinFour_def, disjointSum_indep_iff, unifOn_indep_iff,
    unifOn_indep_iff, unifOn_ground, unifOn_ground]
  refine ⟨⟨inter_subset_right, (encard_le_encard inter_subset_left).trans (by simp)⟩,
    ⟨inter_subset_right, (encard_le_encard inter_subset_left).trans (by simp)⟩, ?_⟩
  rw [singleton_subset_iff]; fin_cases x <;> simp

private lemma nonUniformFinFour_isBase_pair (a b : Fin 4)
    (h1 : ({a, b} : Set (Fin 4)) ∩ {0, 1} = {a}) (h2 : ({a, b} : Set (Fin 4)) ∩ {2, 3} = {b})
    (ha : a ∈ ({0, 1} : Set (Fin 4))) (hb : b ∈ ({2, 3} : Set (Fin 4))) :
    nonUniformFinFour.IsBase ({a, b} : Set (Fin 4)) := by
  rw [nonUniformFinFour_def, disjointSum_isBase_iff, unifOn_ground, unifOn_ground, h1, h2,
    unifOn_isBase_iff_of_le (by rw [encard_pair (by decide)]; norm_num),
    unifOn_isBase_iff_of_le (by rw [encard_pair (by decide)]; norm_num)]
  exact ⟨⟨singleton_subset_iff.mpr ha, by simp⟩, ⟨singleton_subset_iff.mpr hb, by simp⟩,
    pair_subset (Or.inl ha) (Or.inr hb)⟩

/-- `nonUniformFinFour` is coloopless (`nonUniformFinFour✶.Loopless`). -/
instance instColooplessNonUniformFinFour : nonUniformFinFour✶.Loopless := by
  rw [loopless_iff_forall_not_isLoop]
  intro x _ hloop
  have hcol := dual_isLoop_iff_isColoop.mp hloop
  have hx₁ := hcol.mem_of_isBase <| nonUniformFinFour_isBase_pair 0 2
    (by ext y; fin_cases y <;> simp) (by ext y; fin_cases y <;> simp) (by simp) (by simp)
  have hx₂ := hcol.mem_of_isBase <| nonUniformFinFour_isBase_pair 1 3
    (by ext y; fin_cases y <;> simp) (by ext y; fin_cases y <;> simp) (by simp) (by simp)
  fin_cases x <;> simp at hx₁ hx₂

/-- `nonUniformFinFour` is not uniform. -/
theorem nonUniformFinFour_not_isUniform : ¬ nonUniformFinFour.IsUniform := fun hU ↦ by
  rcases hU.indep_or_spanning
      (subset_univ ({0, 1} : Set (Fin 4)) |>.trans nonUniformFinFour_ground.symm.subset) with
    hI | hSp
  · rw [nonUniformFinFour_def, disjointSum_indep_iff, unifOn_ground, inter_self,
      unifOn_indep_iff, encard_pair (by decide)] at hI
    exact absurd hI.1.2 (by decide)
  · have hrk := hSp.eRk_eq
    have hdisj01 : Disjoint ({0, 1} : Set (Fin 4)) {2, 3} := by
      rw [Set.disjoint_left]; rintro x (rfl | rfl) (h | h) <;> exact absurd h (by decide)
    rw [nonUniformFinFour_def, disjointSum_eRk, disjointSum_eRank, unifOn_eRk_eq, unifOn_eRk_eq,
      unifOn_eRank_eq, unifOn_eRank_eq, inter_self, hdisj01.inter_eq, encard_empty,
      encard_pair (by decide), encard_pair (by decide)] at hrk
    exact absurd hrk (by decide)

/-- Non-vacuity and non-tautology witness: there exists a finite, loopless, coloopless matroid on
`Fin 4` that is not uniform. -/
theorem exists_loopless_coloopless_not_isUniform :
    ∃ M : Matroid (Fin 4), M.Finite ∧ M.Loopless ∧ M✶.Loopless ∧ ¬ M.IsUniform :=
  ⟨nonUniformFinFour, inferInstance, inferInstance, inferInstance, nonUniformFinFour_not_isUniform⟩

end IsUniformCharacterizations

/-! ### 3. Proper Non-Bottom Flats, Purity, Dimension, and Björner's EL-Shellability -/

section ProperFlatOrderComplex

open TauCeti.AbstractSimplicialComplex

variable {α : Type*} {M : Matroid α}

/-- When `M` is loopless, the bottom bundled flat `⊥ : M.Flat` has empty underlying set. -/
theorem Flat.coe_bot_eq_empty [M.Loopless] : ((⊥ : M.Flat) : Set α) = ∅ := by
  rw [Flat.coe_bot, M.loops_eq_empty]

/-- Set-level membership characterization of the open interval `Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat)`
of proper non-bottom flats. -/
@[grind =]
theorem Flat.mem_Ioo_bot_top_iff {F : M.Flat} :
    F ∈ Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat) ↔ M.loops ⊂ (F : Set α) ∧ (F : Set α) ⊂ M.E := Iff.rfl

/-- When `M` is loopless, a bundled flat `F : M.Flat` belongs to `Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat)`
if and only if `(F : Set α)` is nonempty and distinct from `M.E`. -/
theorem Flat.mem_Ioo_bot_top_iff_of_loopless [M.Loopless] {F : M.Flat} :
    F ∈ Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat) ↔ (F : Set α).Nonempty ∧ (F : Set α) ≠ M.E := by
  rw [Flat.mem_Ioo_bot_top_iff, M.loops_eq_empty, ssubset_iff_subset_ne, ssubset_iff_subset_ne,
    and_iff_right (empty_subset _), and_iff_right F.subset_ground, nonempty_iff_ne_empty, ne_comm]

/-! #### Private Graded-Rank and Flag Helpers on `M.Flat` -/

private lemma rk_bot_flat (M : Matroid α) : M.rk ((⊥ : M.Flat) : Set α) = 0 := by
  rw [Flat.coe_bot, loops, rk_closure_eq, rk_empty]

private lemma rk_top_flat (M : Matroid α) : M.rk ((⊤ : M.Flat) : Set α) = M.rank := by
  rw [Flat.coe_top, rk_ground]

private lemma rk_insert_flat [RankFinite M] {F : M.Flat} {e : α} (heE : e ∈ M.E)
    (heF : e ∉ (F : Set α)) : M.rk (insert e (F : Set α)) = M.rk (F : Set α) + 1 := by
  have h1 := M.eRk_insert_eq_add_one (X := (F : Set α)) ⟨heE, by rwa [F.closure_coe]⟩
  rwa [← cast_rk_eq (M.isRkFinite_set _), ← cast_rk_eq (M.isRkFinite_set _), ← Nat.cast_one,
    ← Nat.cast_add, Nat.cast_inj] at h1

private lemma rk_strictMono_flat [RankFinite M] {F₁ F₂ : M.Flat} (hlt : F₁ < F₂) :
    M.rk (F₁ : Set α) < M.rk (F₂ : Set α) := by
  obtain ⟨e, he₂, he₁⟩ := exists_of_ssubset hlt
  have h1 := rk_insert_flat (F₂.subset_ground he₂) he₁
  have h2 := M.rk_mono (insert_subset he₂ hlt.le)
  omega

private lemma flat_covBy_iff_rk [RankFinite M] {F₁ F₂ : M.Flat} :
    F₁ ⋖ F₂ ↔ F₁ < F₂ ∧ M.rk (F₂ : Set α) = M.rk (F₁ : Set α) + 1 := by
  refine ⟨fun hcov ↦ ⟨hcov.lt, ?_⟩, fun ⟨hlt, hrk⟩ ↦ Flat.covBy_iff.mpr ⟨hlt, fun e he ↦ ?_⟩⟩
  · obtain ⟨e, ⟨he₂, he₁⟩, hcl⟩ := Flat.covBy_iff_exists.mp hcov
    rw [← hcl, rk_closure_eq, rk_insert_flat (F₂.subset_ground he₂) he₁]
  · let H : M.Flat := Flat.ofClosure M (insert e F₁)
    have hHle : H ≤ F₂ :=
      Flat.ofClosure_le_iff.mpr (inter_subset_left.trans (insert_subset he.1 hlt.le))
    have hHrk : M.rk (H : Set α) = M.rk (F₂ : Set α) := by
      rw [Flat.coe_ofClosure, rk_closure_eq, rk_insert_flat (F₂.subset_ground he.1) he.2, hrk]
    exact congrArg SetLike.coe (hHle.eq_of_not_lt fun hlt' ↦ (rk_strictMono_flat hlt').ne hHrk)

private lemma exists_covBy_le_of_lt_flat [RankFinite M] {F₁ F₂ : M.Flat} (hlt : F₁ < F₂) :
    ∃ H : M.Flat, F₁ ⋖ H ∧ H ≤ F₂ := by
  obtain ⟨e, he₂, he₁⟩ := exists_of_ssubset hlt
  let H : M.Flat := Flat.ofClosure M (insert e F₁)
  have hF₁H : F₁ < H := lt_of_le_of_ne
    ((subset_insert e (F₁ : Set α)).trans
      (M.subset_closure _ (insert_subset (F₂.subset_ground he₂) F₁.subset_ground)))
    fun hEq ↦ he₁ (hEq ▸ M.mem_closure_of_mem' (mem_insert e _) (F₂.subset_ground he₂))
  refine ⟨H, flat_covBy_iff_rk.mpr ⟨hF₁H, ?_⟩,
    Flat.ofClosure_le_iff.mpr (inter_subset_left.trans (insert_subset he₂ hlt.le))⟩
  rw [Flat.coe_ofClosure, rk_closure_eq, rk_insert_flat (F₂.subset_ground he₂) he₁]

/-- The open interval `Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat)` of proper non-bottom flats of a finite
matroid `M` is nonempty if and only if `2 ≤ M.rank`. -/
theorem nonempty_properFlats_iff [M.Finite] :
    Nonempty (Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat)) ↔ 2 ≤ M.rank where
  mp := fun ⟨⟨F, hbot, htop⟩⟩ ↦ by
    have h1 := rk_strictMono_flat hbot; have h2 := rk_strictMono_flat htop
    rw [rk_bot_flat] at h1; rw [rk_top_flat] at h2; omega
  mpr hr := by
    have hlt : (⊥ : M.Flat) < ⊤ := lt_of_le_of_ne bot_le fun hEq ↦ by
      have h := congrArg (fun F : M.Flat ↦ M.rk (F : Set α)) hEq
      rw [rk_bot_flat, rk_top_flat] at h; omega
    obtain ⟨H, hcov, _⟩ := exists_covBy_le_of_lt_flat hlt
    refine ⟨⟨H, hcov.lt, lt_of_le_of_ne le_top fun hEq ↦ ?_⟩⟩
    have hHrk := (flat_covBy_iff_rk.mp hcov).2
    rw [hEq, rk_top_flat, rk_bot_flat] at hHrk; omega

/-- Unrefinable maximal chain `(⊥ = C_0 ⋖ C_1 ⋖ ... ⋖ C_r = ⊤)` in `M.Flat`. -/
@[ext]
private structure FlatFlag (M : Matroid α) where
  toFun : Fin (M.rank + 1) → M.Flat
  bot_eq : toFun 0 = ⊥
  top_eq : toFun (Fin.last M.rank) = ⊤
  covBy_succ : ∀ i : Fin M.rank, toFun i.castSucc ⋖ toFun i.succ

private lemma FlatFlag.finite [M.Finite] : _root_.Finite (FlatFlag M) := by
  have : _root_.Finite ↥(𝒫 M.E) := M.ground_finite.powerset.to_subtype
  have : _root_.Finite M.Flat := .of_injective
    (fun F : M.Flat ↦ (⟨F, F.subset_ground⟩ : 𝒫 M.E))
    fun _ _ h ↦ SetLike.coe_injective (congrArg Subtype.val h)
  exact .of_injective FlatFlag.toFun fun _ _ h ↦ FlatFlag.ext h

private lemma FlatFlag.rk_eq [M.Finite] (C : FlatFlag M) (i : Fin (M.rank + 1)) :
    M.rk (C.toFun i : Set α) = i.1 := by
  induction i using Fin.induction with
  | zero => rw [C.bot_eq, rk_bot_flat, Fin.val_zero]
  | succ j ih =>
    rw [(flat_covBy_iff_rk.mp (C.covBy_succ j)).2, Fin.val_castSucc] at *
    rw [ih, Fin.val_succ]

private lemma FlatFlag.strictMono (C : FlatFlag M) : StrictMono C.toFun :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ (C.covBy_succ i).lt

private def FlatFlag.internalElem (C : FlatFlag M) (hr : 2 ≤ M.rank)
    (j : Fin (M.rank - 1)) : Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat) :=
  let idx : Fin (M.rank + 1) := ⟨j.1 + 1, by omega⟩
  ⟨C.toFun idx, C.bot_eq ▸ C.strictMono (Fin.lt_def.mpr (Nat.succ_pos j.1)),
    C.top_eq ▸ C.strictMono (Fin.lt_def.mpr (by change j.1 + 1 < M.rank; omega))⟩

private lemma FlatFlag.internalElem_injective (C : FlatFlag M) (hr : 2 ≤ M.rank) :
    Function.Injective (C.internalElem hr) := fun _ _ hEq ↦ by
  have hfin := C.strictMono.injective (congrArg Subtype.val hEq)
  ext; have := congrArg Fin.val hfin; dsimp at this; omega

private noncomputable def FlatFlag.facet (C : FlatFlag M) (hr : 2 ≤ M.rank) :
    Finset (Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat)) :=
  Finset.univ.map ⟨C.internalElem hr, C.internalElem_injective hr⟩

private noncomputable def properFlatRkIndex [M.Finite]
    (u : Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat)) : Fin (M.rank + 1) :=
  ⟨M.rk (u.1 : Set α), by have := rk_strictMono_flat u.2.2; rw [rk_top_flat] at this; omega⟩

private lemma FlatFlag.mem_facet_iff [M.Finite] (C : FlatFlag M) (hr : 2 ≤ M.rank)
    {u : Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat)} :
    u ∈ C.facet hr ↔ C.toFun (properFlatRkIndex u) = u.1 := by
  rw [FlatFlag.facet, Finset.mem_map]
  constructor
  · rintro ⟨j, _, rfl⟩
    dsimp only [Function.Embedding.coeFn_mk]
    rw [show properFlatRkIndex (C.internalElem hr j) = ⟨j.1 + 1, by omega⟩ from
      Fin.ext (C.rk_eq _)]
    rfl
  · intro hEq
    have hpos : 0 < (properFlatRkIndex u).1 := by
      have := rk_strictMono_flat u.2.1; rwa [rk_bot_flat] at this
    have hlt : (properFlatRkIndex u).1 < M.rank := by
      have := rk_strictMono_flat u.2.2; rwa [rk_top_flat] at this
    refine ⟨⟨(properFlatRkIndex u).1 - 1, by omega⟩, Finset.mem_univ _, Subtype.ext ?_⟩
    have hidx : (⟨(properFlatRkIndex u).1 - 1 + 1, by omega⟩ : Fin (M.rank + 1)) =
        properFlatRkIndex u := by ext; dsimp; omega
    exact (congrArg C.toFun hidx).trans hEq

private lemma FlatFlag.card_facet (C : FlatFlag M) (hr : 2 ≤ M.rank) :
    (C.facet hr).card = M.rank - 1 := by
  rw [FlatFlag.facet, Finset.card_map, Finset.card_fin]

private lemma FlatFlag.facet_mem_orderComplex [M.Finite] (C : FlatFlag M) (hr : 2 ≤ M.rank) :
    C.facet hr ∈ orderComplex (Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat)) := by
  rw [mem_orderComplex_iff']
  refine ⟨Finset.card_pos.mp (by rw [C.card_facet hr]; omega), fun u hu v hv ↦ ?_⟩
  have hu' := (C.mem_facet_iff hr).mp hu; have hv' := (C.mem_facet_iff hr).mp hv
  exact (le_total (properFlatRkIndex u) (properFlatRkIndex v)).imp
    (fun hle ↦ show u.1 ≤ v.1 by rw [← hu', ← hv']; exact C.strictMono.monotone hle)
    (fun hle ↦ show v.1 ≤ u.1 by rw [← hu', ← hv']; exact C.strictMono.monotone hle)

private lemma chain_le_of_rk_le [RankFinite M] {τ : Finset M.Flat}
    (hch : IsChain (· ≤ ·) (τ : Set M.Flat)) {F₁ F₂ : M.Flat} (h₁ : F₁ ∈ τ) (h₂ : F₂ ∈ τ)
    (hrk : M.rk (F₁ : Set α) ≤ M.rk (F₂ : Set α)) : F₁ ≤ F₂ :=
  (hch.total h₁ h₂).elim id fun hle ↦
    (hle.eq_of_not_lt fun hlt ↦ (rk_strictMono_flat hlt).not_ge hrk).symm.le

private lemma exists_flatFlag_superset [M.Finite] (hr : 2 ≤ M.rank)
    {σ : Finset (Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat))}
    (hch : IsChain (· ≤ ·) (σ : Set (Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat)))) :
    ∃ C : FlatFlag M, σ ⊆ C.facet hr := by
  classical
  let rkF : M.Flat → ℕ := fun F ↦ M.rk (F : Set α)
  let A : Finset M.Flat := insert ⊤ (σ.image Subtype.val)
  have hA_ch : IsChain (· ≤ ·) (A : Set M.Flat) := by
    have h1 : IsChain (· ≤ ·) ((σ.image Subtype.val : Finset M.Flat) : Set M.Flat) := by
      simpa only [Finset.coe_image] using (Subtype.mono_coe _).isChain_image hch
    intro x hx y hy hne
    simp only [A, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (hne rfl).elim
    · exact Or.inr le_top
    · exact Or.inl le_top
    · exact h1 hx hy hne
  -- Build a partial flag f : Fin (k + 1) → M.Flat compatible with σ for each k ≤ M.rank
  have hbuild : ∀ k ≤ M.rank, ∃ f : Fin (k + 1) → M.Flat,
      f 0 = ⊥ ∧ (∀ i : Fin k, f i.castSucc ⋖ f i.succ) ∧ rkF (f (Fin.last k)) = k ∧
      (∀ u ∈ σ, (k ≤ rkF u.1 → f (Fin.last k) ≤ u.1) ∧
        ∀ hle : rkF u.1 ≤ k, f ⟨rkF u.1, by omega⟩ = u.1) := by
    intro k
    induction k with
    | zero =>
      refine fun _ ↦ ⟨fun _ ↦ ⊥, rfl, fun i ↦ Fin.elim0 i, rk_bot_flat M,
        fun u _ ↦ ⟨fun _ ↦ bot_le, fun h0 ↦ ?_⟩⟩
      have hpos : 0 < rkF u.1 := by
        have := rk_strictMono_flat u.2.1; rwa [rk_bot_flat] at this
      omega
    | succ k ih =>
      intro hk1
      obtain ⟨f, hf0, hfcov, hfrk, hcompat⟩ := ih (Nat.le_of_succ_le hk1)
      let Fk : M.Flat := f (Fin.last k)
      let above : Finset M.Flat := A.filter fun U ↦ k < rkF U
      have htop_ab : (⊤ : M.Flat) ∈ above := Finset.mem_filter.mpr
        ⟨Finset.mem_insert_self ⊤ _, by
          change k < M.rk ((⊤ : M.Flat) : Set α); rw [rk_top_flat]; omega⟩
      obtain ⟨V, hVmem, hVmin⟩ := above.exists_min_image rkF ⟨⊤, htop_ab⟩
      obtain ⟨hVA, hVrk⟩ := Finset.mem_filter.mp hVmem
      have hFkV : Fk < V := by
        have hle : Fk ≤ V := by
          rcases Finset.mem_insert.mp hVA with rfl | hVσ
          · exact le_top
          · obtain ⟨u, huσ, rfl⟩ := Finset.mem_image.mp hVσ
            exact (hcompat u huσ).1 hVrk.le
        exact lt_of_le_of_ne hle fun hEq ↦ by rw [← hEq, hfrk] at hVrk; omega
      obtain ⟨H, hcovH, hHV⟩ := exists_covBy_le_of_lt_flat hFkV
      have hHrk : rkF H = k + 1 := by
        change M.rk (H : Set α) = k + 1
        rw [(flat_covBy_iff_rk.mp hcovH).2]; exact congrArg (· + 1) hfrk
      let f' : Fin (k + 2) → M.Flat := Fin.snoc f H
      refine ⟨f', by simp [f', hf0], fun i ↦ ?_, by simp [f', hHrk], fun u hu ↦ ⟨fun hge ↦ ?_,
        fun hle ↦ ?_⟩⟩
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [f', Fk] using hcovH
        · rw [show (j.castSucc : Fin (k + 1)).castSucc = j.castSucc.castSucc from rfl]
          simp only [f', Fin.snoc_castSucc, ← Fin.castSucc_succ]
          exact hfcov j
      · have hu_ab : u.1 ∈ above := Finset.mem_filter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hu), hge⟩
        have hVu : V ≤ u.1 := chain_le_of_rk_le hA_ch hVA
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hu)) (hVmin u.1 hu_ab)
        simpa [f'] using hHV.trans hVu
      · rcases eq_or_lt_of_le hle with heq | hlt
        · have hu_ab : u.1 ∈ above := Finset.mem_filter.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hu), by omega⟩
          have hVu : V ≤ u.1 := chain_le_of_rk_le hA_ch hVA
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hu)) (hVmin u.1 hu_ab)
          have hHu : H = u.1 := (hHV.trans hVu).eq_of_not_lt fun hlt' ↦ by
            have := rk_strictMono_flat hlt'; change rkF H < rkF u.1 at this; omega
          have hidx : (⟨rkF u.1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := Fin.ext heq
          rw [hidx]; simpa [f'] using hHu
        · have hidx : (⟨rkF u.1, by omega⟩ : Fin (k + 2)) =
              (⟨rkF u.1, by omega⟩ : Fin (k + 1)).castSucc := rfl
          rw [hidx]; simp only [f', Fin.snoc_castSucc]
          exact (hcompat u hu).2 (Nat.lt_succ_iff.mp hlt)
  obtain ⟨f, hf0, hfcov, hfrk, hcompat⟩ := hbuild M.rank le_rfl
  let C : FlatFlag M :=
    { toFun := f
      bot_eq := hf0
      top_eq := le_top.eq_of_not_lt fun hlt ↦ by
        have := rk_strictMono_flat hlt; rw [rk_top_flat] at this
        change rkF (f (Fin.last M.rank)) < M.rank at this; omega
      covBy_succ := hfcov }
  refine ⟨C, fun u hu ↦ (C.mem_facet_iff hr).mpr ?_⟩
  have hlt : rkF u.1 < M.rank := by have := rk_strictMono_flat u.2.2; rwa [rk_top_flat] at this
  exact (hcompat u hu).2 hlt.le

/-- For any finite matroid `M` with `2 ≤ M.rank`, the order complex
`orderComplex (Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat))` is pure of dimension `M.rank - 2`. -/
theorem isPure_orderComplex_properFlats [M.Finite] (hr : 2 ≤ M.rank) :
    (orderComplex (Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat))).toPreAbstractSimplicialComplex.IsPure
      (M.rank - 2) := by
  refine PreAbstractSimplicialComplex.isPure_iff.mpr fun σ hσ ↦ ?_
  rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    mem_orderComplex_iff] at hσ
  obtain ⟨C, hσC⟩ := exists_flatFlag_superset hr hσ.2
  exact ⟨C.facet hr, C.facet_mem_orderComplex hr, hσC, by rw [C.card_facet hr]; omega⟩

/-- For any finite matroid `M` with `2 ≤ M.rank`, the order complex
`orderComplex (Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat))` has simplicial dimension `M.rank - 2`. -/
theorem dimension_orderComplex_properFlats [M.Finite] (hr : 2 ≤ M.rank) :
    (orderComplex (Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat))).dimension =
      ((M.rank - 2 : ℕ) : WithBot ℕ∞) := by
  rw [← _root_.AbstractSimplicialComplex.dimension_toPreAbstractSimplicialComplex]
  refine (isPure_orderComplex_properFlats hr).dimension_eq fun hbot ↦ ?_
  obtain ⟨x⟩ := nonempty_properFlats_iff.mpr hr
  have hmem : ({x} : Finset (Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat))) ∈
      (orderComplex (Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat))).toPreAbstractSimplicialComplex :=
    (orderComplex (Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat))).singleton_mem x
  rw [hbot] at hmem; exact hmem.elim

/-- For any finite matroid `M` with `2 ≤ M.rank`, a finite subset `σ` is a maximal face (facet) of
`orderComplex (Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat))` if and only if `σ` is a face of cardinality
`M.rank - 1`. -/
theorem maximal_mem_orderComplex_properFlats_iff [M.Finite] (hr : 2 ≤ M.rank)
    {σ : Finset (Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat))} :
    Maximal (· ∈ orderComplex (Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat))) σ ↔
      σ ∈ orderComplex (Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat)) ∧ σ.card = M.rank - 1 := by
  have hpure := isPure_orderComplex_properFlats (M := M) hr
  have hd : M.rank - 2 + 1 = M.rank - 1 := by omega
  refine ⟨fun hmax ↦ ⟨hmax.prop, hd ▸ hpure.card_eq_of_maximal hmax⟩,
    fun ⟨hσ, hcard⟩ ↦ ⟨hσ, fun τ hτ hστ ↦ ?_⟩⟩
  exact (Finset.eq_of_subset_of_card_le hστ (hcard ▸ hd ▸ hpure.card_le hτ)).symm.subset

/-- Every maximal chain `σ` in `orderComplex (Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat))` of a finite
matroid `M` with `2 ≤ M.rank` has cardinality `M.rank - 1`. -/
theorem card_eq_of_maximal_mem_orderComplex_properFlats [M.Finite] (hr : 2 ≤ M.rank)
    {σ : Finset (Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat))}
    (hσ : Maximal (· ∈ orderComplex (Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat))) σ) :
    σ.card = M.rank - 1 :=
  ((maximal_mem_orderComplex_properFlats_iff hr).mp hσ).2

/-! #### Björner's Edge-Lexicographic (EL) Labeling and Shellability -/

section BjornerEL

private noncomputable def elIndexSet {n : ℕ} (g : Fin n ≃ M.E) (X Y : M.Flat) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun t ↦ (g t : α) ∈ (Y : Set α) \ X) (Classical.decPred _) Finset.univ

private lemma mem_elIndexSet_iff {n : ℕ} {g : Fin n ≃ M.E} {X Y : M.Flat} {t : Fin n} :
    t ∈ elIndexSet g X Y ↔ (g t : α) ∈ (Y : Set α) \ X := by
  rw [elIndexSet, @Finset.mem_filter _ _ (Classical.decPred _), and_iff_right (Finset.mem_univ t)]

private lemma elIndexSet_nonempty_of_lt {n : ℕ} (g : Fin n ≃ M.E) {X Y : M.Flat} (hlt : X < Y) :
    (elIndexSet g X Y).Nonempty := by
  obtain ⟨a, haY, haX⟩ := exists_of_ssubset hlt
  refine ⟨g.symm ⟨a, Y.subset_ground haY⟩, mem_elIndexSet_iff.mpr ?_⟩
  rw [Equiv.apply_symm_apply]; exact ⟨haY, haX⟩

/-- Minimum-index edge label `λ(X, Y) : ℕ` on `M.Flat` induced by `g : Fin n ≃ M.E`. -/
private noncomputable def elLabel {n : ℕ} (g : Fin n ≃ M.E) (X Y : M.Flat) : ℕ :=
  if h : (elIndexSet g X Y).Nonempty then ((elIndexSet g X Y).min' h).1 else 0

private lemma elLabel_lt {n : ℕ} (g : Fin n ≃ M.E) {X Y : M.Flat} (hlt : X < Y) :
    elLabel g X Y < n := by
  have hne := elIndexSet_nonempty_of_lt g hlt
  simp only [elLabel, hne, ↓reduceDIte]; exact ((elIndexSet g X Y).min' hne).2

private lemma elLabel_elem_mem_sdiff {n : ℕ} (g : Fin n ≃ M.E) {X Y : M.Flat} (hlt : X < Y) :
    (g ⟨elLabel g X Y, elLabel_lt g hlt⟩ : α) ∈ (Y : Set α) \ X := by
  have hne := elIndexSet_nonempty_of_lt g hlt
  have hmin : (⟨elLabel g X Y, elLabel_lt g hlt⟩ : Fin n) = (elIndexSet g X Y).min' hne := by
    ext; simp only [elLabel, hne, ↓reduceDIte]
  rw [hmin]; exact mem_elIndexSet_iff.mp (Finset.min'_mem _ hne)

private lemma elLabel_le_of_mem_sdiff {n : ℕ} (g : Fin n ≃ M.E) {X Y : M.Flat} {t : Fin n}
    (ht : (g t : α) ∈ (Y : Set α) \ X) : elLabel g X Y ≤ t.1 := by
  have hmem : t ∈ elIndexSet g X Y := mem_elIndexSet_iff.mpr ht
  have hne : (elIndexSet g X Y).Nonempty := ⟨t, hmem⟩
  simp only [elLabel, hne, ↓reduceDIte]; exact Fin.le_def.mp (Finset.min'_le _ t hmem)

private lemma eq_ofClosure_insert_elLabel {n : ℕ} (g : Fin n ≃ M.E) {X Y : M.Flat} (hcov : X ⋖ Y) :
    Y = Flat.ofClosure M (insert (g ⟨elLabel g X Y, elLabel_lt g hcov.lt⟩ : α) X) :=
  SetLike.coe_injective ((Flat.covBy_iff.mp hcov).2 _ (elLabel_elem_mem_sdiff g hcov.lt)).symm

private noncomputable def elTuple {n : ℕ} (g : Fin n ≃ M.E) (C : FlatFlag M) :
    Lex (Fin M.rank → ℕ) :=
  toLex fun i ↦ elLabel g (C.toFun i.castSucc) (C.toFun i.succ)

private lemma FlatFlag.eq_at_of_elTuple_eq_lt {n : ℕ} (g : Fin n ≃ M.E) {C D : FlatFlag M}
    {m : ℕ} (hm : m ≤ M.rank)
    (hEq : ∀ j : Fin M.rank, j.1 < m → ofLex (elTuple g C) j = ofLex (elTuple g D) j) :
    C.toFun ⟨m, Nat.lt_succ_of_le hm⟩ = D.toFun ⟨m, Nat.lt_succ_of_le hm⟩ := by
  induction m with
  | zero => exact C.bot_eq.trans D.bot_eq.symm
  | succ k ih =>
    have hk : k < M.rank := Nat.lt_of_succ_le hm
    let j : Fin M.rank := ⟨k, hk⟩
    have hcast : C.toFun j.castSucc = D.toFun j.castSucc :=
      ih hk.le fun a ha ↦ hEq a (Nat.lt_succ_of_lt ha)
    have hcovC := C.covBy_succ j; have hcovD := D.covBy_succ j
    have helem : (⟨elLabel g (C.toFun j.castSucc) (C.toFun j.succ), elLabel_lt g hcovC.lt⟩ :
          Fin n) =
        ⟨elLabel g (D.toFun j.castSucc) (D.toFun j.succ), elLabel_lt g hcovD.lt⟩ :=
      Fin.ext (hEq j (Nat.lt_succ_self k))
    change C.toFun j.succ = D.toFun j.succ
    rw [eq_ofClosure_insert_elLabel g hcovC, eq_ofClosure_insert_elLabel g hcovD]
    congr 1; rw [helem, hcast]

private lemma elTuple_injective {n : ℕ} (g : Fin n ≃ M.E) :
    Function.Injective (elTuple g : FlatFlag M → Lex (Fin M.rank → ℕ)) := fun _ _ hEq ↦
  FlatFlag.ext <| funext fun i ↦
    FlatFlag.eq_at_of_elTuple_eq_lt g (Nat.lt_succ_iff.mp i.2) fun j _ ↦
      congrFun (ofLex_inj.mpr hEq) j

/-- Length-`2` diamond swap at a label non-increase on `U ⋖ Y ⋖ W`. -/
private lemma exists_covBy_swap_of_descent [M.Finite] {n : ℕ} (g : Fin n ≃ M.E)
    {U Y W : M.Flat} (hUY : U ⋖ Y) (hYW : Y ⋖ W) (hdesc : elLabel g Y W ≤ elLabel g U Y) :
    ∃ Z : M.Flat, U ⋖ Z ∧ Z ⋖ W ∧ Z ≠ Y ∧ elLabel g U Z < elLabel g U Y := by
  have hUW : U < W := hUY.lt.trans hYW.lt
  let t₀ : Fin n := ⟨elLabel g U W, elLabel_lt g hUW⟩
  have ht₀ : (g t₀ : α) ∈ (W : Set α) \ U := elLabel_elem_mem_sdiff g hUW
  let Z : M.Flat := Flat.ofClosure M (insert (g t₀ : α) U)
  have hUZ_lt : U < Z := lt_of_le_of_ne
    ((subset_insert (g t₀ : α) (U : Set α)).trans
      (M.subset_closure _ (insert_subset (W.subset_ground ht₀.1) U.subset_ground)))
    fun hEq ↦ ht₀.2 (hEq ▸ M.mem_closure_of_mem' (mem_insert _ _) (W.subset_ground ht₀.1))
  have hZrk : M.rk (Z : Set α) = M.rk (U : Set α) + 1 := by
    rw [Flat.coe_ofClosure, rk_closure_eq, rk_insert_flat (W.subset_ground ht₀.1) ht₀.2]
  have hUZ : U ⋖ Z := flat_covBy_iff_rk.mpr ⟨hUZ_lt, hZrk⟩
  have hZW_le : Z ≤ W :=
    Flat.ofClosure_le_iff.mpr (inter_subset_left.trans (insert_subset ht₀.1 hUW.le))
  have hWrk : M.rk (W : Set α) = M.rk (U : Set α) + 2 := by
    rw [(flat_covBy_iff_rk.mp hYW).2, (flat_covBy_iff_rk.mp hUY).2]
  have hZW : Z ⋖ W := flat_covBy_iff_rk.mpr
    ⟨lt_of_le_of_ne hZW_le fun hEq ↦ by rw [hEq, hWrk] at hZrk; omega, by omega⟩
  have hlbl_UZ : elLabel g U Z ≤ t₀.1 := elLabel_le_of_mem_sdiff g
    ⟨M.mem_closure_of_mem' (mem_insert _ _) (W.subset_ground ht₀.1), ht₀.2⟩
  have ht₀_le_YW : t₀.1 ≤ elLabel g Y W := by
    have hyw := elLabel_elem_mem_sdiff g hYW.lt
    exact elLabel_le_of_mem_sdiff g ⟨hyw.1, fun hU ↦ hyw.2 (hUY.le hU)⟩
  have hlt_YW_UY : elLabel g Y W < elLabel g U Y := lt_of_le_of_ne hdesc fun hEq ↦ by
    have hfin : (⟨elLabel g Y W, elLabel_lt g hYW.lt⟩ : Fin n) =
        ⟨elLabel g U Y, elLabel_lt g hUY.lt⟩ := Fin.ext hEq
    exact (elLabel_elem_mem_sdiff g hYW.lt).2 (hfin ▸ (elLabel_elem_mem_sdiff g hUY.lt).1)
  have hUZ_lt_UY : elLabel g U Z < elLabel g U Y := by omega
  exact ⟨Z, hUZ, hZW, fun hZY ↦ hUZ_lt_UY.ne (hZY ▸ rfl), hUZ_lt_UY⟩

/-- If `elTuple g C < elTuple g D`, there is an internal rank `s` (`0 < s < M.rank`) at which
`C.toFun s ≠ D.toFun s` and `D` exhibits a consecutive label non-increase. -/
private lemma exists_descent_of_elTuple_lt {n : ℕ} (g : Fin n ≃ M.E)
    {C D : FlatFlag M} (hlex : elTuple g C < elTuple g D) :
    ∃ (s : ℕ) (_ : 0 < s) (hsr : s < M.rank),
      C.toFun ⟨s, by omega⟩ ≠ D.toFun ⟨s, by omega⟩ ∧
      ofLex (elTuple g D) ⟨s, hsr⟩ ≤ ofLex (elTuple g D) ⟨s - 1, by omega⟩ := by
  classical
  obtain ⟨p, hp_eq, hp_lt⟩ :
      ∃ p : Fin M.rank, (∀ a < p, ofLex (elTuple g C) a = ofLex (elTuple g D) a) ∧
        ofLex (elTuple g C) p < ofLex (elTuple g D) p := hlex
  have hCD_p : C.toFun p.castSucc = D.toFun p.castSucc :=
    FlatFlag.eq_at_of_elTuple_eq_lt g p.2.le fun a ha ↦ hp_eq a (Fin.lt_def.mpr ha)
  have hCD_psucc_ne : C.toFun p.succ ≠ D.toFun p.succ := fun hEq ↦ hp_lt.ne <| by
    change elLabel g (C.toFun p.castSucc) (C.toFun p.succ) =
      elLabel g (D.toFun p.castSucc) (D.toFun p.succ)
    rw [hCD_p, hEq]
  have hp_succ_lt_rank : p.1 + 1 < M.rank := by
    by_contra hge
    exact hCD_psucc_ne (by rw [show p.succ = Fin.last M.rank by ext; dsimp; omega,
      C.top_eq, D.top_eq])
  let Qset : Finset (Fin (M.rank + 1)) :=
    Finset.univ.filter fun q ↦ p.1 + 1 < q.1 ∧ C.toFun q = D.toFun q
  have hQne : Qset.Nonempty := ⟨Fin.last M.rank, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hp_succ_lt_rank, C.top_eq.trans D.top_eq.symm⟩⟩
  let q : Fin (M.rank + 1) := Qset.min' hQne
  obtain ⟨_, hpq, hCD_q⟩ := Finset.mem_filter.mp (Finset.min'_mem Qset hQne)
  have hCD_ne_between : ∀ s : Fin (M.rank + 1), p.1 < s.1 → s.1 < q.1 →
      C.toFun s ≠ D.toFun s := fun s hps hsq hEq ↦ by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hps) with hs1 | hsgt
    · have hs : s = p.succ := Fin.ext hs1.symm; exact hCD_psucc_ne (hs ▸ hEq)
    · exact hsq.not_ge (Fin.le_def.mp (Finset.min'_le Qset s
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsgt, hEq⟩)))
  have hcovCp := C.covBy_succ p
  let tStar : Fin n := ⟨elLabel g (C.toFun p.castSucc) (C.toFun p.succ), elLabel_lt g hcovCp.lt⟩
  have htStar_Cp : (g tStar : α) ∈ (C.toFun p.succ : Set α) \ C.toFun p.castSucc :=
    elLabel_elem_mem_sdiff g hcovCp.lt
  have htStar_Dq : (g tStar : α) ∈ (D.toFun q : Set α) :=
    hCD_q ▸ C.strictMono.monotone (Fin.le_def.mpr (by dsimp; omega)) htStar_Cp.1
  let Tset : Finset (Fin (M.rank + 1)) :=
    Finset.univ.filter fun u ↦ (g tStar : α) ∈ (D.toFun u : Set α)
  have hTne : Tset.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htStar_Dq⟩⟩
  let uMin : Fin (M.rank + 1) := Tset.min' hTne
  have huMin_mem : (g tStar : α) ∈ (D.toFun uMin : Set α) :=
    (Finset.mem_filter.mp (Finset.min'_mem Tset hTne)).2
  have huMin_le_q : uMin ≤ q :=
    Finset.min'_le Tset q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htStar_Dq⟩)
  have hp_lt_uMin : p.castSucc < uMin := lt_of_not_ge fun hle ↦
    (hCD_p ▸ htStar_Cp.2) (D.strictMono.monotone hle huMin_mem)
  let tIdx : Fin M.rank := ⟨uMin.1 - 1, by have := uMin.2; have := hp_lt_uMin; omega⟩
  have htIdx_succ : tIdx.succ = uMin := by
    ext; change uMin.1 - 1 + 1 = uMin.1; have : 0 < uMin.1 := Nat.zero_lt_of_lt hp_lt_uMin; omega
  have htStar_not_prev : (g tStar : α) ∉ (D.toFun tIdx.castSucc : Set α) := fun hmem ↦ by
    have hval : uMin.1 ≤ uMin.1 - 1 := Finset.min'_le Tset tIdx.castSucc
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    have : 0 < uMin.1 := Nat.zero_lt_of_lt hp_lt_uMin; omega
  have hlbl_tIdx_lt : ofLex (elTuple g D) tIdx < ofLex (elTuple g D) p :=
    lt_of_le_of_lt (by
      change elLabel g (D.toFun tIdx.castSucc) (D.toFun tIdx.succ) ≤ tStar.1
      rw [htIdx_succ]; exact elLabel_le_of_mem_sdiff g ⟨huMin_mem, htStar_not_prev⟩) hp_lt
  have hp_lt_tIdx : p < tIdx := by
    have : p.1 < uMin.1 := hp_lt_uMin
    exact (eq_or_lt_of_le (show p.1 ≤ uMin.1 - 1 by omega)).elim
      (fun heq ↦ False.elim (hlbl_tIdx_lt.ne (congrArg (ofLex (elTuple g D)) (Fin.ext heq.symm))))
      id
  have htIdx_lt : tIdx.1 < M.rank := tIdx.2
  have hex_desc : ∃ (s : ℕ) (_ : p.1 < s) (_ : s ≤ tIdx.1),
      ofLex (elTuple g D) ⟨s, by omega⟩ ≤ ofLex (elTuple g D) ⟨s - 1, by omega⟩ := by
    by_contra hno; push Not at hno
    have hinc : ∀ m : ℕ, (hm : p.1 ≤ m) → (hmt : m ≤ tIdx.1) →
        ofLex (elTuple g D) p ≤ ofLex (elTuple g D) ⟨m, by omega⟩ := by
      intro m; induction m with
      | zero => exact fun hm _ ↦
        (congrArg (ofLex (elTuple g D)) (Fin.ext (Nat.eq_zero_of_le_zero hm))).le
      | succ m ih =>
        intro hm hmt
        rcases eq_or_lt_of_le hm with heq | hgt
        · exact (congrArg (ofLex (elTuple g D)) (Fin.ext heq)).le
        · exact (ih (Nat.le_of_lt_succ hgt) (Nat.le_of_succ_le hmt)).trans (hno (m + 1) hgt hmt).le
    exact hlbl_tIdx_lt.not_ge (hinc tIdx.1 hp_lt_tIdx.le le_rfl)
  obtain ⟨s, hps, hst, hdesc⟩ := hex_desc
  have hsq : s < q.1 := by
    have : uMin.1 ≤ q.1 := huMin_le_q; have : 0 < uMin.1 := Nat.zero_lt_of_lt hp_lt_uMin
    have : tIdx.1 = uMin.1 - 1 := rfl; omega
  have hsr : s < M.rank := lt_of_lt_of_le hsq (Nat.lt_succ_iff.mp q.2)
  exact ⟨s, by omega, hsr, hCD_ne_between ⟨s, by omega⟩ hps hsq, hdesc⟩

/-- Single-rank diamond replacement turning a descent of `D` relative to `C` (`elTuple g C <
elTuple g D`) into an earlier flag `D'` intersecting `D` in a codimension-one ridge containing
`C.facet ∩ D.facet`. -/
private lemma exists_flag_swap_of_elTuple_lt [M.Finite]
    [DecidableEq (Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat))] (hr : 2 ≤ M.rank) {n : ℕ}
    (g : Fin n ≃ M.E) {C D : FlatFlag M} (hlex : elTuple g C < elTuple g D) :
    ∃ (D' : FlatFlag M) (x : Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat)),
      elTuple g D' < elTuple g D ∧ x ∈ D.facet hr ∧
      (C.facet hr) ∩ (D.facet hr) ⊆ (D'.facet hr) ∩ (D.facet hr) ∧
      (D'.facet hr) ∩ (D.facet hr) = (D.facet hr).erase x := by
  classical
  obtain ⟨s, hs_pos, hs_rank, hCD_s_ne, hdesc⟩ := exists_descent_of_elTuple_lt g hlex
  let sPrev : Fin M.rank := ⟨s - 1, by omega⟩
  let sCur : Fin M.rank := ⟨s, hs_rank⟩
  let sFlatIdx : Fin (M.rank + 1) := ⟨s, by omega⟩
  have hsPrev_succ : sPrev.succ = sFlatIdx := by ext; dsimp [sPrev, sFlatIdx]; omega
  have hsCur_cast : sCur.castSucc = sFlatIdx := rfl
  have hdesc' : elLabel g (D.toFun sFlatIdx) (D.toFun sCur.succ) ≤
      elLabel g (D.toFun sPrev.castSucc) (D.toFun sFlatIdx) := by
    change elLabel g (D.toFun sCur.castSucc) (D.toFun sCur.succ) ≤
      elLabel g (D.toFun sPrev.castSucc) (D.toFun sPrev.succ) at hdesc
    rwa [hsPrev_succ, hsCur_cast] at hdesc
  obtain ⟨Z, hUZ, hZW, hZY, hUZ_lt_UY⟩ := exists_covBy_swap_of_descent g
    (hsPrev_succ ▸ D.covBy_succ sPrev) (hsCur_cast ▸ D.covBy_succ sCur) hdesc'
  let D' : FlatFlag M :=
    { toFun := fun w ↦ if w = sFlatIdx then Z else D.toFun w
      bot_eq := by
        have h0ne : (0 : Fin (M.rank + 1)) ≠ sFlatIdx := by
          intro h0; have := congrArg Fin.val h0; dsimp [sFlatIdx] at this; omega
        simp only [h0ne, ↓reduceIte]; exact D.bot_eq
      top_eq := by
        have hlne : Fin.last M.rank ≠ sFlatIdx := by
          intro hlast; have := congrArg Fin.val hlast; dsimp [sFlatIdx] at this; omega
        simp only [hlne, ↓reduceIte]; exact D.top_eq
      covBy_succ := fun w ↦ by
        by_cases hw1 : w.castSucc = sFlatIdx
        · have hw_eq : w = sCur :=
            Fin.ext (by simpa only [Fin.val_castSucc] using congrArg Fin.val hw1)
          subst hw_eq
          have hsucc_ne : sCur.succ ≠ sFlatIdx := by
            intro hEq; have := congrArg Fin.val hEq; dsimp [sCur, sFlatIdx] at this; omega
          simp only [hsCur_cast, hsucc_ne, ↓reduceIte]; exact hZW
        · by_cases hw2 : w.succ = sFlatIdx
          · have hw_eq : w = sPrev := by
              ext; have := congrArg Fin.val hw2; dsimp [sPrev, sFlatIdx] at this ⊢; omega
            subst hw_eq
            simp only [hw1, hsPrev_succ, ↓reduceIte]; exact hUZ
          · simp only [hw1, hw2, ↓reduceIte]; exact D.covBy_succ w }
  have hD'_lt_D : elTuple g D' < elTuple g D := by
    refine ⟨sPrev, fun w hw ↦ ?_, ?_⟩
    · have hw1 : w.castSucc ≠ sFlatIdx := fun hEq ↦ by
        have : w.1 = s := by simpa only [Fin.val_castSucc] using congrArg Fin.val hEq
        have : w.1 < s - 1 := hw; omega
      have hw2 : w.succ ≠ sFlatIdx := fun hEq ↦ by
        have : w.1 + 1 = s := by simpa only [Fin.val_succ] using congrArg Fin.val hEq
        have : w.1 < s - 1 := hw; omega
      change elLabel g (if w.castSucc = sFlatIdx then Z else D.toFun w.castSucc)
        (if w.succ = sFlatIdx then Z else D.toFun w.succ) =
        elLabel g (D.toFun w.castSucc) (D.toFun w.succ)
      simp only [hw1, hw2, ↓reduceIte]
    · have hw1 : sPrev.castSucc ≠ sFlatIdx := by
        intro hEq; have := congrArg Fin.val hEq; dsimp [sPrev, sFlatIdx] at this; omega
      change elLabel g (if sPrev.castSucc = sFlatIdx then Z else D.toFun sPrev.castSucc)
        (if sPrev.succ = sFlatIdx then Z else D.toFun sPrev.succ) <
        elLabel g (D.toFun sPrev.castSucc) (D.toFun sPrev.succ)
      simp only [hw1, hsPrev_succ, ↓reduceIte]; exact hUZ_lt_UY
  let x : Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat) :=
    ⟨D.toFun sFlatIdx, D.bot_eq ▸ D.strictMono (Fin.lt_def.mpr hs_pos),
      D.top_eq ▸ D.strictMono hs_rank⟩
  have hxRk : properFlatRkIndex x = sFlatIdx := Fin.ext (D.rk_eq sFlatIdx)
  have hxD : x ∈ D.facet hr := (D.mem_facet_iff hr).mpr (by rw [hxRk])
  have hker : (D'.facet hr) ∩ (D.facet hr) = (D.facet hr).erase x := by
    ext u
    rw [Finset.mem_inter, Finset.mem_erase, D'.mem_facet_iff hr, D.mem_facet_iff hr]
    by_cases hu_eq : properFlatRkIndex u = sFlatIdx
    · refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hne, h2⟩ ↦ ?_⟩
      · dsimp only [D'] at h1; simp only [hu_eq, ↓reduceIte] at h1; rw [hu_eq] at h2
        exact False.elim (hZY (h1.trans h2.symm))
      · rw [hu_eq] at h2; exact False.elim (hne (Subtype.ext h2.symm))
    · dsimp only [D']; simp only [hu_eq, ↓reduceIte]
      exact ⟨fun ⟨_, h2⟩ ↦ ⟨fun hux ↦ hu_eq (hux ▸ hxRk), h2⟩, fun ⟨_, h2⟩ ↦ ⟨h2, h2⟩⟩
  have hx_not_C : x ∉ C.facet hr := fun hxC ↦ by
    have hCx := (C.mem_facet_iff hr).mp hxC; rw [hxRk] at hCx; exact hCD_s_ne hCx
  refine ⟨D', x, hD'_lt_D, hxD, ?_, hker⟩
  rw [hker]
  exact fun u hu ↦ Finset.mem_erase.mpr
    ⟨fun hux ↦ hx_not_C (hux ▸ (Finset.mem_inter.mp hu).1), (Finset.mem_inter.mp hu).2⟩

/-- **Björner's theorem (1980)**: for every finite matroid `M` with `2 ≤ M.rank`, the order complex
`TauCeti.AbstractSimplicialComplex.orderComplex (Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat))` of proper
non-bottom flats is pure shellable of dimension `M.rank - 2`. -/
theorem isShellable_orderComplex_properFlats [M.Finite] (hr : 2 ≤ M.rank) :
    (orderComplex (Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat))).IsShellable (M.rank - 2) := by
  classical
  have _ : _root_.Finite M.E := M.ground_finite.to_subtype
  let _ : Fintype M.E := Fintype.ofFinite M.E
  have hcardE : Fintype.card M.E = M.E.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let g : Fin M.E.ncard ≃ M.E := (Fintype.equivFinOfCardEq hcardE).symm
  have _ : _root_.Finite (FlatFlag M) := FlatFlag.finite
  let _ : Fintype (FlatFlag M) := Fintype.ofFinite (FlatFlag M)
  let S : Finset (Lex (Fin M.rank → ℕ)) := Finset.univ.image (elTuple g)
  let eOrd : Fin S.card ≃o S := S.orderIsoOfFin rfl
  choose invFlag hinvFlag using fun u : S ↦ Finset.mem_image.mp u.2
  let flagEnum : Fin S.card ≃ FlatFlag M :=
    { toFun := fun i ↦ invFlag (eOrd i)
      invFun := fun C ↦ eOrd.symm ⟨elTuple g C, Finset.mem_image_of_mem _ (Finset.mem_univ C)⟩
      left_inv := fun i ↦ eOrd.injective <| by
        rw [OrderIso.apply_symm_apply]; exact Subtype.ext (hinvFlag (eOrd i)).2
      right_inv := fun C ↦ elTuple_injective g (by simp [(hinvFlag _).2]) }
  have hlt_iff : ∀ {i j : Fin S.card}, i < j ↔ elTuple g (flagEnum i) < elTuple g (flagEnum j) :=
    fun {i j} ↦ by
      rw [← eOrd.lt_iff_lt]
      change (eOrd i : Lex (Fin M.rank → ℕ)) < (eOrd j : Lex (Fin M.rank → ℕ)) ↔
        elTuple g (invFlag (eOrd i)) < elTuple g (invFlag (eOrd j))
      rw [(hinvFlag (eOrd i)).2, (hinvFlag (eOrd j)).2]
  let F : Fin S.card → Finset (Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat)) :=
    fun j ↦ (flagEnum j).facet hr
  refine _root_.AbstractSimplicialComplex.isShellable_iff.mpr ⟨S.card, F, ?_, ?_⟩
  · refine PreAbstractSimplicialComplex.isShellingOrder_iff_finset.mpr
      ⟨fun j ↦ by change ((flagEnum j).facet hr).card = M.rank - 2 + 1
                  rw [(flagEnum j).card_facet hr]; omega,
       fun i j hij ↦ ?_⟩
    obtain ⟨D', x, hD'lt, hxD, hsub, hker⟩ :=
      exists_flag_swap_of_elTuple_lt hr g (hlt_iff.mp hij)
    refine ⟨flagEnum.symm D', x, hlt_iff.mpr (by rwa [flagEnum.apply_symm_apply]), hxD, ?_, ?_⟩
    · change (flagEnum i).facet hr ∩ (flagEnum j).facet hr ⊆
        (flagEnum (flagEnum.symm D')).facet hr ∩ (flagEnum j).facet hr
      rwa [flagEnum.apply_symm_apply]
    · change (flagEnum (flagEnum.symm D')).facet hr ∩ (flagEnum j).facet hr =
        ((flagEnum j).facet hr).erase x
      rwa [flagEnum.apply_symm_apply]
  · refine SetLike.ext fun σ ↦ ?_
    rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      PreAbstractSimplicialComplex.mem_ofFacets_iff]
    refine ⟨fun hσ ↦ ?_, fun ⟨hσne, j, hσj⟩ ↦
      ((orderComplex (Set.Ioo (⊥ : M.Flat) (⊤ : M.Flat))).isRelLowerSet_faces
        ((flagEnum j).facet_mem_orderComplex hr)).2 hσj hσne⟩
    obtain ⟨hσne, hσch⟩ := mem_orderComplex_iff.mp hσ
    obtain ⟨C, hσC⟩ := exists_flatFlag_superset hr hσch
    refine ⟨hσne, flagEnum.symm C, ?_⟩
    change σ ⊆ (flagEnum (flagEnum.symm C)).facet hr
    rwa [flagEnum.apply_symm_apply]

end BjornerEL

end ProperFlatOrderComplex

end Matroid
