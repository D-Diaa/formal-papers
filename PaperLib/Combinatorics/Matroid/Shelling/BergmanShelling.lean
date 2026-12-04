module

public import PaperLib.AlgebraicTopology.SimplicialComplex.HomologyFacets.Basic
public import PaperLib.Combinatorics.Matroid.Shelling.FlatInterval
public import PaperLib.Order.Interval.ShellablePoset

import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence

/-!
# EL-Labeling Shellings of Coned and Proper Matroid Bergman Complexes

Develops Björner's EL-labeling theory on `M.Flat` for a finite linearly ordered matroid
`M : Matroid α`: minimum-difference edge labeling (`Matroid.flatEdgeLabel`), maximal flat chains
(`Matroid.MaxFlatChain`), lexicographic order (`Matroid.chainLexLt`), shellability and
contractibility of `M.coneBergmanComplex` (`Matroid.coneBergmanShellingOrder`), shellability and
descent restriction sets of `M.bergmanComplex` (`Matroid.bergmanShellingOrder`), Björner's
bijection with zero-external-activity bases of `M ／ ⊥`
(`Matroid.strictAntiChainLabelsEquivZeroEAContractBot`), `T_{M/⊥}(1, 0)`
homology facet counts, and sphere-bouquet homotopy equivalences.

## Main declarations

- `Matroid.flatEdgeLabel`, `Matroid.flatEdgeLabel_def`, `Matroid.flatEdgeLabel_mem_sdiff`,
  `Matroid.flatEdgeLabel_le_of_mem_sdiff`, `Matroid.ofClosure_insert_flatEdgeLabel_eq_of_covBy`.
- `Matroid.MaxFlatChain`, `Matroid.MaxFlatChain.rk_apply`, `Matroid.MaxFlatChain.strictMono`,
  `Matroid.MaxFlatChain.finset_univ_nonempty`, `Matroid.chainLabels`,
  `Matroid.chainLabels_injective`, `Matroid.chainLexLt`.
- `Matroid.chainToConeFacet`, `Matroid.coneBergmanShellingCard`, `Matroid.coneBergmanShellingOrder`,
  `Matroid.ofFacets_coneBergmanShellingOrder`, `Matroid.isShellingOrder_coneBergmanShellingOrder`,
  `Matroid.bot_notMem_restrictionSet_coneBergmanShellingOrder`,
  `Matroid.collapsible_coneBergmanComplex`, `Matroid.contractibleSpace_coneBergmanComplex`.
- `Matroid.chainToBergmanFacet`, `Matroid.bergmanShellingCard`, `Matroid.bergmanShellingChain`,
  `Matroid.bergmanShellingOrder`, `Matroid.ofFacets_bergmanShellingOrder`,
  `Matroid.isShellingOrder_bergmanShellingOrder`, `Matroid.isShellable_bergmanComplex`,
  `Matroid.mem_restrictionSet_bergmanShellingOrder_iff`,
  `Matroid.restrictionSet_bergmanShellingOrder_eq_self_iff`.
- `Matroid.strictAntiChainLabelsEquivZeroEA`,
  `Matroid.strictAntiChainLabelsEquivZeroEAContractBot`,
  `Matroid.natCard_spanningFacets_bergmanShellingOrder`,
  `Matroid.natCard_spanningFacets_bergmanShellingOrder_of_loopless`,
  `Matroid.isHomologyFacets_bergmanComplex`,
  `Matroid.nonempty_homotopyEquiv_sphereBouquet_of_shelling`,
  `Matroid.nonempty_homotopyEquiv_bergmanComplex_sphereBouquet`,
  `Matroid.nonempty_homotopyEquiv_bergmanComplex_sphereBouquet_of_loopless`.
-/

public section

open Set
open scoped ContinuousMap
open TauCeti.AbstractSimplicialComplex

namespace Matroid

/-! ### 1. Björner's Minimum-Difference Edge Labeling on `M.Flat` -/

section FlatEdgeLabel

variable {α : Type*} [LinearOrder α] {M : Matroid α} [M.Finite]

/-- Björner's minimum-difference edge label on `M.Flat`: the least element of `(H : Set α) \ G`
for any strict inclusion `G < H`. -/
@[expose] noncomputable def flatEdgeLabel (G H : M.Flat) (hlt : G < H) : α :=
  (M.ground_finite.subset (sdiff_subset.trans H.subset_ground)).toFinset.min'
    ((Set.Finite.toFinset_nonempty _).mpr (exists_of_ssubset hlt))

/-- Definitional formula for `Matroid.flatEdgeLabel`. -/
theorem flatEdgeLabel_def (G H : M.Flat) (hlt : G < H) :
    flatEdgeLabel G H hlt =
      (M.ground_finite.subset (sdiff_subset.trans H.subset_ground)).toFinset.min'
        ((Set.Finite.toFinset_nonempty _).mpr (exists_of_ssubset hlt)) := rfl

/-- The edge label `flatEdgeLabel G H hlt` lies in `(H : Set α) \ (G : Set α)`. -/
theorem flatEdgeLabel_mem_sdiff {G H : M.Flat} (hlt : G < H) :
    flatEdgeLabel G H hlt ∈ (H : Set α) \ (G : Set α) := by
  rw [flatEdgeLabel_def]
  exact (M.ground_finite.subset (sdiff_subset.trans H.subset_ground)).mem_toFinset.mp
    (Finset.min'_mem _ _)

/-- `flatEdgeLabel G H hlt` is bounded above by every element of `(H : Set α) \ (G : Set α)`. -/
theorem flatEdgeLabel_le_of_mem_sdiff {G H : M.Flat} (hlt : G < H) {e : α}
    (he : e ∈ (H : Set α) \ (G : Set α)) : flatEdgeLabel G H hlt ≤ e := by
  rw [flatEdgeLabel_def]
  exact Finset.min'_le _ e
    ((M.ground_finite.subset (sdiff_subset.trans H.subset_ground)).mem_toFinset.mpr he)

/-- `flatEdgeLabel G H hlt` is the least element of `(H : Set α) \ (G : Set α)`. -/
theorem isLeast_flatEdgeLabel {G H : M.Flat} (hlt : G < H) :
    IsLeast ((H : Set α) \ (G : Set α)) (flatEdgeLabel G H hlt) :=
  ⟨flatEdgeLabel_mem_sdiff hlt, fun _ he ↦ flatEdgeLabel_le_of_mem_sdiff hlt he⟩

/-- Any least element of `(H : Set α) \ (G : Set α)` equals `flatEdgeLabel G H hlt`. -/
theorem flatEdgeLabel_eq_of_isLeast {G H : M.Flat} (hlt : G < H) {e : α}
    (he : IsLeast ((H : Set α) \ (G : Set α)) e) : flatEdgeLabel G H hlt = e :=
  (isLeast_flatEdgeLabel hlt).unique he

/-- If two strict flat pairs have identical set differences, their edge labels coincide. -/
theorem flatEdgeLabel_eq_of_sdiff_eq {M₁ M₂ : Matroid α} [M₁.Finite] [M₂.Finite]
    {G₁ H₁ : M₁.Flat} {G₂ H₂ : M₂.Flat} (h₁ : G₁ < H₁) (h₂ : G₂ < H₂)
    (hsdiff : (H₁ : Set α) \ (G₁ : Set α) = (H₂ : Set α) \ (G₂ : Set α)) :
    flatEdgeLabel G₁ H₁ h₁ = flatEdgeLabel G₂ H₂ h₂ :=
  flatEdgeLabel_eq_of_isLeast h₁ (hsdiff ▸ isLeast_flatEdgeLabel h₂)

/-- Along any covering relation `G ⋖ H` in `M.Flat`, adjoining `flatEdgeLabel G H hcov.lt` to
`G` spans `H`. -/
theorem ofClosure_insert_flatEdgeLabel_eq_of_covBy {G H : M.Flat} (hcov : G ⋖ H) :
    Flat.ofClosure M (insert (flatEdgeLabel G H hcov.lt) (G : Set α)) = H :=
  SetLike.coe_injective ((Flat.covBy_iff.mp hcov).2 _ (flatEdgeLabel_mem_sdiff hcov.lt))

end FlatEdgeLabel

/-! ### 2. Maximal Flat Chains, Edge Labels, and Lexicographic Order -/

section MaxFlatChainDefs

variable {α : Type*} {M : Matroid α}

/-- A maximal chain in `M.Flat`, represented as a covering sequence of length `M.rank` from `⊥`
to `⊤`. -/
@[ext]
structure MaxFlatChain (M : Matroid α) where
  /-- Underlying covering sequence of flats indexed by `Fin (M.rank + 1)`. -/
  toFun : Fin (M.rank + 1) → M.Flat
  /-- The chain begins at `⊥`. -/
  zero_eq' : toFun 0 = ⊥
  /-- The chain terminates at `⊤`. -/
  last_eq' : toFun (Fin.last M.rank) = ⊤
  /-- Consecutive elements form covering relations in `M.Flat`. -/
  covBy' : ∀ i : Fin M.rank, toFun i.castSucc ⋖ toFun i.succ

namespace MaxFlatChain

instance : FunLike (MaxFlatChain M) (Fin (M.rank + 1)) M.Flat where
  coe c := c.toFun
  coe_injective _ _ h := MaxFlatChain.ext h

@[simp] theorem coe_mk (f : Fin (M.rank + 1) → M.Flat) (h0 : f 0 = ⊥)
    (hlast : f (Fin.last M.rank) = ⊤) (hcov : ∀ i : Fin M.rank, f i.castSucc ⋖ f i.succ) :
    ((⟨f, h0, hlast, hcov⟩ : MaxFlatChain M) : Fin (M.rank + 1) → M.Flat) = f := rfl

/-- Every maximal flat chain starts at `⊥`. -/
@[simp] theorem apply_zero (c : MaxFlatChain M) : c 0 = ⊥ := c.zero_eq'

/-- Every maximal flat chain ends at `⊤`. -/
@[simp] theorem apply_last (c : MaxFlatChain M) : c (Fin.last M.rank) = ⊤ := c.last_eq'

/-- Consecutive elements of a maximal flat chain form a covering step in `M.Flat`. -/
theorem covBy (c : MaxFlatChain M) (i : Fin M.rank) : c i.castSucc ⋖ c i.succ := c.covBy' i

/-- The rank of the `i`-th flat in a maximal flat chain equals `i.1`. -/
@[simp] theorem rk_apply [RankFinite M] (c : MaxFlatChain M) (i : Fin (M.rank + 1)) :
    M.rk (c i : Set α) = i.1 := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero =>
    change M.rk (c 0 : Set α) = 0
    rw [c.apply_zero, Flat.rk_bot]
  | succ m ih =>
    let j : Fin M.rank := ⟨m, Nat.lt_of_succ_lt_succ hk⟩
    have hgr := Nat.covBy_iff_add_one_eq.mp (covBy_iff_lt_covBy_grade.mp (c.covBy j)).2
    simp only [Flat.grade_nat_eq_rk] at hgr
    change M.rk (c j.succ : Set α) = m + 1
    rw [← hgr]
    exact congrArg (· + 1) (ih (Nat.lt_of_succ_lt hk))

/-- Every maximal flat chain is strictly monotone. -/
theorem strictMono (c : MaxFlatChain M) : StrictMono c :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ (c.covBy i).lt

/-- Any positive-index entry of a maximal flat chain lies strictly above `⊥`. -/
theorem bot_lt_apply (c : MaxFlatChain M) {k : Fin (M.rank + 1)} (hk : 0 < k.1) : ⊥ < c k := by
  rw [← c.apply_zero]; exact c.strictMono (Fin.lt_def.mpr hk)

/-- Any entry of index `< M.rank` of a maximal flat chain lies strictly below `⊤`. -/
theorem apply_lt_top (c : MaxFlatChain M) {k : Fin (M.rank + 1)} (hk : k.1 < M.rank) :
    c k < ⊤ := by
  rw [← c.apply_last]; exact c.strictMono (Fin.lt_def.mpr (by simpa [Fin.last] using hk))

/-- Every finite matroid has finitely many maximal flat chains. -/
instance instFinite [M.Finite] : _root_.Finite (MaxFlatChain M) :=
  Finite.of_injective (fun c : MaxFlatChain M ↦ (c : Fin (M.rank + 1) → M.Flat))
    DFunLike.coe_injective

private lemma rk_eq_implies_idx_eq [RankFinite M] {c₁ c₂ : MaxFlatChain M}
    {i j : Fin (M.rank + 1)} (h : c₁ i = c₂ j) : i = j :=
  Fin.ext <| by have := congrArg (fun F : M.Flat ↦ M.rk (F : Set α)) h; simpa using this

private lemma exists_of_isChain [RankFinite M] {τ₀ : Finset M.Flat}
    (hch : IsChain (· ≤ ·) (τ₀ : Set M.Flat)) :
    ∃ c : MaxFlatChain M, ∀ F ∈ τ₀, ∃ i : Fin (M.rank + 1), c i = F := by
  classical
  obtain ⟨τ, hsub, hτch, _, hbot, htop, hcard⟩ :=
    Order.exists_extension_chain_Icc (bot_le : (⊥ : M.Flat) ≤ ⊤) hch fun _ _ ↦ ⟨bot_le, le_top⟩
  rw [Flat.grade_nat_eq_rk, Flat.grade_nat_eq_rk, Flat.rk_top, Flat.rk_bot, Nat.sub_zero] at hcard
  have hmem_img : ∀ k : Fin (M.rank + 1), k.1 ∈ τ.image (grade ℕ) := by
    have himg := (Order.card_le_grade_sub_add_one_of_isChain hτch
      (l := 0) (u := M.rank) fun F _ ↦ ⟨Nat.zero_le _, M.rk_le_rank _⟩).2.mp
      (by omega : τ.card = M.rank + 1 - 0)
    intro k; rw [himg, Finset.mem_Icc]; exact ⟨Nat.zero_le _, Nat.lt_succ_iff.mp k.isLt⟩
  choose f hfτ hfgr using fun k : Fin (M.rank + 1) ↦ Finset.mem_image.mp (hmem_img k)
  have hinj := Order.injOn_grade_of_isChain hτch
  have hcov : ∀ i : Fin M.rank, f i.castSucc ⋖ f i.succ := fun i ↦ by
    have hlt_gr : grade ℕ (f i.castSucc) < grade ℕ (f i.succ) := by
      rw [hfgr, hfgr]; exact Nat.lt_succ_self i.1
    have hlt : f i.castSucc < f i.succ := by
      rcases hτch.total (hfτ i.castSucc) (hfτ i.succ) with hle | hle
      · exact hle.lt_of_ne fun h ↦ hlt_gr.ne (congrArg (grade ℕ) h)
      · exact absurd (grade_mono hle) (not_le_of_gt hlt_gr)
    exact covBy_iff_lt_covBy_grade.mpr
      ⟨hlt, Nat.covBy_iff_add_one_eq.mpr (by rw [hfgr, hfgr]; rfl)⟩
  have h0_gr : grade ℕ (⊥ : M.Flat) = 0 := Flat.rk_bot M
  have htop_gr : grade ℕ (⊤ : M.Flat) = M.rank := Flat.rk_top M
  refine ⟨⟨f, hinj (hfτ 0) hbot (by rw [hfgr 0, h0_gr]; rfl),
    hinj (hfτ _) htop (by rw [hfgr _, htop_gr]; rfl), hcov⟩, fun F hF ↦ ?_⟩
  have hFrk : M.rk (F : Set α) < M.rank + 1 := Nat.lt_succ_of_le (M.rk_le_rank _)
  exact ⟨⟨M.rk (F : Set α), hFrk⟩,
    hinj (hfτ ⟨M.rk (F : Set α), hFrk⟩) (hsub hF) (hfgr ⟨M.rk (F : Set α), hFrk⟩)⟩

/-- Every finite-rank matroid admits at least one maximal flat chain. -/
theorem finset_univ_nonempty [RankFinite M] : Nonempty (MaxFlatChain M) :=
  let ⟨c, _⟩ := exists_of_isChain (M := M) (τ₀ := ∅)
    (by simp : IsChain (· ≤ ·) ((∅ : Finset M.Flat) : Set M.Flat))
  ⟨c⟩

end MaxFlatChain

end MaxFlatChainDefs

section ChainLabelsAndLex

variable {α : Type*} [LinearOrder α] {M : Matroid α} [M.Finite]

/-- The edge-label tuple `Fin M.rank → α` of a maximal flat chain `c`. -/
@[expose] noncomputable def chainLabels (c : MaxFlatChain M) (i : Fin M.rank) : α :=
  flatEdgeLabel (c i.castSucc) (c i.succ) (c.covBy i).lt

/-- Definitional formula for `Matroid.chainLabels`. -/
theorem chainLabels_def (c : MaxFlatChain M) :
    chainLabels c = fun i : Fin M.rank ↦ flatEdgeLabel (c i.castSucc) (c i.succ) (c.covBy i).lt :=
  rfl

/-- Evaluation of `chainLabels c` at index `i`. -/
@[simp, grind =] theorem chainLabels_apply (c : MaxFlatChain M) (i : Fin M.rank) :
    chainLabels c i = flatEdgeLabel (c i.castSucc) (c i.succ) (c.covBy i).lt := rfl

private lemma chain_eq_of_labels_prefix_eq {c₁ c₂ : MaxFlatChain M} {k : ℕ} (hk : k ≤ M.rank)
    (hpref : ∀ j : Fin M.rank, j.1 < k → chainLabels c₁ j = chainLabels c₂ j) :
    c₁ ⟨k, Nat.lt_succ_of_le hk⟩ = c₂ ⟨k, Nat.lt_succ_of_le hk⟩ := by
  induction k with
  | zero => exact (c₁.apply_zero).trans (c₂.apply_zero).symm
  | succ m ih =>
    let jm : Fin M.rank := ⟨m, hk⟩
    have hm_eq : c₁ jm.castSucc = c₂ jm.castSucc :=
      ih (Nat.le_of_lt hk) fun j hj ↦ hpref j (Nat.lt_succ_of_lt hj)
    have hlab := hpref jm (Nat.lt_succ_self m)
    have h1 := ofClosure_insert_flatEdgeLabel_eq_of_covBy (c₁.covBy jm)
    have h2 := ofClosure_insert_flatEdgeLabel_eq_of_covBy (c₂.covBy jm)
    rw [← chainLabels_apply c₁ jm, hlab, hm_eq] at h1
    rw [← chainLabels_apply c₂ jm] at h2
    change c₁ jm.succ = c₂ jm.succ
    rw [← h1, h2]

/-- A maximal flat chain is uniquely determined by its edge-label tuple. -/
theorem chainLabels_injective : Function.Injective (chainLabels (M := M)) := by
  intro c₁ c₂ hEq
  apply DFunLike.coe_injective; funext ⟨k, hk⟩
  exact chain_eq_of_labels_prefix_eq (Nat.lt_succ_iff.mp hk) fun j _ ↦ congrFun hEq j

/-- Strict lexicographic order on maximal flat chains induced by `chainLabels`. -/
@[expose] def chainLexLt (c₁ c₂ : MaxFlatChain M) : Prop :=
  ∃ i : Fin M.rank, (∀ j : Fin M.rank, j < i → chainLabels c₁ j = chainLabels c₂ j) ∧
    chainLabels c₁ i < chainLabels c₂ i

/-- Definitional formula for `Matroid.chainLexLt`. -/
theorem chainLexLt_def (c₁ c₂ : MaxFlatChain M) :
    chainLexLt c₁ c₂ ↔
      ∃ i : Fin M.rank, (∀ j : Fin M.rank, j < i → chainLabels c₁ j = chainLabels c₂ j) ∧
        chainLabels c₁ i < chainLabels c₂ i := Iff.rfl

private lemma chainLexLt_irrefl (c : MaxFlatChain M) : ¬ chainLexLt c c :=
  fun ⟨_, _, hi⟩ ↦ lt_irrefl _ hi

/-- Lexicographic linear order on `MaxFlatChain M` induced by `chainLexLt`. -/
noncomputable instance instLinearOrderMaxFlatChain : LinearOrder (MaxFlatChain M) :=
  let _ : DecidableRel (chainLexLt (M := M)) := Classical.decRel _
  @linearOrderOfSTO (MaxFlatChain M) chainLexLt
    { irrefl := fun _ ⟨_, _, hi⟩ ↦ lt_irrefl _ hi
      trans := fun _ _ _ ⟨i₁, hpre₁, hlt₁⟩ ⟨i₂, hpre₂, hlt₂⟩ ↦ by
        rcases lt_trichotomy i₁ i₂ with h12 | rfl | h21
        · refine ⟨i₁, fun j hj ↦ (hpre₁ j hj).trans (hpre₂ j (hj.trans h12)), ?_⟩
          rw [hpre₂ i₁ h12] at hlt₁; exact hlt₁
        · exact ⟨i₁, fun j hj ↦ (hpre₁ j hj).trans (hpre₂ j hj), hlt₁.trans hlt₂⟩
        · refine ⟨i₂, fun j hj ↦ (hpre₁ j (hj.trans h21)).trans (hpre₂ j hj), ?_⟩
          rw [← hpre₁ i₂ h21] at hlt₂; exact hlt₂
      trichotomous := fun c₁ c₂ h12 h21 ↦ by
        classical
        by_contra hne
        let S := Finset.univ.filter fun i : Fin M.rank ↦ chainLabels c₁ i ≠ chainLabels c₂ i
        have hdiff : S.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
          exact hne (chainLabels_injective (funext fun i ↦ not_not.mp (hemp (Finset.mem_univ i))))
        let i := S.min' hdiff
        have hne_i : chainLabels c₁ i ≠ chainLabels c₂ i :=
          (Finset.mem_filter.mp (S.min'_mem hdiff)).2
        have hpre : ∀ j : Fin M.rank, j < i → chainLabels c₁ j = chainLabels c₂ j := fun j hj ↦ by
          by_contra hjne
          exact hj.not_ge (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩))
        rcases lt_trichotomy (chainLabels c₁ i) (chainLabels c₂ i) with hlt | heq | hgt
        · exact h12 ⟨i, hpre, hlt⟩
        · exact hne_i heq
        · exact h21 ⟨i, fun j hj ↦ (hpre j hj).symm, hgt⟩ }
    (Classical.decRel _)

/-- Strict order on `MaxFlatChain M` coincides with `chainLexLt`. -/
@[simp, grind =] theorem maxFlatChain_lt_iff {c₁ c₂ : MaxFlatChain M} :
    c₁ < c₂ ↔ chainLexLt c₁ c₂ := Iff.rfl

end ChainLabelsAndLex

section ShellingCardAndChain

variable {α : Type*}

/-- Number of maximal chains in `M.Flat` (facets of `M.bergmanComplex` and
`M.coneBergmanComplex`). -/
@[expose] noncomputable def bergmanShellingCard (M : Matroid α) : ℕ :=
  Nat.card (MaxFlatChain M)

/-- Definitional formula for `Matroid.bergmanShellingCard`. -/
theorem bergmanShellingCard_def (M : Matroid α) :
    bergmanShellingCard M = Nat.card (MaxFlatChain M) := rfl

/-- Number of maximal chains in `M.Flat` (facet count for `M.coneBergmanComplex`). -/
noncomputable abbrev coneBergmanShellingCard (M : Matroid α) : ℕ := bergmanShellingCard M

/-- Definitional formula for `Matroid.coneBergmanShellingCard`. -/
theorem coneBergmanShellingCard_def (M : Matroid α) :
    coneBergmanShellingCard M = Nat.card (MaxFlatChain M) := rfl

/-- Order isomorphism enumerating `MaxFlatChain M` in increasing lexicographic order. -/
@[expose] noncomputable def bergmanShellingChain [LinearOrder α] (M : Matroid α) [M.Finite] :
    Fin (bergmanShellingCard M) ≃o MaxFlatChain M := by
  classical
  let _ : Fintype (MaxFlatChain M) := Fintype.ofFinite _
  have hcard : (Finset.univ : Finset (MaxFlatChain M)).card = bergmanShellingCard M := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; rfl
  let e₁ := (Finset.univ : Finset (MaxFlatChain M)).orderIsoOfFin hcard
  let e₂ : ↥(Finset.univ : Finset (MaxFlatChain M)) ≃o MaxFlatChain M :=
    { toFun := Subtype.val
      invFun := fun c ↦ ⟨c, Finset.mem_univ c⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact e₁.trans e₂

/-- `bergmanShellingChain M` is strictly monotone with respect to `chainLexLt`. -/
theorem bergmanShellingChain_lt_iff [LinearOrder α] {M : Matroid α} [M.Finite]
    {i j : Fin (bergmanShellingCard M)} :
    chainLexLt (bergmanShellingChain M i) (bergmanShellingChain M j) ↔ i < j :=
  (bergmanShellingChain M).lt_iff_lt

/-- Every finite matroid has at least one maximal flat chain. -/
theorem bergmanShellingCard_pos (M : Matroid α) [M.Finite] : 0 < bergmanShellingCard M :=
  have := MaxFlatChain.finset_univ_nonempty (M := M)
  Nat.card_pos

end ShellingCardAndChain

/-! ### 3. EL-Exchange Lemma at Label Descents and Lexicographic Steps -/

section ElExchange

private lemma exists_mem_sdiff_step_of_mem_sdiff {α : Type*} {M : Matroid α}
    (c : MaxFlatChain M) {t u : ℕ} (ht : t ≤ u) (hu : u ≤ M.rank) {e : α}
    (he : e ∈ (c ⟨u, Nat.lt_succ_of_le hu⟩ : Set α) \
      (c ⟨t, Nat.lt_succ_of_le (ht.trans hu)⟩ : Set α)) :
    ∃ k : Fin M.rank, t ≤ k.1 ∧ k.1 < u ∧ e ∈ (c k.succ : Set α) \ (c k.castSucc : Set α) := by
  induction u with
  | zero => obtain rfl : t = 0 := Nat.le_zero.mp ht; exact absurd he.1 he.2
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le ht with rfl | htm
    · exact absurd he.1 he.2
    · by_cases hm : e ∈ (c ⟨m, by omega⟩ : Set α)
      · obtain ⟨k, hk1, hk2, hmem⟩ := ih (Nat.lt_succ_iff.mp htm) (Nat.le_of_lt hu) ⟨hm, he.2⟩
        exact ⟨k, hk1, Nat.lt_succ_of_lt hk2, hmem⟩
      · exact ⟨⟨m, hu⟩, Nat.lt_succ_iff.mp htm, Nat.lt_succ_self m, he.1, hm⟩

variable {α : Type*} [LinearOrder α] {M : Matroid α} [M.Finite]

private lemma chainExchange_of_descent (c : MaxFlatChain M) (m : ℕ) (hm : m + 1 < M.rank)
    (hdesc : chainLabels c ⟨m + 1, hm⟩ < chainLabels c ⟨m, Nat.lt_of_succ_lt hm⟩) :
    ∃ c' : MaxFlatChain M, chainLexLt c' c ∧
      (∀ r : Fin (M.rank + 1), r ≠ ⟨m + 1, by omega⟩ → c' r = c r) := by
  let im : Fin M.rank := ⟨m, Nat.lt_of_succ_lt hm⟩
  let im1 : Fin M.rank := ⟨m + 1, hm⟩
  let G := c im.castSucc; let H := c im.succ; let K := c im1.succ
  let b := chainLabels c im1
  have hb_mem : b ∈ (K : Set α) \ (H : Set α) := flatEdgeLabel_mem_sdiff (c.covBy im1).lt
  have hGH : G ≤ H := (c.covBy im).le
  have hbG : b ∉ (G : Set α) := fun h ↦ hb_mem.2 (hGH h)
  let H' : M.Flat := Flat.ofClosure M (insert b (G : Set α))
  have hbH' : b ∈ (H' : Set α) :=
    M.mem_closure_of_mem' (mem_insert _ _) (K.subset_ground hb_mem.1)
  have hGH'_cov : G ⋖ H' := Flat.covBy_iff_exists.mpr ⟨b, ⟨hbH', hbG⟩, rfl⟩
  have hH'K : H' ≤ K := Flat.ofClosure_le_iff.mpr
    (inter_subset_left.trans (insert_subset hb_mem.1 (hGH.trans (c.covBy im1).le)))
  have hH'K_cov : H' ⋖ K := by
    have h1 := Nat.covBy_iff_add_one_eq.mp (covBy_iff_lt_covBy_grade.mp hGH'_cov).2
    simp only [Flat.grade_nat_eq_rk] at h1
    have hrkG : M.rk (G : Set α) = m := c.rk_apply im.castSucc
    have hrkK : M.rk (K : Set α) = m + 2 := c.rk_apply im1.succ
    exact covBy_iff_lt_covBy_grade.mpr
      ⟨hH'K.lt_of_ne fun hEq ↦ by rw [hEq, hrkK, hrkG] at h1; omega,
       Nat.covBy_iff_add_one_eq.mpr
        (by rw [Flat.grade_nat_eq_rk, Flat.grade_nat_eq_rk]; omega)⟩
  let idx : Fin (M.rank + 1) := ⟨m + 1, by omega⟩
  let f' : Fin (M.rank + 1) → M.Flat := Function.update c idx H'
  have h0 : f' 0 = ⊥ := by
    dsimp only [f']
    rw [Function.update_of_ne (Fin.ne_of_val_ne (Nat.zero_ne_add_one m)), c.apply_zero]
  have hlast : f' (Fin.last M.rank) = ⊤ := by
    dsimp only [f']
    rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp [idx]; omega)), c.apply_last]
  have hcov : ∀ j : Fin M.rank, f' j.castSucc ⋖ f' j.succ := fun j ↦ by
    by_cases hj1 : j.castSucc = idx
    · obtain rfl : j = im1 :=
        Fin.ext (by have := congrArg Fin.val hj1; simpa [idx, im1] using this)
      dsimp only [f']
      rw [hj1, Function.update_self, Function.update_of_ne (Fin.ne_of_val_ne (by simp [idx, im1]))]
      exact hH'K_cov
    · by_cases hj2 : j.succ = idx
      · obtain rfl : j = im :=
          Fin.ext (by have := congrArg Fin.val hj2; simpa [idx, im] using this)
        dsimp only [f']
        rw [Function.update_of_ne hj1, hj2, Function.update_self]
        exact hGH'_cov
      · dsimp only [f']; rw [Function.update_of_ne hj1, Function.update_of_ne hj2]; exact c.covBy j
  let c' : MaxFlatChain M := ⟨f', h0, hlast, hcov⟩
  have hpt_cast : c' im.castSucc = G := by
    change f' im.castSucc = G; dsimp only [f']
    rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp [idx, im]))]
  have hpt_succ : c' im.succ = H' := by
    change f' im.succ = H'; dsimp only [f']
    rw [show im.succ = idx from Fin.ext (by simp [idx, im]), Function.update_self]
  have hlab_eq : chainLabels c' im = b := by
    refine flatEdgeLabel_eq_of_isLeast _ ⟨?_, fun x hx ↦ ?_⟩
    · rw [hpt_cast, hpt_succ]; exact ⟨hbH', hbG⟩
    · rw [hpt_cast, hpt_succ] at hx
      by_cases hxH : x ∈ (H : Set α)
      · exact hdesc.le.trans (flatEdgeLabel_le_of_mem_sdiff (c.covBy im).lt ⟨hxH, hx.2⟩)
      · exact flatEdgeLabel_le_of_mem_sdiff (c.covBy im1).lt ⟨hH'K hx.1, hxH⟩
  refine ⟨c', ⟨im, fun j hj ↦ ?_, hlab_eq.symm ▸ hdesc⟩, fun r hr ↦ Function.update_of_ne hr H' c⟩
  have hj_lt : j.1 < m := Fin.lt_def.mp hj
  have hj1 : j.castSucc ≠ idx := Fin.ne_of_val_ne (by change j.1 ≠ m + 1; omega)
  have hj2 : j.succ ≠ idx := Fin.ne_of_val_ne (by change j.1 + 1 ≠ m + 1; omega)
  have hpt1 : c' j.castSucc = c j.castSucc := by
    change f' j.castSucc = c j.castSucc; dsimp only [f']; exact Function.update_of_ne hj1 H' c
  have hpt2 : c' j.succ = c j.succ := by
    change f' j.succ = c j.succ; dsimp only [f']; exact Function.update_of_ne hj2 H' c
  exact flatEdgeLabel_eq_of_sdiff_eq (c'.covBy j).lt (c.covBy j).lt (by rw [hpt1, hpt2])

private lemma exists_chain_exchange_of_chainLexLt {c₁ c₂ : MaxFlatChain M}
    (hlt : chainLexLt c₁ c₂) :
    ∃ (c₃ : MaxFlatChain M) (i : Fin (M.rank + 1)),
      0 < i.1 ∧ i.1 < M.rank ∧ chainLexLt c₃ c₂ ∧
        (∀ k : Fin (M.rank + 1), k ≠ i → c₃ k = c₂ k) ∧ c₂ i ∉ Set.range c₁ := by
  classical
  obtain ⟨t, hpre, ht_lt⟩ := hlt
  have hct_eq : c₁ t.castSucc = c₂ t.castSucc :=
    chain_eq_of_labels_prefix_eq (Nat.le_of_lt t.isLt) fun j hj ↦ hpre j hj
  let S : Finset ℕ := (Finset.Ioc t.1 M.rank).filter fun u ↦
    ∃ hu : u < M.rank + 1, c₂ ⟨u, hu⟩ ∈ Set.range c₁
  have hS_ne : S.Nonempty := ⟨M.rank, Finset.mem_filter.mpr
    ⟨Finset.mem_Ioc.mpr ⟨t.isLt, le_rfl⟩, Nat.lt_succ_self M.rank, Fin.last M.rank, by
      change c₁ (Fin.last M.rank) = c₂ (Fin.last M.rank); rw [c₁.apply_last, c₂.apply_last]⟩⟩
  let u := S.min' hS_ne
  have hu_mem := Finset.mem_filter.mp (Finset.min'_mem S hS_ne)
  have hu_gt : t.1 < u := (Finset.mem_Ioc.mp hu_mem.1).1
  have hu_le : u ≤ M.rank := (Finset.mem_Ioc.mp hu_mem.1).2
  obtain ⟨hu_lt, m₀, hm₀_eq⟩ := hu_mem.2
  have hm₀_eq_idx : m₀ = ⟨u, hu_lt⟩ := MaxFlatChain.rk_eq_implies_idx_eq hm₀_eq
  subst hm₀_eq_idx
  have hu_ge : t.1 + 2 ≤ u := by
    by_contra hlt_u
    have hsucc : c₁ t.succ = c₂ t.succ := by
      have h1 : (⟨u, hu_lt⟩ : Fin (M.rank + 1)) = t.succ := Fin.ext (by dsimp; omega)
      rw [← h1, hm₀_eq]
    exact ht_lt.ne (flatEdgeLabel_eq_of_sdiff_eq (c₁.covBy t).lt (c₂.covBy t).lt
      (by rw [hct_eq, hsucc]))
  have hc1_lt : c₁ t.succ < c₂ ⟨u, hu_lt⟩ := by
    rw [← hm₀_eq]; exact c₁.strictMono (Fin.lt_def.mpr (by change t.1 + 1 < u; omega))
  have ha1_mem : chainLabels c₁ t ∈ (c₂ ⟨u, hu_lt⟩ : Set α) \ (c₂ t.castSucc : Set α) := by
    have hmem := flatEdgeLabel_mem_sdiff (c₁.covBy t).lt
    rw [← chainLabels_apply c₁ t] at hmem
    exact ⟨hc1_lt.le hmem.1, hct_eq ▸ hmem.2⟩
  obtain ⟨k, htk, hku, hmem_k⟩ :=
    exists_mem_sdiff_step_of_mem_sdiff c₂ (Nat.le_of_lt hu_gt) hu_le ha1_mem
  have hk_rank : k.1 < M.rank := lt_of_lt_of_le hku hu_le
  have hlab_k_lt : chainLabels c₂ k < chainLabels c₂ t :=
    (flatEdgeLabel_le_of_mem_sdiff (c₂.covBy k).lt hmem_k).trans_lt ht_lt
  have htk_lt : t.1 < k.1 := lt_of_le_of_ne htk fun hEq ↦ by
    rw [Fin.ext hEq.symm] at hlab_k_lt; exact lt_irrefl _ hlab_k_lt
  have hdesc_ex : ∃ m : ℕ, t.1 ≤ m ∧ m + 1 ≤ k.1 ∧
      ∃ hm : m + 1 < M.rank, chainLabels c₂ ⟨m + 1, hm⟩ < chainLabels c₂ ⟨m, by omega⟩ := by
    by_contra hno; push Not at hno
    have hmono : ∀ d, t.1 + d ≤ k.1 →
        ∃ hlt : t.1 + d < M.rank, chainLabels c₂ t ≤ chainLabels c₂ ⟨t.1 + d, hlt⟩ := by
      intro d; induction d with
      | zero => intro _; exact ⟨t.isLt, le_rfl⟩
      | succ d ih =>
        intro hd
        obtain ⟨hlt_d, hle_d⟩ := ih (Nat.le_of_succ_le hd)
        have hlt_r : t.1 + d + 1 < M.rank := lt_of_le_of_lt hd hk_rank
        exact ⟨hlt_r, hle_d.trans (hno (t.1 + d) (Nat.le_add_right _ _) hd hlt_r)⟩
    obtain ⟨hlt_f, hle⟩ := hmono (k.1 - t.1) (Nat.add_sub_of_le (Nat.le_of_lt htk_lt)).le
    rw [show (⟨t.1 + (k.1 - t.1), hlt_f⟩ : Fin M.rank) = k from
      Fin.ext (Nat.add_sub_of_le (Nat.le_of_lt htk_lt))] at hle
    exact (hle.trans_lt hlab_k_lt).false
  obtain ⟨m, htm, hmk, hm, hdesc⟩ := hdesc_ex
  obtain ⟨c₃, hlex, hupd⟩ := chainExchange_of_descent c₂ m hm hdesc
  have hnot_range : c₂ ⟨m + 1, by omega⟩ ∉ Set.range c₁ := fun hmem ↦ by
    have hle_u := S.min'_le (m + 1) (Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega, hmem⟩)
    change u ≤ m + 1 at hle_u; omega
  exact ⟨c₃, ⟨m + 1, by omega⟩, Nat.succ_pos m, hm, hlex, hupd, hnot_range⟩

end ElExchange

/-! ### 4. Shelling of `M.coneBergmanComplex` (for `1 ≤ M.rank`) -/

section ConeBergmanFacets

variable {α : Type*} {M : Matroid α}

/-- Image of a maximal flat chain `c` as a top-dimensional face of `M.coneBergmanComplex`. -/
@[expose] noncomputable def chainToConeFacet (c : MaxFlatChain M) :
    Finset {F : M.Flat // F < ⊤} := by
  classical
  exact Finset.univ.image fun i : Fin M.rank ↦ ⟨c i.castSucc, c.apply_lt_top i.isLt⟩

/-- Cardinality of `chainToConeFacet c` equals `M.rank`. -/
@[simp] theorem card_chainToConeFacet (c : MaxFlatChain M) :
    (chainToConeFacet c).card = M.rank := by
  classical
  rw [chainToConeFacet, Finset.card_image_of_injective _ fun i j h ↦
    Fin.castSucc_injective M.rank (c.strictMono.injective (congrArg Subtype.val h)),
    Finset.card_fin]

private lemma mem_chainToConeFacet_iff {c : MaxFlatChain M} {F : {F : M.Flat // F < ⊤}} :
    F ∈ chainToConeFacet c ↔ ∃ i : Fin M.rank, c i.castSucc = F.1 := by
  classical
  rw [chainToConeFacet]; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, congrArg Subtype.val hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩

end ConeBergmanFacets

section ConeBergmanShelling

variable {α : Type*} [LinearOrder α] {M : Matroid α} [M.Finite]

/-- Lexicographic facet enumeration for `M.coneBergmanComplex`. -/
@[expose] noncomputable def coneBergmanShellingOrder (M : Matroid α) [M.Finite] :
    Fin (coneBergmanShellingCard M) → Finset {F : M.Flat // F < ⊤} :=
  fun j ↦ chainToConeFacet (bergmanShellingChain M j)

/-- Definitional formula for `Matroid.coneBergmanShellingOrder`. -/
theorem coneBergmanShellingOrder_def (M : Matroid α) [M.Finite] :
    coneBergmanShellingOrder M = fun j ↦ chainToConeFacet (bergmanShellingChain M j) := rfl

/-- The facets `coneBergmanShellingOrder M` generate `M.coneBergmanComplex`. -/
theorem ofFacets_coneBergmanShellingOrder (M : Matroid α) [M.Finite] :
    PreAbstractSimplicialComplex.ofFacets M.coneBergmanShellingOrder =
      M.coneBergmanComplex.toPreAbstractSimplicialComplex := by
  classical
  refine SetLike.ext fun σ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_ofFacets_iff,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_coneBergmanComplex_iff]
  constructor
  · rintro ⟨hσne, j, hσj⟩
    refine ⟨hσne, fun x hx y hy _ ↦ ?_⟩
    obtain ⟨ix, hix⟩ := mem_chainToConeFacet_iff.mp (hσj hx)
    obtain ⟨iy, hiy⟩ := mem_chainToConeFacet_iff.mp (hσj hy)
    rcases le_total ix iy with h | h
    · exact Or.inl (Subtype.mk_le_mk.mpr (hix ▸ hiy ▸
        (bergmanShellingChain M j).strictMono.monotone (Fin.castSucc_le_castSucc_iff.mpr h)))
    · exact Or.inr (Subtype.mk_le_mk.mpr (hix ▸ hiy ▸
        (bergmanShellingChain M j).strictMono.monotone (Fin.castSucc_le_castSucc_iff.mpr h)))
  · rintro ⟨hσne, hσch⟩
    obtain ⟨c, hc⟩ := MaxFlatChain.exists_of_isChain (M := M) (τ₀ := σ.image Subtype.val)
      (by rw [Finset.coe_image]; exact (Subtype.mono_coe _).isChain_image hσch)
    refine ⟨hσne, (bergmanShellingChain M).symm c, fun F hF ↦ ?_⟩
    rw [coneBergmanShellingOrder_def]; dsimp only
    rw [(bergmanShellingChain M).apply_symm_apply, mem_chainToConeFacet_iff]
    obtain ⟨i, hi⟩ := hc F.1 (Finset.mem_image_of_mem Subtype.val hF)
    have hilt : i < Fin.last M.rank :=
      c.strictMono.lt_iff_lt.mp (by rw [hi, c.apply_last]; exact F.2)
    exact ⟨⟨i.1, Fin.lt_def.mp hilt⟩, hi⟩

/-- For `1 ≤ M.rank`, `M.coneBergmanShellingOrder` is a shelling order of dimension
`M.rank - 1`. -/
theorem isShellingOrder_coneBergmanShellingOrder (M : Matroid α) [M.Finite]
    (hr : 1 ≤ M.rank) :
    PreAbstractSimplicialComplex.IsShellingOrder (M.rank - 1) M.coneBergmanShellingOrder := by
  classical
  refine PreAbstractSimplicialComplex.isShellingOrder_iff_finset.mpr
    ⟨fun j ↦ by rw [coneBergmanShellingOrder_def, card_chainToConeFacet]; omega, fun i j hij ↦ ?_⟩
  let c₁ := bergmanShellingChain M i
  let c₂ := bergmanShellingChain M j
  obtain ⟨c₃, idx, _, hidx_lt, hlex₃₂, hupd, hnot⟩ :=
    exists_chain_exchange_of_chainLexLt (bergmanShellingChain_lt_iff.mpr hij)
  let k := (bergmanShellingChain M).symm c₃
  have hkj : k < j := by
    rw [← bergmanShellingChain_lt_iff, (bergmanShellingChain M).apply_symm_apply]; exact hlex₃₂
  let x : {F : M.Flat // F < ⊤} := ⟨c₂ idx, c₂.apply_lt_top hidx_lt⟩
  have hxk : x ∉ chainToConeFacet c₃ := fun hm ↦ by
    obtain ⟨r, hr⟩ := mem_chainToConeFacet_iff.mp hm
    have hr_idx : r.castSucc = idx := MaxFlatChain.rk_eq_implies_idx_eq hr
    have heq_c : c₃ = c₂ := by
      apply DFunLike.coe_injective; funext s
      by_cases hs : s = idx
      · have hx_eq : x.1 = c₂ r.castSucc := congrArg c₂ hr_idx.symm
        rw [hs, ← hr_idx]; exact hr.trans hx_eq
      · exact hupd s hs
    rw [heq_c] at hlex₃₂
    exact chainLexLt_irrefl c₂ hlex₃₂
  have hker : M.coneBergmanShellingOrder k ∩ M.coneBergmanShellingOrder j =
      (M.coneBergmanShellingOrder j).erase x := by
    simp only [coneBergmanShellingOrder_def, k, (bergmanShellingChain M).apply_symm_apply]
    ext y; simp only [Finset.mem_inter, Finset.mem_erase, mem_chainToConeFacet_iff]
    refine ⟨fun ⟨hy₃, hy₂⟩ ↦ ⟨fun hyx ↦ hxk (hyx ▸ mem_chainToConeFacet_iff.mpr hy₃), hy₂⟩,
      fun ⟨hyx, r, hr⟩ ↦ ⟨⟨r, ?_⟩, ⟨r, hr⟩⟩⟩
    rw [hupd r.castSucc (fun hEq ↦ hyx (Subtype.ext (by rw [← hr, hEq]))), hr]
  refine ⟨k, x, hkj, mem_chainToConeFacet_iff.mpr ⟨⟨idx.1, hidx_lt⟩, rfl⟩, fun y hy ↦ ?_, hker⟩
  obtain ⟨hy₁, hy₂⟩ := Finset.mem_inter.mp hy
  rw [hker]
  refine Finset.mem_erase.mpr ⟨fun hyx ↦ hnot ?_, hy₂⟩
  obtain ⟨r, hr⟩ :=
    mem_chainToConeFacet_iff.mp (by simpa [coneBergmanShellingOrder_def] using hy₁)
  exact ⟨r.castSucc, hr.trans (congrArg Subtype.val hyx)⟩

/-- In `M.coneBergmanShellingOrder`, the cone apex `⊥` never lies in any restriction set. -/
theorem bot_notMem_restrictionSet_coneBergmanShellingOrder (M : Matroid α) [M.Finite]
    (hr : 1 ≤ M.rank) (j : Fin (coneBergmanShellingCard M)) :
    (⟨⊥, Flat.bot_lt_top_of_one_le_rank hr⟩ : {F : M.Flat // F < ⊤}) ∉
      PreAbstractSimplicialComplex.restrictionSet M.coneBergmanShellingOrder j := by
  classical
  let botV : {F : M.Flat // F < ⊤} := ⟨⊥, Flat.bot_lt_top_of_one_le_rank hr⟩
  intro hmem
  obtain ⟨_, i, hij, hsub⟩ :=
    PreAbstractSimplicialComplex.mem_restrictionSet_iff_erase_subset.mp hmem
  let c₁ := bergmanShellingChain M i
  let c₂ := bergmanShellingChain M j
  have heq_c : c₁ = c₂ := by
    apply DFunLike.coe_injective; funext ⟨s, hs⟩
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · exact (c₁.apply_zero).trans (c₂.apply_zero).symm
    · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hs) with rfl | hs_lt
      · exact (c₁.apply_last).trans (c₂.apply_last).symm
      · let y : {F : M.Flat // F < ⊤} := ⟨c₂ ⟨s, hs⟩, c₂.apply_lt_top hs_lt⟩
        have hy_er : y ∈ (M.coneBergmanShellingOrder j).erase botV := by
          refine Finset.mem_erase.mpr ⟨fun hyb ↦ ?_, ?_⟩
          · have hrk := congrArg (fun F : M.Flat ↦ M.rk (F : Set α)) (congrArg Subtype.val hyb)
            simp only [y, botV, MaxFlatChain.rk_apply, Flat.rk_bot] at hrk; omega
          · rw [coneBergmanShellingOrder_def]
            exact mem_chainToConeFacet_iff.mpr ⟨⟨s, hs_lt⟩, rfl⟩
        have hy_mem := hsub hy_er
        rw [coneBergmanShellingOrder_def] at hy_mem
        obtain ⟨r, hr⟩ := mem_chainToConeFacet_iff.mp hy_mem
        have hrs : r.castSucc = ⟨s, hs⟩ := MaxFlatChain.rk_eq_implies_idx_eq hr
        exact (congrArg c₁ hrs).symm.trans hr
  exact hij.ne ((bergmanShellingChain M).injective heq_c)

/-- Every facet of `M.coneBergmanShellingOrder` is non-spanning (hence `0` homology facets). -/
theorem restrictionSet_coneBergmanShellingOrder_ne (M : Matroid α) [M.Finite]
    (hr : 1 ≤ M.rank) (j : Fin (coneBergmanShellingCard M)) :
    PreAbstractSimplicialComplex.restrictionSet M.coneBergmanShellingOrder j ≠
      M.coneBergmanShellingOrder j := fun hEq ↦
  bot_notMem_restrictionSet_coneBergmanShellingOrder M hr j <| hEq ▸ by
    rw [coneBergmanShellingOrder_def]
    exact mem_chainToConeFacet_iff.mpr ⟨⟨0, hr⟩, (bergmanShellingChain M j).apply_zero⟩

/-- Empty family of homology facets for `M.coneBergmanComplex` (for `1 ≤ M.rank`). -/
theorem isHomologyFacets_coneBergmanComplex_empty (M : Matroid α) [M.Finite] (hr : 1 ≤ M.rank) :
    M.coneBergmanComplex.IsHomologyFacets ∅ := by
  classical
  have hB : {σ : Finset {F : M.Flat // F < ⊤} |
      ∃ j : Fin (coneBergmanShellingCard M),
        PreAbstractSimplicialComplex.restrictionSet M.coneBergmanShellingOrder j =
          M.coneBergmanShellingOrder j ∧ M.coneBergmanShellingOrder j = σ} = ∅ := by
    ext σ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨j, hj, _⟩; exact restrictionSet_coneBergmanShellingOrder_ne M hr j hj
  rw [← AbstractSimplicialComplex.toPreAbstractSimplicialComplex_isHomologyFacets,
    ← ofFacets_coneBergmanShellingOrder M, ← hB]
  exact (isShellingOrder_coneBergmanShellingOrder M hr).isHomologyFacets_ofFacets
    (bergmanShellingCard_pos M)

/-- For any finite matroid `M` with `1 ≤ M.rank`, `M.coneBergmanComplex` is combinatorially
collapsible. -/
theorem collapsible_coneBergmanComplex {α : Type*} (M : Matroid α) [M.Finite] (hr : 1 ≤ M.rank) :
    PreAbstractSimplicialComplex.Collapsible
      M.coneBergmanComplex.toPreAbstractSimplicialComplex := by
  classical
  let _ : LinearOrder α := linearOrderOfSTO WellOrderingRel
  rw [← ofFacets_coneBergmanShellingOrder M]
  exact (isShellingOrder_coneBergmanShellingOrder M hr).collapsible_ofFacets
    (bergmanShellingCard_pos M) (restrictionSet_coneBergmanShellingOrder_ne M hr)

/-- For any finite matroid `M` with `1 ≤ M.rank`, the realization of `M.coneBergmanComplex` is
contractible. -/
theorem contractibleSpace_coneBergmanComplex {α : Type*} (M : Matroid α) [M.Finite]
    (hr : 1 ≤ M.rank) :
    ContractibleSpace (AbstractSimplicialComplex.Realization M.coneBergmanComplex) :=
  (collapsible_coneBergmanComplex M hr).contractibleSpace_realization

end ConeBergmanShelling

/-! ### 5. Shelling of `M.bergmanComplex` and Descent Homology Facets (for `2 ≤ M.rank`) -/

section BergmanFacets

variable {α : Type*} {M : Matroid α}

/-- Image of a maximal flat chain `c` as a top-dimensional face of `M.bergmanComplex`. -/
@[expose] noncomputable def chainToBergmanFacet (c : MaxFlatChain M) :
    Finset (Set.Ioo (⊥ : M.Flat) ⊤) := by
  classical
  exact Finset.univ.image fun i : Fin (M.rank - 1) ↦
    ⟨c ⟨i.1 + 1, by omega⟩, c.bot_lt_apply (Nat.succ_pos i.1), c.apply_lt_top (by dsimp; omega)⟩

/-- Cardinality of `chainToBergmanFacet c` equals `M.rank - 1`. -/
@[simp] theorem card_chainToBergmanFacet (c : MaxFlatChain M) :
    (chainToBergmanFacet c).card = M.rank - 1 := by
  classical
  rw [chainToBergmanFacet, Finset.card_image_of_injective _ fun i j h ↦ by
    have hk := c.strictMono.injective (congrArg Subtype.val h)
    exact Fin.ext (by have := congrArg Fin.val hk; dsimp only at this; omega),
    Finset.card_fin]

private lemma mem_chainToBergmanFacet_iff {c : MaxFlatChain M}
    {F : Set.Ioo (⊥ : M.Flat) ⊤} :
    F ∈ chainToBergmanFacet c ↔ ∃ i : Fin (M.rank - 1), c ⟨i.1 + 1, by omega⟩ = F.1 := by
  classical
  rw [chainToBergmanFacet]; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, congrArg Subtype.val hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩

end BergmanFacets

section BergmanShelling

variable {α : Type*} [LinearOrder α] {M : Matroid α} [M.Finite]

/-- Lexicographic facet enumeration for `M.bergmanComplex`. -/
@[expose] noncomputable def bergmanShellingOrder (M : Matroid α) [M.Finite] :
    Fin (bergmanShellingCard M) → Finset (Set.Ioo (⊥ : M.Flat) ⊤) :=
  fun j ↦ chainToBergmanFacet (bergmanShellingChain M j)

/-- Definitional formula for `Matroid.bergmanShellingOrder`. -/
theorem bergmanShellingOrder_def (M : Matroid α) [M.Finite] :
    bergmanShellingOrder M = fun j ↦ chainToBergmanFacet (bergmanShellingChain M j) := rfl

/-- The facets `bergmanShellingOrder M` generate `M.bergmanComplex`. -/
theorem ofFacets_bergmanShellingOrder (M : Matroid α) [M.Finite] :
    PreAbstractSimplicialComplex.ofFacets M.bergmanShellingOrder =
      M.bergmanComplex.toPreAbstractSimplicialComplex := by
  classical
  refine SetLike.ext fun σ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_ofFacets_iff,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_bergmanComplex_iff]
  constructor
  · rintro ⟨hσne, j, hσj⟩
    refine ⟨hσne, fun x hx y hy _ ↦ ?_⟩
    obtain ⟨ix, hix⟩ := mem_chainToBergmanFacet_iff.mp (hσj hx)
    obtain ⟨iy, hiy⟩ := mem_chainToBergmanFacet_iff.mp (hσj hy)
    rcases le_total ix iy with h | h
    · exact Or.inl (Subtype.mk_le_mk.mpr (hix ▸ hiy ▸
        (bergmanShellingChain M j).strictMono.monotone (Fin.le_def.mpr (by dsimp; omega))))
    · exact Or.inr (Subtype.mk_le_mk.mpr (hix ▸ hiy ▸
        (bergmanShellingChain M j).strictMono.monotone (Fin.le_def.mpr (by dsimp; omega))))
  · rintro ⟨hσne, hσch⟩
    obtain ⟨c, hc⟩ := MaxFlatChain.exists_of_isChain (M := M) (τ₀ := σ.image Subtype.val)
      (by rw [Finset.coe_image]; exact (Subtype.mono_coe _).isChain_image hσch)
    refine ⟨hσne, (bergmanShellingChain M).symm c, fun F hF ↦ ?_⟩
    rw [bergmanShellingOrder_def]; dsimp only
    rw [(bergmanShellingChain M).apply_symm_apply, mem_chainToBergmanFacet_iff]
    obtain ⟨i, hi⟩ := hc F.1 (Finset.mem_image_of_mem Subtype.val hF)
    have h0_lt : (0 : Fin (M.rank + 1)) < i :=
      (c.strictMono.lt_iff_lt (a := 0) (b := i)).mp (by rw [c.apply_zero, hi]; exact F.2.1)
    have hgt : 0 < i.1 := Fin.lt_def.mp h0_lt
    have hi_lt : i < Fin.last M.rank :=
      (c.strictMono.lt_iff_lt (a := i) (b := Fin.last M.rank)).mp
        (by rw [hi, c.apply_last]; exact F.2.2)
    have hlt : i.1 < M.rank := Fin.lt_def.mp hi_lt
    exact ⟨⟨i.1 - 1, by omega⟩, by rw [← hi]; exact congrArg c (Fin.ext (by dsimp; omega))⟩

/-- For `2 ≤ M.rank`, `M.bergmanShellingOrder` is a shelling order of `M.bergmanComplex` of
dimension `M.rank - 2`. -/
theorem isShellingOrder_bergmanShellingOrder (M : Matroid α) [M.Finite] (hr : 2 ≤ M.rank) :
    PreAbstractSimplicialComplex.IsShellingOrder (M.rank - 2) M.bergmanShellingOrder := by
  classical
  refine PreAbstractSimplicialComplex.isShellingOrder_iff_finset.mpr
    ⟨fun j ↦ by rw [bergmanShellingOrder_def, card_chainToBergmanFacet]; omega, fun i j hij ↦ ?_⟩
  let c₁ := bergmanShellingChain M i
  let c₂ := bergmanShellingChain M j
  obtain ⟨c₃, idx, hidx_pos, hidx_lt, hlex₃₂, hupd, hnot⟩ :=
    exists_chain_exchange_of_chainLexLt (bergmanShellingChain_lt_iff.mpr hij)
  let k := (bergmanShellingChain M).symm c₃
  have hkj : k < j := by
    rw [← bergmanShellingChain_lt_iff, (bergmanShellingChain M).apply_symm_apply]; exact hlex₃₂
  let idx' : Fin (M.rank - 1) := ⟨idx.1 - 1, by omega⟩
  have hidx_eq : (⟨idx'.1 + 1, by omega⟩ : Fin (M.rank + 1)) = idx :=
    Fin.ext (by simp [idx']; omega)
  let x : Set.Ioo (⊥ : M.Flat) ⊤ := ⟨c₂ idx, c₂.bot_lt_apply hidx_pos, c₂.apply_lt_top hidx_lt⟩
  have hxk : x ∉ chainToBergmanFacet c₃ := fun hm ↦ by
    obtain ⟨r, hr⟩ := mem_chainToBergmanFacet_iff.mp hm
    have hr_idx : (⟨r.1 + 1, by omega⟩ : Fin (M.rank + 1)) = idx :=
      MaxFlatChain.rk_eq_implies_idx_eq hr
    have heq_c : c₃ = c₂ := by
      apply DFunLike.coe_injective; funext s
      by_cases hs : s = idx
      · have hx_eq : x.1 = c₂ ⟨r.1 + 1, by omega⟩ := congrArg c₂ hr_idx.symm
        rw [hs, ← hr_idx]; exact hr.trans hx_eq
      · exact hupd s hs
    rw [heq_c] at hlex₃₂
    exact chainLexLt_irrefl c₂ hlex₃₂
  have hker : M.bergmanShellingOrder k ∩ M.bergmanShellingOrder j =
      (M.bergmanShellingOrder j).erase x := by
    simp only [bergmanShellingOrder_def, k, (bergmanShellingChain M).apply_symm_apply]
    ext y; simp only [Finset.mem_inter, Finset.mem_erase, mem_chainToBergmanFacet_iff]
    refine ⟨fun ⟨hy₃, hy₂⟩ ↦ ⟨fun hyx ↦ hxk (hyx ▸ mem_chainToBergmanFacet_iff.mpr hy₃), hy₂⟩,
      fun ⟨hyx, r, hr⟩ ↦ ⟨⟨r, ?_⟩, ⟨r, hr⟩⟩⟩
    rw [hupd ⟨r.1 + 1, by omega⟩ (fun hEq ↦ hyx (Subtype.ext (by rw [← hr, hEq]))), hr]
  refine ⟨k, x, hkj, mem_chainToBergmanFacet_iff.mpr ⟨idx', hidx_eq.symm ▸ rfl⟩, fun y hy ↦ ?_,
    hker⟩
  obtain ⟨hy₁, hy₂⟩ := Finset.mem_inter.mp hy
  rw [hker]
  refine Finset.mem_erase.mpr ⟨fun hyx ↦ hnot ?_, hy₂⟩
  obtain ⟨r, hr⟩ :=
    mem_chainToBergmanFacet_iff.mp (by simpa [bergmanShellingOrder_def] using hy₁)
  exact ⟨⟨r.1 + 1, by omega⟩, hr.trans (congrArg Subtype.val hyx)⟩

/-- For `2 ≤ M.rank`, `M.bergmanComplex` is shellable of dimension `M.rank - 2`. -/
theorem isShellable_bergmanComplex (M : Matroid α) [M.Finite] (hr : 2 ≤ M.rank) :
    M.bergmanComplex.IsShellable (M.rank - 2) :=
  AbstractSimplicialComplex.isShellable_iff.mpr
    ⟨bergmanShellingCard M, M.bergmanShellingOrder, isShellingOrder_bergmanShellingOrder M hr,
      (ofFacets_bergmanShellingOrder M).symm⟩

/-- Descent characterization of restriction sets in `M.bergmanShellingOrder`: the `i`-th proper flat
of `c = bergmanShellingChain M j` lies in the restriction set iff `chainLabels c` descends at
`i`. -/
theorem mem_restrictionSet_bergmanShellingOrder_iff (M : Matroid α) [M.Finite] (hr : 2 ≤ M.rank)
    (j : Fin (bergmanShellingCard M)) (i : Fin (M.rank - 1)) :
    (⟨(bergmanShellingChain M j) ⟨i.1 + 1, by omega⟩,
      (bergmanShellingChain M j).bot_lt_apply (Nat.succ_pos i.1),
      (bergmanShellingChain M j).apply_lt_top (by have := i.isLt; dsimp; omega)⟩ :
        Set.Ioo (⊥ : M.Flat) ⊤) ∈
      PreAbstractSimplicialComplex.restrictionSet M.bergmanShellingOrder j ↔
      chainLabels (bergmanShellingChain M j) ⟨i.1 + 1, by omega⟩ <
        chainLabels (bergmanShellingChain M j) ⟨i.1, by omega⟩ := by
  classical
  let c := bergmanShellingChain M j
  let idx : Fin (M.rank + 1) := ⟨i.1 + 1, by omega⟩
  let v : Set.Ioo (⊥ : M.Flat) ⊤ := ⟨c idx, c.bot_lt_apply (Nat.succ_pos i.1),
    c.apply_lt_top (by have := i.isLt; dsimp [idx]; omega)⟩
  change v ∈ PreAbstractSimplicialComplex.restrictionSet M.bergmanShellingOrder j ↔ _
  rw [PreAbstractSimplicialComplex.mem_restrictionSet_iff_erase_subset, and_iff_right
    (by rw [bergmanShellingOrder_def]; exact mem_chainToBergmanFacet_iff.mpr ⟨i, rfl⟩)]
  constructor
  · rintro ⟨j', hj', hsub⟩
    let c' := bergmanShellingChain M j'
    have hagree : ∀ s : Fin (M.rank + 1), s ≠ idx → c' s = c s := by
      rintro ⟨s, hs⟩ hs_ne
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · exact (c'.apply_zero).trans (c.apply_zero).symm
      · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hs) with rfl | hs_lt
        · exact (c'.apply_last).trans (c.apply_last).symm
        · let r : Fin (M.rank - 1) := ⟨s - 1, by omega⟩
          let w : Set.Ioo (⊥ : M.Flat) ⊤ :=
            ⟨c ⟨s, hs⟩, c.bot_lt_apply hs_pos, c.apply_lt_top hs_lt⟩
          have hw_er : w ∈ (M.bergmanShellingOrder j).erase v := by
            refine Finset.mem_erase.mpr ⟨fun hwv ↦ hs_ne (Fin.ext ?_), ?_⟩
            · have hrk := congrArg (fun F : M.Flat ↦ M.rk (F : Set α)) (congrArg Subtype.val hwv)
              simpa [w, v, idx] using hrk
            · rw [bergmanShellingOrder_def]
              exact mem_chainToBergmanFacet_iff.mpr
                ⟨r, by convert rfl using 2; exact Fin.ext (by simp [r]; omega)⟩
          have hw' := hsub hw_er
          rw [bergmanShellingOrder_def] at hw'
          obtain ⟨q, hq⟩ := mem_chainToBergmanFacet_iff.mp hw'
          have hqc : (⟨q.1 + 1, by omega⟩ : Fin (M.rank + 1)) = ⟨s, hs⟩ :=
            MaxFlatChain.rk_eq_implies_idx_eq (hq.symm : w.1 = c' ⟨q.1 + 1, by omega⟩).symm
          exact (congrArg c' hqc).symm.trans hq
    obtain ⟨t, hpre, ht_lt⟩ := bergmanShellingChain_lt_iff.mpr hj'
    have ht_eq : t = ⟨i.1, by omega⟩ := by
      apply Fin.ext
      rcases lt_trichotomy t.1 i.1 with hlt_t | hEq_t | hgt_t
      · have h1 := hagree ⟨t.1, by omega⟩ (Fin.ne_of_val_ne (by simp [idx]; omega))
        have h2 := hagree ⟨t.1 + 1, by omega⟩ (Fin.ne_of_val_ne (by simp [idx]; omega))
        have hsd : ((c' t.succ : M.Flat) : Set α) \ ((c' t.castSucc : M.Flat) : Set α) =
            ((c t.succ : M.Flat) : Set α) \ ((c t.castSucc : M.Flat) : Set α) := by
          rw [show c' t.castSucc = c t.castSucc from h1, show c' t.succ = c t.succ from h2]
        exact absurd (flatEdgeLabel_eq_of_sdiff_eq (c'.covBy t).lt (c.covBy t).lt hsd) ht_lt.ne
      · exact hEq_t
      · have hlab : chainLabels c' ⟨i.1, by omega⟩ = chainLabels c ⟨i.1, by omega⟩ :=
          hpre ⟨i.1, by omega⟩ (Fin.lt_def.mpr hgt_t)
        have hG := hagree ⟨i.1, by omega⟩ (Fin.ne_of_val_ne (by simp [idx]))
        have hH : c' idx = c idx := by
          have h1 := ofClosure_insert_flatEdgeLabel_eq_of_covBy (c'.covBy ⟨i.1, by omega⟩)
          have h2 := ofClosure_insert_flatEdgeLabel_eq_of_covBy (c.covBy ⟨i.1, by omega⟩)
          change Flat.ofClosure M
            (insert (chainLabels c' ⟨i.1, by omega⟩) (c' ⟨i.1, by omega⟩ : Set α)) = c' idx at h1
          rw [hlab, hG] at h1; exact h1.symm.trans h2
        have hcc : c' = c := by
          apply DFunLike.coe_injective; funext s
          by_cases hs : s = idx
          · exact hs ▸ hH
          · exact hagree s hs
        exact absurd hcc (fun h ↦ hj'.ne ((bergmanShellingChain M).injective h))
    subst ht_eq
    have ha'_mem : chainLabels c' ⟨i.1, by omega⟩ ∈
        (c ⟨i.1 + 2, by omega⟩ : Set α) \ (c ⟨i.1, by omega⟩ : Set α) := by
      have hm := flatEdgeLabel_mem_sdiff (c'.covBy ⟨i.1, by omega⟩).lt
      rw [← chainLabels_apply c' ⟨i.1, by omega⟩] at hm
      have hG := hagree ⟨i.1, by omega⟩ (Fin.ne_of_val_ne (by simp [idx]))
      have hK := hagree ⟨i.1 + 2, by omega⟩ (Fin.ne_of_val_ne (by simp [idx]))
      have hlt_K : c' ⟨i.1 + 1, by omega⟩ < c ⟨i.1 + 2, by omega⟩ := by
        rw [← hK]; exact (c'.covBy ⟨i.1 + 1, by omega⟩).lt
      exact ⟨hlt_K.le hm.1, (congrArg SetLike.coe hG).symm ▸ hm.2⟩
    have ha'_notH : chainLabels c' ⟨i.1, by omega⟩ ∉ (c idx : Set α) := fun hH ↦
      ht_lt.not_ge (flatEdgeLabel_le_of_mem_sdiff (c.covBy ⟨i.1, by omega⟩).lt ⟨hH, ha'_mem.2⟩)
    exact (flatEdgeLabel_le_of_mem_sdiff (c.covBy ⟨i.1 + 1, by omega⟩).lt
      ⟨ha'_mem.1, ha'_notH⟩).trans_lt ht_lt
  · intro hdesc
    obtain ⟨c', hlex, hupd⟩ := chainExchange_of_descent c i.1 (by omega) hdesc
    refine ⟨(bergmanShellingChain M).symm c',
      by rw [← bergmanShellingChain_lt_iff, (bergmanShellingChain M).apply_symm_apply]; exact hlex,
      fun w hw ↦ ?_⟩
    obtain ⟨hwv, hwj⟩ := Finset.mem_erase.mp hw
    rw [bergmanShellingOrder_def] at hwj ⊢; dsimp only at hwj ⊢
    rw [(bergmanShellingChain M).apply_symm_apply]
    obtain ⟨r, hr⟩ := mem_chainToBergmanFacet_iff.mp hwj
    have hr_ne : (⟨r.1 + 1, by omega⟩ : Fin (M.rank + 1)) ≠ idx :=
      fun hEq ↦ hwv (Subtype.ext (by rw [← hr, hEq]))
    exact mem_chainToBergmanFacet_iff.mpr ⟨r, (hupd ⟨r.1 + 1, by omega⟩ hr_ne).trans hr⟩

private lemma fin_strictAnti_of_step {n : ℕ} {f : Fin n → α}
    (h : ∀ i : Fin (n - 1), f ⟨i.1 + 1, by omega⟩ < f ⟨i.1, by omega⟩) : StrictAnti f := by
  have hstep : ∀ (d a : ℕ) (ha : a + d < n), d = 0 ∨ f ⟨a + d, ha⟩ < f ⟨a, by omega⟩ := by
    intro d; induction d with
    | zero => intro _ _; exact Or.inl rfl
    | succ d ih =>
      intro a ha; right
      have h1 := h ⟨a + d, by omega⟩
      rcases ih a (by omega) with rfl | h2
      · exact h1
      · exact h1.trans h2
  intro a b hab
  have hab' : a.1 < b.1 := Fin.lt_def.mp hab
  rcases hstep (b.1 - a.1) a.1 (by omega) with h0 | hlt
  · exfalso; omega
  · convert hlt using 2; exact Fin.ext (by dsimp; omega)

/-- A facet of `M.bergmanShellingOrder` is spanning (`restrictionSet = facet`) iff its
corresponding chain has strictly antitone edge labels. -/
theorem restrictionSet_bergmanShellingOrder_eq_self_iff (M : Matroid α) [M.Finite]
    (hr : 2 ≤ M.rank) (j : Fin (bergmanShellingCard M)) :
    PreAbstractSimplicialComplex.restrictionSet M.bergmanShellingOrder j =
      M.bergmanShellingOrder j ↔ StrictAnti (chainLabels (bergmanShellingChain M j)) := by
  classical
  let c := bergmanShellingChain M j
  have hiff : PreAbstractSimplicialComplex.restrictionSet M.bergmanShellingOrder j =
      M.bergmanShellingOrder j ↔ ∀ i : Fin (M.rank - 1),
        chainLabels c ⟨i.1 + 1, by omega⟩ < chainLabels c ⟨i.1, by omega⟩ := by
    constructor
    · intro hEq i
      rw [← mem_restrictionSet_bergmanShellingOrder_iff M hr j i, hEq, bergmanShellingOrder_def]
      exact mem_chainToBergmanFacet_iff.mpr ⟨i, rfl⟩
    · intro hall
      refine Finset.Subset.antisymm (PreAbstractSimplicialComplex.restrictionSet_subset _ _)
        fun v hv ↦ ?_
      rw [bergmanShellingOrder_def] at hv
      obtain ⟨i, hi⟩ := mem_chainToBergmanFacet_iff.mp hv
      have hmem := (mem_restrictionSet_bergmanShellingOrder_iff M hr j i).mpr (hall i)
      convert hmem using 1; exact Subtype.ext hi.symm
  rw [hiff]
  exact ⟨fin_strictAnti_of_step, fun hanti i ↦ hanti (Fin.lt_def.mpr (by dsimp; omega))⟩

end BergmanShelling

/-! ### 6. External-Activity-0 Bijection, `T_{M/⊥}(1, 0)`, and Sphere-Bouquet Homotopy Type -/

section ExternalActivityAndHomotopy

private lemma chain_mem_indep_and_closure {α : Type*} {M : Matroid α} [M.Loopless]
    (c : MaxFlatChain M) (u : Fin M.rank → α)
    (hu : ∀ i : Fin M.rank, u i ∈ (c i.succ : Set α) \ (c i.castSucc : Set α)) :
    M.IsBase (Set.range u) ∧ Function.Injective u := by
  have hbot_empty : ((⊥ : M.Flat) : Set α) = ∅ := by
    rw [Flat.coe_bot, M.loopless_iff.mp ‹M.Loopless›]
  have hprefix : ∀ (k : ℕ) (hk : k ≤ M.rank),
      M.Indep {x : α | ∃ i : Fin M.rank, i.1 < k ∧ u i = x} ∧
        M.closure {x : α | ∃ i : Fin M.rank, i.1 < k ∧ u i = x} =
          (c ⟨k, Nat.lt_succ_of_le hk⟩ : Set α) := by
    intro k; induction k with
    | zero =>
      intro _
      have hemp : {x : α | ∃ i : Fin M.rank, i.1 < 0 ∧ u i = x} = ∅ := by ext; simp
      exact ⟨by rw [hemp]; exact M.empty_indep,
        by rw [hemp, ← hbot_empty, (⊥ : M.Flat).closure_coe, ← c.apply_zero]; rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨hind, hcl⟩ := ih (Nat.le_of_lt hm)
      let jm : Fin M.rank := ⟨m, hm⟩
      have hnext : {x : α | ∃ i : Fin M.rank, i.1 < m + 1 ∧ u i = x} =
          insert (u jm) {x : α | ∃ i : Fin M.rank, i.1 < m ∧ u i = x} := by
        ext x; simp only [Set.mem_ofPred_eq, mem_insert_iff]
        exact ⟨fun ⟨i, hi, hix⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim
          (fun h ↦ Or.inr ⟨i, h, hix⟩) fun h ↦ Or.inl (by rw [← hix, show i = jm from Fin.ext h]),
          fun h ↦ h.elim (fun hx ↦ ⟨jm, Nat.lt_succ_self m, hx.symm⟩)
            fun ⟨i, hi, hix⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, hix⟩⟩
      have huE : u jm ∈ M.E := (c jm.succ).subset_ground (hu jm).1
      have huncl : u jm ∉ M.closure {x : α | ∃ i : Fin M.rank, i.1 < m ∧ u i = x} := by
        rw [hcl]; exact (hu jm).2
      rw [hnext]
      refine ⟨(hind.insert_indep_iff_of_notMem
        (fun hmem ↦ huncl (M.mem_closure_of_mem' hmem huE))).mpr ⟨huE, huncl⟩, ?_⟩
      rw [← closure_insert_closure_eq_closure_insert, hcl]
      exact (Flat.covBy_iff.mp (c.covBy jm)).2 (u jm) (hu jm)
  obtain ⟨hind_full, hcl_full⟩ := hprefix M.rank le_rfl
  have hrange : {x : α | ∃ i : Fin M.rank, i.1 < M.rank ∧ u i = x} = Set.range u := by
    ext x; simp
  rw [hrange] at hind_full hcl_full
  have hspan : M.Spanning (Set.range u) := by
    rw [spanning_iff_closure_eq hind_full.subset_ground, hcl_full]
    change (c (Fin.last M.rank) : Set α) = M.E
    rw [c.apply_last, Flat.coe_top]
  refine ⟨hind_full.isBase_of_spanning hspan, fun i j hij ↦ ?_⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hi_in : u i ∈ M.closure {x : α | ∃ r : Fin M.rank, r.1 < j.1 ∧ u r = x} :=
      M.mem_closure_of_mem' ⟨i, hlt, rfl⟩ ((c i.succ).subset_ground (hu i).1)
    rw [(hprefix j.1 (Nat.le_of_lt j.isLt)).2, hij] at hi_in; exact absurd hi_in (hu j).2
  · rfl
  · have hj_in : u j ∈ M.closure {x : α | ∃ r : Fin M.rank, r.1 < i.1 ∧ u r = x} :=
      M.mem_closure_of_mem' ⟨j, hgt, rfl⟩ ((c j.succ).subset_ground (hu j).1)
    rw [(hprefix i.1 (Nat.le_of_lt i.isLt)).2, ← hij] at hj_in; exact absurd hj_in (hu i).2

variable {α : Type*} [LinearOrder α]

private lemma chain_range_labels_isBase_and_ea_zero {M : Matroid α} [M.Finite] [M.Loopless]
    (c : MaxFlatChain M) :
    M.IsBase (Set.range (chainLabels c)) ∧ M.externalActivity (Set.range (chainLabels c)) = 0 := by
  have hu : ∀ i : Fin M.rank, chainLabels c i ∈ (c i.succ : Set α) \ (c i.castSucc : Set α) :=
    fun i ↦ flatEdgeLabel_mem_sdiff (c.covBy i).lt
  obtain ⟨hB, hinj⟩ := chain_mem_indep_and_closure c (chainLabels c) hu
  refine ⟨hB, ?_⟩
  rw [externalActivity_def,
    Set.ncard_eq_zero (M.ground_finite.subset fun f hf ↦ (Set.mem_ofPred_eq.mp hf).1.1),
    Set.eq_empty_iff_forall_notMem]
  intro f ⟨⟨hfE, hfB⟩, hact⟩
  have hf_bot : f ∉ (c 0 : Set α) := by
    rw [c.apply_zero, Flat.coe_bot, M.loopless_iff.mp ‹M.Loopless›]; exact notMem_empty f
  have hf_top : f ∈ (c (Fin.last M.rank) : Set α) := by rw [c.apply_last, Flat.coe_top]; exact hfE
  obtain ⟨k, _, _, hfk⟩ :=
    exists_mem_sdiff_step_of_mem_sdiff c (Nat.zero_le M.rank) le_rfl ⟨hf_top, hf_bot⟩
  have he_lt : chainLabels c k < f :=
    (flatEdgeLabel_le_of_mem_sdiff (c.covBy k).lt hfk).lt_of_ne fun hEq ↦ hfB ⟨k, hEq⟩
  let u' := Function.update (chainLabels c) k f
  have hu' : ∀ i : Fin M.rank, u' i ∈ (c i.succ : Set α) \ (c i.castSucc : Set α) := fun i ↦ by
    by_cases hi : i = k
    · subst hi; simpa [u'] using hfk
    · simpa [u', hi] using hu i
  obtain ⟨hB', _⟩ := chain_mem_indep_and_closure c u' hu'
  have hrange : Set.range u' = insert f (Set.range (chainLabels c) \ {chainLabels c k}) := by
    ext x; simp only [Set.mem_range, mem_insert_iff, mem_sdiff, mem_singleton_iff, u']
    constructor
    · rintro ⟨i, hi⟩
      by_cases hik : i = k
      · rw [hik, Function.update_self] at hi; exact Or.inl hi.symm
      · rw [Function.update_of_ne hik] at hi
        exact Or.inr ⟨⟨i, hi⟩, fun hEq ↦ hik (hinj (hi.trans hEq))⟩
    · rintro (rfl | ⟨⟨i, rfl⟩, hne⟩)
      · exact ⟨k, Function.update_self _ _ _⟩
      · exact ⟨i, Function.update_of_ne (fun hEq ↦ hne (congrArg (chainLabels c) hEq)) _ _⟩
  rw [hrange] at hB'
  exact hact (chainLabels c k) ⟨k, rfl⟩ he_lt hB'

private lemma strictAnti_eq_of_range_eq {n : ℕ} {f g : Fin n → α}
    (hf : StrictAnti f) (hg : StrictAnti g) (hr : Set.range f = Set.range g) : f = g := by
  have hval : ∀ m (hm : m < n), f ⟨m, hm⟩ = g ⟨m, hm⟩ := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      obtain ⟨k, hk⟩ := (hr ▸ ⟨⟨m, hm⟩, rfl⟩ : f ⟨m, hm⟩ ∈ Set.range g)
      have hmk : m ≤ k.1 := by_contra fun hlt ↦ (Nat.lt_of_not_ge hlt).ne
        (congrArg Fin.val (hf.injective ((ih k.1 (Nat.lt_of_not_ge hlt) k.isLt).trans hk)))
      obtain ⟨r, hr'⟩ := (hr.symm ▸ ⟨⟨m, hm⟩, rfl⟩ : g ⟨m, hm⟩ ∈ Set.range f)
      have hmr : m ≤ r.1 := by_contra fun hlt ↦ (Nat.lt_of_not_ge hlt).ne
        (congrArg Fin.val (hg.injective ((ih r.1 (Nat.lt_of_not_ge hlt) r.isLt).symm.trans hr')))
      exact le_antisymm (by rw [← hk]; exact hg.antitone (Fin.le_def.mpr hmk))
        (by rw [← hr']; exact hf.antitone (Fin.le_def.mpr hmr))
  ext ⟨m, hm⟩; exact hval m hm

private noncomputable def baseOrderIso {M : Matroid α} [M.Finite]
    {B : Set α} (hB : M.IsBase B) :
    Fin M.rank ≃o ((M.set_finite B hB.subset_ground).toFinset) := by
  classical
  have hcard : (M.set_finite B hB.subset_ground).toFinset.card = M.rank := by
    rw [← Set.ncard_coe_finset, (M.set_finite B hB.subset_ground).coe_toFinset, hB.ncard_eq_rank]
  exact (M.set_finite B hB.subset_ground).toFinset.orderIsoOfFin hcard

private noncomputable def decreasingBaseEnum {M : Matroid α} [M.Finite]
    {B : Set α} (hB : M.IsBase B) : Fin M.rank → α :=
  fun i ↦ (baseOrderIso hB (Fin.rev i)).1

private lemma decreasingBaseEnum_strictAnti {M : Matroid α} [M.Finite]
    {B : Set α} (hB : M.IsBase B) : StrictAnti (decreasingBaseEnum hB) :=
  fun _ _ hij ↦ Subtype.coe_lt_coe.mpr ((baseOrderIso hB).strictMono (Fin.rev_lt_rev.mpr hij))

private lemma range_decreasingBaseEnum {M : Matroid α} [M.Finite]
    {B : Set α} (hB : M.IsBase B) : Set.range (decreasingBaseEnum hB) = B := by
  ext x
  rw [← (M.set_finite B hB.subset_ground).mem_toFinset, Set.mem_range]
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (baseOrderIso hB (Fin.rev i)).2, fun hx ↦
    ⟨Fin.rev ((baseOrderIso hB).symm ⟨x, hx⟩), ?_⟩⟩
  dsimp only [decreasingBaseEnum]
  rw [Fin.rev_rev]; exact congrArg Subtype.val ((baseOrderIso hB).apply_symm_apply ⟨x, hx⟩)

private lemma mem_base_of_decreasingBaseEnum {M : Matroid α} [M.Finite]
    {B : Set α} (hB : M.IsBase B) (i : Fin M.rank) : decreasingBaseEnum hB i ∈ B :=
  (congrArg (decreasingBaseEnum hB i ∈ ·) (range_decreasingBaseEnum hB)).mp
    (Set.mem_range_self i)

private lemma notMem_closure_prefix_decreasing {M : Matroid α} [M.Finite]
    {B : Set α} (hB : M.IsBase B) (k : Fin M.rank) :
    decreasingBaseEnum hB k ∉ M.closure
      {x : α | ∃ i : Fin M.rank, i.1 < k.1 ∧ decreasingBaseEnum hB i = x} := by
  intro hcl
  have hsub : {x : α | ∃ i : Fin M.rank, i.1 < k.1 ∧ decreasingBaseEnum hB i = x} ⊆
      B \ {decreasingBaseEnum hB k} := by
    rintro x ⟨i, hi, rfl⟩
    exact ⟨mem_base_of_decreasingBaseEnum hB i,
      fun hEq ↦ hi.ne (congrArg Fin.val ((decreasingBaseEnum_strictAnti hB).injective hEq))⟩
  exact hB.indep.notMem_closure_sdiff_of_mem (mem_base_of_decreasingBaseEnum hB k)
    (M.closure_subset_closure hsub hcl)

private noncomputable def chainOfZeroEA {M : Matroid α} [M.Finite]
    (B : {B : Set α // M.IsBase B ∧ M.externalActivity B = 0}) : MaxFlatChain M := by
  have hB : M.IsBase B.1 := B.2.1
  let f : Fin (M.rank + 1) → M.Flat := fun k ↦
    Flat.ofClosure M {x : α | ∃ i : Fin M.rank, i.1 < k.1 ∧ decreasingBaseEnum hB i = x}
  have hf0 : f 0 = ⊥ := by
    change Flat.ofClosure M {x : α | ∃ i : Fin M.rank, i.1 < 0 ∧ _} = ⊥
    rw [show {x : α | ∃ i : Fin M.rank, i.1 < 0 ∧ decreasingBaseEnum hB i = x} = ∅ by ext; simp,
      Flat.ofClosure_empty]
  have hflast : f (Fin.last M.rank) = ⊤ := by
    change Flat.ofClosure M {x : α | ∃ i : Fin M.rank, i.1 < M.rank ∧ _} = ⊤
    have hfull : {x : α | ∃ i : Fin M.rank, i.1 < M.rank ∧ decreasingBaseEnum hB i = x} = B.1 := by
      ext x; simp only [Set.mem_ofPred_eq]
      refine ⟨fun ⟨i, _, hi⟩ ↦ hi ▸ mem_base_of_decreasingBaseEnum hB i, fun hx ↦ ?_⟩
      have hx' : x ∈ Set.range (decreasingBaseEnum hB) := (range_decreasingBaseEnum hB).symm ▸ hx
      obtain ⟨i, hi⟩ := hx'; exact ⟨i, i.isLt, hi⟩
    rw [hfull]; exact SetLike.coe_injective (by simp [hB.closure_eq])
  have hfcov : ∀ k : Fin M.rank, f k.castSucc ⋖ f k.succ := fun k ↦ by
    refine Flat.covBy_iff_exists.mpr ⟨decreasingBaseEnum hB k,
      ⟨?_, notMem_closure_prefix_decreasing hB k⟩, ?_⟩
    · exact M.mem_closure_of_mem' ⟨k, Nat.lt_succ_self _, rfl⟩
        (hB.subset_ground (mem_base_of_decreasingBaseEnum hB k))
    · change M.closure (insert (decreasingBaseEnum hB k) (M.closure
          {x : α | ∃ i : Fin M.rank, i.1 < k.1 ∧ decreasingBaseEnum hB i = x})) =
        M.closure {x : α | ∃ i : Fin M.rank, i.1 < k.1 + 1 ∧ decreasingBaseEnum hB i = x}
      rw [closure_insert_closure_eq_closure_insert]
      congr 1; ext x; simp only [mem_insert_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨k, Nat.lt_succ_self _, hx.symm⟩)
          fun ⟨i, hi, hix⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, hix⟩,
        fun ⟨i, hi, hix⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim
          (fun h ↦ Or.inr ⟨i, h, hix⟩) fun h ↦ Or.inl (by rw [← hix, show i = k from Fin.ext h])⟩
  exact ⟨f, hf0, hflast, hfcov⟩

private lemma chainLabels_chainOfZeroEA {M : Matroid α} [M.Finite]
    (B : {B : Set α // M.IsBase B ∧ M.externalActivity B = 0}) :
    chainLabels (chainOfZeroEA B) = decreasingBaseEnum B.2.1 := by
  have hB : M.IsBase B.1 := B.2.1
  have hEA : M.externalActivity B.1 = 0 := B.2.2
  have hd_anti := decreasingBaseEnum_strictAnti hB
  ext k
  refine flatEdgeLabel_eq_of_isLeast ((chainOfZeroEA B).covBy k).lt ⟨⟨?_, ?_⟩, fun y hy ↦ ?_⟩
  · exact M.mem_closure_of_mem' ⟨k, Nat.lt_succ_self _, rfl⟩
      (hB.subset_ground (mem_base_of_decreasingBaseEnum hB k))
  · exact notMem_closure_prefix_decreasing hB k
  · change y ∈ ((chainOfZeroEA B) k.succ : Set α) \ ((chainOfZeroEA B) k.castSucc : Set α) at hy
    by_cases hyB : y ∈ B.1
    · have hy_mem : y ∈ Set.range (decreasingBaseEnum hB) :=
        (range_decreasingBaseEnum hB).symm ▸ hyB
      obtain ⟨j, rfl⟩ := hy_mem
      rcases lt_trichotomy j k with hjk | rfl | hjk
      · exfalso; exact hy.2 (M.mem_closure_of_mem' ⟨j, hjk, rfl⟩ (hB.subset_ground hyB))
      · exact le_rfl
      · exfalso
        have hsub : {x : α | ∃ i : Fin M.rank, i.1 < k.1 + 1 ∧ decreasingBaseEnum hB i = x} ⊆
            B.1 \ {decreasingBaseEnum hB j} := by
          rintro x ⟨i, hi, rfl⟩
          exact ⟨mem_base_of_decreasingBaseEnum hB i,
            fun hEq ↦ by have : i = j := hd_anti.injective hEq; omega⟩
        exact hB.indep.notMem_closure_sdiff_of_mem hyB (M.closure_subset_closure hsub hy.1)
    · have hyE : y ∈ M.E := ((chainOfZeroEA B) k.succ).subset_ground hy.1
      have hnot_act : ¬ M.IsExternallyActive B.1 y := fun hact ↦ by
        have hpos : 0 < M.externalActivity B.1 := by
          rw [externalActivity_def]
          exact (Set.ncard_pos (M.ground_finite.subset fun _ h ↦ (Set.mem_ofPred_eq.mp h).1.1)).mpr
            ⟨y, hact⟩
        omega
      rw [isExternallyActive_iff, and_iff_right ⟨hyE, hyB⟩] at hnot_act
      push Not at hnot_act
      obtain ⟨e, heB, hey, hB'⟩ := hnot_act
      have he_fc : e ∈ M.fundCircuit y B.1 := by
        rw [hB.indep.mem_fundCircuit_iff (hB.closure_eq ▸ hyE) hyB,
          ← insert_sdiff_singleton_comm hey.ne']
        exact hB'.indep
      let Ik : Set α := {x : α | ∃ i : Fin M.rank, i.1 < k.1 + 1 ∧ decreasingBaseEnum hB i = x}
      have hIk_sub : Ik ⊆ B.1 := by rintro x ⟨i, _, rfl⟩; exact mem_base_of_decreasingBaseEnum hB i
      have hIk_ind : M.Indep Ik := hB.indep.subset hIk_sub
      have hC_sub : M.fundCircuit y Ik ⊆ insert y Ik := M.fundCircuit_subset_insert y Ik
      have hfc_eq : M.fundCircuit y Ik = M.fundCircuit y B.1 :=
        (hIk_ind.fundCircuit_isCircuit hy.1 (fun h ↦ hyB (hIk_sub h))).eq_fundCircuit_of_subset
          hB.indep (hC_sub.trans (insert_subset_insert hIk_sub))
      have he_Ik : e ∈ insert y Ik := hC_sub (hfc_eq ▸ he_fc)
      rcases he_Ik with rfl | ⟨j, hj, rfl⟩
      · exact absurd hey (lt_irrefl _)
      · exact (hd_anti.antitone (Nat.lt_succ_iff.mp hj)).trans_lt hey |>.le

/-- **Björner's EL-descent / external-activity-0 bijection (loopless case)**: for a loopless finite
linearly ordered matroid `M`, maximal flat chains with strictly decreasing edge labels correspond
bijectively to bases of `M` of external activity `0`. -/
noncomputable def strictAntiChainLabelsEquivZeroEA (M : Matroid α)
    [M.Finite] [M.Loopless] :
    {c : MaxFlatChain M // StrictAnti (chainLabels c)} ≃
      {B : Set α // M.IsBase B ∧ M.externalActivity B = 0} where
  toFun c := ⟨Set.range (chainLabels c.1), chain_range_labels_isBase_and_ea_zero c.1⟩
  invFun B := ⟨chainOfZeroEA B,
    chainLabels_chainOfZeroEA B ▸ decreasingBaseEnum_strictAnti B.2.1⟩
  left_inv c := Subtype.ext <| chainLabels_injective <| by
    let B : {B : Set α // M.IsBase B ∧ M.externalActivity B = 0} :=
      ⟨Set.range (chainLabels c.1), chain_range_labels_isBase_and_ea_zero c.1⟩
    exact strictAnti_eq_of_range_eq
      (chainLabels_chainOfZeroEA B ▸ decreasingBaseEnum_strictAnti B.2.1) c.2
      (by rw [chainLabels_chainOfZeroEA B, range_decreasingBaseEnum])
  right_inv B := Subtype.ext <| by
    dsimp only; rw [chainLabels_chainOfZeroEA B, range_decreasingBaseEnum]

private def contractBotOrderIsoFlat {α : Type*} (M : Matroid α) :
    (M ／ ((⊥ : M.Flat) : Set α)).Flat ≃o M.Flat :=
  (Flat.contractOrderIsoIci (⊥ : M.Flat)).trans
    { toFun := fun F ↦ F.1
      invFun := fun F ↦ ⟨F, Set.mem_Ici.mpr bot_le⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }

private lemma coe_contractBotOrderIsoFlat_symm {α : Type*} {M : Matroid α} (F : M.Flat) :
    (((contractBotOrderIsoFlat M).symm F : (M ／ ((⊥ : M.Flat) : Set α)).Flat) : Set α) =
      (F : Set α) \ ((⊥ : M.Flat) : Set α) :=
  Flat.coe_contractOrderIsoIci_symm_apply (⊥ : M.Flat) ⟨F, Set.mem_Ici.mpr bot_le⟩

/-- **Björner's EL-descent / external-activity-0 bijection (general case via `M ／ ⊥`)**:
for any finite linearly ordered matroid `M`, maximal flat chains with strictly decreasing edge
labels correspond bijectively to bases of `M ／ (⊥ : M.Flat).carrier` of external activity `0`. -/
noncomputable def strictAntiChainLabelsEquivZeroEAContractBot (M : Matroid α)
    [M.Finite] :
    {c : MaxFlatChain M // StrictAnti (chainLabels c)} ≃
      {B : Set α // (M ／ (⊥ : M.Flat).carrier).IsBase B ∧
        (M ／ (⊥ : M.Flat).carrier).externalActivity B = 0} := by
  let N := M ／ (⊥ : M.Flat).carrier
  let _ : N.Loopless := Flat.contract_loopless (⊥ : M.Flat)
  have hNrank : N.rank = M.rank := by
    change (M ／ ((⊥ : M.Flat) : Set α)).rank = M.rank
    rw [Flat.contract_rank, Flat.rk_bot, Nat.sub_zero]
  let eFlat := contractBotOrderIsoFlat M
  have hcast : N.rank + 1 = M.rank + 1 := congrArg (· + 1) hNrank
  let fwd : MaxFlatChain M → MaxFlatChain N := fun c ↦
    { toFun := fun i ↦ eFlat.symm (c (i.cast hcast))
      zero_eq' := by simp [eFlat.symm.map_bot]
      last_eq' := by
        have hlast : (Fin.last N.rank).cast hcast = Fin.last M.rank :=
          Fin.ext (by dsimp; exact hNrank)
        rw [hlast, c.apply_last]; exact eFlat.symm.map_top
      covBy' := fun i ↦ (apply_covBy_apply_iff eFlat.symm).mpr <| by
        rw [show (i.castSucc).cast hcast = (i.cast hNrank).castSucc from Fin.ext rfl,
          show (i.succ).cast hcast = (i.cast hNrank).succ from Fin.ext rfl]
        exact c.covBy (i.cast hNrank) }
  let bwd : MaxFlatChain N → MaxFlatChain M := fun c' ↦
    { toFun := fun i ↦ eFlat (c' (i.cast hcast.symm))
      zero_eq' := by simp [eFlat.map_bot]
      last_eq' := by
        rw [show (Fin.last M.rank).cast hcast.symm = Fin.last N.rank from Fin.ext (by simp),
          c'.apply_last]; exact eFlat.map_top
      covBy' := fun i ↦ (apply_covBy_apply_iff eFlat).mpr <| by
        rw [show (i.castSucc).cast hcast.symm = (i.cast hNrank.symm).castSucc from Fin.ext rfl,
          show (i.succ).cast hcast.symm = (i.cast hNrank.symm).succ from Fin.ext rfl]
        exact c'.covBy (i.cast hNrank.symm) }
  have hlab_eq : ∀ (c : MaxFlatChain M) (i : Fin N.rank),
      chainLabels (fwd c) i = chainLabels c (i.cast hNrank) := fun c i ↦ by
    refine flatEdgeLabel_eq_of_sdiff_eq ((fwd c).covBy i).lt (c.covBy (i.cast hNrank)).lt ?_
    change ((eFlat.symm (c ((i.succ).cast hcast)) : N.Flat) : Set α) \
        ((eFlat.symm (c ((i.castSucc).cast hcast)) : N.Flat) : Set α) =
      ((c (i.cast hNrank).succ : M.Flat) : Set α) \ ((c (i.cast hNrank).castSucc : M.Flat) : Set α)
    rw [coe_contractBotOrderIsoFlat_symm, coe_contractBotOrderIsoFlat_symm,
      show (i.castSucc).cast hcast = (i.cast hNrank).castSucc from Fin.ext rfl,
      show (i.succ).cast hcast = (i.cast hNrank).succ from Fin.ext rfl]
    have hbot1 : ((⊥ : M.Flat) : Set α) ⊆ (c (i.cast hNrank).castSucc : Set α) :=
      (bot_le : ⊥ ≤ c (i.cast hNrank).castSucc)
    ext x; simp only [mem_sdiff]
    exact ⟨fun ⟨⟨hxH, hxL⟩, hnot⟩ ↦ ⟨hxH, fun hxG ↦ hnot ⟨hxG, hxL⟩⟩,
      fun ⟨hxH, hxG⟩ ↦ ⟨⟨hxH, fun hxL ↦ hxG (hbot1 hxL)⟩, fun ⟨h, _⟩ ↦ hxG h⟩⟩
  let eChain : {c : MaxFlatChain M // StrictAnti (chainLabels c)} ≃
      {c' : MaxFlatChain N // StrictAnti (chainLabels c')} :=
    { toFun := fun c ↦ ⟨fwd c.1, fun i j hij ↦ by
        rw [hlab_eq, hlab_eq]; exact c.2 (Fin.lt_def.mpr (by simpa using hij))⟩
      invFun := fun c' ↦ ⟨bwd c'.1, fun i j hij ↦ by
        have h1 : fwd (bwd c'.1) = c'.1 := by
          apply DFunLike.coe_injective; funext k; exact eFlat.symm_apply_apply _
        have heq1 := hlab_eq (bwd c'.1) (i.cast hNrank.symm)
        have heq2 := hlab_eq (bwd c'.1) (j.cast hNrank.symm)
        rw [h1, show (i.cast hNrank.symm).cast hNrank = i from Fin.ext rfl] at heq1
        rw [h1, show (j.cast hNrank.symm).cast hNrank = j from Fin.ext rfl] at heq2
        rw [← heq1, ← heq2]; exact c'.2 (Fin.lt_def.mpr (by simpa using hij))⟩
      left_inv := fun c ↦ Subtype.ext <| DFunLike.coe_injective
        (funext fun k ↦ eFlat.apply_symm_apply _)
      right_inv := fun c' ↦ Subtype.ext <| DFunLike.coe_injective
        (funext fun k ↦ eFlat.symm_apply_apply _) }
  exact eChain.trans (strictAntiChainLabelsEquivZeroEA N)

/-- The number of spanning facets in `M.bergmanShellingOrder` equals `T_{M / ⊥}(1, 0)`. -/
theorem natCard_spanningFacets_bergmanShellingOrder (M : Matroid α) [M.Finite]
    (hr : 2 ≤ M.rank) :
    (Nat.card {j : Fin (bergmanShellingCard M) |
        PreAbstractSimplicialComplex.restrictionSet M.bergmanShellingOrder j =
          M.bergmanShellingOrder j} : ℤ) =
      MvPolynomial.eval ![1, 0] (M ／ (⊥ : M.Flat).carrier).tuttePoly := by
  let N := M ／ (⊥ : M.Flat).carrier
  let e₁ : {j : Fin (bergmanShellingCard M) //
      PreAbstractSimplicialComplex.restrictionSet M.bergmanShellingOrder j =
        M.bergmanShellingOrder j} ≃
      {c : MaxFlatChain M // StrictAnti (chainLabels c)} :=
    { toFun := fun j ↦ ⟨bergmanShellingChain M j.1,
        (restrictionSet_bergmanShellingOrder_eq_self_iff M hr j.1).mp j.2⟩
      invFun := fun c ↦ ⟨(bergmanShellingChain M).symm c.1,
        (restrictionSet_bergmanShellingOrder_eq_self_iff M hr _).mpr (by simpa using c.2)⟩
      left_inv := fun j ↦ Subtype.ext ((bergmanShellingChain M).symm_apply_apply j.1)
      right_inv := fun c ↦ Subtype.ext ((bergmanShellingChain M).apply_symm_apply c.1) }
  have hcard : Nat.card {j : Fin (bergmanShellingCard M) |
        PreAbstractSimplicialComplex.restrictionSet M.bergmanShellingOrder j =
          M.bergmanShellingOrder j} =
      {B : Set α | N.IsBase B ∧ N.externalActivity B = 0}.ncard := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr
      (e₁.trans (strictAntiChainLabelsEquivZeroEAContractBot M))
  rw [hcard, eval_one_zero_tuttePoly_eq_ncard_externalActivity N]

/-- When `M` is loopless of rank `≥ 2`, the number of spanning facets in `M.bergmanShellingOrder`
equals `T_M(1, 0)`. -/
theorem natCard_spanningFacets_bergmanShellingOrder_of_loopless (M : Matroid α) [M.Finite]
    [M.Loopless] (hr : 2 ≤ M.rank) :
    (Nat.card {j : Fin (bergmanShellingCard M) |
        PreAbstractSimplicialComplex.restrictionSet M.bergmanShellingOrder j =
          M.bergmanShellingOrder j} : ℤ) =
      MvPolynomial.eval ![1, 0] M.tuttePoly := by
  have hbot : (⊥ : M.Flat).carrier = ∅ := by
    change ((⊥ : M.Flat) : Set α) = ∅
    rw [Flat.coe_bot, M.loopless_iff.mp ‹M.Loopless›]
  have h := natCard_spanningFacets_bergmanShellingOrder M hr
  rwa [hbot, contract_empty] at h

/-- The spanning facets of `M.bergmanShellingOrder` form a homology facet family of
`M.bergmanComplex`. -/
theorem isHomologyFacets_bergmanComplex (M : Matroid α) [M.Finite] (hr : 2 ≤ M.rank) :
    M.bergmanComplex.IsHomologyFacets
      {σ : Finset (Set.Ioo (⊥ : M.Flat) ⊤) | ∃ j : Fin (bergmanShellingCard M),
        PreAbstractSimplicialComplex.restrictionSet M.bergmanShellingOrder j =
          M.bergmanShellingOrder j ∧ M.bergmanShellingOrder j = σ} := by
  classical
  rw [← AbstractSimplicialComplex.toPreAbstractSimplicialComplex_isHomologyFacets,
    ← ofFacets_bergmanShellingOrder M]
  exact (isShellingOrder_bergmanShellingOrder M hr).isHomologyFacets_ofFacets
    (bergmanShellingCard_pos M)

/-- Helper lifting any shelling order of a pure `d`-complex to a sphere-bouquet homotopy
equivalence indexed by its spanning-facet count `t.toNat`. -/
theorem nonempty_homotopyEquiv_sphereBouquet_of_shelling {ι : Type*} {d m : ℕ}
    {K : AbstractSimplicialComplex ι} {F : Fin m → Finset ι} (hm : 0 < m)
    (hF : PreAbstractSimplicialComplex.IsShellingOrder d F)
    (hof : PreAbstractSimplicialComplex.ofFacets F = K.toPreAbstractSimplicialComplex)
    {t : ℤ} (ht_nonneg : 0 ≤ t)
    (ht_eq : (Nat.card {j : Fin m |
        PreAbstractSimplicialComplex.restrictionSet F j = F j} : ℤ) = t) :
    Nonempty (AbstractSimplicialComplex.Realization K ≃ₕ TopCat.sphereBouquet t.toNat d) := by
  classical
  let B : Set (Finset ι) :=
    {σ | ∃ j : Fin m, PreAbstractSimplicialComplex.restrictionSet F j = F j ∧ F j = σ}
  have hHom : K.IsHomologyFacets B := by
    rw [← AbstractSimplicialComplex.toPreAbstractSimplicialComplex_isHomologyFacets, ← hof]
    exact hF.isHomologyFacets_ofFacets hm
  let eB : {j : Fin m // PreAbstractSimplicialComplex.restrictionSet F j = F j} ≃ B :=
    Equiv.ofBijective (fun j ↦ ⟨F j.1, j.1, j.2, rfl⟩)
      ⟨fun _ _ h ↦ Subtype.ext (hF.injective (congrArg Subtype.val h)),
        fun ⟨_, j, hj, hσ⟩ ↦ ⟨⟨j, hj⟩, Subtype.ext hσ⟩⟩
  let _ : Finite B := Finite.of_equiv _ eB
  have hcardB : Nat.card B = t.toNat := by
    rw [← Nat.card_congr eB, ← Int.natCast_inj, Int.toNat_of_nonneg ht_nonneg]; exact ht_eq
  have hres := hHom.nonempty_homotopyEquiv_sphereBouquet
    fun _ ⟨j, _, hσ⟩ ↦ hσ ▸ (PreAbstractSimplicialComplex.isShellingOrder_iff.mp hF).1 j
  rwa [hcardB] at hres

/-- **Björner's Bergman-complex homotopy theorem**: for any finite linearly ordered matroid `M`
with `2 ≤ M.rank`, `Realization M.bergmanComplex` is homotopy equivalent to a bouquet of
`T_{M/⊥}(1, 0)` spheres of dimension `M.rank - 2`. -/
theorem nonempty_homotopyEquiv_bergmanComplex_sphereBouquet (M : Matroid α) [M.Finite]
    (hr : 2 ≤ M.rank) :
    Nonempty (AbstractSimplicialComplex.Realization M.bergmanComplex ≃ₕ
      TopCat.sphereBouquet
        (MvPolynomial.eval ![1, 0] (M ／ (⊥ : M.Flat).carrier).tuttePoly).toNat (M.rank - 2)) :=
  nonempty_homotopyEquiv_sphereBouquet_of_shelling (bergmanShellingCard_pos M)
    (isShellingOrder_bergmanShellingOrder M hr) (ofFacets_bergmanShellingOrder M)
    (eval_one_zero_tuttePoly_nonneg (M ／ (⊥ : M.Flat).carrier))
    (natCard_spanningFacets_bergmanShellingOrder M hr)

/-- Loopless specialization of `nonempty_homotopyEquiv_bergmanComplex_sphereBouquet`:
`Realization M.bergmanComplex` is homotopy equivalent to `T_M(1, 0)` spheres of dimension
`M.rank - 2`. -/
theorem nonempty_homotopyEquiv_bergmanComplex_sphereBouquet_of_loopless (M : Matroid α) [M.Finite]
    [M.Loopless] (hr : 2 ≤ M.rank) :
    Nonempty (AbstractSimplicialComplex.Realization M.bergmanComplex ≃ₕ
      TopCat.sphereBouquet (MvPolynomial.eval ![1, 0] M.tuttePoly).toNat (M.rank - 2)) := by
  have hbot : (⊥ : M.Flat).carrier = ∅ := by
    change ((⊥ : M.Flat) : Set α) = ∅; rw [Flat.coe_bot, M.loopless_iff.mp ‹M.Loopless›]
  have h := nonempty_homotopyEquiv_bergmanComplex_sphereBouquet M hr
  rwa [hbot, contract_empty] at h

end ExternalActivityAndHomotopy

end Matroid
