module

public import PaperLib.GroupTheory.Coxeter.ReducedWordGraph.Basic
public import PaperLib.GroupTheory.Coxeter.ReducedWordGraph.Bipartite
public import PaperLib.GroupTheory.Coxeter.ReducedWordGraph.SignRatio
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import TauCeti.GroupTheory.Coxeter.DemazureProduct

/-!
# Knutson–Miller Subword Complexes, Gallery Connectivity, and Ridge-Flip Signs

This module develops Knutson–Miller subword complexes $\Delta_W(Q, w)$ for an arbitrary Coxeter
system `cs : CoxeterSystem M W`, arbitrary word `Q : List B`, and arbitrary element `w : W`,
proving the Demazure-product face characterization, unconditional gallery connectivity of facets
via the exchange condition, and the unconditional ridge-flip sign theorem for $\tau$ across
adjacent facets.

## Main declarations

* **Subword extraction**: `CoxeterSystem.subwordAt`, `CoxeterSystem.length_subwordAt`,
  `CoxeterSystem.subwordAt_empty`, `CoxeterSystem.subwordAt_univ`,
  `CoxeterSystem.subwordAt_singleton`, `CoxeterSystem.subwordAt_eq_map_filter`,
  `CoxeterSystem.subwordAt_union_of_lt`, `CoxeterSystem.subwordAt_sublist_of_subset`,
  `CoxeterSystem.exists_subset_subwordAt_eq_of_sublist`.
* **Subword facets, faces, Demazure characterization, and simplicial complex**:
  `CoxeterSystem.IsSubwordFacet`, `CoxeterSystem.IsSubwordFace`,
  `CoxeterSystem.isSubwordFace_iff_bruhatLE_demazureProd`,
  `CoxeterSystem.card_of_isSubwordFacet`, `CoxeterSystem.isSubwordFacet_iff_isSubwordFace_and_card`,
  `CoxeterSystem.subwordComplex`, `CoxeterSystem.mem_subwordComplex_iff`.
* **Facet adjacency and unconditional gallery connectivity**:
  `CoxeterSystem.AdjSubwordFacets`, `CoxeterSystem.adjSubwordFacets_iff_exists_insert_erase`,
  `CoxeterSystem.AdjSubwordFacets.symm`, `CoxeterSystem.subwordFacets_connected`.
* **Unconditional ridge-flip sign theorem on $\Delta_W(Q, w)$**:
  `CoxeterSystem.tSignRatio_subwordAt_of_adjSubwordFacets`.
-/

public section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-! ### Subword extraction -/

/-- Extract the subword of `Q` at the sorted positions in `I : Finset (Fin Q.length)`. -/
def subwordAt (Q : List B) (I : Finset (Fin Q.length)) : List B :=
  List.ofFn (fun k : Fin I.card ↦ Q.get (I.orderEmbOfFin rfl k))

theorem subwordAt_def (Q : List B) (I : Finset (Fin Q.length)) :
    subwordAt Q I = List.ofFn (fun k : Fin I.card ↦ Q.get (I.orderEmbOfFin rfl k)) := by
  rfl

@[simp]
theorem length_subwordAt (Q : List B) (I : Finset (Fin Q.length)) :
    (subwordAt Q I).length = I.card := by
  simp [subwordAt]

@[simp]
theorem subwordAt_empty (Q : List B) : subwordAt Q ∅ = [] := by
  apply List.eq_nil_of_length_eq_zero
  simp

private lemma eq_of_pairwise_lt_of_mem_iff {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b t => exact ((hmem b).mpr List.mem_cons_self |> List.not_mem_nil).elim
  | cons a s ih =>
    cases l₂ with
    | nil => exact ((hmem a).mp List.mem_cons_self |> List.not_mem_nil).elim
    | cons b t =>
      obtain ⟨ha, hs⟩ := List.pairwise_cons.mp h₁
      obtain ⟨hb, ht⟩ := List.pairwise_cons.mp h₂
      have hab : a = b := by
        have h1 : b ≤ a := by
          rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | hat
          · exact le_rfl
          · exact le_of_lt (hb a hat)
        have h2 : a ≤ b := by
          rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | hbs
          · exact le_rfl
          · exact le_of_lt (ha b hbs)
        exact le_antisymm h2 h1
      subst hab
      congr 1
      refine ih hs ht fun x ↦ ?_
      have hx := hmem x
      simp only [List.mem_cons] at hx
      constructor
      · intro hxs
        rcases hx.mp (Or.inr hxs) with rfl | hxt
        · exact (lt_irrefl x (ha x hxs)).elim
        · exact hxt
      · intro hxt
        rcases hx.mpr (Or.inr hxt) with rfl | hxs
        · exact (lt_irrefl x (hb x hxt)).elim
        · exact hxs

private lemma ofFn_orderEmbOfFin_eq_filter_finRange {n : ℕ} (I : Finset (Fin n)) :
    List.ofFn (I.orderEmbOfFin rfl) = (List.finRange n).filter (· ∈ I) := by
  apply eq_of_pairwise_lt_of_mem_iff
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact (I.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)
  · exact (List.pairwise_lt_finRange n).filter _
  · intro x
    simp only [List.mem_ofFn, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨k, rfl⟩
      exact Finset.orderEmbOfFin_mem I rfl k
    · intro hx
      have hrange := Finset.range_orderEmbOfFin I rfl
      have hx' : x ∈ Set.range (I.orderEmbOfFin rfl) := by rw [hrange]; exact hx
      exact hx'

/-- Filter representation of `subwordAt`: selecting the positions of `I` in order from
`List.finRange Q.length` and mapping `Q.get`. -/
theorem subwordAt_eq_map_filter (Q : List B) (I : Finset (Fin Q.length)) :
    subwordAt Q I = ((List.finRange Q.length).filter (· ∈ I)).map Q.get := by
  rw [subwordAt, ← ofFn_orderEmbOfFin_eq_filter_finRange, List.map_ofFn]
  rfl

@[simp]
theorem subwordAt_univ (Q : List B) : subwordAt Q Finset.univ = Q := by
  rw [subwordAt_eq_map_filter]
  simp only [Finset.mem_univ, decide_true, List.filter_true]
  exact List.map_get_finRange Q

@[simp]
theorem subwordAt_singleton (Q : List B) (i : Fin Q.length) : subwordAt Q {i} = [Q[i]] := by
  rw [subwordAt_eq_map_filter]
  have hf : (List.finRange Q.length).filter (· ∈ ({i} : Finset (Fin Q.length))) = [i] := by
    apply eq_of_pairwise_lt_of_mem_iff ((List.pairwise_lt_finRange _).filter _) (by simp)
    intro x; simp
  rw [hf]
  simp

/-- If every index in `A` is strictly less than every index in `B'`, then `subwordAt Q (A ∪ B')`
is the concatenation `subwordAt Q A ++ subwordAt Q B'`. -/
theorem subwordAt_union_of_lt {Q : List B} {A B' : Finset (Fin Q.length)}
    (h : ∀ a ∈ A, ∀ b ∈ B', a < b) :
    subwordAt Q (A ∪ B') = subwordAt Q A ++ subwordAt Q B' := by
  rw [subwordAt_eq_map_filter, subwordAt_eq_map_filter, subwordAt_eq_map_filter, ← List.map_append]
  congr 1
  apply eq_of_pairwise_lt_of_mem_iff
  · exact (List.pairwise_lt_finRange _).filter _
  · rw [List.pairwise_append]
    refine ⟨(List.pairwise_lt_finRange _).filter _, (List.pairwise_lt_finRange _).filter _, ?_⟩
    intro a ha b hb
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha hb
    exact h a ha b hb
  · intro x
    simp [Finset.mem_union]

/-- Monotonicity of `subwordAt` with respect to set inclusion and the sublist order. -/
theorem subwordAt_sublist_of_subset {Q : List B} {I J : Finset (Fin Q.length)} (h : I ⊆ J) :
    (subwordAt Q I).Sublist (subwordAt Q J) := by
  rw [subwordAt_eq_map_filter, subwordAt_eq_map_filter]
  apply List.Sublist.map
  suffices H : ∀ l : List (Fin Q.length),
      (l.filter (· ∈ I)).Sublist (l.filter (· ∈ J)) from H (List.finRange Q.length)
  intro l
  induction l with
  | nil => simp
  | cons x t ih =>
    by_cases hxI : x ∈ I
    · have hxJ : x ∈ J := h hxI
      simp [hxI, hxJ, ih]
    · by_cases hxJ : x ∈ J
      · simp only [List.filter_cons, hxI, hxJ, decide_false, decide_true, Bool.false_eq_true,
          ↓reduceIte]
        exact ih.cons x
      · simp [hxI, hxJ, ih]

theorem subwordAt_sublist (Q : List B) (I : Finset (Fin Q.length)) :
    (subwordAt Q I).Sublist Q := by
  simpa using subwordAt_sublist_of_subset (Q := Q) (Finset.subset_univ I)

/-- Every sublist of `subwordAt Q J` is `subwordAt Q I` for some subset `I ⊆ J`. -/
theorem exists_subset_subwordAt_eq_of_sublist {Q : List B} {σ : List B}
    {J : Finset (Fin Q.length)} (h : σ.Sublist (subwordAt Q J)) :
    ∃ I ⊆ J, subwordAt Q I = σ := by
  rw [subwordAt_eq_map_filter] at h
  suffices H : ∀ (l : List (Fin Q.length)) (τ : List B),
      l.Pairwise (· < ·) → (∀ x ∈ l, x ∈ J) → τ.Sublist (l.map Q.get) →
      ∃ I ⊆ J, (∀ x ∈ I, x ∈ l) ∧ (l.filter (· ∈ I)).map Q.get = τ by
    obtain ⟨I, hIJ, _, hEq⟩ := H ((List.finRange Q.length).filter (· ∈ J)) σ
      ((List.pairwise_lt_finRange _).filter _)
      (fun x hx ↦ by simpa using hx) h
    refine ⟨I, hIJ, ?_⟩
    rw [subwordAt_eq_map_filter]
    have hfilt : (List.finRange Q.length).filter (· ∈ I) =
        ((List.finRange Q.length).filter (· ∈ J)).filter (· ∈ I) := by
      rw [List.filter_filter]
      refine List.filter_congr fun x _ ↦ ?_
      by_cases hxI : x ∈ I
      · simp [hxI, hIJ hxI]
      · simp [hxI]
    rw [hfilt, hEq]
  intro l τ hl hlJ hsub
  induction l generalizing τ with
  | nil =>
    cases hsub
    exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hl
    have haJ : a ∈ J := hlJ a List.mem_cons_self
    have htJ : ∀ x ∈ t, x ∈ J := fun x hx ↦ hlJ x (List.mem_cons_of_mem a hx)
    cases hsub with
    | cons _ hsub' =>
      obtain ⟨I, hIJ, hIt, hEq⟩ := ih τ ht htJ hsub'
      have haI : a ∉ I := fun h ↦ lt_irrefl a (ha a (hIt a h))
      refine ⟨I, hIJ, fun x hx ↦ List.mem_cons_of_mem a (hIt x hx), ?_⟩
      simp [haI, hEq]
    | cons_cons _ hsub' =>
      obtain ⟨I, hIJ, hIt, hEq⟩ := ih _ ht htJ hsub'
      have haI : a ∉ I := fun h ↦ lt_irrefl a (ha a (hIt a h))
      refine ⟨insert a I, Finset.insert_subset haJ hIJ, fun x hx ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hxI
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (hIt x hxI)
      · have hft : t.filter (· ∈ insert a I) = t.filter (· ∈ I) := by
          refine List.filter_congr fun x hxt ↦ ?_
          have hxa : x ≠ a := fun h ↦ lt_irrefl a (h ▸ ha x hxt)
          simp [hxa]
        simp only [List.filter_cons, Finset.mem_insert_self, decide_true, ↓reduceIte,
          List.map_cons, hft, hEq]

private lemma subwordAt_cons_of_mem {a : B} {Q : List B} {I : Finset (Fin (a :: Q).length)}
    (h0 : (0 : Fin (a :: Q).length) ∈ I) :
    subwordAt (a :: Q) I = a :: subwordAt Q (I.preimage Fin.succ (Fin.succ_injective _).injOn) := by
  rw [subwordAt_eq_map_filter, subwordAt_eq_map_filter]
  have hfr : List.finRange (a :: Q).length = 0 :: (List.finRange Q.length).map Fin.succ := by
    simp [List.finRange_succ]
  rw [hfr, List.filter_cons]
  simp only [h0, decide_true, ↓reduceIte, List.map_cons, List.filter_map,
    List.get_eq_getElem, List.length_cons, Fin.val_zero, List.getElem_cons_zero,
    List.map_map, List.cons.injEq, true_and]
  congr 1; exact List.filter_congr fun x _ ↦ by simp

private lemma subwordAt_cons_of_notMem {a : B} {Q : List B} {I : Finset (Fin (a :: Q).length)}
    (h0 : (0 : Fin (a :: Q).length) ∉ I) :
    subwordAt (a :: Q) I = subwordAt Q (I.preimage Fin.succ (Fin.succ_injective _).injOn) := by
  rw [subwordAt_eq_map_filter, subwordAt_eq_map_filter]
  have hfr : List.finRange (a :: Q).length = 0 :: (List.finRange Q.length).map Fin.succ := by
    simp [List.finRange_succ]
  rw [hfr, List.filter_cons]
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, List.filter_map, List.map_map]
  congr 1; exact List.filter_congr fun x _ ↦ by simp

private lemma subwordAt_erase_eq_eraseIdx {Q : List B} {I : Finset (Fin Q.length)} {r : ℕ}
    (hr : r < (subwordAt Q I).length) :
    (subwordAt Q I).eraseIdx r =
      subwordAt Q (I.erase (I.orderEmbOfFin rfl ⟨r, by simpa using hr⟩)) := by
  set i := I.orderEmbOfFin rfl ⟨r, by simpa using hr⟩
  have hiI : i ∈ I := Finset.orderEmbOfFin_mem I rfl _
  set L := I.filter (· < i)
  set R := I.filter (i < ·)
  have hI_split : I = (L ∪ {i}) ∪ R := by
    ext x; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun hx ↦ ?_, by rintro ((⟨hx, _⟩ | rfl) | ⟨hx, _⟩) <;> assumption⟩
    rcases lt_trichotomy x i with hlt | rfl | hgt
    · exact Or.inl (Or.inl ⟨hx, hlt⟩)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨hx, hgt⟩
  have hIe_split : I.erase i = L ∪ R := by
    ext x; simp only [L, R, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun ⟨hne, hx⟩ ↦ (lt_or_gt_of_ne hne).imp (⟨hx, ·⟩) (⟨hx, ·⟩), ?_⟩
    rintro (⟨hx, hlt⟩ | ⟨hx, hgt⟩)
    · exact ⟨ne_of_lt hlt, hx⟩
    · exact ⟨ne_of_gt hgt, hx⟩
  have hsubI : subwordAt Q I = subwordAt Q L ++ [Q[i]] ++ subwordAt Q R := by
    trans subwordAt Q ((L ∪ {i}) ∪ R)
    · exact congrArg (subwordAt Q) hI_split
    · rw [subwordAt_union_of_lt, subwordAt_union_of_lt, subwordAt_singleton]
      · intro a ha b hb; rw [Finset.mem_singleton.mp hb]; exact (Finset.mem_filter.mp ha).2
      · intro a ha b hb
        rcases Finset.mem_union.mp ha with haL | hai
        · exact lt_trans (Finset.mem_filter.mp haL).2 (Finset.mem_filter.mp hb).2
        · rw [Finset.mem_singleton.mp hai]; exact (Finset.mem_filter.mp hb).2
  have hsubIe : subwordAt Q (I.erase i) = subwordAt Q L ++ subwordAt Q R := by
    rw [hIe_split, subwordAt_union_of_lt]
    intro a ha b hb
    exact lt_trans (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hLcard : L.card = r := by
    have hbij : L = (Finset.univ.filter (fun k : Fin I.card ↦ k.1 < r)).image
        (I.orderEmbOfFin rfl) := by
      ext x
      simp only [L, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx, hlt⟩
        have hrange := Finset.range_orderEmbOfFin I rfl
        obtain ⟨k, rfl⟩ : x ∈ Set.range (I.orderEmbOfFin rfl) := by rw [hrange]; exact hx
        refine ⟨k, ?_, rfl⟩
        have hklt : k < ⟨r, by simpa using hr⟩ := (I.orderEmbOfFin rfl).lt_iff_lt.mp hlt
        exact hklt
      · rintro ⟨k, hk, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem I rfl k,
          (I.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hk)⟩
    rw [hbij, Finset.card_image_of_injective _ (I.orderEmbOfFin rfl).injective]
    have hfin : (Finset.univ.filter (fun k : Fin I.card ↦ k.1 < r)).card = r := by
      have hr' : r < I.card := by simpa using hr
      rw [show (Finset.univ.filter (fun k : Fin I.card ↦ k.1 < r)) =
          (Finset.range r).attach.image (fun x ↦ ⟨x.1, lt_trans (Finset.mem_range.mp x.2) hr'⟩)
          by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun hk ↦ ⟨k.1, hk, Fin.ext rfl⟩, fun ⟨_, hk, heq⟩ ↦ heq ▸ hk⟩]
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    exact hfin
  rw [hsubI, hsubIe, List.append_assoc, List.eraseIdx_append_of_length_le (by simp [hLcard])]
  simp [hLcard]

/-! ### Subword facets, faces, Demazure characterization, and simplicial complex -/

/-- A subset `I : Finset (Fin Q.length)` is a *facet* of the subword complex $\Delta_W(Q, w)$ if
its complement subword `subwordAt Q Iᶜ` is a reduced word spelling `w`. -/
def IsSubwordFacet (cs : CoxeterSystem M W) (Q : List B) (w : W)
    (I : Finset (Fin Q.length)) : Prop :=
  cs.IsReduced (subwordAt Q Iᶜ) ∧ cs.wordProd (subwordAt Q Iᶜ) = w

theorem isSubwordFacet_iff (cs : CoxeterSystem M W) (Q : List B) (w : W)
    (I : Finset (Fin Q.length)) :
    cs.IsSubwordFacet Q w I ↔ cs.IsReduced (subwordAt Q Iᶜ) ∧ cs.wordProd (subwordAt Q Iᶜ) = w :=
  Iff.rfl

theorem IsSubwordFacet.isReduced {cs : CoxeterSystem M W} {Q : List B} {w : W}
    {I : Finset (Fin Q.length)} (h : cs.IsSubwordFacet Q w I) :
    cs.IsReduced (subwordAt Q Iᶜ) :=
  h.1

theorem IsSubwordFacet.wordProd_eq {cs : CoxeterSystem M W} {Q : List B} {w : W}
    {I : Finset (Fin Q.length)} (h : cs.IsSubwordFacet Q w I) :
    cs.wordProd (subwordAt Q Iᶜ) = w :=
  h.2

/-- A subset `F : Finset (Fin Q.length)` is a *face* of the subword complex $\Delta_W(Q, w)$ if
it is contained in some facet of $\Delta_W(Q, w)$. -/
def IsSubwordFace (cs : CoxeterSystem M W) (Q : List B) (w : W)
    (F : Finset (Fin Q.length)) : Prop :=
  ∃ I : Finset (Fin Q.length), F ⊆ I ∧ cs.IsSubwordFacet Q w I

theorem isSubwordFace_iff (cs : CoxeterSystem M W) (Q : List B) (w : W)
    (F : Finset (Fin Q.length)) :
    cs.IsSubwordFace Q w F ↔ ∃ I : Finset (Fin Q.length), F ⊆ I ∧ cs.IsSubwordFacet Q w I :=
  Iff.rfl

/-- **Demazure characterization of faces of $\Delta_W(Q, w)$**: `F` is a face of $\Delta_W(Q, w)$
if and only if `w ≤_B δ(subwordAt Q Fᶜ)` in the strong Bruhat order. -/
theorem isSubwordFace_iff_bruhatLE_demazureProd (cs : CoxeterSystem M W) (Q : List B) (w : W)
    (F : Finset (Fin Q.length)) :
    cs.IsSubwordFace Q w F ↔ cs.BruhatLE w (cs.demazureProd (subwordAt Q Fᶜ)) := by
  rw [cs.bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq]
  constructor
  · rintro ⟨I, hFI, _, hprod⟩
    exact ⟨subwordAt Q Iᶜ, subwordAt_sublist_of_subset (Finset.compl_subset_compl.mpr hFI), hprod⟩
  · rintro ⟨σ, hsub, hprod⟩
    obtain ⟨τ, hτσ, hτred, hτprod⟩ := cs.exists_isReduced_sublist σ
    obtain ⟨J, hJsub, hJeq⟩ := exists_subset_subwordAt_eq_of_sublist (hτσ.trans hsub)
    refine ⟨Jᶜ, ?_, ?_, ?_⟩
    · exact Finset.subset_compl_comm.mp hJsub
    · simpa [hJeq] using hτred
    · simpa [hJeq] using hτprod.trans hprod

/-- Every facet of $\Delta_W(Q, w)$ has cardinality `Q.length - cs.length w`. -/
theorem card_of_isSubwordFacet (cs : CoxeterSystem M W) {Q : List B} {w : W}
    {I : Finset (Fin Q.length)} (hI : cs.IsSubwordFacet Q w I) :
    I.card = Q.length - cs.length w := by
  have hcomp : Iᶜ.card = cs.length w := by
    rw [← length_subwordAt Q Iᶜ, ← hI.1.eq, hI.2]
  have hsum : I.card + Iᶜ.card = Q.length := by
    simp [Fintype.card_fin]
  omega

/-- A face of $\Delta_W(Q, w)$ is a facet if and only if its cardinality equals
`Q.length - cs.length w` (so $\Delta_W(Q, w)$ is pure). -/
theorem isSubwordFacet_iff_isSubwordFace_and_card (cs : CoxeterSystem M W) {Q : List B} {w : W}
    {I : Finset (Fin Q.length)} :
    cs.IsSubwordFacet Q w I ↔
      cs.IsSubwordFace Q w I ∧ I.card = Q.length - cs.length w := by
  constructor
  · intro hI
    exact ⟨⟨I, Finset.Subset.rfl, hI⟩, cs.card_of_isSubwordFacet hI⟩
  · rintro ⟨⟨J, hIJ, hJ⟩, hcard⟩
    have hJcard := cs.card_of_isSubwordFacet hJ
    have hEq : I = J := Finset.eq_of_subset_of_card_le hIJ (by omega)
    rwa [hEq]

/-- The Knutson–Miller subword complex $\Delta_W(Q, w)$ as a Mathlib `PreAbstractSimplicialComplex`
on `Fin Q.length` (whose faces are the nonempty subsets satisfying `IsSubwordFace`). -/
def subwordComplex (cs : CoxeterSystem M W) (Q : List B) (w : W) :
    PreAbstractSimplicialComplex (Fin Q.length) where
  faces := {F | F.Nonempty ∧ cs.IsSubwordFace Q w F}
  isRelLowerSet_faces := fun _ ⟨hne, I, hFI, hI⟩ ↦
    ⟨hne, fun _ hGF hGne ↦ ⟨hGne, I, hGF.trans hFI, hI⟩⟩

@[simp]
theorem mem_subwordComplex_iff (cs : CoxeterSystem M W) (Q : List B) (w : W)
    (F : Finset (Fin Q.length)) :
    F ∈ cs.subwordComplex Q w ↔ F.Nonempty ∧ cs.IsSubwordFace Q w F :=
  Iff.rfl

/-! ### Facet adjacency and unconditional gallery connectivity -/

/-- Two facets `I, J` of $\Delta_W(Q, w)$ are *adjacent* (share a codimension-$1$ ridge) if
`(I \ J).card = 1` and `(J \ I).card = 1`. -/
def AdjSubwordFacets (cs : CoxeterSystem M W) (Q : List B) (w : W)
    (I J : Finset (Fin Q.length)) : Prop :=
  cs.IsSubwordFacet Q w I ∧ cs.IsSubwordFacet Q w J ∧
    (I \ J).card = 1 ∧ (J \ I).card = 1

theorem adjSubwordFacets_iff (cs : CoxeterSystem M W) (Q : List B) (w : W)
    (I J : Finset (Fin Q.length)) :
    cs.AdjSubwordFacets Q w I J ↔
      cs.IsSubwordFacet Q w I ∧ cs.IsSubwordFacet Q w J ∧
        (I \ J).card = 1 ∧ (J \ I).card = 1 :=
  Iff.rfl

theorem AdjSubwordFacets.left_facet {cs : CoxeterSystem M W} {Q : List B} {w : W}
    {I J : Finset (Fin Q.length)} (h : cs.AdjSubwordFacets Q w I J) :
    cs.IsSubwordFacet Q w I :=
  h.1

theorem AdjSubwordFacets.right_facet {cs : CoxeterSystem M W} {Q : List B} {w : W}
    {I J : Finset (Fin Q.length)} (h : cs.AdjSubwordFacets Q w I J) :
    cs.IsSubwordFacet Q w J :=
  h.2.1

theorem AdjSubwordFacets.symm {cs : CoxeterSystem M W} {Q : List B} {w : W}
    {I J : Finset (Fin Q.length)} (h : cs.AdjSubwordFacets Q w I J) :
    cs.AdjSubwordFacets Q w J I :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Symmetric swap characterization of adjacent facets: `J = insert j (I.erase i)` for distinct
`i ∈ I \ J` and `j ∈ J \ I`. -/
theorem adjSubwordFacets_iff_exists_insert_erase (cs : CoxeterSystem M W) (Q : List B) (w : W)
    (I J : Finset (Fin Q.length)) :
    cs.AdjSubwordFacets Q w I J ↔
      cs.IsSubwordFacet Q w I ∧ cs.IsSubwordFacet Q w J ∧
        ∃ i j : Fin Q.length, i ≠ j ∧ i ∈ I ∧ j ∉ I ∧ J = insert j (I.erase i) := by
  constructor
  · rintro ⟨hI, hJ, hIJ, hJI⟩
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hIJ
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hJI
    have hiMem : i ∈ I \ J := hi ▸ Finset.mem_singleton_self i
    have hjMem : j ∈ J \ I := hj ▸ Finset.mem_singleton_self j
    obtain ⟨hiI, hiJ⟩ := Finset.mem_sdiff.mp hiMem
    obtain ⟨hjJ, hjI⟩ := Finset.mem_sdiff.mp hjMem
    have hij : i ≠ j := fun h ↦ hjI (h ▸ hiI)
    refine ⟨hI, hJ, i, j, hij, hiI, hjI, ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hxJ
      by_cases hxI : x ∈ I
      · exact Or.inr ⟨fun h ↦ hiJ (h ▸ hxJ), hxI⟩
      · have hxJI : x ∈ J \ I := Finset.mem_sdiff.mpr ⟨hxJ, hxI⟩
        rw [hj, Finset.mem_singleton] at hxJI
        exact Or.inl hxJI
    · rintro (rfl | ⟨hxi, hxI⟩)
      · exact hjJ
      · by_contra hxJ
        have hxIJ : x ∈ I \ J := Finset.mem_sdiff.mpr ⟨hxI, hxJ⟩
        rw [hi, Finset.mem_singleton] at hxIJ
        exact hxi hxIJ
  · rintro ⟨hI, hJ, i, j, hij, hiI, hjI, rfl⟩
    refine ⟨hI, hJ, ?_, ?_⟩
    · have h1 : I \ insert j (I.erase i) = {i} := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hxI, hnot⟩
          by_contra hxi
          exact hnot (Or.inr ⟨hxi, hxI⟩)
        · rintro rfl
          exact ⟨hiI, fun h ↦ h.elim hij (fun h' ↦ h'.1 rfl)⟩
      rw [h1, Finset.card_singleton]
    · have h2 : insert j (I.erase i) \ I = {j} := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | ⟨_, hxI⟩, hxnot⟩
          · rfl
          · exact (hxnot hxI).elim
        · rintro rfl
          exact ⟨Or.inl rfl, hjI⟩
      rw [h2, Finset.card_singleton]

private def liftZeroIn {n : ℕ} (F : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  insert 0 (F.map ⟨Fin.succ, Fin.succ_injective n⟩)

private def liftZeroOut {n : ℕ} (F : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  F.map ⟨Fin.succ, Fin.succ_injective n⟩

private lemma preimage_compl_liftZeroIn {n : ℕ} (F : Finset (Fin n)) :
    (liftZeroIn F)ᶜ.preimage Fin.succ (Fin.succ_injective n).injOn = Fᶜ := by
  ext x
  simp [liftZeroIn, Fin.succ_ne_zero]

private lemma preimage_compl_liftZeroOut {n : ℕ} (F : Finset (Fin n)) :
    (liftZeroOut F)ᶜ.preimage Fin.succ (Fin.succ_injective n).injOn = Fᶜ := by
  ext x
  simp [liftZeroOut]

private lemma liftZeroIn_preimage {n : ℕ} {I : Finset (Fin (n + 1))} (h0 : (0 : Fin (n + 1)) ∈ I) :
    liftZeroIn (I.preimage Fin.succ (Fin.succ_injective n).injOn) = I := by
  ext x
  cases x using Fin.cases with
  | zero => simp [liftZeroIn, h0]
  | succ k => simp [liftZeroIn, Fin.succ_ne_zero]

private lemma liftZeroOut_preimage {n : ℕ} {I : Finset (Fin (n + 1))} (h0 : (0 : Fin (n + 1)) ∉ I) :
    liftZeroOut (I.preimage Fin.succ (Fin.succ_injective n).injOn) = I := by
  ext x
  cases x using Fin.cases with
  | zero => simp [liftZeroOut, h0]
  | succ k => simp [liftZeroOut]

private lemma isSubwordFacet_liftZeroIn_iff (cs : CoxeterSystem M W) {a : B} {Q : List B} {w : W}
    (F : Finset (Fin Q.length)) :
    cs.IsSubwordFacet (a :: Q) w (liftZeroIn F) ↔ cs.IsSubwordFacet Q w F := by
  have h0 : (0 : Fin (a :: Q).length) ∉ (liftZeroIn F)ᶜ := by simp [liftZeroIn]
  rw [IsSubwordFacet, IsSubwordFacet, subwordAt_cons_of_notMem h0, preimage_compl_liftZeroIn]

private lemma isSubwordFacet_liftZeroOut_iff (cs : CoxeterSystem M W) {a : B} {Q : List B} {w : W}
    (hd : cs.IsLeftDescent w a) (F : Finset (Fin Q.length)) :
    cs.IsSubwordFacet (a :: Q) w (liftZeroOut F) ↔ cs.IsSubwordFacet Q (cs.simple a * w) F := by
  have h0 : (0 : Fin (a :: Q).length) ∈ (liftZeroOut F)ᶜ := by simp [liftZeroOut]
  rw [IsSubwordFacet, IsSubwordFacet, subwordAt_cons_of_mem h0, preimage_compl_liftZeroOut]
  constructor
  · rintro ⟨hred, hprod⟩
    refine ⟨by simpa using hred.drop 1, ?_⟩
    rw [← hprod, cs.wordProd_cons, cs.simple_mul_simple_cancel_left]
  · rintro ⟨hred, hprod⟩
    exact ⟨cs.isReduced_cons_of_isLeftDescent hd hred hprod,
      by rw [cs.wordProd_cons, hprod, cs.simple_mul_simple_cancel_left]⟩

private lemma adjSubwordFacets_liftZeroIn (cs : CoxeterSystem M W) {a : B} {Q : List B} {w : W}
    {F₁ F₂ : Finset (Fin Q.length)} (h : cs.AdjSubwordFacets Q w F₁ F₂) :
    cs.AdjSubwordFacets (a :: Q) w (liftZeroIn F₁) (liftZeroIn F₂) := by
  rw [adjSubwordFacets_iff_exists_insert_erase] at h ⊢
  obtain ⟨h₁, h₂, i, j, hij, hi, hj, rfl⟩ := h
  refine ⟨(cs.isSubwordFacet_liftZeroIn_iff F₁).mpr h₁,
    (cs.isSubwordFacet_liftZeroIn_iff _).mpr h₂,
    i.succ, j.succ, fun heq ↦ hij (Fin.succ_injective _ heq),
    by simp [liftZeroIn, hi], by simp [liftZeroIn, hj, Fin.succ_ne_zero], ?_⟩
  ext x
  cases x using Fin.cases with
  | zero => simp [liftZeroIn, (Fin.succ_ne_zero i).symm]
  | succ k =>
    simp only [liftZeroIn, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk,
      Fin.succ_ne_zero, false_or, Fin.succ_inj, exists_eq_right, Finset.mem_erase, ne_eq]

private lemma adjSubwordFacets_liftZeroOut (cs : CoxeterSystem M W) {a : B} {Q : List B} {w : W}
    (hd : cs.IsLeftDescent w a) {F₁ F₂ : Finset (Fin Q.length)}
    (h : cs.AdjSubwordFacets Q (cs.simple a * w) F₁ F₂) :
    cs.AdjSubwordFacets (a :: Q) w (liftZeroOut F₁) (liftZeroOut F₂) := by
  rw [adjSubwordFacets_iff_exists_insert_erase] at h ⊢
  obtain ⟨h₁, h₂, i, j, hij, hi, hj, rfl⟩ := h
  refine ⟨(cs.isSubwordFacet_liftZeroOut_iff hd F₁).mpr h₁,
    (cs.isSubwordFacet_liftZeroOut_iff hd _).mpr h₂,
    i.succ, j.succ, fun heq ↦ hij (Fin.succ_injective _ heq),
    by simp [liftZeroOut, hi], by simp [liftZeroOut, hj], ?_⟩
  ext x
  cases x using Fin.cases with
  | zero => simp [liftZeroOut, Fin.succ_ne_zero]
  | succ k => simp [liftZeroOut, Fin.succ_inj]

private lemma reflTransGen_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hf : ∀ x y, r x y → s (f x) (f y)) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen s (f a) (f b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (hf _ _ hbc)

private lemma reflTransGen_adjSubwordFacets_symm {cs : CoxeterSystem M W} {Q : List B} {w : W}
    {I J : Finset (Fin Q.length)} (h : Relation.ReflTransGen (cs.AdjSubwordFacets Q w) I J) :
    Relation.ReflTransGen (cs.AdjSubwordFacets Q w) J I := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head hbc.symm ih

/-- **Unconditional gallery connectivity of subword complexes**: for any Coxeter system `cs`,
any word `Q`, and any element `w`, any two facets of $\Delta_W(Q, w)$ are connected by a finite
sequence of adjacent facet flips. -/
theorem subwordFacets_connected (cs : CoxeterSystem M W) (Q : List B) (w : W)
    {I J : Finset (Fin Q.length)} (hI : cs.IsSubwordFacet Q w I) (hJ : cs.IsSubwordFacet Q w J) :
    Relation.ReflTransGen (cs.AdjSubwordFacets Q w) I J := by
  induction Q generalizing w with
  | nil =>
    have hEq : I = J := by ext x; exact Fin.elim0 x
    subst hEq
    exact Relation.ReflTransGen.refl
  | cons a Q' ih =>
    have hcross : ∀ (A B' : Finset (Fin (a :: Q').length)),
        cs.IsSubwordFacet (a :: Q') w A → cs.IsSubwordFacet (a :: Q') w B' →
        (0 : Fin (a :: Q').length) ∈ A → (0 : Fin (a :: Q').length) ∉ B' →
        Relation.ReflTransGen (cs.AdjSubwordFacets (a :: Q') w) A B' := by
      intro A B' hA hB' h0A h0B'
      set A' := A.preimage Fin.succ (Fin.succ_injective Q'.length).injOn
      set B'' := B'.preimage Fin.succ (Fin.succ_injective Q'.length).injOn
      have hAeq : liftZeroIn A' = A := liftZeroIn_preimage h0A
      have hBeq : liftZeroOut B'' = B' := liftZeroOut_preimage h0B'
      have h0Bc : (0 : Fin (a :: Q').length) ∈ B'ᶜ := Finset.mem_compl.mpr h0B'
      have hda : cs.IsLeftDescent w a := by
        have hred := hB'.1
        have hprod := hB'.2
        rw [subwordAt_cons_of_mem h0Bc] at hred hprod
        exact hprod ▸ hred.isLeftDescent_wordProd_cons
      have hA' : cs.IsSubwordFacet Q' w A' :=
        (cs.isSubwordFacet_liftZeroIn_iff A').mp (hAeq.symm ▸ hA)
      have hB'' : cs.IsSubwordFacet Q' (cs.simple a * w) B'' :=
        (cs.isSubwordFacet_liftZeroOut_iff hda B'').mp (hBeq.symm ▸ hB')
      obtain ⟨r, hr, hprod_r, hred_r⟩ := cs.exchangeCondition hA'.1 (hA'.2.symm ▸ hda)
      set k := A'ᶜ.orderEmbOfFin rfl ⟨r, by simpa using hr⟩
      have hkA' : k ∉ A' := Finset.mem_compl.mp (Finset.orderEmbOfFin_mem A'ᶜ rfl _)
      have hcompl_eq : (insert k A')ᶜ = A'ᶜ.erase k := by
        ext x; simp [Finset.mem_compl, Finset.mem_erase, and_comm]
      have hK' : cs.IsSubwordFacet Q' (cs.simple a * w) (insert k A') := by
        rw [IsSubwordFacet, hcompl_eq, ← subwordAt_erase_eq_eraseIdx hr]
        exact ⟨hred_r, hprod_r.symm.trans (by rw [hA'.2])⟩
      set K := liftZeroOut (insert k A')
      have hK : cs.IsSubwordFacet (a :: Q') w K :=
        (cs.isSubwordFacet_liftZeroOut_iff hda _).mpr hK'
      have hadjAK : cs.AdjSubwordFacets (a :: Q') w A K := by
        rw [adjSubwordFacets_iff_exists_insert_erase]
        refine ⟨hA, hK, 0, k.succ, (Fin.succ_ne_zero k).symm, h0A, ?_, ?_⟩
        · rw [← hAeq]; simp [liftZeroIn, hkA', Fin.succ_ne_zero]
        · rw [← hAeq]
          ext x
          cases x using Fin.cases with
          | zero => simp [K, liftZeroOut, liftZeroIn, Fin.succ_ne_zero]
          | succ y => simp [K, liftZeroOut, liftZeroIn, Fin.succ_ne_zero, Fin.succ_inj]
      have hKB' : Relation.ReflTransGen (cs.AdjSubwordFacets (a :: Q') w) K B' := by
        rw [← hBeq]
        exact reflTransGen_map liftZeroOut
          (fun _ _ h ↦ cs.adjSubwordFacets_liftZeroOut hda h) (ih (cs.simple a * w) hK' hB'')
      exact Relation.ReflTransGen.head hadjAK hKB'
    set I' := I.preimage Fin.succ (Fin.succ_injective Q'.length).injOn
    set J' := J.preimage Fin.succ (Fin.succ_injective Q'.length).injOn
    by_cases h0I : (0 : Fin (a :: Q').length) ∈ I
    · by_cases h0J : (0 : Fin (a :: Q').length) ∈ J
      · have hIeq : liftZeroIn I' = I := liftZeroIn_preimage h0I
        have hJeq : liftZeroIn J' = J := liftZeroIn_preimage h0J
        have hI' : cs.IsSubwordFacet Q' w I' :=
          (cs.isSubwordFacet_liftZeroIn_iff I').mp (hIeq.symm ▸ hI)
        have hJ' : cs.IsSubwordFacet Q' w J' :=
          (cs.isSubwordFacet_liftZeroIn_iff J').mp (hJeq.symm ▸ hJ)
        rw [← hIeq, ← hJeq]
        exact reflTransGen_map liftZeroIn
          (fun _ _ h ↦ cs.adjSubwordFacets_liftZeroIn h) (ih w hI' hJ')
      · exact hcross I J hI hJ h0I h0J
    · by_cases h0J : (0 : Fin (a :: Q').length) ∈ J
      · exact reflTransGen_adjSubwordFacets_symm (hcross J I hJ hI h0J h0I)
      · have h0Ic : (0 : Fin (a :: Q').length) ∈ Iᶜ := Finset.mem_compl.mpr h0I
        have hda : cs.IsLeftDescent w a := by
          have hred := hI.1
          have hprod := hI.2
          rw [subwordAt_cons_of_mem h0Ic] at hred hprod
          exact hprod ▸ hred.isLeftDescent_wordProd_cons
        have hIeq : liftZeroOut I' = I := liftZeroOut_preimage h0I
        have hJeq : liftZeroOut J' = J := liftZeroOut_preimage h0J
        have hI' : cs.IsSubwordFacet Q' (cs.simple a * w) I' :=
          (cs.isSubwordFacet_liftZeroOut_iff hda I').mp (hIeq.symm ▸ hI)
        have hJ' : cs.IsSubwordFacet Q' (cs.simple a * w) J' :=
          (cs.isSubwordFacet_liftZeroOut_iff hda J').mp (hJeq.symm ▸ hJ)
        rw [← hIeq, ← hJeq]
        exact reflTransGen_map liftZeroOut
          (fun _ _ h ↦ cs.adjSubwordFacets_liftZeroOut hda h) (ih (cs.simple a * w) hI' hJ')

/-! ### Unconditional ridge-flip sign theorem for $\tau$ on $\Delta_W(Q, w)$ -/

private lemma subwordAt_split_between {Q : List B} {K : Finset (Fin Q.length)}
    {p q : Fin Q.length} (hpq : p < q) (hpK : p ∉ K) (hqK : q ∉ K) :
    subwordAt Q (insert p K) =
      subwordAt Q (K.filter (· < p)) ++
        (Q[p] :: subwordAt Q (K.filter fun k ↦ p < k ∧ k < q)) ++
        subwordAt Q (K.filter (q < ·)) ∧
    subwordAt Q (insert q K) =
      subwordAt Q (K.filter (· < p)) ++
        (subwordAt Q (K.filter fun k ↦ p < k ∧ k < q) ++ [Q[q]]) ++
        subwordAt Q (K.filter (q < ·)) := by
  set L := K.filter (· < p)
  set M' := K.filter fun k ↦ p < k ∧ k < q
  set R := K.filter (q < ·)
  have hK_parts : K = L ∪ M' ∪ R := by
    ext x
    simp only [L, M', R, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      have hxp : x ≠ p := fun h ↦ hpK (h ▸ hx)
      have hxq : x ≠ q := fun h ↦ hqK (h ▸ hx)
      rcases lt_or_gt_of_ne hxp with hlt | hgt
      · exact Or.inl (Or.inl ⟨hx, hlt⟩)
      · rcases lt_or_gt_of_ne hxq with hlt' | hgt'
        · exact Or.inl (Or.inr ⟨hx, hgt, hlt'⟩)
        · exact Or.inr ⟨hx, hgt'⟩
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> assumption
  have hp_eq : insert p K = (L ∪ ({p} ∪ M')) ∪ R := by
    rw [hK_parts]; ext x; simp [Finset.mem_union, Finset.mem_insert]
  have hq_eq : insert q K = (L ∪ (M' ∪ {q})) ∪ R := by
    rw [hK_parts]; ext x; simp [Finset.mem_union, Finset.mem_insert]
  constructor
  · rw [hp_eq, subwordAt_union_of_lt, subwordAt_union_of_lt, subwordAt_union_of_lt,
      subwordAt_singleton, List.singleton_append]
    · intro a ha b hb; rw [Finset.mem_singleton.mp ha]; exact (Finset.mem_filter.mp hb).2.1
    · intro a ha b hb
      rcases Finset.mem_union.mp hb with hbp | hbM
      · rw [Finset.mem_singleton.mp hbp]; exact (Finset.mem_filter.mp ha).2
      · exact lt_trans (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hbM).2.1
    · intro a ha b hb
      have hbq := (Finset.mem_filter.mp hb).2
      rcases Finset.mem_union.mp ha with haL | haPM
      · exact lt_trans (lt_trans (Finset.mem_filter.mp haL).2 hpq) hbq
      · rcases Finset.mem_union.mp haPM with hap | haM
        · rw [Finset.mem_singleton.mp hap]; exact lt_trans hpq hbq
        · exact lt_trans (Finset.mem_filter.mp haM).2.2 hbq
  · rw [hq_eq, subwordAt_union_of_lt, subwordAt_union_of_lt, subwordAt_union_of_lt,
      subwordAt_singleton]
    · intro a ha b hb; rw [Finset.mem_singleton.mp hb]; exact (Finset.mem_filter.mp ha).2.2
    · intro a ha b hb
      rcases Finset.mem_union.mp hb with hbM | hbq
      · exact lt_trans (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hbM).2.1
      · rw [Finset.mem_singleton.mp hbq]; exact lt_trans (Finset.mem_filter.mp ha).2 hpq
    · intro a ha b hb
      have hbq := (Finset.mem_filter.mp hb).2
      rcases Finset.mem_union.mp ha with haL | haMQ
      · exact lt_trans (lt_trans (Finset.mem_filter.mp haL).2 hpq) hbq
      · rcases Finset.mem_union.mp haMQ with haM | haq
        · exact lt_trans (Finset.mem_filter.mp haM).2.2 hbq
        · rw [Finset.mem_singleton.mp haq]; exact hbq

private lemma tSignRatio_subwordAt_of_adjSubwordFacets_lt (cs : CoxeterSystem M W) {Q : List B}
    {w : W} {I J : Finset (Fin Q.length)} (h : cs.AdjSubwordFacets Q w I J)
    {i j : Fin Q.length} (hi : i ∈ I \ J) (hj : j ∈ J \ I) (hlt : i < j) :
    cs.tSignRatio ⟨subwordAt Q Iᶜ, h.left_facet.isReduced, h.left_facet.wordProd_eq⟩
      ⟨subwordAt Q Jᶜ, h.right_facet.isReduced, h.right_facet.wordProd_eq⟩ =
      (-1 : ℤˣ) ^ (Iᶜ.filter fun k ↦ i < k ∧ k < j).card := by
  have hiI : i ∈ I := (Finset.mem_sdiff.mp hi).1
  have hiJ : i ∉ J := (Finset.mem_sdiff.mp hi).2
  have hjJ : j ∈ J := (Finset.mem_sdiff.mp hj).1
  have hjI : j ∉ I := (Finset.mem_sdiff.mp hj).2
  have hIJ_eq : I \ J = {i} := by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h.2.2.1
    exact (Finset.mem_singleton.mp (hx ▸ hi)) ▸ hx
  have hJI_eq : J \ I = {j} := by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h.2.2.2
    exact (Finset.mem_singleton.mp (hx ▸ hj)) ▸ hx
  set K := Iᶜ ∩ Jᶜ
  have hiK : i ∉ K := fun h' ↦ (Finset.mem_compl.mp (Finset.mem_inter.mp h').1) hiI
  have hjK : j ∉ K := fun h' ↦ (Finset.mem_compl.mp (Finset.mem_inter.mp h').2) hjJ
  have hIc_eq : Iᶜ = insert j K := by
    ext x
    simp only [K, Finset.mem_compl, Finset.mem_insert, Finset.mem_inter]
    refine ⟨fun hxI ↦ ?_, ?_⟩
    · by_cases hxJ : x ∈ J
      · exact Or.inl (Finset.mem_singleton.mp (hJI_eq ▸ Finset.mem_sdiff.mpr ⟨hxJ, hxI⟩))
      · exact Or.inr ⟨hxI, hxJ⟩
    · rintro (rfl | ⟨hxI, _⟩); exacts [hjI, hxI]
  have hJc_eq : Jᶜ = insert i K := by
    ext x
    simp only [K, Finset.mem_compl, Finset.mem_insert, Finset.mem_inter]
    refine ⟨fun hxJ ↦ ?_, ?_⟩
    · by_cases hxI : x ∈ I
      · exact Or.inl (Finset.mem_singleton.mp (hIJ_eq ▸ Finset.mem_sdiff.mpr ⟨hxI, hxJ⟩))
      · exact Or.inr ⟨hxI, hxJ⟩
    · rintro (rfl | ⟨_, hxJ⟩); exacts [hiJ, hxJ]
  obtain ⟨hJc_sub, hIc_sub⟩ := subwordAt_split_between (Q := Q) hlt hiK hjK
  rw [← hJc_eq] at hJc_sub
  rw [← hIc_eq] at hIc_sub
  have hfilt : Iᶜ.filter (fun k ↦ i < k ∧ k < j) = K.filter (fun k ↦ i < k ∧ k < j) := by
    rw [hIc_eq]
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hx, h1, h2⟩ ↦ ⟨hx.resolve_left (fun hxj ↦ lt_irrefl j (hxj ▸ h2)), h1, h2⟩,
      fun ⟨hxK, h1, h2⟩ ↦ ⟨Or.inr hxK, h1, h2⟩⟩
  rw [hfilt, ← length_subwordAt Q (K.filter fun k ↦ i < k ∧ k < j), cs.tSignRatio_symm]
  have h1 : cs.IsReduced (subwordAt Q (K.filter (· < i)) ++
      (Q[i] :: subwordAt Q (K.filter fun k ↦ i < k ∧ k < j)) ++
      subwordAt Q (K.filter (j < ·))) := hJc_sub ▸ h.2.1.1
  have h2 : cs.IsReduced (subwordAt Q (K.filter (· < i)) ++
      (subwordAt Q (K.filter fun k ↦ i < k ∧ k < j) ++ [Q[j]]) ++
      subwordAt Q (K.filter (j < ·))) := hIc_sub ▸ h.1.1
  have heq : cs.wordProd (subwordAt Q (K.filter (· < i)) ++
      (Q[i] :: subwordAt Q (K.filter fun k ↦ i < k ∧ k < j)) ++
      subwordAt Q (K.filter (j < ·))) =
      cs.wordProd (subwordAt Q (K.filter (· < i)) ++
      (subwordAt Q (K.filter fun k ↦ i < k ∧ k < j) ++ [Q[j]]) ++
      subwordAt Q (K.filter (j < ·))) := by
    rw [← hJc_sub, ← hIc_sub, h.2.1.2, h.1.2]
  have hmain := cs.tSignRatio_append_cons_append h1 h2 heq
  have hw_eq : cs.wordProd (subwordAt Q (K.filter (· < i)) ++
      (Q[i] :: subwordAt Q (K.filter fun k ↦ i < k ∧ k < j)) ++
      subwordAt Q (K.filter (j < ·))) = w := by
    rw [← hJc_sub, h.2.1.2]
  subst hw_eq
  convert hmain using 1
  · congr 1 <;> exact Subtype.ext (by assumption)

/-- **Unconditional Ridge-Flip Sign Theorem on $\Delta_W(Q, w)$**: if `I` and `J` are adjacent
facets of $\Delta_W(Q, w)$ with `i ∈ I \ J` and `j ∈ J \ I`, then the relative $T$-sign ratio
between their complement reduced words equals `(-1 : ℤˣ) ^ k`, where `k` is the number of
complement positions in `Iᶜ` strictly between `min i j` and `max i j`. -/
theorem tSignRatio_subwordAt_of_adjSubwordFacets (cs : CoxeterSystem M W) {Q : List B} {w : W}
    {I J : Finset (Fin Q.length)} (h : cs.AdjSubwordFacets Q w I J)
    {i j : Fin Q.length} (hi : i ∈ I \ J) (hj : j ∈ J \ I) :
    cs.tSignRatio ⟨subwordAt Q Iᶜ, h.left_facet.isReduced, h.left_facet.wordProd_eq⟩
      ⟨subwordAt Q Jᶜ, h.right_facet.isReduced, h.right_facet.wordProd_eq⟩ =
      (-1 : ℤˣ) ^ (Iᶜ.filter fun k ↦ min i j < k ∧ k < max i j).card := by
  have hij : i ≠ j := fun heq ↦ (Finset.mem_sdiff.mp hj).2 (heq ▸ (Finset.mem_sdiff.mp hi).1)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
    exact cs.tSignRatio_subwordAt_of_adjSubwordFacets_lt h hi hj hlt
  · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt), cs.tSignRatio_symm,
      cs.tSignRatio_subwordAt_of_adjSubwordFacets_lt h.symm hj hi hgt]
    congr 2
    have hIJ_eq : I \ J = {i} := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h.2.2.1
      exact (Finset.mem_singleton.mp (hx ▸ hi)) ▸ hx
    have hJI_eq : J \ I = {j} := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h.2.2.2
      exact (Finset.mem_singleton.mp (hx ▸ hj)) ▸ hx
    ext k
    simp only [Finset.mem_filter, Finset.mem_compl]
    refine ⟨fun ⟨hkJ, h1, h2⟩ ↦ ⟨fun hkI ↦ ?_, h1, h2⟩,
      fun ⟨hkI, h1, h2⟩ ↦ ⟨fun hkJ ↦ ?_, h1, h2⟩⟩
    · have hki : k = i := Finset.mem_singleton.mp (hIJ_eq ▸ Finset.mem_sdiff.mpr ⟨hkI, hkJ⟩)
      exact lt_irrefl i (hki ▸ h2)
    · have hkj : k = j := Finset.mem_singleton.mp (hJI_eq ▸ Finset.mem_sdiff.mpr ⟨hkJ, hkI⟩)
      exact lt_irrefl j (hkj ▸ h1)

end CoxeterSystem
