module

public import PaperLib.Combinatorics.SimpleGraph.DegenerateMixing

import TauCeti.Combinatorics.SimpleGraph.Bipartite

/-!
# Sudoku Colorings, Uniquely Color Extendable Vertices, and Sudoku Numbers

This module develops extendable partial colorings (`PaperLib.SimpleGraph.IsExtendableColoring`),
Sudoku colorings (`PaperLib.SimpleGraph.IsSudokuColoring`), the Sudoku number
`PaperLib.SimpleGraph.sudokuNumber`, uniquely color extendable (u.c.e.) vertices
(`PaperLib.SimpleGraph.IsUceVertex`), iterative u.c.e. uniqueness criteria, general
degree/neighborhood obstructions to being a Sudoku coloring, exact evaluations for
empty/subsingleton/complete graphs and connected bipartite graphs, and concrete `[Nontrivial]`
witnesses (`cycleGraph 4`, `completeGraph (Fin 3)`, and a 4-vertex 3-chromatic graph with an
uncolored pendant vertex).

All proofs use only standard Lean axioms.

## Main definitions

- `PaperLib.SimpleGraph.IsExtendableColoring`: partial proper colorings extending to a full proper
  coloring of `G`.
- `PaperLib.SimpleGraph.IsSudokuColoring`: partial proper colorings admitting a unique proper
  extension to `G`.
- `PaperLib.SimpleGraph.sudokuNumber`: minimum size of a finite vertex subset admitting a Sudoku
  coloring of `G` in `G.chromaticNumber.toNat` colors.
- `PaperLib.SimpleGraph.IsUceVertex`: uncolored vertices whose color is uniquely forced across all
  proper extensions of an extendable partial coloring.

## Main results

- **Extendable & Sudoku colorings**: `PaperLib.SimpleGraph.isExtendableColoring_def`,
  `PaperLib.SimpleGraph.isExtendableColoring_iff`,
  `PaperLib.SimpleGraph.IsExtendableColoring.congr`,
  `PaperLib.SimpleGraph.IsExtendableColoring.recolorOfEquiv`,
  `PaperLib.SimpleGraph.isSudokuColoring_def`, `PaperLib.SimpleGraph.isSudokuColoring_iff`,
  `PaperLib.SimpleGraph.IsSudokuColoring.isExtendableColoring`,
  `PaperLib.SimpleGraph.IsSudokuColoring.unique_extension`,
  `PaperLib.SimpleGraph.IsSudokuColoring.congr`,
  `PaperLib.SimpleGraph.isSudokuColoring_induce_univ`.
- **Sudoku number & base evaluations**: `PaperLib.SimpleGraph.sudokuNumber_def`,
  `PaperLib.SimpleGraph.sudokuNumber_le`, `PaperLib.SimpleGraph.sudokuNumber_le_of_card_eq`,
  `PaperLib.SimpleGraph.exists_isSudokuColoring_ncard_eq_sudokuNumber`,
  `PaperLib.SimpleGraph.le_sudokuNumber_iff`, `PaperLib.SimpleGraph.sudokuNumber_le_card`,
  `PaperLib.SimpleGraph.Iso.sudokuNumber_eq`,
  `PaperLib.SimpleGraph.sudokuNumber_eq_zero_of_isEmpty`,
  `PaperLib.SimpleGraph.sudokuNumber_eq_zero_of_subsingleton`,
  `PaperLib.SimpleGraph.sudokuNumber_top`,
  `PaperLib.SimpleGraph.Connected.sudokuNumber_eq_one_of_isBipartite`.
- **Uniquely color extendable vertices**: `PaperLib.SimpleGraph.isUceVertex_def`,
  `PaperLib.SimpleGraph.isUceVertex_iff`, `PaperLib.SimpleGraph.IsUceVertex.notMem`,
  `PaperLib.SimpleGraph.IsUceVertex.isExtendableColoring`,
  `PaperLib.SimpleGraph.IsUceVertex.existsUnique_color`,
  `PaperLib.SimpleGraph.isSudokuColoring_of_forall_uce`,
  `PaperLib.SimpleGraph.IsUceVertex.isSudokuColoring_insert_iff`,
  `PaperLib.SimpleGraph.isSudokuColoring_of_uce_chain`,
  `PaperLib.SimpleGraph.isUceVertex_of_colorDominating`,
  `PaperLib.SimpleGraph.isUceVertex_of_uce_neighbors_and_colored`,
  `PaperLib.SimpleGraph.isUceVertex_of_neighbor_subgraph_chromaticNumber`.
- **Sudoku coloring obstructions**:
  `PaperLib.SimpleGraph.not_isSudokuColoring_of_ncard_neighborSet_le`,
  `PaperLib.SimpleGraph.not_isSudokuColoring_of_degree_le`,
  `PaperLib.SimpleGraph.not_isSudokuColoring_of_ncard_neighborSet_eq_one`,
  `PaperLib.SimpleGraph.not_isSudokuColoring_of_adj_ncard_neighborSet_le`,
  `PaperLib.SimpleGraph.not_isSudokuColoring_of_adj_degree_le`.
- **Concrete evaluations**: `PaperLib.SimpleGraph.sudokuNumber_cycleGraph_four`,
  `PaperLib.SimpleGraph.sudokuNumber_top_fin_three`.

## References

- E. S. Mahmoodian, R. Naserasr, and M. Zaker, *Defining sets in vertex colorings of graphs and
  latin rectangles*, Discrete Mathematics **167/168** (1997), 451–460,
  DOI `10.1016/s0012-365x(96)00247-6`.
- F. Harary, S. T. Hedetniemi, and R. W. Robinson, *Uniquely colorable graphs*, Journal of
  Combinatorial Theory **6** (1969), 264–270, DOI `10.1016/s0021-9800(69)80086-4`.
- G. Chartrand and D. P. Geller, *On uniquely colorable planar graphs*, Journal of Combinatorial
  Theory **6** (1969), 271–278, DOI `10.1016/s0021-9800(69)80087-6`.
- G. Chartrand and P. Zhang, *Chromatic Graph Theory*, Chapman and Hall/CRC, 2008,
  DOI `10.1201/9780429438868`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Extendable Colorings and Sudoku Colorings -/

section ExtendableAndSudoku

variable {V W α β : Type*}

/-- A partial proper coloring `C₀ : (G.induce S).Coloring α` is **extendable** in `G` if it is
the restriction `C.induce S` of some proper `α`-coloring `C` of `G`. -/
def IsExtendableColoring (G : SimpleGraph V) {S : Set V} (C₀ : (G.induce S).Coloring α) : Prop :=
  ∃ C : G.Coloring α, C.induce S = C₀

/-- Definitional expansion of `PaperLib.SimpleGraph.IsExtendableColoring`. -/
theorem isExtendableColoring_def (G : SimpleGraph V) {S : Set V}
    (C₀ : (G.induce S).Coloring α) :
    IsExtendableColoring G C₀ = (∃ C : G.Coloring α, C.induce S = C₀) := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsExtendableColoring`. -/
@[grind =]
theorem isExtendableColoring_iff {G : SimpleGraph V} {S : Set V}
    {C₀ : (G.induce S).Coloring α} :
    IsExtendableColoring G C₀ ↔ ∃ C : G.Coloring α, C.induce S = C₀ := Iff.rfl

/-- Extendability transfers along a graph isomorphism `e : G ≃g H` preserving `S ↦ T`. -/
theorem IsExtendableColoring.congr {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Set V} {T : Set W} {C₀ : (G.induce S).Coloring α}
    (h : IsExtendableColoring G C₀) (e : G ≃g H) (he : Set.BijOn e S T) :
    IsExtendableColoring H (C₀.comap (e.induce he).symm.toHom) := by
  obtain ⟨C, rfl⟩ := h
  refine ⟨C.comap e.symm.toHom, ?_⟩
  ext w
  rfl

/-- Extendability is preserved by relabeling colors along an equivalence `g : α ≃ β`. -/
theorem IsExtendableColoring.recolorOfEquiv {G : SimpleGraph V} {S : Set V}
    {C₀ : (G.induce S).Coloring α} (h : IsExtendableColoring G C₀) (g : α ≃ β) :
    IsExtendableColoring G ((G.induce S).recolorOfEquiv g C₀) := by
  obtain ⟨C, rfl⟩ := h
  refine ⟨G.recolorOfEquiv g C, ?_⟩
  ext v
  simp [Coloring.induce_apply]

/-- A partial proper coloring `C₀ : (G.induce S).Coloring α` is a **Sudoku coloring** of `G` if
it admits a unique extension to a proper `α`-coloring of `G`. -/
def IsSudokuColoring (G : SimpleGraph V) {S : Set V} (C₀ : (G.induce S).Coloring α) : Prop :=
  ∃! C : G.Coloring α, C.induce S = C₀

/-- Definitional expansion of `PaperLib.SimpleGraph.IsSudokuColoring`. -/
theorem isSudokuColoring_def (G : SimpleGraph V) {S : Set V} (C₀ : (G.induce S).Coloring α) :
    IsSudokuColoring G C₀ = (∃! C : G.Coloring α, C.induce S = C₀) := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsSudokuColoring`. -/
@[grind =]
theorem isSudokuColoring_iff {G : SimpleGraph V} {S : Set V} {C₀ : (G.induce S).Coloring α} :
    IsSudokuColoring G C₀ ↔ ∃! C : G.Coloring α, C.induce S = C₀ := Iff.rfl

/-- Every Sudoku coloring is extendable. -/
theorem IsSudokuColoring.isExtendableColoring {G : SimpleGraph V} {S : Set V}
    {C₀ : (G.induce S).Coloring α} (h : IsSudokuColoring G C₀) :
    IsExtendableColoring G C₀ :=
  h.exists

/-- Any two extensions of a Sudoku coloring to `G` are equal. -/
theorem IsSudokuColoring.unique_extension {G : SimpleGraph V} {S : Set V}
    {C₀ : (G.induce S).Coloring α} (h : IsSudokuColoring G C₀) {C₁ C₂ : G.Coloring α}
    (h₁ : C₁.induce S = C₀) (h₂ : C₂.induce S = C₀) : C₁ = C₂ := by
  obtain ⟨C, _, huniq⟩ := h
  exact (huniq C₁ h₁).trans (huniq C₂ h₂).symm

private lemma induce_coloringCongr {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Set V} {T : Set W} (e : G ≃g H) (he : Set.BijOn e S T) (g : α ≃ β)
    (C : G.Coloring α) :
    (coloringCongr e g C).induce T = coloringCongr (e.induce he) g (C.induce S) := by
  ext w
  rfl

/-- Being a Sudoku coloring transfers along a graph isomorphism `e : G ≃g H` (with `BijOn e S T`)
and a color equivalence `g : α ≃ β`. -/
theorem IsSudokuColoring.congr {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Set V} {T : Set W} {C₀ : (G.induce S).Coloring α}
    (h : IsSudokuColoring G C₀) (e : G ≃g H) (he : Set.BijOn e S T) (g : α ≃ β) :
    IsSudokuColoring H (coloringCongr (e.induce he) g C₀) := by
  obtain ⟨C, hC, huniq⟩ := h
  refine ⟨coloringCongr e g C, ?_, fun D' hD' ↦ ?_⟩
  · dsimp only
    rw [induce_coloringCongr e he g C, hC]
  · set D : G.Coloring α := (coloringCongr e g).symm D'
    have hD_ind : D.induce S = C₀ := by
      have h1 : coloringCongr (e.induce he) g (D.induce S) = D'.induce T := by
        rw [← induce_coloringCongr e he g D]
        simp [D]
      exact (coloringCongr (e.induce he) g).injective (h1.trans hD')
    have hDC : D = C := huniq D hD_ind
    calc
      D' = coloringCongr e g D := ((coloringCongr e g).apply_symm_apply D').symm
      _ = coloringCongr e g C := congrArg (coloringCongr e g) hDC

/-- Restricting a full coloring `C : G.Coloring α` to `Set.univ` gives a Sudoku coloring. -/
theorem isSudokuColoring_induce_univ {G : SimpleGraph V} (C : G.Coloring α) :
    IsSudokuColoring G (C.induce Set.univ) := by
  refine ⟨C, rfl, fun C' hC' ↦ ?_⟩
  ext v
  have hv := DFunLike.congr_fun hC' ⟨v, Set.mem_univ v⟩
  simpa [Coloring.induce_apply] using hv

end ExtendableAndSudoku

/-! ### 2. Sudoku Number and Base Evaluations -/

section SudokuNumber

variable {V W : Type*}

/-- The **Sudoku number** of `G` is the minimum cardinality of a finite vertex subset `S`
admitting a Sudoku coloring of `G` using `G.chromaticNumber.toNat` colors (or `0` if no finite
Sudoku set exists). -/
noncomputable def sudokuNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ (S : Set V), S.Finite ∧ S.ncard = k ∧
    ∃ C₀ : (G.induce S).Coloring (Fin G.chromaticNumber.toNat), IsSudokuColoring G C₀}

/-- Definitional expansion of `PaperLib.SimpleGraph.sudokuNumber`. -/
theorem sudokuNumber_def (G : SimpleGraph V) :
    sudokuNumber G =
      sInf {k : ℕ | ∃ (S : Set V), S.Finite ∧ S.ncard = k ∧
        ∃ C₀ : (G.induce S).Coloring (Fin G.chromaticNumber.toNat), IsSudokuColoring G C₀} := by
  rfl

/-- Any finite subset `S` admitting a Sudoku coloring using `G.chromaticNumber.toNat` colors
upper-bounds `sudokuNumber G` by `S.ncard`. -/
theorem sudokuNumber_le {G : SimpleGraph V} {S : Set V} (hS : S.Finite)
    {C₀ : (G.induce S).Coloring (Fin G.chromaticNumber.toNat)} (hC₀ : IsSudokuColoring G C₀) :
    sudokuNumber G ≤ S.ncard :=
  Nat.sInf_le ⟨S, hS, rfl, C₀, hC₀⟩

/-- Any finite subset `S` admitting a Sudoku coloring in a palette `α` of size
`G.chromaticNumber.toNat` upper-bounds `sudokuNumber G` by `S.ncard`. -/
theorem sudokuNumber_le_of_card_eq {G : SimpleGraph V} {α : Type*} [Fintype α]
    (hcard : Fintype.card α = G.chromaticNumber.toNat) {S : Set V} (hS : S.Finite)
    {C₀ : (G.induce S).Coloring α} (hC₀ : IsSudokuColoring G C₀) :
    sudokuNumber G ≤ S.ncard := by
  let g : α ≃ Fin G.chromaticNumber.toNat := Fintype.equivFinOfCardEq hcard
  have hC₀' : IsSudokuColoring G (coloringCongr (Iso.refl.induce (Set.bijOn_id S)) g C₀) :=
    hC₀.congr Iso.refl (Set.bijOn_id S) g
  exact sudokuNumber_le hS hC₀'

private lemma sudokuNumber_set_nonempty_of_finite [Finite V] (G : SimpleGraph V) :
    {k : ℕ | ∃ (S : Set V), S.Finite ∧ S.ncard = k ∧
      ∃ C₀ : (G.induce S).Coloring (Fin G.chromaticNumber.toNat),
        IsSudokuColoring G C₀}.Nonempty := by
  obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
  exact ⟨(Set.univ : Set V).ncard, Set.univ, Set.finite_univ, rfl, C.induce Set.univ,
    isSudokuColoring_induce_univ C⟩

/-- Every finite graph attains its Sudoku number on some vertex subset `S`. -/
theorem exists_isSudokuColoring_ncard_eq_sudokuNumber [Finite V] (G : SimpleGraph V) :
    ∃ (S : Set V) (C₀ : (G.induce S).Coloring (Fin G.chromaticNumber.toNat)),
      S.ncard = sudokuNumber G ∧ IsSudokuColoring G C₀ := by
  obtain ⟨S, _, hncard, C₀, hC₀⟩ := Nat.sInf_mem (sudokuNumber_set_nonempty_of_finite G)
  exact ⟨S, C₀, hncard, hC₀⟩

/-- Lower-bound characterization of `sudokuNumber G` for finite graphs. -/
theorem le_sudokuNumber_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ sudokuNumber G ↔
      ∀ (S : Set V) (C₀ : (G.induce S).Coloring (Fin G.chromaticNumber.toNat)),
        IsSudokuColoring G C₀ → k ≤ S.ncard := by
  refine ⟨fun hk S C₀ hC₀ ↦ hk.trans (sudokuNumber_le S.toFinite hC₀), fun h ↦ ?_⟩
  obtain ⟨S, C₀, hncard, hC₀⟩ := exists_isSudokuColoring_ncard_eq_sudokuNumber G
  exact hncard ▸ h S C₀ hC₀

/-- The Sudoku number of a finite graph never exceeds its number of vertices. -/
theorem sudokuNumber_le_card [Finite V] (G : SimpleGraph V) :
    sudokuNumber G ≤ Nat.card V := by
  obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
  have hle := sudokuNumber_le (Set.finite_univ (α := V)) (isSudokuColoring_induce_univ C)
  simpa using hle

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.sudokuNumber`. -/
theorem Iso.sudokuNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    sudokuNumber G = sudokuNumber H := by
  have hchi : G.chromaticNumber.toNat = H.chromaticNumber.toNat :=
    congrArg ENat.toNat (chromaticNumber_congr e)
  have hset :
      {k : ℕ | ∃ (S : Set V), S.Finite ∧ S.ncard = k ∧
        ∃ C₀ : (G.induce S).Coloring (Fin G.chromaticNumber.toNat), IsSudokuColoring G C₀} =
      {k : ℕ | ∃ (T : Set W), T.Finite ∧ T.ncard = k ∧
        ∃ D₀ : (H.induce T).Coloring (Fin H.chromaticNumber.toNat), IsSudokuColoring H D₀} := by
    ext k
    constructor
    · rintro ⟨S, hS, rfl, C₀, hC₀⟩
      refine ⟨e '' S, hS.image e, Set.ncard_image_of_injective S e.injective,
        coloringCongr (e.induce e.injective.injOn.bijOn_image) (finCongr hchi) C₀,
        hC₀.congr e e.injective.injOn.bijOn_image (finCongr hchi)⟩
    · rintro ⟨T, hT, rfl, D₀, hD₀⟩
      refine ⟨e.symm '' T, hT.image e.symm, Set.ncard_image_of_injective T e.symm.injective,
        coloringCongr (e.symm.induce e.symm.injective.injOn.bijOn_image)
          (finCongr hchi.symm) D₀,
        hD₀.congr e.symm e.symm.injective.injOn.bijOn_image (finCongr hchi.symm)⟩
  rw [sudokuNumber_def, sudokuNumber_def, hset]

/-- The Sudoku number of any graph on an empty vertex type is `0`. -/
theorem sudokuNumber_eq_zero_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    sudokuNumber G = 0 := by
  have hle : sudokuNumber G ≤ (∅ : Set V).ncard := by
    refine sudokuNumber_le Set.finite_empty (C₀ := Coloring.ofIsEmpty) ?_
    refine ⟨Coloring.ofIsEmpty, ?_, fun C' _ ↦ Subsingleton.elim _ _⟩
    exact Subsingleton.elim _ _
  simpa using hle

/-- The Sudoku number of any graph on a subsingleton vertex type is `0`. -/
theorem sudokuNumber_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    sudokuNumber G = 0 := by
  have hchi : G.chromaticNumber.toNat ≤ 1 :=
    ENat.toNat_le_of_le_natCast (by simpa using chromaticNumber_le_one_of_subsingleton G)
  have : Subsingleton (Fin G.chromaticNumber.toNat) := Fin.subsingleton_iff_le_one.mpr hchi
  have : Finite V := Finite.of_subsingleton
  obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
  have hsud : IsSudokuColoring G (C.induce (∅ : Set V)) := by
    refine ⟨C, rfl, fun C' _ ↦ ?_⟩
    exact DFunLike.ext C' C fun v ↦ Subsingleton.elim _ _
  have hle := sudokuNumber_le Set.finite_empty hsud
  simpa using hle

/-- The Sudoku number of the complete graph on a finite vertex type `V` is `Fintype.card V - 1`. -/
theorem sudokuNumber_top [Fintype V] :
    sudokuNumber (⊤ : SimpleGraph V) = Fintype.card V - 1 := by
  by_cases hsub : Fintype.card V ≤ 1
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hsub
    rw [sudokuNumber_eq_zero_of_subsingleton]
    omega
  · have hpos : 0 < Fintype.card V := by omega
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
    have hchi : (⊤ : SimpleGraph V).chromaticNumber.toNat = Fintype.card V := by
      simp [chromaticNumber_top]
    apply le_antisymm
    · let C : (⊤ : SimpleGraph V).Coloring V := (⊤ : SimpleGraph V).selfColoring
      let S : Set V := ({v₀}ᶜ : Set V)
      have hsud : IsSudokuColoring (⊤ : SimpleGraph V) (C.induce S) := by
        refine ⟨C, rfl, fun C' hC' ↦ ?_⟩
        have hagree : ∀ v : V, v ≠ v₀ → C' v = C v := fun v hv ↦ by
          have hv' := DFunLike.congr_fun hC' ⟨v, hv⟩
          simpa [Coloring.induce_apply] using hv'
        ext v
        by_cases hv : v = v₀
        · subst hv
          obtain ⟨w, hw⟩ : ∃ w : V, C w = C' v := ⟨C' v, rfl⟩
          have hwv : w = v := by
            by_contra hne
            have hcw : C' w = C w := hagree w hne
            exact hne ((Hom.injective_of_top_hom C') (hcw.trans hw))
          rw [← hw, hwv]
        · exact hagree v hv
      have hcardS : S.ncard = Fintype.card V - 1 := by
        simp [S, Set.ncard_compl]
      exact hcardS ▸ sudokuNumber_le_of_card_eq hchi.symm S.toFinite hsud
    · rw [le_sudokuNumber_iff]
      intro S C₀ hC₀
      have hcompl_sub : Sᶜ.Subsingleton := by
        intro x hx y hy
        by_contra hxy
        obtain ⟨C, hC⟩ := hC₀.isExtendableColoring
        let g : Equiv.Perm (Fin (⊤ : SimpleGraph V).chromaticNumber.toNat) :=
          Equiv.swap (C x) (C y)
        let C' := (⊤ : SimpleGraph V).recolorOfEquiv g C
        have hC' : C'.induce S = C₀ := by
          rw [← hC]
          ext ⟨v, hv⟩
          have hvx : v ≠ x := fun h ↦ hx (h ▸ hv)
          have hvy : v ≠ y := fun h ↦ hy (h ▸ hv)
          have hcvx : C v ≠ C x := (Hom.injective_of_top_hom C).ne hvx
          have hcvy : C v ≠ C y := (Hom.injective_of_top_hom C).ne hvy
          simp [C', Coloring.induce_apply, g, Equiv.swap_apply_of_ne_of_ne hcvx hcvy]
        have heq := hC₀.unique_extension hC' hC
        have hx_eq := DFunLike.congr_fun heq x
        have hcx_ne : C x ≠ C y := (Hom.injective_of_top_hom C).ne hxy
        simp [C', g, Equiv.swap_apply_left] at hx_eq
        exact hcx_ne hx_eq.symm
      have hcompl_le : Sᶜ.ncard ≤ 1 := by
        rw [Set.ncard_eq_toFinset_card Sᶜ Sᶜ.toFinite, Finset.card_le_one]
        intro x hx y hy
        exact hcompl_sub (Sᶜ.toFinite.mem_toFinset.mp hx) (Sᶜ.toFinite.mem_toFinset.mp hy)
      have hsum : S.ncard + Sᶜ.ncard = Fintype.card V := by
        rw [Set.ncard_add_ncard_compl S, Nat.card_eq_fintype_card]
      omega

/-- Every finite connected non-edgeless bipartite graph has Sudoku number `1`. -/
theorem Connected.sudokuNumber_eq_one_of_isBipartite [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hbip : G.IsBipartite) (hne : G ≠ ⊥) :
    sudokuNumber G = 1 := by
  have hchi : G.chromaticNumber = 2 := chromaticNumber_eq_two_iff.mpr ⟨hbip, hne⟩
  have hchi_nat : G.chromaticNumber.toNat = 2 := by simp [hchi]
  obtain ⟨v₀⟩ := hconn.nonempty
  apply le_antisymm
  · obtain ⟨C₂⟩ := hbip
    let C : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv C₂
    have hsud : IsSudokuColoring G (C.induce ({v₀} : Set V)) := by
      refine ⟨C, rfl, fun C' hC' ↦ ?_⟩
      rcases Coloring.eq_or_eq_recolorOfEquiv_boolNot hconn.preconnected C C' with rfl | hflip
      · rfl
      · exfalso
        have hv0 : C' v₀ = C v₀ := by
          simpa [Coloring.induce_apply] using DFunLike.congr_fun hC' ⟨v₀, Set.mem_singleton v₀⟩
        have hflipv0 := DFunLike.congr_fun hflip v₀
        rw [hv0] at hflipv0
        simp only [coe_recolorOfEquiv, RelHom.comp_apply, RelEmbedding.coe_toRelHom,
          Embedding.coe_completeGraph, Equiv.coe_toEmbedding, Equiv.boolNot_apply] at hflipv0
        exact Bool.not_ne_self (C v₀) hflipv0.symm
    have hcard_bool : Fintype.card Bool = G.chromaticNumber.toNat := by simp [hchi_nat]
    simpa using sudokuNumber_le_of_card_eq hcard_bool (Set.finite_singleton v₀) hsud
  · rw [le_sudokuNumber_iff]
    intro S C₀ hC₀
    by_contra! hlt
    have hS0 : S.ncard = 0 := by omega
    have hSe : S = ∅ := (Set.ncard_eq_zero (S.toFinite)).mp hS0
    subst hSe
    obtain ⟨C, hC⟩ := hC₀.isExtendableColoring
    let e : Fin G.chromaticNumber.toNat ≃ Bool := (finCongr hchi_nat).trans finTwoEquiv
    let flip : Equiv.Perm (Fin G.chromaticNumber.toNat) := (e.trans Equiv.boolNot).trans e.symm
    let C' := G.recolorOfEquiv flip C
    have hC' : C'.induce ∅ = C₀ := by
      rw [← hC]
      ext ⟨v, hv⟩
      exact False.elim hv
    have heq := hC₀.unique_extension hC' hC
    have hv0 := DFunLike.congr_fun heq v₀
    have hneq : flip (C v₀) ≠ C v₀ := by
      intro heq'
      have := congrArg e heq'
      simp only [flip, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.boolNot_apply] at this
      exact Bool.not_ne_self _ this
    exact hneq (by simpa [C'] using hv0)

end SudokuNumber

/-! ### 3. Uniquely Color Extendable (u.c.e.) Vertices -/

section UceVertex

variable {V α : Type*}

/-- Given a partial coloring `C₀ : (G.induce S).Coloring α`, a vertex `u ∉ S` is **uniquely color
extendable (u.c.e.)** if `C₀` is extendable and every extension of `C₀` assigns the same color to
`u`. -/
def IsUceVertex (G : SimpleGraph V) {S : Set V} (C₀ : (G.induce S).Coloring α) (u : V) : Prop :=
  u ∉ S ∧ IsExtendableColoring G C₀ ∧
    ∀ C₁ C₂ : G.Coloring α, C₁.induce S = C₀ → C₂.induce S = C₀ → C₁ u = C₂ u

/-- Definitional expansion of `PaperLib.SimpleGraph.IsUceVertex`. -/
theorem isUceVertex_def (G : SimpleGraph V) {S : Set V} (C₀ : (G.induce S).Coloring α) (u : V) :
    IsUceVertex G C₀ u = (u ∉ S ∧ IsExtendableColoring G C₀ ∧
      ∀ C₁ C₂ : G.Coloring α, C₁.induce S = C₀ → C₂.induce S = C₀ → C₁ u = C₂ u) := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsUceVertex`. -/
@[grind =]
theorem isUceVertex_iff {G : SimpleGraph V} {S : Set V} {C₀ : (G.induce S).Coloring α} {u : V} :
    IsUceVertex G C₀ u ↔ u ∉ S ∧ IsExtendableColoring G C₀ ∧
      ∀ C₁ C₂ : G.Coloring α, C₁.induce S = C₀ → C₂.induce S = C₀ → C₁ u = C₂ u := Iff.rfl

/-- A u.c.e. vertex lies outside the precolored set `S`. -/
theorem IsUceVertex.notMem {G : SimpleGraph V} {S : Set V} {C₀ : (G.induce S).Coloring α} {u : V}
    (h : IsUceVertex G C₀ u) : u ∉ S := h.1

/-- The underlying partial coloring of a u.c.e. vertex is extendable. -/
theorem IsUceVertex.isExtendableColoring {G : SimpleGraph V} {S : Set V}
    {C₀ : (G.induce S).Coloring α} {u : V} (h : IsUceVertex G C₀ u) :
    IsExtendableColoring G C₀ := h.2.1

/-- A u.c.e. vertex `u` forces a unique color `c : α` across all proper extensions of `C₀`. -/
theorem IsUceVertex.existsUnique_color {G : SimpleGraph V} {S : Set V}
    {C₀ : (G.induce S).Coloring α} {u : V} (h : IsUceVertex G C₀ u) :
    ∃! c : α, ∀ C : G.Coloring α, C.induce S = C₀ → C u = c := by
  obtain ⟨C, hC⟩ := h.isExtendableColoring
  refine ⟨C u, fun C' hC' ↦ h.2.2 C' C hC' hC, fun c' hc' ↦ (hc' C hC).symm⟩

/-- If every vertex outside `S` is a u.c.e. vertex for `C₀`, then `C₀` is a Sudoku coloring. -/
theorem isSudokuColoring_of_forall_uce {G : SimpleGraph V} {S : Set V}
    {C₀ : (G.induce S).Coloring α} (h : ∀ u ∉ S, IsUceVertex G C₀ u) :
    IsSudokuColoring G C₀ := by
  by_cases hS : ∀ v : V, v ∈ S
  · have hSuniv : S = Set.univ := Set.eq_univ_iff_forall.mpr hS
    subst hSuniv
    let C : G.Coloring α := C₀.comap G.induceUnivIso.symm.toHom
    have hC : C.induce Set.univ = C₀ := by
      ext ⟨v, hv⟩
      rfl
    simpa [← hC] using isSudokuColoring_induce_univ C
  · push Not at hS
    obtain ⟨u, hu⟩ := hS
    obtain ⟨C, hC⟩ := (h u hu).isExtendableColoring
    refine ⟨C, hC, fun C' hC' ↦ ?_⟩
    ext v
    by_cases hv : v ∈ S
    · have h1 := DFunLike.congr_fun hC' ⟨v, hv⟩
      have h2 := DFunLike.congr_fun hC ⟨v, hv⟩
      simpa [Coloring.induce_apply] using h1.trans h2.symm
    · exact (h v hv).2.2 C' C hC' hC

/-- Adding a u.c.e. vertex `u` with its forced color from an extension `C` preserves and reflects
the Sudoku-coloring property. -/
theorem IsUceVertex.isSudokuColoring_insert_iff {G : SimpleGraph V} {S : Set V}
    {C₀ : (G.induce S).Coloring α} {u : V} (h_uce : IsUceVertex G C₀ u)
    {C : G.Coloring α} (hC : C.induce S = C₀) :
    IsSudokuColoring G C₀ ↔ IsSudokuColoring G (C.induce (insert u S)) := by
  constructor
  · intro h_sud
    refine ⟨C, rfl, fun C' hC' ↦ ?_⟩
    have hC'_S : C'.induce S = C₀ := by
      rw [← hC]
      ext ⟨v, hv⟩
      have hv' := DFunLike.congr_fun hC' ⟨v, Set.mem_insert_of_mem u hv⟩
      simpa [Coloring.induce_apply] using hv'
    exact h_sud.unique_extension hC'_S hC
  · intro h_ins
    refine ⟨C, hC, fun C' hC' ↦ ?_⟩
    have hC'_ins : C'.induce (insert u S) = C.induce (insert u S) := by
      ext ⟨v, hv⟩
      rcases Set.mem_insert_iff.mp hv with rfl | hvS
      · simpa [Coloring.induce_apply] using h_uce.2.2 C' C hC' hC
      · have h1 := DFunLike.congr_fun hC' ⟨v, hvS⟩
        have h2 := DFunLike.congr_fun hC ⟨v, hvS⟩
        simpa [Coloring.induce_apply] using h1.trans h2.symm
    exact h_ins.unique_extension hC'_ins rfl

private lemma isSudokuColoring_of_uce_chain_aux {G : SimpleGraph V} (C : G.Coloring α) :
    ∀ (ls : List V) (S : Set V),
      (∀ v : V, v ∉ S → v ∈ ls) →
      (∀ (i : ℕ) (hi : i < ls.length),
        IsUceVertex G (C.induce (S ∪ {v : V | v ∈ ls.take i})) ls[i]) →
      IsSudokuColoring G (C.induce S)
  | [], S, hcover, _ => by
    have hSuniv : S = Set.univ := Set.eq_univ_iff_forall.mpr fun v ↦ by
      by_contra hv
      exact List.not_mem_nil (hcover v hv)
    subst hSuniv
    exact isSudokuColoring_induce_univ C
  | u :: rest, S, hcover, hchain => by
    have hu_raw := hchain 0 (Nat.zero_lt_succ rest.length)
    have hset0 : S ∪ {v : V | v ∈ (u :: rest).take 0} = S := by simp
    have hu : IsUceVertex G (C.induce S) u := by
      rw [hset0] at hu_raw
      exact hu_raw
    have hcover' : ∀ v : V, v ∉ insert u S → v ∈ rest := fun v hv ↦ by
      have hne : v ≠ u := fun h ↦ hv (h ▸ Set.mem_insert u S)
      have hvS : v ∉ S := fun h ↦ hv (Set.mem_insert_of_mem u h)
      exact (List.mem_cons.mp (hcover v hvS)).resolve_left hne
    have hchain' : ∀ (j : ℕ) (hj : j < rest.length),
        IsUceVertex G (C.induce (insert u S ∪ {v : V | v ∈ rest.take j})) rest[j] := by
      intro j hj
      have hj1 : j + 1 < (u :: rest).length := Nat.succ_lt_succ hj
      have hset : insert u S ∪ {v : V | v ∈ rest.take j} =
          S ∪ {v : V | v ∈ (u :: rest).take (j + 1)} := by
        ext v
        simp [Set.mem_union, Set.mem_insert_iff, List.take_succ_cons, List.mem_cons]
        tauto
      rw [hset]
      exact hchain (j + 1) hj1
    have ih := isSudokuColoring_of_uce_chain_aux C rest (insert u S) hcover' hchain'
    exact (hu.isSudokuColoring_insert_iff rfl).mpr ih

/-- **Iterative u.c.e. criterion**: if an extension `C` of `C₀` exists and a list `ls` covering
`V \ S` has each vertex `ls[i]` uniquely color extendable relative to `C` restricted to `S`
together with the preceding vertices `ls.take i`, then `C₀` is a Sudoku coloring. -/
theorem isSudokuColoring_of_uce_chain {G : SimpleGraph V} {S : Set V}
    {C₀ : (G.induce S).Coloring α} {C : G.Coloring α} (hC : C.induce S = C₀)
    (ls : List V) (hcover : ∀ v : V, v ∉ S → v ∈ ls)
    (hchain : ∀ (i : ℕ) (hi : i < ls.length),
      IsUceVertex G (C.induce (S ∪ {v : V | v ∈ ls.take i})) ls[i]) :
    IsSudokuColoring G C₀ := by
  rw [← hC]
  exact isSudokuColoring_of_uce_chain_aux C ls S hcover hchain

/-- If an uncolored vertex `w ∉ S` is color-dominating—every color `c' ≠ c` appears on some
neighbor of `w` in `S` under an extendable coloring `C₀`—then `w` is a u.c.e. vertex. -/
theorem isUceVertex_of_colorDominating {G : SimpleGraph V} {S : Set V}
    {C₀ : (G.induce S).Coloring α} {w : V} (hw : w ∉ S) (hC₀ : IsExtendableColoring G C₀)
    (hdom : ∃ c : α, ∀ c' ≠ c, ∃ v : S, G.Adj w v.1 ∧ C₀ v = c') :
    IsUceVertex G C₀ w := by
  obtain ⟨c, hc⟩ := hdom
  have hforce : ∀ C : G.Coloring α, C.induce S = C₀ → C w = c := by
    intro C hC
    by_contra hne
    obtain ⟨v, hadj, hv⟩ := hc (C w) hne
    have hCv : C v.1 = C w := by
      have := DFunLike.congr_fun hC v
      simpa [Coloring.induce_apply, hv] using this
    exact C.valid hadj hCv.symm
  exact ⟨hw, hC₀, fun C₁ C₂ h₁ h₂ ↦ (hforce C₁ h₁).trans (hforce C₂ h₂).symm⟩

/-- If `w ∉ S` sees, for every color `c' ≠ c`, either a neighbor in `S` colored `c'` or a u.c.e.
neighbor forced to color `c'` across all extensions of `C₀`, then `w` is a u.c.e. vertex. -/
theorem isUceVertex_of_uce_neighbors_and_colored {G : SimpleGraph V} {S : Set V}
    {C₀ : (G.induce S).Coloring α} {w : V} (hw : w ∉ S) (hC₀ : IsExtendableColoring G C₀)
    (hdom : ∃ c : α, ∀ c' ≠ c,
      (∃ v : S, G.Adj w v.1 ∧ C₀ v = c') ∨
      (∃ u, G.Adj w u ∧ IsUceVertex G C₀ u ∧ ∀ C : G.Coloring α, C.induce S = C₀ → C u = c')) :
    IsUceVertex G C₀ w := by
  obtain ⟨c, hc⟩ := hdom
  have hforce : ∀ C : G.Coloring α, C.induce S = C₀ → C w = c := by
    intro C hC
    by_contra hne
    rcases hc (C w) hne with ⟨v, hadj, hv⟩ | ⟨u, hadj, _, hCu⟩
    · have hCv : C v.1 = C w := by
        have := DFunLike.congr_fun hC v
        simpa [Coloring.induce_apply, hv] using this
      exact C.valid hadj hCv.symm
    · exact C.valid hadj (hCu C hC).symm
  exact ⟨hw, hC₀, fun C₁ C₂ h₁ h₂ ↦ (hforce C₁ h₁).trans (hforce C₂ h₂).symm⟩

/-- If `w ∉ S` has a neighbor subset `T ⊆ G.neighborSet w` whose induced subgraph has chromatic
number at least `Fintype.card α - 1`, and some color `i : α` is forbidden on `T` in every
extension of `C₀`, then every extension assigns `i` to `w` and hence `w` is a u.c.e. vertex. -/
theorem isUceVertex_of_neighbor_subgraph_chromaticNumber [Fintype α] {G : SimpleGraph V}
    {S : Set V} {C₀ : (G.induce S).Coloring α} {w : V} (hw : w ∉ S)
    (hC₀ : IsExtendableColoring G C₀) {T : Set V} (hT : T ⊆ G.neighborSet w) {i : α}
    (hchi : (Fintype.card α - 1 : ℕ∞) ≤ (G.induce T).chromaticNumber)
    (havoid : ∀ C : G.Coloring α, C.induce S = C₀ → ∀ u ∈ T, C u ≠ i) :
    IsUceVertex G C₀ w := by
  have hforce : ∀ C : G.Coloring α, C.induce S = C₀ → C w = i := by
    classical
    intro C hC
    by_contra hne
    let β := {a : α // a ≠ C w ∧ a ≠ i}
    let D : (G.induce T).Coloring β :=
      Coloring.mk (fun u ↦ ⟨C u.1, (C.valid (hT u.2)).symm, havoid C hC u.1 u.2⟩)
        fun {u₁ u₂} hadj hEq ↦ C.valid hadj (congrArg Subtype.val hEq)
    have hle : (G.induce T).chromaticNumber ≤ Fintype.card β := D.colorable.chromaticNumber_le
    have hcard_β : Fintype.card β + 2 = Fintype.card α := by
      have hsub : ({C w, i} : Finset α).card = 2 := Finset.card_pair hne
      have hpart : Fintype.card β + ({C w, i} : Finset α).card = Fintype.card α := by
        have hβ : Fintype.card β = (Finset.univ \ ({C w, i} : Finset α)).card := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr ?_
          exact
            { toFun := fun ⟨a, ha⟩ ↦ ⟨a, Finset.mem_sdiff.mpr
                ⟨Finset.mem_univ a, by simp [Finset.mem_insert, Finset.mem_singleton, ha.1, ha.2]⟩⟩
              invFun := fun ⟨a, ha⟩ ↦ ⟨a, by
                have ha' := (Finset.mem_sdiff.mp ha).2
                simpa [Finset.mem_insert, Finset.mem_singleton] using ha'⟩
              left_inv := fun ⟨_, _⟩ ↦ rfl
              right_inv := fun ⟨_, _⟩ ↦ rfl }
        rw [hβ, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
        have hle_univ : ({C w, i} : Finset α).card ≤ Fintype.card α := by
          simpa using Finset.card_le_univ ({C w, i} : Finset α)
        omega
      omega
    have hcast : ((Fintype.card α - 1 : ℕ) : ℕ∞) ≤ (Fintype.card β : ℕ∞) := by
      have h1 : (Fintype.card α : ℕ∞) - 1 ≤ (G.induce T).chromaticNumber := hchi
      have h2' : ((Fintype.card α - 1 : ℕ) : ℕ∞) = (Fintype.card α : ℕ∞) - 1 := by
        rw [ENat.natCast_sub]
        rfl
      rw [h2']
      exact h1.trans hle
    have hnat : Fintype.card α - 1 ≤ Fintype.card β := Nat.cast_le.mp hcast
    omega
  exact ⟨hw, hC₀, fun C₁ C₂ h₁ h₂ ↦ (hforce C₁ h₁).trans (hforce C₂ h₂).symm⟩

end UceVertex

/-! ### 4. General Sudoku Coloring Obstructions -/

section Obstructions

variable {V α : Type*}

private lemma exists_color_ne_of_ncard_lt {G : SimpleGraph V} {k : ℕ}
    (hk : (k : ℕ∞) ≤ G.chromaticNumber) (C : G.Coloring α) {T : Set V}
    (hTfin : T.Finite) (hT : T.ncard < k) :
    ∃ c : α, ∀ u ∈ T, C u ≠ c := by
  by_cases hfin : Finite α
  · have : Fintype α := Fintype.ofFinite α
    have hcard : k ≤ Fintype.card α := by
      have hle : G.chromaticNumber ≤ Fintype.card α := C.colorable.chromaticNumber_le
      exact Nat.cast_le.mp (hk.trans hle)
    classical
    let F : Finset α := (hTfin.image C).toFinset
    have hF : F.card < Fintype.card α := by
      have h1 : F.card = (C '' T).ncard := by
        rw [Set.ncard_eq_toFinset_card (C '' T) (hTfin.image C)]
      have h2 : (C '' T).ncard ≤ T.ncard := Set.ncard_image_le hTfin
      omega
    have hne : (Finset.univ \ F).Nonempty := by
      refine Finset.sdiff_nonempty.mpr fun hsub ↦ ?_
      have hle := Finset.card_le_card hsub
      simp only [Finset.card_univ] at hle
      omega
    obtain ⟨c, hc⟩ := hne
    have hcF : c ∉ F := (Finset.mem_sdiff.mp hc).2
    refine ⟨c, fun u hu hcu ↦ hcF ?_⟩
    exact (Set.Finite.mem_toFinset _).mpr ⟨u, hu, hcu⟩
  · have : Infinite α := not_finite_iff_infinite.mp hfin
    have hdiff : ((Set.univ : Set α) \ C '' T).Infinite :=
      Set.infinite_univ.sdiff (hTfin.image C)
    obtain ⟨c, _, hc⟩ := hdiff.nonempty
    exact ⟨c, fun u hu hcu ↦ hc ⟨u, hu, hcu⟩⟩

private lemma not_isSudokuColoring_of_single_vertex_ncard_lt {G : SimpleGraph V} {S : Set V}
    {C₀ : (G.induce S).Coloring α} {k : ℕ} (hk : (k : ℕ∞) ≤ G.chromaticNumber)
    (hC₀ : IsExtendableColoring G C₀) {v : V} (hv : v ∉ S)
    (hNfin : (G.neighborSet v).Finite) (hN : (G.neighborSet v).ncard + 1 < k) :
    ¬ IsSudokuColoring G C₀ := by
  intro h_sud
  obtain ⟨C, hC⟩ := hC₀
  have hTfin : (insert v (G.neighborSet v)).Finite := hNfin.insert v
  have hTcard : (insert v (G.neighborSet v)).ncard < k := by
    have hle := Set.ncard_insert_le v (G.neighborSet v)
    omega
  obtain ⟨c', hc'⟩ := exists_color_ne_of_ncard_lt hk C hTfin hTcard
  classical
  let C' : G.Coloring α :=
    (isProperColoring_update_of_forall_adj_ne C.isProperColoring v
      (fun u hadj ↦ hc' u (Set.mem_insert_of_mem v hadj))).toColoring
  have hC' : C'.induce S = C₀ := by
    rw [← hC]
    ext ⟨w, hw⟩
    have hne : w ≠ v := fun h ↦ hv (h ▸ hw)
    simp [C', Coloring.induce_apply, Function.update_of_ne hne]
  have heq := h_sud.unique_extension hC' hC
  have hv_eq := DFunLike.congr_fun heq v
  have hcv : C v ≠ c' := hc' v (Set.mem_insert v _)
  simp [C'] at hv_eq
  exact hcv hv_eq.symm

/-- If a finite graph `G` has `2 ≤ G.chromaticNumber.toNat` and an extendable partial coloring
`C₀` on `S` leaves uncolored a vertex `v ∉ S` with at most `G.chromaticNumber.toNat - 2`
neighbors, then `C₀` is not a Sudoku coloring. -/
theorem not_isSudokuColoring_of_ncard_neighborSet_le [Finite V] {G : SimpleGraph V}
    {S : Set V} {C₀ : (G.induce S).Coloring α} (h2 : 2 ≤ G.chromaticNumber.toNat)
    (hC₀ : IsExtendableColoring G C₀) {v : V} (hv : v ∉ S)
    (hdeg : (G.neighborSet v).ncard ≤ G.chromaticNumber.toNat - 2) :
    ¬ IsSudokuColoring G C₀ := by
  have hne_top : G.chromaticNumber ≠ ⊤ := by
    have : Fintype V := Fintype.ofFinite V
    exact (chromaticNumber_le_card.trans_lt (ENat.natCast_lt_top _)).ne
  have hk : (G.chromaticNumber.toNat : ℕ∞) ≤ G.chromaticNumber := by
    rw [ENat.natCast_toNat hne_top]
  exact not_isSudokuColoring_of_single_vertex_ncard_lt hk hC₀ hv (G.neighborSet v).toFinite
    (by omega)

/-- Degree form of `PaperLib.SimpleGraph.not_isSudokuColoring_of_ncard_neighborSet_le`: an
uncolored vertex `v ∉ S` of degree at most `G.chromaticNumber.toNat - 2` prevents `C₀` from being a
Sudoku coloring. -/
theorem not_isSudokuColoring_of_degree_le [Finite V] {G : SimpleGraph V} {S : Set V}
    {C₀ : (G.induce S).Coloring α} (h2 : 2 ≤ G.chromaticNumber.toNat)
    (hC₀ : IsExtendableColoring G C₀) {v : V} [Fintype (G.neighborSet v)] (hv : v ∉ S)
    (hdeg : G.degree v ≤ G.chromaticNumber.toNat - 2) :
    ¬ IsSudokuColoring G C₀ :=
  not_isSudokuColoring_of_ncard_neighborSet_le h2 hC₀ hv (by simpa [G.ncard_neighborSet] using hdeg)

/-- If `3 ≤ G.chromaticNumber` and an extendable partial coloring `C₀` leaves an uncolored
pendant vertex `v ∉ S` (with `(G.neighborSet v).ncard = 1`), then `C₀` is not a Sudoku
coloring. -/
theorem not_isSudokuColoring_of_ncard_neighborSet_eq_one {G : SimpleGraph V} {S : Set V}
    {C₀ : (G.induce S).Coloring α} (h3 : 3 ≤ G.chromaticNumber)
    (hC₀ : IsExtendableColoring G C₀) {v : V} (hv : v ∉ S)
    (hdeg : (G.neighborSet v).ncard = 1) :
    ¬ IsSudokuColoring G C₀ :=
  not_isSudokuColoring_of_single_vertex_ncard_lt (k := 3) h3 hC₀ hv
    (Set.finite_of_ncard_pos (by omega)) (by omega)

/-- If a finite graph `G` has `2 ≤ G.chromaticNumber.toNat` and an extendable partial coloring
`C₀` on `S` leaves uncolored two adjacent vertices `x, y ∉ S`, each having at most
`G.chromaticNumber.toNat - 1` neighbors, then `C₀` is not a Sudoku coloring. -/
theorem not_isSudokuColoring_of_adj_ncard_neighborSet_le [Finite V] {G : SimpleGraph V}
    {S : Set V} {C₀ : (G.induce S).Coloring α} (h2 : 2 ≤ G.chromaticNumber.toNat)
    (hC₀ : IsExtendableColoring G C₀) {x y : V} (hadj : G.Adj x y) (hx : x ∉ S) (hy : y ∉ S)
    (hdx : (G.neighborSet x).ncard ≤ G.chromaticNumber.toNat - 1)
    (hdy : (G.neighborSet y).ncard ≤ G.chromaticNumber.toNat - 1) :
    ¬ IsSudokuColoring G C₀ := by
  intro h_sud
  obtain ⟨C, hC⟩ := hC₀
  have hne_top : G.chromaticNumber ≠ ⊤ := by
    have : Fintype V := Fintype.ofFinite V
    exact (chromaticNumber_le_card.trans_lt (ENat.natCast_lt_top _)).ne
  have hk : (G.chromaticNumber.toNat : ℕ∞) ≤ G.chromaticNumber := by
    rw [ENat.natCast_toNat hne_top]
  let Tx : Set V := insert x (G.neighborSet x \ {y})
  let Ty : Set V := insert y (G.neighborSet y \ {x})
  have hTx_lt : Tx.ncard < G.chromaticNumber.toNat := by
    have hdiff : (G.neighborSet x \ {y}).ncard = (G.neighborSet x).ncard - 1 :=
      Set.ncard_sdiff_singleton_of_mem ((G.mem_neighborSet x y).mpr hadj)
    have hle : Tx.ncard ≤ (G.neighborSet x \ {y}).ncard + 1 :=
      Set.ncard_insert_le x (G.neighborSet x \ {y})
    have hy_mem : 1 ≤ (G.neighborSet x).ncard :=
      (Set.ncard_pos (G.neighborSet x).toFinite).mpr ⟨y, (G.mem_neighborSet x y).mpr hadj⟩
    omega
  have hTy_lt : Ty.ncard < G.chromaticNumber.toNat := by
    have hdiff : (G.neighborSet y \ {x}).ncard = (G.neighborSet y).ncard - 1 :=
      Set.ncard_sdiff_singleton_of_mem ((G.mem_neighborSet y x).mpr hadj.symm)
    have hle : Ty.ncard ≤ (G.neighborSet y \ {x}).ncard + 1 :=
      Set.ncard_insert_le y (G.neighborSet y \ {x})
    have hx_mem : 1 ≤ (G.neighborSet y).ncard :=
      (Set.ncard_pos (G.neighborSet y).toFinite).mpr ⟨x, (G.mem_neighborSet y x).mpr hadj.symm⟩
    omega
  obtain ⟨cx, hcx⟩ := exists_color_ne_of_ncard_lt hk C Tx.toFinite hTx_lt
  obtain ⟨cy, hcy⟩ := exists_color_ne_of_ncard_lt hk C Ty.toFinite hTy_lt
  have hcx_ne : cx ≠ C x := (hcx x (Set.mem_insert x _)).symm
  have hcy_ne : cy ≠ C y := (hcy y (Set.mem_insert y _)).symm
  have hpair : ∃ a b : α, a ≠ b ∧ (a ≠ C x ∨ b ≠ C y) ∧
      (∀ u ∈ G.neighborSet x, u ≠ y → C u ≠ a) ∧
      (∀ u ∈ G.neighborSet y, u ≠ x → C u ≠ b) := by
    have hcx_ok : ∀ u ∈ G.neighborSet x, u ≠ y → C u ≠ cx :=
      fun u hu huy ↦ hcx u (Set.mem_insert_of_mem x ⟨hu, huy⟩)
    have hcy_ok : ∀ u ∈ G.neighborSet y, u ≠ x → C u ≠ cy :=
      fun u hu hux ↦ hcy u (Set.mem_insert_of_mem y ⟨hu, hux⟩)
    have hCx_ok : ∀ u ∈ G.neighborSet x, u ≠ y → C u ≠ C x :=
      fun u hu _ ↦ (C.valid hu).symm
    have hCy_ok : ∀ u ∈ G.neighborSet y, u ≠ x → C u ≠ C y :=
      fun u hu _ ↦ (C.valid hu).symm
    by_cases h1 : cx = C y
    · by_cases h2' : cy = C x
      · exact ⟨C y, C x, (C.valid hadj).symm, Or.inl (C.valid hadj).symm,
          fun u hu huy ↦ h1 ▸ hcx_ok u hu huy, fun u hu hux ↦ h2' ▸ hcy_ok u hu hux⟩
      · exact ⟨C x, cy, Ne.symm h2', Or.inr hcy_ne, hCx_ok, hcy_ok⟩
    · exact ⟨cx, C y, h1, Or.inl hcx_ne, hcx_ok, hCy_ok⟩
  obtain ⟨a, b, hab, hdiff, ha_ok, hb_ok⟩ := hpair
  classical
  let f : V → α := Function.update (Function.update C x a) y b
  have hf_prop : G.IsProperColoring f := by
    intro u v huv
    have hxy : x ≠ y := hadj.ne
    by_cases hux : u = x <;> by_cases huy : u = y <;>
      by_cases hvx : v = x <;> by_cases hvy : v = y
    all_goals try exact (hxy (hux.symm.trans huy)).elim
    all_goals try exact (hxy (hvx.symm.trans hvy)).elim
    all_goals try exact (G.irrefl (hux ▸ hvx ▸ huv)).elim
    all_goals try exact (G.irrefl (huy ▸ hvy ▸ huv)).elim
    · simp [f, hux, hvy, hxy, hab]
    · simp [f, hux, hvx, hvy, hxy, (ha_ok v (hux ▸ huv) hvy).symm]
    · simp [f, huy, hvx, hxy, hab.symm]
    · simp [f, huy, hvx, hvy, (hb_ok v (huy ▸ huv) hvx).symm]
    · simp [f, hux, huy, hvx, hxy, ha_ok u (hvx ▸ huv.symm) huy]
    · simp [f, hux, huy, hvy, hb_ok u (hvy ▸ huv.symm) hux]
    · simp [f, hux, huy, hvx, hvy, C.valid huv]
  let C' : G.Coloring α := hf_prop.toColoring
  have hC' : C'.induce S = C₀ := by
    rw [← hC]
    ext ⟨w, hw⟩
    have hwx : w ≠ x := fun h ↦ hx (h ▸ hw)
    have hwy : w ≠ y := fun h ↦ hy (h ▸ hw)
    simp [C', Coloring.induce_apply, f, hwx, hwy]
  have heq := h_sud.unique_extension hC' hC
  rcases hdiff with hax | hby
  · exact hax (by simpa [C', f, hadj.ne] using DFunLike.congr_fun heq x)
  · exact hby (by simpa [C', f] using DFunLike.congr_fun heq y)

/-- Degree form of `PaperLib.SimpleGraph.not_isSudokuColoring_of_adj_ncard_neighborSet_le`: two
adjacent uncolored vertices `x, y ∉ S` of degrees at most `G.chromaticNumber.toNat - 1` prevent
`C₀` from being a Sudoku coloring. -/
theorem not_isSudokuColoring_of_adj_degree_le [Finite V] {G : SimpleGraph V} {S : Set V}
    {C₀ : (G.induce S).Coloring α} (h2 : 2 ≤ G.chromaticNumber.toNat)
    (hC₀ : IsExtendableColoring G C₀) {x y : V} (hadj : G.Adj x y)
    [Fintype (G.neighborSet x)] [Fintype (G.neighborSet y)] (hx : x ∉ S) (hy : y ∉ S)
    (hdx : G.degree x ≤ G.chromaticNumber.toNat - 1)
    (hdy : G.degree y ≤ G.chromaticNumber.toNat - 1) :
    ¬ IsSudokuColoring G C₀ :=
  not_isSudokuColoring_of_adj_ncard_neighborSet_le h2 hC₀ hadj hx hy
    (by simpa [G.ncard_neighborSet] using hdx) (by simpa [G.ncard_neighborSet] using hdy)

end Obstructions

/-! ### 5. Concrete Witnesses -/

section Witnesses

private def pawGraph : SimpleGraph (Fin 4) where
  Adj u v := (u ≠ v ∧ u.1 < 3 ∧ v.1 < 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ huv ↦ by
    rcases huv with ⟨hne, hu, hv⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hne.symm, hv, hu⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun _ hu ↦ by
    rcases hu with ⟨hne, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne rfl
    · exact absurd (h1.symm.trans h2) (by decide)
    · exact absurd (h1.symm.trans h2) (by decide)⟩

private instance instDecidableRelPawGraphAdj : DecidableRel pawGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u ≠ v ∧ u.1 < 3 ∧ v.1 < 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)))

/-- Concrete witness: the `4`-cycle `cycleGraph 4` has Sudoku number `1`. -/
theorem sudokuNumber_cycleGraph_four : sudokuNumber (cycleGraph 4) = 1 := by
  refine Connected.sudokuNumber_eq_one_of_isBipartite connected_cycleGraph_add_one
    (IsBipartite.cycleGraph_of_even (by decide)) ?_
  intro hbot
  have hadj : (cycleGraph 4).Adj 0 1 := by decide
  rw [hbot] at hadj
  exact hadj

/-- Concrete witness: the complete graph on `Fin 3` has Sudoku number `2`. -/
theorem sudokuNumber_top_fin_three : sudokuNumber (⊤ : SimpleGraph (Fin 3)) = 2 := by
  simpa using sudokuNumber_top (V := Fin 3)

/-- Negative concrete witness on a `4`-vertex `3`-chromatic graph (a triangle on `{0, 1, 2}` with
pendant vertex `3` adjacent to `2`): the extendable `3`-coloring on `{0, 1, 2}` leaves the
pendant vertex `3` uncolored and therefore is not a Sudoku coloring. -/
private theorem exists_not_isSudokuColoring_pendant_witness :
    ∃ (G : SimpleGraph (Fin 4)) (S : Set (Fin 4))
      (C₀ : (G.induce S).Coloring (Fin 3)) (v : Fin 4),
      Nontrivial (Fin 4) ∧ G.chromaticNumber = 3 ∧ IsExtendableColoring G C₀ ∧
      v ∉ S ∧ (G.neighborSet v).ncard = 1 ∧ ¬ IsSudokuColoring G C₀ := by
  let C : pawGraph.Coloring (Fin 3) :=
    Coloring.mk (fun u ↦ ⟨u.1 % 3, Nat.mod_lt _ (by decide)⟩) fun {u v} huv ↦ by
      fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide
  have hchi : pawGraph.chromaticNumber = 3 := by
    apply le_antisymm C.colorable.chromaticNumber_le
    refine le_chromaticNumber_of_pairwise_adj (by simp)
      (fun i : Fin 3 ↦ ⟨i.1, by omega⟩) fun i j hij ↦ ?_
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
  let S : Set (Fin 4) := {0, 1, 2}
  let C₀ := C.induce S
  have hv : (3 : Fin 4) ∉ S := by decide
  have hdeg : (pawGraph.neighborSet 3).ncard = 1 := by
    have hset : pawGraph.neighborSet 3 = {2} := by
      ext w
      fin_cases w <;> decide
    simp [hset]
  refine ⟨pawGraph, S, C₀, 3, inferInstance, hchi, ⟨C, rfl⟩, hv, hdeg, ?_⟩
  exact not_isSudokuColoring_of_ncard_neighborSet_eq_one (by rw [hchi]) ⟨C, rfl⟩ hv hdeg

end Witnesses

end PaperLib.SimpleGraph
