module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.ShrinkReconstruction

/-!
# Finite Generation of Closed Surface Triangulations by Corner Splitting

Every closed surface triangulation `K` is obtained from a combinatorially irreducible closed
surface triangulation `B` of the same Euler characteristic and orientability by applying finitely
many corner splits (`AbstractSimplicialComplex.cornerSplit`), up to simplicial equivalence.

## Main declarations

- `AbstractSimplicialComplex.IsGeneratedByCornerSplits`: inductive closure relation asserting that
  a complex `K` is obtained from a base complex `B` by finitely many corner splits along valid link
  arcs (modulo `SimplicialEquiv`).
- `AbstractSimplicialComplex.IsGeneratedByCornerSplits.refl`,
  `AbstractSimplicialComplex.IsGeneratedByCornerSplits.trans_equiv`,
  `AbstractSimplicialComplex.IsGeneratedByCornerSplits.of_equiv_left`,
  `AbstractSimplicialComplex.IsGeneratedByCornerSplits.trans`,
  `AbstractSimplicialComplex.IsGeneratedByCornerSplits.of_cornerSplit`.
- Preservation along corner-split generation:
  `AbstractSimplicialComplex.IsGeneratedByCornerSplits.isClosedSurfaceTriangulation`,
  `AbstractSimplicialComplex.IsGeneratedByCornerSplits.eulerChar_eq`,
  `AbstractSimplicialComplex.IsGeneratedByCornerSplits.isCombinatoriallyOrientable_iff`,
  `AbstractSimplicialComplex.IsGeneratedByCornerSplits.hasDisjointCables`.
- `IsClosedSurfaceTriangulation.exists_irreducible_isGeneratedByCornerSplits` and
  `IsClosedSurfaceTriangulation.exists_fin_irreducible_isGeneratedByCornerSplits`:
  finite splitting generation from a combinatorially irreducible closed surface triangulation
  (either on a vertex type in the same universe or on `Fin n`).
-/

public section

namespace AbstractSimplicialComplex

universe u v w

/-! ### 1. Inductive corner-split generation relation -/

/-- `IsGeneratedByCornerSplits B K` holds when `K` is obtained from `B` by applying finitely many
corner splits along valid link arcs, up to simplicial equivalence.

The base complex `B` may live in any universe `u`, while `K` and all intermediate complexes live
in universe `v`, allowing finite model bases on `Fin n : Type 0` to generate triangulations on
arbitrary vertex types. -/
inductive IsGeneratedByCornerSplits {κ : Type u} (B : AbstractSimplicialComplex κ) :
    {ι : Type v} → AbstractSimplicialComplex ι → Prop
  | equiv {ι : Type v} {K : AbstractSimplicialComplex ι} :
      Nonempty (B.toPreAbstractSimplicialComplex.SimplicialEquiv K.toPreAbstractSimplicialComplex) →
      IsGeneratedByCornerSplits B K
  | step {α ι : Type v} {M : AbstractSimplicialComplex α} {K : AbstractSimplicialComplex ι}
      {u v₀ w₀ : α} {E₁ : Set (Finset α)} :
      IsGeneratedByCornerSplits B M →
      IsLinkArc (M.vertexLink v₀) u w₀ E₁ →
      Nonempty ((M.cornerSplit u v₀ w₀ E₁).toPreAbstractSimplicialComplex.SimplicialEquiv
        K.toPreAbstractSimplicialComplex) →
      IsGeneratedByCornerSplits B K

namespace IsGeneratedByCornerSplits

/-- Every complex is generated from itself by zero corner splits. -/
theorem refl {ι : Type u} (K : AbstractSimplicialComplex ι) :
    IsGeneratedByCornerSplits K K :=
  .equiv ⟨PreAbstractSimplicialComplex.SimplicialEquiv.refl _⟩

/-- Right-transport of corner-split generation along a simplicial equivalence. -/
theorem trans_equiv {κ : Type u} {ι α : Type v}
    {B : AbstractSimplicialComplex κ} {K : AbstractSimplicialComplex ι}
    {L : AbstractSimplicialComplex α} (h : IsGeneratedByCornerSplits B K)
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex) :
    IsGeneratedByCornerSplits B L := by
  cases h with
  | equiv hBK => exact .equiv ⟨hBK.some.trans e⟩
  | step hBM harc hMK => exact .step hBM harc ⟨hMK.some.trans e⟩

/-- Left-transport of corner-split generation along a simplicial equivalence (potentially changing
the universe of the base complex). -/
theorem of_equiv_left {κ' : Type w} {κ : Type u} {ι : Type v}
    {B' : AbstractSimplicialComplex κ'} {B : AbstractSimplicialComplex κ}
    {K : AbstractSimplicialComplex ι}
    (e : B'.toPreAbstractSimplicialComplex.SimplicialEquiv B.toPreAbstractSimplicialComplex)
    (h : IsGeneratedByCornerSplits B K) :
    IsGeneratedByCornerSplits B' K := by
  induction h with
  | equiv hBK => exact .equiv ⟨e.trans hBK.some⟩
  | step _ harc hMK ih => exact .step ih harc hMK

/-- A single corner split is generated from its input complex. -/
theorem of_cornerSplit {ι : Type u} {K : AbstractSimplicialComplex ι}
    {u v₀ w₀ : ι} {E₁ : Set (Finset ι)} (harc : IsLinkArc (K.vertexLink v₀) u w₀ E₁) :
    IsGeneratedByCornerSplits K (K.cornerSplit u v₀ w₀ E₁) :=
  .step (.refl K) harc ⟨PreAbstractSimplicialComplex.SimplicialEquiv.refl _⟩

/-- Transitivity of corner-split generation. -/
theorem trans {κ : Type u} {α ι : Type v}
    {B : AbstractSimplicialComplex κ} {M : AbstractSimplicialComplex α}
    {K : AbstractSimplicialComplex ι} (hBM : IsGeneratedByCornerSplits B M)
    (hMK : IsGeneratedByCornerSplits M K) :
    IsGeneratedByCornerSplits B K := by
  induction hMK with
  | equiv h => exact hBM.trans_equiv h.some
  | step _ harc hstep ih => exact .step ih harc hstep

/-! ### 2. Invariants preserved along corner-split generation -/

/-- Corner-split generation preserves closed surface triangulations. -/
theorem isClosedSurfaceTriangulation {κ : Type u} {ι : Type v}
    {B : AbstractSimplicialComplex κ} {K : AbstractSimplicialComplex ι}
    (h : IsGeneratedByCornerSplits B K) (hB : B.IsClosedSurfaceTriangulation) :
    K.IsClosedSurfaceTriangulation := by
  induction h with
  | equiv hBK => exact (isClosedSurfaceTriangulation_iff_of_simplicialEquiv hBK.some).mpr hB
  | step _ harc hMK ih =>
      exact (isClosedSurfaceTriangulation_iff_of_simplicialEquiv hMK.some).mpr
        (ih.isClosedSurfaceTriangulation_cornerSplit harc)

/-- Corner-split generation preserves the Euler characteristic of closed surface triangulations. -/
theorem eulerChar_eq {κ : Type u} {ι : Type v}
    {B : AbstractSimplicialComplex κ} {K : AbstractSimplicialComplex ι}
    (h : IsGeneratedByCornerSplits B K) (hB : B.IsClosedSurfaceTriangulation) :
    K.eulerChar = B.eulerChar := by
  induction h with
  | equiv hBK => exact eulerChar_eq_of_simplicialEquiv hBK.some
  | step hBM harc hMK ih =>
      have hM := hBM.isClosedSurfaceTriangulation hB
      rw [eulerChar_eq_of_simplicialEquiv hMK.some, hM.eulerChar_cornerSplit harc, ih]

/-- Corner-split generation preserves combinatorial orientability. -/
theorem isCombinatoriallyOrientable_iff {κ : Type u} {ι : Type v}
    {B : AbstractSimplicialComplex κ} {K : AbstractSimplicialComplex ι}
    (h : IsGeneratedByCornerSplits B K) :
    K.IsCombinatoriallyOrientable ↔ B.IsCombinatoriallyOrientable := by
  induction h with
  | equiv hBK => exact isCombinatoriallyOrientable_iff_of_simplicialEquiv hBK.some
  | step _ harc hMK ih =>
      rw [isCombinatoriallyOrientable_iff_of_simplicialEquiv hMK.some,
        isCombinatoriallyOrientable_cornerSplit_iff harc, ih]

/-- Corner-split generation preserves `HasDisjointCables` on closed surface triangulations. -/
theorem hasDisjointCables {κ : Type u} {ι : Type v}
    {B : AbstractSimplicialComplex κ} {K : AbstractSimplicialComplex ι}
    (h : IsGeneratedByCornerSplits B K) (hB : B.IsClosedSurfaceTriangulation)
    (hdisj : B.HasDisjointCables) :
    K.HasDisjointCables := by
  induction h with
  | equiv hBK => exact (hasDisjointCables_iff_of_simplicialEquiv hBK.some).mpr hdisj
  | step hBM harc hMK ih =>
      have hM := hBM.isClosedSurfaceTriangulation hB
      exact (hasDisjointCables_iff_of_simplicialEquiv hMK.some).mpr
        (hM.hasDisjointCables_cornerSplit ih harc)

end IsGeneratedByCornerSplits

/-! ### 3. Finite generation from combinatorially irreducible bases -/

private lemma natCard_subtype_ne_lt {ι : Type v} [Finite ι] (b : ι) :
    Nat.card {y : ι // y ≠ b} < Nat.card ι := by
  classical
  let _ := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← Fintype.card_congr (Equiv.optionSubtypeNe b), Fintype.card_option]
  exact Nat.lt_succ_self _

/-- Relabeling an `AbstractSimplicialComplex` along an equivalence `e : ι ≃ κ`. -/
private def reindexComplex {ι : Type u} {κ : Type v} (K : AbstractSimplicialComplex ι)
    (e : ι ≃ κ) : AbstractSimplicialComplex κ where
  faces := {τ : Finset κ | τ.map e.symm.toEmbedding ∈ K}
  isRelLowerSet_faces := fun _ hτ ↦
    ⟨Finset.map_nonempty.mp (K.isRelLowerSet_faces hτ).1,
      fun {_} hsub hne ↦ (K.isRelLowerSet_faces hτ).2 (Finset.map_subset_map.mpr hsub)
        (Finset.map_nonempty.mpr hne)⟩
  singleton_mem := fun v ↦ by
    change ({v} : Finset κ).map e.symm.toEmbedding ∈ K.faces
    simpa using K.singleton_mem (e.symm v)

private def reindexComplexEquiv {ι : Type u} {κ : Type v} (K : AbstractSimplicialComplex ι)
    (e : ι ≃ κ) :
    K.toPreAbstractSimplicialComplex.SimplicialEquiv
      (reindexComplex K e).toPreAbstractSimplicialComplex where
  toEquiv := e
  map_mem_iff' σ := by
    change (σ.map e.toEmbedding).map e.symm.toEmbedding ∈ K ↔ σ ∈ K
    rw [Finset.map_map]; convert Iff.rfl; ext x; simp

/-- Every closed surface triangulation `K` is generated by finitely many corner splits from a
combinatorially irreducible closed surface triangulation `B` with the same Euler characteristic and
orientability. -/
theorem IsClosedSurfaceTriangulation.exists_irreducible_isGeneratedByCornerSplits {ι : Type v}
    {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation) :
    ∃ (κ : Type v) (B : AbstractSimplicialComplex κ),
      B.IsClosedSurfaceTriangulation ∧
      B.IsCombinatoriallyIrreducible ∧
      B.eulerChar = K.eulerChar ∧
      (B.IsCombinatoriallyOrientable ↔ K.IsCombinatoriallyOrientable) ∧
      IsGeneratedByCornerSplits B K := by
  suffices h : ∀ (n : ℕ) {α : Type v} (M : AbstractSimplicialComplex α),
      M.IsClosedSurfaceTriangulation → Nat.card α = n →
      ∃ (κ : Type v) (B : AbstractSimplicialComplex κ),
        B.IsClosedSurfaceTriangulation ∧
        B.IsCombinatoriallyIrreducible ∧
        B.eulerChar = M.eulerChar ∧
        (B.IsCombinatoriallyOrientable ↔ M.IsCombinatoriallyOrientable) ∧
        IsGeneratedByCornerSplits B M from
    h (Nat.card ι) K hK rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α M hM hcard
    by_cases hirr : M.IsCombinatoriallyIrreducible
    · exact ⟨α, M, hM, hirr, rfl, Iff.rfl, .refl M⟩
    · have hc_exists : ∃ a b : α, M.IsCombinatorialCable a b := by
        by_contra hno
        exact hirr (isCombinatoriallyIrreducible_iff.mpr fun a b hab ↦ hno ⟨a, b, hab⟩)
      obtain ⟨a, b, hc⟩ := hc_exists
      have hab : a ≠ b := (isCombinatorialCable_iff.mp hc).1.ne
      have _ : Finite α := hM.isSurfaceTriangulation.finite
      have hlt : Nat.card {y : α // y ≠ b} < n := hcard ▸ natCard_subtype_ne_lt b
      have hM' : (M.edgeShrink a b hab).IsClosedSurfaceTriangulation :=
        hM.edgeShrink_of_isCombinatorialCable hab hc
      obtain ⟨u, w, E₁, harc, ⟨e⟩⟩ := hM.exists_cornerSplit_equiv_of_edgeShrink hab hc
      obtain ⟨κ, B, hB, hirrB, _, _, hgenB⟩ :=
        ih (Nat.card {y : α // y ≠ b}) hlt (M.edgeShrink a b hab) hM' rfl
      have hgen : IsGeneratedByCornerSplits B M := .step hgenB harc ⟨e.symm⟩
      exact ⟨κ, B, hB, hirrB, (hgen.eulerChar_eq hB).symm,
        hgen.isCombinatoriallyOrientable_iff.symm, hgen⟩

/-- Every closed surface triangulation `K` is generated by finitely many corner splits from a
combinatorially irreducible closed surface triangulation `B` on `Fin n` with the same Euler
characteristic and orientability. -/
theorem IsClosedSurfaceTriangulation.exists_fin_irreducible_isGeneratedByCornerSplits {ι : Type v}
    {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation) :
    ∃ (n : ℕ) (B : AbstractSimplicialComplex (Fin n)),
      B.IsClosedSurfaceTriangulation ∧
      B.IsCombinatoriallyIrreducible ∧
      B.eulerChar = K.eulerChar ∧
      (B.IsCombinatoriallyOrientable ↔ K.IsCombinatoriallyOrientable) ∧
      IsGeneratedByCornerSplits B K := by
  classical
  obtain ⟨κ, B₀, hB₀, hirr₀, hchi₀, hori₀, hgen₀⟩ :=
    hK.exists_irreducible_isGeneratedByCornerSplits
  have _ : Finite κ := hB₀.isSurfaceTriangulation.finite
  let _ := Fintype.ofFinite κ
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let B := reindexComplex B₀ e
  let eB := reindexComplexEquiv B₀ e
  exact ⟨Fintype.card κ, B,
    (isClosedSurfaceTriangulation_iff_of_simplicialEquiv eB).mpr hB₀,
    (isCombinatoriallyIrreducible_iff_of_simplicialEquiv eB).mpr hirr₀,
    (eulerChar_eq_of_simplicialEquiv eB).trans hchi₀,
    (isCombinatoriallyOrientable_iff_of_simplicialEquiv eB).trans hori₀,
    hgen₀.of_equiv_left eB.symm⟩

end AbstractSimplicialComplex
