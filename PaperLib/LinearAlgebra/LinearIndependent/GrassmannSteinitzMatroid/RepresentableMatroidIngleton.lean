/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Matroid.KinserInequality
public import PaperLib.Combinatorics.Matroid.QPolymatroid.MatroidBridge
public import PaperLib.LinearAlgebra.Charpoly.OrthogonalInvariant

/-!
# Vector Matroid Rank, Orthogonal Dual Rank Identity, Minor Permanence, and Ingleton's Inequality

This module develops four interconnected foundational results linking finite-dimensional linear
algebra, Grassmann–Steinitz exchange, representable matroid minors and duality, and Ingleton's
four-subspace inequality. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

1. **Vector matroid rank, submodularity, and Grassmann–Steinitz basis exchange**: For any family
   `v : α → V` in a module over a division ring `K`, the finite-subset rank function
   `PaperLib.LinearAlgebra.LinearIndependent.vectorMatroidRank` satisfies normalization,
   monotonicity, cardinality bounds, exact characterization of linear independence, invariance under
   injective linear maps, agreement with `(Matroid.vectorMatroid K v Set.univ).rk`, submodularity
   (`vectorMatroidRank_submodular`), and Steinitz basis exchange (`steinitz_basis_exchange`).
2. **Deletion and quotient-projection contraction**: Restricting to `E \ D` preserves rank
   (`vectorMatroidRank_delete_eq`), while projecting modulo `Submodule.span K (v '' (C : Set α))`
   satisfies the exact contraction rank identity `vectorMatroidRank_contract_add`, bridging
   directly to `Matroid.vectorMatroid_contract` and minor permanence
   (`vectorMatroid_minor_isRepresentableOver`).
3. **Orthogonal-complement dual rank identity**: For a subspace `W ≤ (ι → K)` over a field `K`
   on a finite coordinate type `ι` and its canonical dot-product orthogonal complement
   `PaperLib.Matrix.dotOrthogonal W`, the coordinate projection rank
   `PaperLib.LinearAlgebra.LinearIndependent.subspaceCoordRank` satisfies the exact matroid-duality
   rank identity `orthogonalComplement_dualMatroidRank`. When the rows of a matrix `B` span
   `LinearMap.ker A.mulVecLin`, this yields the dual vector matroid identity
   `vectorMatroid_ker_eq_dual_rowSpan`.
4. **Ingleton's four-subspace dimension inequality and the Vámos matroid**: Over any division ring
   `K`, any four finite-dimensional subspaces `A, B, C, D` satisfy
   `ingletonInequality_fourSubspaces`, yielding `ingletonInequality_vectorMatroidRank`,
   `ingletonInequality_isRepresentableOver`, and the direct bridge
   `ingletonInequality_isRepresentableOver_matroid` to `Matroid.IngletonInequality` (without
   assuming `[M.RankFinite]`). Evaluating on `PaperLib.QPolymatroid.vamosMatroid` gives `15 < 16`
   (`vamosMatroid_violates_ingleton`, `not_satisfiesIngleton_vamosMatroid`), proving that the
   Vámos matroid is not representable over any division ring
   (`not_isRepresentableOver_vamosMatroid_anyDivisionRing`).

## Main definitions

* `PaperLib.LinearAlgebra.LinearIndependent.vectorMatroidRank`: finite-subset dimension rank
  function `Module.finrank K ↥(Submodule.span K (v '' (S : Set α)))`.
* `PaperLib.LinearAlgebra.LinearIndependent.subspaceCoordRank`: coordinate projection rank
  `Module.finrank K ↥(Submodule.map (LinearMap.funLeft K K (Subtype.val : S → ι)) W)`.

## Main results

* `PaperLib.LinearAlgebra.LinearIndependent.vectorMatroidRank_eq_card_iff_linearIndepOn`,
  `PaperLib.LinearAlgebra.LinearIndependent.vectorMatroidRank_submodular`,
  `PaperLib.LinearAlgebra.LinearIndependent.steinitz_basis_exchange`: independence
  characterization, submodularity, and Grassmann–Steinitz basis exchange.
* `PaperLib.LinearAlgebra.LinearIndependent.vectorMatroidRank_delete_eq`,
  `PaperLib.LinearAlgebra.LinearIndependent.vectorMatroidRank_contract_add`,
  `PaperLib.LinearAlgebra.LinearIndependent.vectorMatroid_contract_rk_eq`,
  `PaperLib.LinearAlgebra.LinearIndependent.vectorMatroid_minor_isRepresentableOver`: deletion and
  quotient-projection contraction rank laws and minor permanence.
* `PaperLib.LinearAlgebra.LinearIndependent.dotOrthogonal_rowSpan_eq_ker`,
  `PaperLib.LinearAlgebra.LinearIndependent.subspaceCoordRank_rowSpan_eq_vectorMatroidRank`,
  `PaperLib.LinearAlgebra.LinearIndependent.orthogonalComplement_dualMatroidRank`,
  `PaperLib.LinearAlgebra.LinearIndependent.vectorMatroid_ker_eq_dual_rowSpan`: orthogonal
  complement duality for coordinate projections and matrix-kernel vector matroids.
* `PaperLib.LinearAlgebra.LinearIndependent.ingletonInequality_fourSubspaces`,
  `PaperLib.LinearAlgebra.LinearIndependent.ingletonInequality_vectorMatroidRank`,
  `PaperLib.LinearAlgebra.LinearIndependent.ingletonInequality_isRepresentableOver_matroid`,
  `PaperLib.LinearAlgebra.LinearIndependent.vamosMatroid_violates_ingleton`,
  `PaperLib.LinearAlgebra.LinearIndependent.not_satisfiesIngleton_vamosMatroid`,
  `PaperLib.LinearAlgebra.LinearIndependent.not_isRepresentableOver_vamosMatroid_anyDivisionRing`:
  Ingleton's inequality over division rings and universal non-representability of `V₈`.

## References

* [J. Oxley, *Matroid Theory*][oxley2011] (2011), 2nd ed., Oxford University Press, Ch. 1–3 and 6,
  doi:10.1093/acprof:oso/9780198566946.001.0001, ISBN 978-0-19-856694-6.
* A. W. Ingleton, *Representation of matroids*, in *Combinatorial Mathematics and its Applications*
  (Proc. Conf., Oxford, 1969), Academic Press, London, 1971, pp. 149–167.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics,
  Springer, Ch. III (§§1–5), doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

vector matroid, Grassmann–Steinitz exchange, orthogonal duality, Ingleton inequality, Vámos matroid
-/

public section

namespace PaperLib.LinearAlgebra.LinearIndependent

open scoped _root_.Matrix

private lemma finiteDimensional_span_finset {K V α : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] (v : α → V) (S : Finset α) :
    FiniteDimensional K ↥(Submodule.span K (v '' (S : Set α))) :=
  Module.Finite.span_of_finite K ((S.finite_toSet).image v)

/-! ### Section 1: Vector Matroid Rank, Submodularity, and Grassmann–Steinitz Exchange -/

section VectorMatroidRank

/-- The finite-subset rank function of a vector family `v : α → V` over a division ring `K`,
defined as the `K`-dimension of `Submodule.span K (v '' (S : Set α))`. -/
noncomputable def vectorMatroidRank (K : Type*) [DivisionRing K] {V α : Type*}
    [AddCommGroup V] [Module K V] (v : α → V) (S : Finset α) : ℕ :=
  Module.finrank K ↥(Submodule.span K (v '' (S : Set α)))

/-- Definitional unfolding of `vectorMatroidRank`. -/
theorem vectorMatroidRank_def (K : Type*) [DivisionRing K] {V α : Type*}
    [AddCommGroup V] [Module K V] (v : α → V) (S : Finset α) :
    vectorMatroidRank K v S = Module.finrank K ↥(Submodule.span K (v '' (S : Set α))) := by
  rfl

/-- The empty set has vector matroid rank `0`. -/
@[simp]
theorem vectorMatroidRank_empty (K : Type*) [DivisionRing K] {V α : Type*}
    [AddCommGroup V] [Module K V] (v : α → V) :
    vectorMatroidRank K v ∅ = 0 := by
  rw [vectorMatroidRank_def, Finset.coe_empty, Set.image_empty, Submodule.span_empty, finrank_bot]

/-- A nonzero vector spans a `1`-dimensional subspace, hence has rank `1`. -/
theorem vectorMatroidRank_singleton_of_ne_zero (K : Type*) [DivisionRing K] {V α : Type*}
    [AddCommGroup V] [Module K V] {v : α → V} {a : α} (ha : v a ≠ 0) :
    vectorMatroidRank K v {a} = 1 := by
  rw [vectorMatroidRank_def, Finset.coe_singleton, Set.image_singleton]
  exact finrank_span_singleton ha

/-- A zero vector spans the trivial subspace, hence has rank `0`. -/
@[simp]
theorem vectorMatroidRank_singleton_zero (K : Type*) [DivisionRing K] {V α : Type*}
    [AddCommGroup V] [Module K V] {v : α → V} {a : α} (ha : v a = 0) :
    vectorMatroidRank K v {a} = 0 := by
  rw [vectorMatroidRank_def, Finset.coe_singleton, Set.image_singleton, ha,
    Submodule.span_zero_singleton, finrank_bot]

/-- Vector matroid rank is monotone with respect to subset inclusion. -/
@[gcongr]
theorem vectorMatroidRank_mono (K : Type*) [DivisionRing K] {V α : Type*}
    [AddCommGroup V] [Module K V] (v : α → V) {S T : Finset α} (hST : S ⊆ T) :
    vectorMatroidRank K v S ≤ vectorMatroidRank K v T := by
  have : FiniteDimensional K ↥(Submodule.span K (v '' (T : Set α))) :=
    finiteDimensional_span_finset v T
  rw [vectorMatroidRank_def, vectorMatroidRank_def]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hST)))

/-- The vector matroid rank of a finite set `S` is at most `S.card`. -/
theorem vectorMatroidRank_le_card (K : Type*) [DivisionRing K] {V α : Type*}
    [AddCommGroup V] [Module K V] (v : α → V) (S : Finset α) :
    vectorMatroidRank K v S ≤ S.card := by
  rw [vectorMatroidRank_def, Set.image_eq_range]
  exact (finrank_range_le_card (R := K) (fun x : S ↦ v x.1)).trans_eq (Fintype.card_coe S)

/-- A finite subset `S` has vector matroid rank equal to `S.card` if and only if `v` is linearly
independent on `S`. -/
theorem vectorMatroidRank_eq_card_iff_linearIndepOn (K : Type*) [DivisionRing K] {V α : Type*}
    [AddCommGroup V] [Module K V] (v : α → V) (S : Finset α) :
    vectorMatroidRank K v S = S.card ↔ LinearIndepOn K v (S : Set α) := by
  rw [vectorMatroidRank_def, Set.image_eq_range, LinearIndepOn,
    linearIndependent_iff_card_eq_finrank_span (R := K) (b := fun x : (S : Set α) ↦ v x.1),
    Set.finrank, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset, eq_comm]

/-- Composing a vector family with an injective linear map preserves its vector matroid rank. -/
theorem vectorMatroidRank_comp_injective (K : Type*) [DivisionRing K] {V W α : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (hf : Function.Injective f) (v : α → V) (S : Finset α) :
    vectorMatroidRank K (f ∘ v) S = vectorMatroidRank K v S := by
  rw [vectorMatroidRank_def, vectorMatroidRank_def, Set.image_comp, ← Submodule.map_span]
  exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective f hf _).symm

/-- Agreement between `vectorMatroidRank` and the matroid rank function of
`Matroid.vectorMatroid K v Set.univ`. -/
theorem vectorMatroidRank_eq_matroid_rk (K : Type*) [DivisionRing K] {V α : Type*}
    [AddCommGroup V] [Module K V] (v : α → V) (S : Finset α) :
    vectorMatroidRank K v S = (Matroid.vectorMatroid K v Set.univ).rk (S : Set α) := by
  have : Module.Finite K ↥(Submodule.span K (v '' ((S : Set α) ∩ Set.univ))) := by
    rw [Set.inter_univ]
    exact finiteDimensional_span_finset v S
  rw [Matroid.vectorMatroid_rk_eq_finrank K v Set.univ (S : Set α), Set.inter_univ,
    vectorMatroidRank_def]

/-- **Submodularity of Vector Matroid Rank**: over any division ring `K`,
`r(S ∪ T) + r(S ∩ T) ≤ r(S) + r(T)` for all finite subsets `S, T : Finset α`. -/
theorem vectorMatroidRank_submodular (K : Type*) [DivisionRing K] {V α : Type*}
    [AddCommGroup V] [Module K V] [DecidableEq α] (v : α → V) (S T : Finset α) :
    vectorMatroidRank K v (S ∪ T) + vectorMatroidRank K v (S ∩ T) ≤
      vectorMatroidRank K v S + vectorMatroidRank K v T := by
  have : FiniteDimensional K ↥(Submodule.span K (v '' (S : Set α))) :=
    finiteDimensional_span_finset v S
  have : FiniteDimensional K ↥(Submodule.span K (v '' (T : Set α))) :=
    finiteDimensional_span_finset v T
  have hsup :
      Submodule.span K (v '' ((S ∪ T : Finset α) : Set α)) =
        Submodule.span K (v '' (S : Set α)) ⊔ Submodule.span K (v '' (T : Set α)) := by
    rw [Finset.coe_union, Set.image_union, Submodule.span_union]
  have hinf :
      Submodule.span K (v '' ((S ∩ T : Finset α) : Set α)) ≤
        Submodule.span K (v '' (S : Set α)) ⊓ Submodule.span K (v '' (T : Set α)) :=
    le_inf
      (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_left)))
      (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_right)))
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span K (v '' (S : Set α))) (Submodule.span K (v '' (T : Set α)))
  have hmono :
      Module.finrank K ↥(Submodule.span K (v '' ((S ∩ T : Finset α) : Set α))) ≤
        Module.finrank K ↥(Submodule.span K (v '' (S : Set α)) ⊓
          Submodule.span K (v '' (T : Set α))) :=
    Submodule.finrank_mono hinf
  rw [vectorMatroidRank_def, vectorMatroidRank_def, vectorMatroidRank_def, vectorMatroidRank_def,
    hsup]
  omega

/-- **Grassmann–Steinitz Basis Exchange**: if `B₁` is a finite linearly independent index set
spanning the same `K`-subspace as a finite index set `B₂` (in particular, when both `B₁` and `B₂`
are bases of the same subspace) and `a ∈ B₁ \ B₂`, then there exists `b ∈ B₂ \ B₁` such that
`insert b (B₁.erase a)` is linearly independent and spans the same subspace. -/
theorem steinitz_basis_exchange {K : Type*} [DivisionRing K] {V α : Type*}
    [AddCommGroup V] [Module K V] [DecidableEq α] {v : α → V} {B₁ B₂ : Finset α}
    (hB₁ : LinearIndepOn K v (B₁ : Set α))
    (hspan : Submodule.span K (v '' (B₁ : Set α)) = Submodule.span K (v '' (B₂ : Set α)))
    {a : α} (ha : a ∈ B₁ \ B₂) :
    ∃ b ∈ B₂ \ B₁,
      LinearIndepOn K v ((insert b (B₁.erase a) : Finset α) : Set α) ∧
      Submodule.span K (v '' ((insert b (B₁.erase a) : Finset α) : Set α)) =
        Submodule.span K (v '' (B₁ : Set α)) := by
  have ha₁ : a ∈ B₁ := (Finset.mem_sdiff.mp ha).1
  have ha₂ : a ∉ B₂ := (Finset.mem_sdiff.mp ha).2
  set U : Submodule K V := Submodule.span K (v '' ((B₁.erase a : Finset α) : Set α))
  set W : Submodule K V := Submodule.span K (v '' (B₁ : Set α))
  -- Step 1: Show `v a ∉ U`, then locate a pivot `b ∈ B₂ \ B₁` with `v b ∉ U`.
  have hva_notMem : v a ∉ U := by
    have hli : LinearIndepOn K v (insert a ((B₁.erase a : Finset α) : Set α)) := by
      rw [← Finset.coe_insert, Finset.insert_erase ha₁]
      exact hB₁
    have hnot : a ∉ ((B₁.erase a : Finset α) : Set α) := by simp
    exact ((linearIndepOn_insert hnot).mp hli).2
  have hex : ∃ b ∈ B₂ \ B₁, v b ∉ U := by
    by_contra hno
    push Not at hno
    have hB₂_le : Submodule.span K (v '' (B₂ : Set α)) ≤ U := by
      rw [Submodule.span_le]
      rintro _ ⟨b, hb₂, rfl⟩
      by_cases hb₁ : b ∈ B₁
      · have hba : b ≠ a := fun h ↦ ha₂ (h ▸ hb₂)
        exact Submodule.subset_span ⟨b, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hba, hb₁⟩), rfl⟩
      · exact hno b (Finset.mem_sdiff.mpr ⟨hb₂, hb₁⟩)
    have hvaW : v a ∈ W := Submodule.subset_span ⟨a, ha₁, rfl⟩
    rw [hspan] at hvaW
    exact hva_notMem (hB₂_le hvaW)
  rcases hex with ⟨b, hb_sdiff, hvb_notMem⟩
  have hb₂ : b ∈ B₂ := (Finset.mem_sdiff.mp hb_sdiff).1
  have hb₁ : b ∉ B₁ := (Finset.mem_sdiff.mp hb_sdiff).2
  -- Step 2: Adjoining `b` to `B₁.erase a` preserves linear independence and keeps span inside `W`.
  have hb_not_erase : b ∉ ((B₁.erase a : Finset α) : Set α) := by simp [hb₁]
  have hli_erase : LinearIndepOn K v ((B₁.erase a : Finset α) : Set α) :=
    hB₁.mono (Finset.coe_subset.mpr (Finset.erase_subset a B₁))
  have hli_new : LinearIndepOn K v ((insert b (B₁.erase a) : Finset α) : Set α) := by
    rw [Finset.coe_insert]
    exact (linearIndepOn_insert hb_not_erase).mpr ⟨hli_erase, hvb_notMem⟩
  have hle_W : Submodule.span K (v '' ((insert b (B₁.erase a) : Finset α) : Set α)) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx_er
    · rw [hspan]
      exact Submodule.subset_span ⟨x, hb₂, rfl⟩
    · exact Submodule.subset_span ⟨x, Finset.mem_of_mem_erase hx_er, rfl⟩
  -- Step 3: Equal finite dimension forces span equality.
  have : FiniteDimensional K ↥W := finiteDimensional_span_finset v B₁
  have hcard_eq : (insert b (B₁.erase a)).card = B₁.card := by
    rw [Finset.card_insert_of_notMem (by simp [hb₁]), Finset.card_erase_of_mem ha₁]
    exact Nat.sub_add_cancel (Finset.one_le_card.mpr ⟨a, ha₁⟩)
  have hrank_new :
      Module.finrank K ↥(Submodule.span K (v '' ((insert b (B₁.erase a) : Finset α) : Set α))) =
        Module.finrank K ↥W := by
    have h1 :=
      (vectorMatroidRank_eq_card_iff_linearIndepOn K v (insert b (B₁.erase a))).mpr hli_new
    have h2 := (vectorMatroidRank_eq_card_iff_linearIndepOn K v B₁).mpr hB₁
    rw [vectorMatroidRank_def] at h1 h2
    exact h1.trans (hcard_eq.trans h2.symm)
  exact ⟨b, hb_sdiff, hli_new, Submodule.eq_of_le_of_finrank_eq hle_W hrank_new⟩

end VectorMatroidRank

/-! ### Section 2: Closure under Deletion and Quotient-Projection Contraction -/

section Minors

/-- Deletion of a subset `D` from a vector matroid leaves the rank of every finite subset
`S ⊆ E \ D` equal to `vectorMatroidRank K v S`. -/
theorem vectorMatroidRank_delete_eq (K : Type*) [DivisionRing K] {V α : Type*}
    [AddCommGroup V] [Module K V] (v : α → V) (E D : Set α) (S : Finset α)
    (hS : (S : Set α) ⊆ E \ D) :
    ((Matroid.vectorMatroid K v E).delete D).rk (S : Set α) = vectorMatroidRank K v S := by
  rw [Matroid.vectorMatroid_delete]
  have hinter : (S : Set α) ∩ (E \ D) = (S : Set α) := Set.inter_eq_self_of_subset_left hS
  have : Module.Finite K ↥(Submodule.span K (v '' ((S : Set α) ∩ (E \ D)))) := by
    rw [hinter]
    exact finiteDimensional_span_finset v S
  rw [Matroid.vectorMatroid_rk_eq_finrank, hinter, vectorMatroidRank_def]

/-- **Quotient-Projection Contraction Rank Identity**: projecting `v` modulo the span of `C`
satisfies `r(q ∘ v, S) + r(v, C) = r(v, S ∪ C)` for all finite subsets `C, S : Finset α`. -/
theorem vectorMatroidRank_contract_add (K : Type*) [DivisionRing K] {V α : Type*}
    [AddCommGroup V] [Module K V] [DecidableEq α] (v : α → V) (C S : Finset α) :
    vectorMatroidRank K (Submodule.mkQ (Submodule.span K (v '' (C : Set α))) ∘ v) S +
      vectorMatroidRank K v C = vectorMatroidRank K v (S ∪ C) := by
  set W_C : Submodule K V := Submodule.span K (v '' (C : Set α))
  set W_SC : Submodule K V := Submodule.span K (v '' ((S ∪ C : Finset α) : Set α))
  have : FiniteDimensional K ↥W_SC := finiteDimensional_span_finset v (S ∪ C)
  let f : W_SC →ₗ[K] (V ⧸ W_C) := W_C.mkQ.comp W_SC.subtype
  -- Step 1: Identify `LinearMap.range f` with the span of `(W_C.mkQ ∘ v) '' S`.
  have hrange : LinearMap.range f = Submodule.span K ((W_C.mkQ ∘ v) '' (S : Set α)) := by
    apply le_antisymm
    · rintro _ ⟨⟨u, hu⟩, rfl⟩
      have hmap : W_C.mkQ u ∈ Submodule.map W_C.mkQ W_SC := ⟨u, hu, rfl⟩
      have hSC_eq : W_SC = Submodule.span K (v '' (S : Set α)) ⊔ W_C := by
        simp [W_SC, W_C, Finset.coe_union, Set.image_union, Submodule.span_union]
      have hWC_zero : Submodule.map W_C.mkQ W_C = ⊥ :=
        eq_bot_iff.mpr fun _ ⟨_, hy, hxy⟩ ↦
          hxy ▸ (Submodule.Quotient.mk_eq_zero W_C).mpr hy
      rw [hSC_eq, Submodule.map_sup, Submodule.map_span, ← Set.image_comp, hWC_zero,
        sup_bot_eq] at hmap
      exact hmap
    · rw [Submodule.span_le]
      rintro _ ⟨a, haS, rfl⟩
      refine ⟨⟨v a, Submodule.subset_span ⟨a, ?_, rfl⟩⟩, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_union_left C (Finset.mem_coe.mp haS))
  -- Step 2: Identify `LinearMap.ker f` with `W_C` and apply rank-nullity to `f`.
  have hWC_le : W_C ≤ W_SC :=
    Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_right))
  have hker_eq : Module.finrank K ↥(LinearMap.ker f) = Module.finrank K ↥W_C :=
    LinearEquiv.finrank_eq
      { toFun := fun x ↦ ⟨x.1.1, (Submodule.Quotient.mk_eq_zero W_C).mp x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, hWC_le y.2⟩, (Submodule.Quotient.mk_eq_zero W_C).mpr y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker_eq] at hrn
  simpa only [vectorMatroidRank_def, W_C, W_SC] using hrn

/-- Subtraction form of the quotient-projection contraction rank identity. -/
theorem vectorMatroidRank_contract_eq_sub (K : Type*) [DivisionRing K] {V α : Type*}
    [AddCommGroup V] [Module K V] [DecidableEq α] (v : α → V) (C S : Finset α) :
    vectorMatroidRank K (Submodule.mkQ (Submodule.span K (v '' (C : Set α))) ∘ v) S =
      vectorMatroidRank K v (S ∪ C) - vectorMatroidRank K v C := by
  have h := vectorMatroidRank_contract_add K v C S
  omega

/-- Agreement between the matroid contraction rank `((vectorMatroid K v Set.univ).contract C).rk S`
and the quotient-projected `vectorMatroidRank` for disjoint finite sets `S` and `C`. -/
theorem vectorMatroid_contract_rk_eq (K : Type*) [DivisionRing K] {V α : Type*}
    [AddCommGroup V] [Module K V] (v : α → V) (C S : Finset α)
    (hdisj : Disjoint S C) :
    ((Matroid.vectorMatroid K v Set.univ).contract (C : Set α)).rk (S : Set α) =
      vectorMatroidRank K (Submodule.mkQ (Submodule.span K (v '' (C : Set α))) ∘ v) S := by
  rw [Matroid.vectorMatroid_contract, Set.inter_univ]
  have hSsub : (S : Set α) ⊆ Set.univ \ (C : Set α) :=
    fun _ hx ↦ ⟨trivial, Finset.disjoint_left.mp hdisj hx⟩
  have hinter : (S : Set α) ∩ (Set.univ \ (C : Set α)) = (S : Set α) :=
    Set.inter_eq_self_of_subset_left hSsub
  set q := Submodule.mkQ (Submodule.span K (v '' (C : Set α)))
  have : Module.Finite K
      ↥(Submodule.span K ((q ∘ v) '' ((S : Set α) ∩ (Set.univ \ (C : Set α))))) := by
    rw [hinter]
    exact finiteDimensional_span_finset (q ∘ v) S
  rw [Matroid.vectorMatroid_rk_eq_finrank, hinter, vectorMatroidRank_def]

/-- Every minor of a vector matroid over a division ring `K` is `K`-representable. -/
theorem vectorMatroid_minor_isRepresentableOver (K : Type*) [DivisionRing K] {V α : Type*}
    [AddCommGroup V] [Module K V] (v : α → V) (E : Set α) {N : Matroid α}
    (hN : N ≤m Matroid.vectorMatroid K v E) :
    N.IsRepresentableOver K :=
  (Matroid.vectorMatroid_isRepresentableOver K v E).minor hN

end Minors

/-! ### Section 3: Orthogonal-Complement Subspaces and Dual Matroid Rank Identity -/

section OrthogonalDual

private lemma dotOrthogonal_sup {K ι : Type*} [CommSemiring K] [Fintype ι]
    (W₁ W₂ : Submodule K (ι → K)) :
    PaperLib.Matrix.dotOrthogonal (W₁ ⊔ W₂) =
      PaperLib.Matrix.dotOrthogonal W₁ ⊓ PaperLib.Matrix.dotOrthogonal W₂ := by
  ext x
  simp only [PaperLib.Matrix.mem_dotOrthogonal_iff, Submodule.mem_inf, Submodule.mem_sup]
  constructor
  · intro hx
    exact ⟨fun w hw ↦ hx w ⟨w, hw, 0, Submodule.zero_mem _, add_zero w⟩,
      fun w hw ↦ hx w ⟨0, Submodule.zero_mem _, w, hw, zero_add w⟩⟩
  · rintro ⟨hx₁, hx₂⟩ w ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    rw [dotProduct_add, hx₁ w₁ hw₁, hx₂ w₂ hw₂, add_zero]

/-- For a matrix `A : Matrix (Fin k) ι K`, the canonical dot-product orthogonal complement
`PaperLib.Matrix.dotOrthogonal` of its row space equals `LinearMap.ker A.mulVecLin`. -/
theorem dotOrthogonal_rowSpan_eq_ker {K ι : Type*} [CommRing K] [Fintype ι] {k : ℕ}
    (A : Matrix (Fin k) ι K) :
    PaperLib.Matrix.dotOrthogonal (Submodule.span K (Set.range A.row)) =
      LinearMap.ker A.mulVecLin := by
  ext x
  rw [PaperLib.Matrix.mem_dotOrthogonal_iff, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hx
    ext i
    rw [Matrix.mulVec, dotProduct_comm]
    exact hx (A.row i) (Submodule.subset_span ⟨i, rfl⟩)
  · intro hx w hw
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [dotProduct_add, h₁, h₂, add_zero])
      (fun r _ _ h ↦ by rw [dotProduct_smul, h, smul_zero]) hw
    rintro _ ⟨i, rfl⟩
    rw [dotProduct_comm]
    exact congrFun hx i

/-- The coordinate projection rank of a subspace `W ≤ (ι → K)` onto a coordinate subset
`S : Finset ι`. -/
noncomputable def subspaceCoordRank {K ι : Type*} [DivisionRing K]
    (W : Submodule K (ι → K)) (S : Finset ι) : ℕ :=
  Module.finrank K ↥(Submodule.map (LinearMap.funLeft K K (Subtype.val : S → ι)) W)

/-- Definitional unfolding of `subspaceCoordRank`. -/
theorem subspaceCoordRank_def {K ι : Type*} [DivisionRing K]
    (W : Submodule K (ι → K)) (S : Finset ι) :
    subspaceCoordRank W S =
      Module.finrank K ↥(Submodule.map (LinearMap.funLeft K K (Subtype.val : S → ι)) W) := by
  rfl

/-- Projecting onto the empty set of coordinates gives rank `0`. -/
@[simp]
theorem subspaceCoordRank_empty {K ι : Type*} [DivisionRing K]
    (W : Submodule K (ι → K)) :
    subspaceCoordRank W ∅ = 0 := by
  rw [subspaceCoordRank_def]
  have : Subsingleton (↥(∅ : Finset ι) → K) :=
    ⟨fun _ _ ↦ funext fun x ↦ absurd x.2 (Finset.notMem_empty x.1)⟩
  exact Submodule.finrank_eq_zero.mpr (Subsingleton.elim _ _)

/-- Projecting onto all coordinates preserves the dimension of `W`. -/
theorem subspaceCoordRank_univ {K ι : Type*} [DivisionRing K] [Fintype ι]
    (W : Submodule K (ι → K)) :
    subspaceCoordRank W Finset.univ = Module.finrank K ↥W := by
  rw [subspaceCoordRank_def]
  have hinj :
      Function.Injective
        (LinearMap.funLeft K K (Subtype.val : ↥(Finset.univ : Finset ι) → ι)) := by
    intro _ _ hxy
    ext i
    exact congrFun hxy ⟨i, Finset.mem_univ i⟩
  exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj W).symm

/-- Over a field `K`, the coordinate projection rank of the row space of a matrix `A` onto `S`
equals the vector matroid rank of the columns of `A` indexed by `S`. -/
theorem subspaceCoordRank_rowSpan_eq_vectorMatroidRank {K ι : Type*} [Field K] {k : ℕ}
    (A : Matrix (Fin k) ι K) (S : Finset ι) :
    subspaceCoordRank (Submodule.span K (Set.range A.row)) S = vectorMatroidRank K A.col S := by
  let B : Matrix (Fin k) S K := A.submatrix id Subtype.val
  have hmap :
      Submodule.map (LinearMap.funLeft K K (Subtype.val : S → ι))
        (Submodule.span K (Set.range A.row)) = Submodule.span K (Set.range B.row) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hcol : A.col '' (S : Set ι) = Set.range B.col := Set.image_eq_range _ _
  rw [subspaceCoordRank_def, vectorMatroidRank_def, hmap, hcol,
    ← Matrix.rank_eq_finrank_span_row B, ← Matrix.rank_eq_finrank_span_cols B]

private def coordZeroOn (K : Type*) [CommSemiring K] {ι : Type*} (S : Set ι) :
    Submodule K (ι → K) :=
  ⨅ i ∈ S, LinearMap.ker (LinearMap.proj i)

private lemma mem_coordZeroOn_iff {K ι : Type*} [CommSemiring K] {S : Set ι} {x : ι → K} :
    x ∈ coordZeroOn K S ↔ ∀ i ∈ S, x i = 0 := by
  simp [coordZeroOn]

private lemma dotOrthogonal_coordZeroOn_compl {K ι : Type*} [CommRing K] [Fintype ι]
    (S : Finset ι) :
    PaperLib.Matrix.dotOrthogonal (coordZeroOn K (S : Set ι)ᶜ) = coordZeroOn K (S : Set ι) := by
  classical
  ext x
  rw [PaperLib.Matrix.mem_dotOrthogonal_iff, mem_coordZeroOn_iff]
  constructor
  · intro hx i hi
    have hmem : Pi.single i (1 : K) ∈ coordZeroOn K (S : Set ι)ᶜ :=
      mem_coordZeroOn_iff.mpr fun j hj ↦
        Pi.single_eq_of_ne (fun h ↦ hj (by simpa [h] using hi)) _
    simpa using hx (Pi.single i 1) hmem
  · intro hx w hw
    rw [mem_coordZeroOn_iff] at hw
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · simp [hx i hi]
    · simp [hw i hi]

private lemma finrank_coordZeroOn_compl {K ι : Type*} [Field K] (S : Finset ι) :
    Module.finrank K ↥(coordZeroOn K (S : Set ι)ᶜ) = S.card := by
  classical
  let e : ↥(⨅ i ∈ (S : Set ι)ᶜ, LinearMap.ker (LinearMap.proj i : (ι → K) →ₗ[K] K)) ≃ₗ[K]
      (↥(S : Set ι) → K) :=
    LinearMap.iInfKerProjEquiv K (fun _ : ι ↦ K) disjoint_compl_right
      fun x _ ↦ em (x ∈ (S : Set ι))
  rw [coordZeroOn, LinearEquiv.finrank_eq e, Module.finrank_pi,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private lemma subspaceCoordRank_add_finrank_inf_coordZeroOn {K ι : Type*} [Field K]
    (W : Submodule K (ι → K)) [Module.Finite K ↥W] (S : Finset ι) :
    subspaceCoordRank W S + Module.finrank K ↥(W ⊓ coordZeroOn K (S : Set ι)) =
      Module.finrank K ↥W := by
  let f : W →ₗ[K] (S → K) := (LinearMap.funLeft K K (Subtype.val : S → ι)).comp W.subtype
  have hrange : LinearMap.range f =
      Submodule.map (LinearMap.funLeft K K (Subtype.val : S → ι)) W := by
    ext y
    simp [f]
  have hker : Module.finrank K ↥(LinearMap.ker f) =
      Module.finrank K ↥(W ⊓ coordZeroOn K (S : Set ι)) :=
    LinearEquiv.finrank_eq
      { toFun := fun x ↦
          ⟨x.1.1, x.1.2, mem_coordZeroOn_iff.mpr fun i hi ↦ congrFun x.2 ⟨i, hi⟩⟩
        invFun := fun y ↦
          ⟨⟨y.1, y.2.1⟩, funext fun i ↦ mem_coordZeroOn_iff.mp y.2.2 i.1 i.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker] at hrn
  simpa only [subspaceCoordRank_def] using hrn

/-- **Orthogonal-Complement Dual Matroid Rank Identity**: over any field `K`, for every subspace
`W ≤ (ι → K)` on a finite coordinate type `ι` and every coordinate subset `S : Finset ι`,
`r(W⊥, S) + r(W, univ) = |S| + r(W, Sᶜ)`. -/
theorem orthogonalComplement_dualMatroidRank {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (W : Submodule K (ι → K)) (S : Finset ι) :
    subspaceCoordRank (PaperLib.Matrix.dotOrthogonal W) S + subspaceCoordRank W Finset.univ =
      S.card + subspaceCoordRank W Sᶜ := by
  -- Step 1: Express projection ranks of `W⊥` on `S` and `W` on `Sᶜ` via `coordZeroOn`.
  have h1 := subspaceCoordRank_add_finrank_inf_coordZeroOn (PaperLib.Matrix.dotOrthogonal W) S
  have h2 : PaperLib.Matrix.dotOrthogonal W ⊓ coordZeroOn K (S : Set ι) =
      PaperLib.Matrix.dotOrthogonal (W ⊔ coordZeroOn K (S : Set ι)ᶜ) := by
    rw [← dotOrthogonal_coordZeroOn_compl S, ← dotOrthogonal_sup]
  have h7 := subspaceCoordRank_add_finrank_inf_coordZeroOn W Sᶜ
  rw [Finset.coe_compl] at h7
  -- Step 2: Combine orthogonal-complement dimension and Grassmann identities.
  have h3 := PaperLib.Matrix.finrank_add_finrank_dotOrthogonal (W ⊔ coordZeroOn K (S : Set ι)ᶜ)
  have h4 := PaperLib.Matrix.finrank_add_finrank_dotOrthogonal W
  have h5 := Submodule.finrank_sup_add_finrank_inf_eq W (coordZeroOn K (S : Set ι)ᶜ)
  have h6 := finrank_coordZeroOn_compl (K := K) S
  rw [h2] at h1
  rw [subspaceCoordRank_univ]
  omega

/-- Subtraction form of `orthogonalComplement_dualMatroidRank`. -/
theorem orthogonalComplement_dualMatroidRank_sub {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] (W : Submodule K (ι → K)) (S : Finset ι) :
    subspaceCoordRank (PaperLib.Matrix.dotOrthogonal W) S =
      S.card + subspaceCoordRank W Sᶜ - Module.finrank K ↥W := by
  have h := orthogonalComplement_dualMatroidRank W S
  rw [subspaceCoordRank_univ] at h
  omega

/-- **Matrix-Kernel Vector Matroid Duality**: if the rows of `B : Matrix (Fin l) ι K` span
`LinearMap.ker A.mulVecLin`, then the column vector matroid of `B` is the matroid dual of the
column vector matroid of `A`. -/
theorem vectorMatroid_ker_eq_dual_rowSpan {K ι : Type*} [Field K] [Fintype ι]
    {k l : ℕ} (A : Matrix (Fin k) ι K) (B : Matrix (Fin l) ι K)
    (hker : Submodule.span K (Set.range B.row) = LinearMap.ker A.mulVecLin) :
    Matroid.vectorMatroid K B.col Set.univ = (Matroid.vectorMatroid K A.col Set.univ)✶ := by
  classical
  let M : Matroid ι := Matroid.vectorMatroid K A.col Set.univ
  let N : Matroid ι := Matroid.vectorMatroid K B.col Set.univ
  have : M.Finite := ⟨Set.finite_univ⟩
  have : N.Finite := ⟨Set.finite_univ⟩
  have hE : N.E = M✶.E := rfl
  -- Step 1: Reduce matroid equality to equality of finite-subset rank functions.
  refine Matroid.ext_indep hE fun J hJE ↦ ?_
  have hJfin : J.Finite := Set.toFinite J
  rw [← N.nullity_eq_zero_iff_indep (by simp [N]) hJfin,
    ← M✶.nullity_eq_zero_iff_indep hJE hJfin]
  suffices hrk : N.rk J = M✶.rk J by
    rw [Matroid.nullity_def, Matroid.nullity_def, hE, hrk]
  set S : Finset ι := hJfin.toFinset
  have hSJ : (S : Set ι) = J := Set.Finite.coe_toFinset hJfin
  rw [← hSJ]
  -- Step 2: Match both rank functions via `subspaceCoordRank` and `dotOrthogonal`.
  set W : Submodule K (ι → K) := Submodule.span K (Set.range A.row)
  have hBspan : Submodule.span K (Set.range B.row) = PaperLib.Matrix.dotOrthogonal W := by
    rw [hker, dotOrthogonal_rowSpan_eq_ker]
  have hNrk : N.rk (S : Set ι) = subspaceCoordRank (PaperLib.Matrix.dotOrthogonal W) S := by
    rw [← vectorMatroidRank_eq_matroid_rk K B.col S,
      ← subspaceCoordRank_rowSpan_eq_vectorMatroidRank B S, hBspan]
  have hMrank : M.rank = subspaceCoordRank W Finset.univ := by
    have h1 := vectorMatroidRank_eq_matroid_rk K A.col Finset.univ
    rw [Finset.coe_univ] at h1
    rw [← M.rk_ground]
    change (Matroid.vectorMatroid K A.col Set.univ).rk Set.univ = _
    rw [← h1, ← subspaceCoordRank_rowSpan_eq_vectorMatroidRank A Finset.univ]
  have hMcompl : M.rk (M.E \ (S : Set ι)) = subspaceCoordRank W Sᶜ := by
    have hdiff : M.E \ (S : Set ι) = ((Sᶜ : Finset ι) : Set ι) := by
      ext i
      simp [M]
    rw [hdiff, ← vectorMatroidRank_eq_matroid_rk K A.col Sᶜ,
      ← subspaceCoordRank_rowSpan_eq_vectorMatroidRank A Sᶜ]
  have hdual := M.dual_rk_add_rank (X := (S : Set ι)) (by simp [M])
  have horth := orthogonalComplement_dualMatroidRank W S
  have hncard : (S : Set ι).ncard = S.card := Set.ncard_coe_finset S
  rw [hNrk]
  rw [hMrank, hMcompl, hncard] at hdual
  omega

end OrthogonalDual

/-! ### Section 4: Ingleton's Four-Subspace Inequality and the Vámos Matroid -/

section IngletonAndVamos

/-- **Ingleton's Four-Subspace Dimension Inequality**: over any division ring `K`, any four
finite-dimensional subspaces `A, B, C, D` of a `K`-module `V` satisfy
`dim A + dim B + dim(A ⊔ B ⊔ C) + dim(A ⊔ B ⊔ D) + dim(C ⊔ D) ≤`
`dim(A ⊔ B) + dim(A ⊔ C) + dim(A ⊔ D) + dim(B ⊔ C) + dim(B ⊔ D)`. -/
theorem ingletonInequality_fourSubspaces {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] (A B C D : Submodule K V)
    [FiniteDimensional K A] [FiniteDimensional K B]
    [FiniteDimensional K C] [FiniteDimensional K D] :
    Module.finrank K ↥A + Module.finrank K ↥B + Module.finrank K ↥(A ⊔ B ⊔ C) +
      Module.finrank K ↥(A ⊔ B ⊔ D) + Module.finrank K ↥(C ⊔ D) ≤
    Module.finrank K ↥(A ⊔ B) + Module.finrank K ↥(A ⊔ C) + Module.finrank K ↥(A ⊔ D) +
      Module.finrank K ↥(B ⊔ C) + Module.finrank K ↥(B ⊔ D) := by
  set P : Submodule K V := (A ⊔ C) ⊓ (B ⊔ C)
  set Q : Submodule K V := (A ⊔ D) ⊓ (B ⊔ D)
  have : FiniteDimensional K ↥(A ⊔ C) := Submodule.finiteDimensional_sup A C
  have : FiniteDimensional K ↥(B ⊔ C) := Submodule.finiteDimensional_sup B C
  have : FiniteDimensional K ↥(A ⊔ D) := Submodule.finiteDimensional_sup A D
  have : FiniteDimensional K ↥(B ⊔ D) := Submodule.finiteDimensional_sup B D
  have : FiniteDimensional K ↥P := Submodule.finiteDimensional_inf_left (A ⊔ C) (B ⊔ C)
  have : FiniteDimensional K ↥Q := Submodule.finiteDimensional_inf_left (A ⊔ D) (B ⊔ D)
  have : FiniteDimensional K ↥(P ⊔ Q) := Submodule.finiteDimensional_sup P Q
  have : FiniteDimensional K ↥(P ⊓ Q) := Submodule.finiteDimensional_inf_left P Q
  -- Step 1: Bound `A ⊓ B ≤ P ⊓ Q` and `C ⊔ D ≤ P ⊔ Q`.
  have hAB_le : A ⊓ B ≤ P ⊓ Q :=
    le_inf (le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans le_sup_left))
      (le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans le_sup_left))
  have hCD_le : C ⊔ D ≤ P ⊔ Q :=
    sup_le ((le_inf le_sup_right le_sup_right).trans le_sup_left)
      ((le_inf le_sup_right le_sup_right).trans le_sup_right)
  -- Step 2: Apply Grassmann's identity to `(A, B)`, `(A ⊔ C, B ⊔ C)`, `(A ⊔ D, B ⊔ D)`, `(P, Q)`.
  have hsupC : (A ⊔ C) ⊔ (B ⊔ C) = A ⊔ B ⊔ C := by
    rw [sup_assoc, ← sup_assoc C B C, sup_comm C B, sup_assoc B C C, sup_idem, ← sup_assoc]
  have hsupD : (A ⊔ D) ⊔ (B ⊔ D) = A ⊔ B ⊔ D := by
    rw [sup_assoc, ← sup_assoc D B D, sup_comm D B, sup_assoc B D D, sup_idem, ← sup_assoc]
  have gAB := Submodule.finrank_sup_add_finrank_inf_eq A B
  have gC := Submodule.finrank_sup_add_finrank_inf_eq (A ⊔ C) (B ⊔ C)
  have gD := Submodule.finrank_sup_add_finrank_inf_eq (A ⊔ D) (B ⊔ D)
  have gPQ := Submodule.finrank_sup_add_finrank_inf_eq P Q
  change Module.finrank K ↥((A ⊔ C) ⊔ (B ⊔ C)) + Module.finrank K ↥P = _ at gC
  change Module.finrank K ↥((A ⊔ D) ⊔ (B ⊔ D)) + Module.finrank K ↥Q = _ at gD
  rw [hsupC] at gC
  rw [hsupD] at gD
  have m1 : Module.finrank K ↥(A ⊓ B) ≤ Module.finrank K ↥(P ⊓ Q) := Submodule.finrank_mono hAB_le
  have m2 : Module.finrank K ↥(C ⊔ D) ≤ Module.finrank K ↥(P ⊔ Q) := Submodule.finrank_mono hCD_le
  omega

private lemma finrank_span_union {K V α : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [DecidableEq α] (v : α → V) (X Y : Finset α) :
    Module.finrank K ↥(Submodule.span K (v '' ((X ∪ Y : Finset α) : Set α))) =
      Module.finrank K
        ↥(Submodule.span K (v '' (X : Set α)) ⊔ Submodule.span K (v '' (Y : Set α))) :=
  congrArg (fun U : Submodule K V ↦ Module.finrank K ↥U) (by
    rw [Finset.coe_union, Set.image_union, Submodule.span_union])

private lemma finrank_span_union_union {K V α : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [DecidableEq α] (v : α → V) (X Y Z : Finset α) :
    Module.finrank K ↥(Submodule.span K (v '' ((X ∪ Y ∪ Z : Finset α) : Set α))) =
      Module.finrank K
        ↥(Submodule.span K (v '' (X : Set α)) ⊔ Submodule.span K (v '' (Y : Set α)) ⊔
          Submodule.span K (v '' (Z : Set α))) :=
  congrArg (fun U : Submodule K V ↦ Module.finrank K ↥U) (by
    simp only [Finset.coe_union, Set.image_union, Submodule.span_union])

/-- **Ingleton's Inequality for Vector Matroids**: for any four finite subsets `S₁, S₂, S₃, S₄`
and any vector family `v : α → V` over a division ring `K`, `vectorMatroidRank K v` satisfies
Ingleton's inequality. -/
theorem ingletonInequality_vectorMatroidRank {K V α : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [DecidableEq α] (v : α → V)
    (S₁ S₂ S₃ S₄ : Finset α) :
    vectorMatroidRank K v S₁ + vectorMatroidRank K v S₂ +
      vectorMatroidRank K v (S₁ ∪ S₂ ∪ S₃) + vectorMatroidRank K v (S₁ ∪ S₂ ∪ S₄) +
      vectorMatroidRank K v (S₃ ∪ S₄) ≤
    vectorMatroidRank K v (S₁ ∪ S₂) + vectorMatroidRank K v (S₁ ∪ S₃) +
      vectorMatroidRank K v (S₁ ∪ S₄) + vectorMatroidRank K v (S₂ ∪ S₃) +
      vectorMatroidRank K v (S₂ ∪ S₄) := by
  let A := Submodule.span K (v '' (S₁ : Set α))
  let B := Submodule.span K (v '' (S₂ : Set α))
  let C := Submodule.span K (v '' (S₃ : Set α))
  let D := Submodule.span K (v '' (S₄ : Set α))
  have : FiniteDimensional K ↥A := finiteDimensional_span_finset v S₁
  have : FiniteDimensional K ↥B := finiteDimensional_span_finset v S₂
  have : FiniteDimensional K ↥C := finiteDimensional_span_finset v S₃
  have : FiniteDimensional K ↥D := finiteDimensional_span_finset v S₄
  simp only [vectorMatroidRank_def]
  rw [finrank_span_union_union, finrank_span_union_union]
  simp only [finrank_span_union]
  exact ingletonInequality_fourSubspaces A B C D

/-- Every matroid representable over a division ring `K` satisfies Ingleton's inequality on any
four finite subsets of its ground set. -/
theorem ingletonInequality_isRepresentableOver {K α : Type*} [DivisionRing K] [DecidableEq α]
    {M : Matroid α} (hM : M.IsRepresentableOver K) {S₁ S₂ S₃ S₄ : Finset α}
    (h₁ : (S₁ : Set α) ⊆ M.E) (h₂ : (S₂ : Set α) ⊆ M.E)
    (h₃ : (S₃ : Set α) ⊆ M.E) (h₄ : (S₄ : Set α) ⊆ M.E) :
    M.rk (S₁ : Set α) + M.rk (S₂ : Set α) +
      M.rk ((S₁ ∪ S₂ ∪ S₃ : Finset α) : Set α) + M.rk ((S₁ ∪ S₂ ∪ S₄ : Finset α) : Set α) +
      M.rk ((S₃ ∪ S₄ : Finset α) : Set α) ≤
    M.rk ((S₁ ∪ S₂ : Finset α) : Set α) + M.rk ((S₁ ∪ S₃ : Finset α) : Set α) +
      M.rk ((S₁ ∪ S₄ : Finset α) : Set α) + M.rk ((S₂ ∪ S₃ : Finset α) : Set α) +
      M.rk ((S₂ ∪ S₄ : Finset α) : Set α) := by
  obtain ⟨v, hv⟩ := hM
  have hrk : ∀ S : Finset α, (S : Set α) ⊆ M.E → M.rk (S : Set α) = vectorMatroidRank K v S := by
    intro S hS
    have hinter : (S : Set α) ∩ M.E = (S : Set α) := Set.inter_eq_self_of_subset_left hS
    have : Module.Finite K ↥(Submodule.span K (v '' ((S : Set α) ∩ M.E))) := by
      rw [hinter]
      exact finiteDimensional_span_finset v S
    have hMrk : M.rk (S : Set α) = (Matroid.vectorMatroid K v M.E).rk (S : Set α) :=
      congrArg (fun N ↦ N.rk (S : Set α)) hv
    rw [hMrk, Matroid.vectorMatroid_rk_eq_finrank, hinter, vectorMatroidRank_def]
  have hU : ∀ {X Y : Finset α}, (X : Set α) ⊆ M.E → (Y : Set α) ⊆ M.E →
      ((X ∪ Y : Finset α) : Set α) ⊆ M.E := fun hX hY ↦ by
    rw [Finset.coe_union]; exact Set.union_subset hX hY
  rw [hrk S₁ h₁, hrk S₂ h₂, hrk (S₁ ∪ S₂ ∪ S₃) (hU (hU h₁ h₂) h₃),
    hrk (S₁ ∪ S₂ ∪ S₄) (hU (hU h₁ h₂) h₄), hrk (S₃ ∪ S₄) (hU h₃ h₄),
    hrk (S₁ ∪ S₂) (hU h₁ h₂), hrk (S₁ ∪ S₃) (hU h₁ h₃), hrk (S₁ ∪ S₄) (hU h₁ h₄),
    hrk (S₂ ∪ S₃) (hU h₂ h₃), hrk (S₂ ∪ S₄) (hU h₂ h₄)]
  exact ingletonInequality_vectorMatroidRank v S₁ S₂ S₃ S₄

/-- Direct bridge to the canonical `Matroid.IngletonInequality` predicate for any matroid `M`
representable over a division ring `K` and any four finite subsets `X₁, X₂, X₃, X₄` (without
assuming `[M.RankFinite]`). -/
theorem ingletonInequality_isRepresentableOver_matroid {K α : Type*} [DivisionRing K]
    {M : Matroid α} (hM : M.IsRepresentableOver K) (X₁ X₂ X₃ X₄ : Finset α) :
    M.IngletonInequality (X₁ : Set α) (X₂ : Set α) (X₃ : Set α) (X₄ : Set α) := by
  classical
  let interE (X : Finset α) : Finset α := (X.finite_toSet.inter_of_left M.E).toFinset
  have hcoe : ∀ X : Finset α, (interE X : Set α) = (X : Set α) ∩ M.E :=
    fun X ↦ Set.Finite.coe_toFinset _
  have hsub : ∀ X : Finset α, (interE X : Set α) ⊆ M.E := fun X ↦ by
    rw [hcoe]; exact Set.inter_subset_right
  have hrk1 : ∀ X : Finset α, M.rk (interE X : Set α) = M.rk (X : Set α) := fun X ↦ by
    rw [hcoe, M.rk_inter_ground]
  have hrk2 : ∀ X Y : Finset α,
      M.rk ((interE X ∪ interE Y : Finset α) : Set α) = M.rk ((X : Set α) ∪ (Y : Set α)) :=
    fun X Y ↦ by
      rw [Finset.coe_union, hcoe, hcoe, ← Set.union_inter_distrib_right, M.rk_inter_ground]
  have hrk3 : ∀ X Y Z : Finset α,
      M.rk ((interE X ∪ interE Y ∪ interE Z : Finset α) : Set α) =
        M.rk ((X : Set α) ∪ (Y : Set α) ∪ (Z : Set α)) := fun X Y Z ↦ by
    simp only [Finset.coe_union, hcoe, ← Set.union_inter_distrib_right, M.rk_inter_ground]
  have hing := ingletonInequality_isRepresentableOver hM
    (hsub X₃) (hsub X₄) (hsub X₁) (hsub X₂)
  rw [hrk1 X₃, hrk1 X₄, hrk3 X₃ X₄ X₁, hrk3 X₃ X₄ X₂, hrk2 X₁ X₂,
    hrk2 X₃ X₄, hrk2 X₃ X₁, hrk2 X₃ X₂, hrk2 X₄ X₁, hrk2 X₄ X₂] at hing
  rw [Matroid.ingletonInequality_def,
    show (X₁ : Set α) ∪ (X₃ : Set α) ∪ (X₄ : Set α) = (X₃ : Set α) ∪ X₄ ∪ X₁ by ac_rfl,
    show (X₂ : Set α) ∪ (X₃ : Set α) ∪ (X₄ : Set α) = (X₃ : Set α) ∪ X₄ ∪ X₂ by ac_rfl,
    show (X₁ : Set α) ∪ (X₃ : Set α) = (X₃ : Set α) ∪ X₁ by ac_rfl,
    show (X₁ : Set α) ∪ (X₄ : Set α) = (X₄ : Set α) ∪ X₁ by ac_rfl,
    show (X₂ : Set α) ∪ (X₃ : Set α) = (X₃ : Set α) ∪ X₂ by ac_rfl,
    show (X₂ : Set α) ∪ (X₄ : Set α) = (X₄ : Set α) ∪ X₂ by ac_rfl]
  omega

private lemma mem_vamosBlocks_iff (X : Finset (Fin 8)) :
    X ∈ PaperLib.QPolymatroid.vamosBlocks ↔
      X = {0, 1, 2, 3} ∨ X = {0, 3, 4, 5} ∨ X = {1, 2, 4, 5} ∨
        X = {0, 3, 6, 7} ∨ X = {1, 2, 6, 7} := by
  change X ∈ ({({0, 1, 2, 3} : Finset (Fin 8)), {0, 3, 4, 5}, {1, 2, 4, 5},
    {0, 3, 6, 7}, {1, 2, 6, 7}} : Set (Finset (Fin 8))) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma vamosMatroid_rk_of_mem {X : Finset (Fin 8)}
    (hX : X ∈ PaperLib.QPolymatroid.vamosBlocks) :
    PaperLib.QPolymatroid.vamosMatroid.rk (X : Set (Fin 8)) = 3 := by
  classical
  rw [PaperLib.QPolymatroid.vamosMatroid_rk]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hX h

private lemma vamosMatroid_rk_of_notMem {X : Finset (Fin 8)}
    (hX : X ∉ PaperLib.QPolymatroid.vamosBlocks) :
    PaperLib.QPolymatroid.vamosMatroid.rk (X : Set (Fin 8)) = min X.card 4 := by
  classical
  rw [PaperLib.QPolymatroid.vamosMatroid_rk]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hX

/-- Exact left-hand side value (`16`) of Ingleton's expression on the four defining pairs
`{0, 3}`, `{1, 2}`, `{4, 5}`, `{6, 7}` of `PaperLib.QPolymatroid.vamosMatroid`. -/
theorem vamosMatroid_ingleton_lhs :
    let A : Finset (Fin 8) := {0, 3}
    let B : Finset (Fin 8) := {1, 2}
    let C : Finset (Fin 8) := {4, 5}
    let D : Finset (Fin 8) := {6, 7}
    PaperLib.QPolymatroid.vamosMatroid.rk (A : Set (Fin 8)) +
      PaperLib.QPolymatroid.vamosMatroid.rk (B : Set (Fin 8)) +
      PaperLib.QPolymatroid.vamosMatroid.rk ((A ∪ B ∪ C : Finset (Fin 8)) : Set (Fin 8)) +
      PaperLib.QPolymatroid.vamosMatroid.rk ((A ∪ B ∪ D : Finset (Fin 8)) : Set (Fin 8)) +
      PaperLib.QPolymatroid.vamosMatroid.rk ((C ∪ D : Finset (Fin 8)) : Set (Fin 8)) = 16 := by
  dsimp only
  rw [vamosMatroid_rk_of_notMem (by rw [mem_vamosBlocks_iff]; decide),
    vamosMatroid_rk_of_notMem (by rw [mem_vamosBlocks_iff]; decide),
    vamosMatroid_rk_of_notMem (by rw [mem_vamosBlocks_iff]; decide),
    vamosMatroid_rk_of_notMem (by rw [mem_vamosBlocks_iff]; decide),
    vamosMatroid_rk_of_notMem (by rw [mem_vamosBlocks_iff]; decide)]
  decide

/-- Exact right-hand side value (`15`) of Ingleton's expression on the four defining pairs
`{0, 3}`, `{1, 2}`, `{4, 5}`, `{6, 7}` of `PaperLib.QPolymatroid.vamosMatroid`. -/
theorem vamosMatroid_ingleton_rhs :
    let A : Finset (Fin 8) := {0, 3}
    let B : Finset (Fin 8) := {1, 2}
    let C : Finset (Fin 8) := {4, 5}
    let D : Finset (Fin 8) := {6, 7}
    PaperLib.QPolymatroid.vamosMatroid.rk ((A ∪ B : Finset (Fin 8)) : Set (Fin 8)) +
      PaperLib.QPolymatroid.vamosMatroid.rk ((A ∪ C : Finset (Fin 8)) : Set (Fin 8)) +
      PaperLib.QPolymatroid.vamosMatroid.rk ((A ∪ D : Finset (Fin 8)) : Set (Fin 8)) +
      PaperLib.QPolymatroid.vamosMatroid.rk ((B ∪ C : Finset (Fin 8)) : Set (Fin 8)) +
      PaperLib.QPolymatroid.vamosMatroid.rk ((B ∪ D : Finset (Fin 8)) : Set (Fin 8)) = 15 := by
  dsimp only
  rw [vamosMatroid_rk_of_mem (by rw [mem_vamosBlocks_iff]; decide),
    vamosMatroid_rk_of_mem (by rw [mem_vamosBlocks_iff]; decide),
    vamosMatroid_rk_of_mem (by rw [mem_vamosBlocks_iff]; decide),
    vamosMatroid_rk_of_mem (by rw [mem_vamosBlocks_iff]; decide),
    vamosMatroid_rk_of_mem (by rw [mem_vamosBlocks_iff]; decide)]

/-- **Ingleton Violation of the Vámos Matroid**: on the four defining pairs
`{0, 3}`, `{1, 2}`, `{4, 5}`, `{6, 7}` of `PaperLib.QPolymatroid.vamosMatroid`, the Ingleton
right-hand side (`15`) is strictly less than the left-hand side (`16`). -/
theorem vamosMatroid_violates_ingleton :
    let A : Finset (Fin 8) := {0, 3}
    let B : Finset (Fin 8) := {1, 2}
    let C : Finset (Fin 8) := {4, 5}
    let D : Finset (Fin 8) := {6, 7}
    PaperLib.QPolymatroid.vamosMatroid.rk ((A ∪ B : Finset (Fin 8)) : Set (Fin 8)) +
      PaperLib.QPolymatroid.vamosMatroid.rk ((A ∪ C : Finset (Fin 8)) : Set (Fin 8)) +
      PaperLib.QPolymatroid.vamosMatroid.rk ((A ∪ D : Finset (Fin 8)) : Set (Fin 8)) +
      PaperLib.QPolymatroid.vamosMatroid.rk ((B ∪ C : Finset (Fin 8)) : Set (Fin 8)) +
      PaperLib.QPolymatroid.vamosMatroid.rk ((B ∪ D : Finset (Fin 8)) : Set (Fin 8)) <
    PaperLib.QPolymatroid.vamosMatroid.rk (A : Set (Fin 8)) +
      PaperLib.QPolymatroid.vamosMatroid.rk (B : Set (Fin 8)) +
      PaperLib.QPolymatroid.vamosMatroid.rk ((A ∪ B ∪ C : Finset (Fin 8)) : Set (Fin 8)) +
      PaperLib.QPolymatroid.vamosMatroid.rk ((A ∪ B ∪ D : Finset (Fin 8)) : Set (Fin 8)) +
      PaperLib.QPolymatroid.vamosMatroid.rk ((C ∪ D : Finset (Fin 8)) : Set (Fin 8)) := by
  dsimp only
  rw [vamosMatroid_ingleton_lhs, vamosMatroid_ingleton_rhs]
  decide

/-- `PaperLib.QPolymatroid.vamosMatroid` fails `Matroid.IngletonInequality` on its defining
four-pair configuration `{4, 5}`, `{6, 7}`, `{0, 3}`, `{1, 2}`. -/
theorem not_ingletonInequality_vamosMatroid :
    ¬ PaperLib.QPolymatroid.vamosMatroid.IngletonInequality
      ({4, 5} : Set (Fin 8)) ({6, 7} : Set (Fin 8))
      ({0, 3} : Set (Fin 8)) ({1, 2} : Set (Fin 8)) := by
  rw [Matroid.ingletonInequality_def]
  have hviol := vamosMatroid_violates_ingleton
  dsimp only at hviol
  have coe₂ : ∀ x y : Fin 8,
      ({x, y} : Set (Fin 8)) = (({x, y} : Finset (Fin 8)) : Set (Fin 8)) :=
    fun _ _ ↦ by simp only [Finset.coe_insert, Finset.coe_singleton]
  have coeU : ∀ X Y : Finset (Fin 8),
      (X : Set (Fin 8)) ∪ (Y : Set (Fin 8)) = ((X ∪ Y : Finset (Fin 8)) : Set (Fin 8)) :=
    fun X Y ↦ (Finset.coe_union X Y).symm
  simp only [coe₂, coeU]
  have h1 : (({4, 5} : Finset (Fin 8)) ∪ {0, 3} ∪ {1, 2}) = {0, 3} ∪ {1, 2} ∪ {4, 5} := by decide
  have h2 : (({6, 7} : Finset (Fin 8)) ∪ {0, 3} ∪ {1, 2}) = {0, 3} ∪ {1, 2} ∪ {6, 7} := by decide
  have h3 : (({4, 5} : Finset (Fin 8)) ∪ {0, 3}) = {0, 3} ∪ {4, 5} := by decide
  have h4 : (({4, 5} : Finset (Fin 8)) ∪ {1, 2}) = {1, 2} ∪ {4, 5} := by decide
  have h5 : (({6, 7} : Finset (Fin 8)) ∪ {0, 3}) = {0, 3} ∪ {6, 7} := by decide
  have h6 : (({6, 7} : Finset (Fin 8)) ∪ {1, 2}) = {1, 2} ∪ {6, 7} := by decide
  rw [h1, h2, h3, h4, h5, h6]
  omega

/-- `PaperLib.QPolymatroid.vamosMatroid` fails `Matroid.SatisfiesIngleton`. -/
theorem not_satisfiesIngleton_vamosMatroid :
    ¬ PaperLib.QPolymatroid.vamosMatroid.SatisfiesIngleton := by
  rw [Matroid.satisfiesIngleton_def]
  exact fun h ↦ not_ingletonInequality_vamosMatroid (h {4, 5} {6, 7} {0, 3} {1, 2})

/-- **Universal Non-Representability of the Vámos Matroid**: `PaperLib.QPolymatroid.vamosMatroid`
is not representable over any division ring `K` (commutative or noncommutative). -/
theorem not_isRepresentableOver_vamosMatroid_anyDivisionRing
    (K : Type*) [DivisionRing K] :
    ¬ PaperLib.QPolymatroid.vamosMatroid.IsRepresentableOver K := fun hrep ↦
  not_ingletonInequality_vamosMatroid <| by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      ingletonInequality_isRepresentableOver_matroid hrep {4, 5} {6, 7} {0, 3} {1, 2}

end IngletonAndVamos

/-! ### Section 5: Concrete Positive Witnesses -/

section Witnesses

private lemma finrank_span_stdBasis_subset (n : ℕ) (S : Finset (Fin n)) :
    Module.finrank ℚ ↥(Submodule.span ℚ
      ((fun i : Fin n ↦ Pi.single i (1 : ℚ)) '' (S : Set (Fin n)))) = S.card := by
  have hli : LinearIndepOn ℚ (fun i : Fin n ↦ Pi.single i (1 : ℚ)) (S : Set (Fin n)) := by
    convert (Pi.basisFun ℚ (Fin n)).linearIndependent.linearIndepOn (S : Set (Fin n)) using 1
    ext i
    simp [Pi.basisFun_apply]
  have h := (vectorMatroidRank_eq_card_iff_linearIndepOn ℚ
    (fun i : Fin n ↦ Pi.single i (1 : ℚ)) S).mpr hli
  rwa [vectorMatroidRank_def] at h

/-- Concrete witness of `vectorMatroidRank` in `Fin 3 → ℚ`: the three coplanar vectors
`![1, 0, 0]`, `![0, 1, 0]`, `![1, 1, 0]` have total rank `2`, rank `2` on `{0, 1}`, and rank `1`
on `{0}`. -/
private theorem witness_vectorMatroidRank_rat3 :
    let v : Fin 3 → (Fin 3 → ℚ) := ![![1, 0, 0], ![0, 1, 0], ![1, 1, 0]]
    vectorMatroidRank ℚ v Finset.univ = 2 ∧
      vectorMatroidRank ℚ v ({0, 1} : Finset (Fin 3)) = 2 ∧
      vectorMatroidRank ℚ v ({0} : Finset (Fin 3)) = 1 := by
  dsimp only
  set v : Fin 3 → (Fin 3 → ℚ) := ![![1, 0, 0], ![0, 1, 0], ![1, 1, 0]]
  have h0 : v 0 ≠ 0 := by
    intro h; have := congrFun h 0; norm_num [v] at this
  have hr0 : vectorMatroidRank ℚ v {0} = 1 := vectorMatroidRank_singleton_of_ne_zero ℚ h0
  have himg01 :
      v '' (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) =
        (fun i : Fin 3 ↦ Pi.single i (1 : ℚ)) '' (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
    refine Set.image_congr fun i hi ↦ ?_
    have hi' : i = 0 ∨ i = 1 := by simpa using hi
    rcases hi' with rfl | rfl <;> ext j <;> fin_cases j <;> norm_num [v, Pi.single_apply]
  have hr01 : vectorMatroidRank ℚ v ({0, 1} : Finset (Fin 3)) = 2 := by
    rw [vectorMatroidRank_def, himg01, finrank_span_stdBasis_subset]
    decide
  have hspan_eq :
      Submodule.span ℚ (v '' ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))) =
        Submodule.span ℚ (v '' (({0, 1} : Finset (Fin 3)) : Set (Fin 3))) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, -, rfl⟩
      fin_cases i
      · exact Submodule.subset_span ⟨0, by simp, rfl⟩
      · exact Submodule.subset_span ⟨1, by simp, rfl⟩
      · change v 2 ∈ Submodule.span ℚ (v '' (({0, 1} : Finset (Fin 3)) : Set (Fin 3)))
        have h2 : v 2 = v 0 + v 1 := by ext j; fin_cases j <;> norm_num [v]
        rw [h2]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨0, by simp, rfl⟩)
          (Submodule.subset_span ⟨1, by simp, rfl⟩)
    · exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_univ _)))
  have hruniv : vectorMatroidRank ℚ v Finset.univ = 2 := by
    rw [vectorMatroidRank_def, hspan_eq, ← vectorMatroidRank_def, hr01]
  exact ⟨hruniv, hr01, hr0⟩

/-- Concrete witness of `orthogonalComplement_dualMatroidRank` in `Fin 3 → ℚ`: for the
`1`-dimensional diagonal line `W = span {![1, 1, 1]}`, its orthogonal complement is `2`-dimensional
and projects surjectively onto `S = {0, 1}`, verifying `2 + 1 = 2 + 1`. -/
private theorem witness_orthogonalComplement_dual_rat3 :
    let W : Submodule ℚ (Fin 3 → ℚ) := Submodule.span ℚ {![1, 1, 1]}
    let S : Finset (Fin 3) := {0, 1}
    Module.finrank ℚ ↥W = 1 ∧
      Module.finrank ℚ ↥(PaperLib.Matrix.dotOrthogonal W) = 2 ∧
      subspaceCoordRank (PaperLib.Matrix.dotOrthogonal W) S = 2 ∧
      subspaceCoordRank W Sᶜ = 1 := by
  dsimp only
  set w : Fin 3 → ℚ := ![1, 1, 1]
  set W : Submodule ℚ (Fin 3 → ℚ) := Submodule.span ℚ {w}
  set S : Finset (Fin 3) := {0, 1}
  have hw0 : w ≠ 0 := by
    intro h; have := congrFun h 0; norm_num [w] at this
  have hW : Module.finrank ℚ ↥W = 1 := finrank_span_singleton hw0
  have hWperp : Module.finrank ℚ ↥(PaperLib.Matrix.dotOrthogonal W) = 2 := by
    have := PaperLib.Matrix.finrank_add_finrank_dotOrthogonal W
    rw [Fintype.card_fin] at this
    omega
  have hWSc : subspaceCoordRank W Sᶜ = 1 := by
    have hle : subspaceCoordRank W Sᶜ ≤ 1 := by
      have := subspaceCoordRank_add_finrank_inf_coordZeroOn W Sᶜ; omega
    have hpos : 0 < subspaceCoordRank W Sᶜ := by
      rw [subspaceCoordRank_def]
      refine Module.finrank_pos_iff.mpr ?_
      refine ⟨⟨LinearMap.funLeft ℚ ℚ (Subtype.val : ↥Sᶜ → Fin 3) w,
        ⟨w, Submodule.subset_span (Set.mem_singleton w), rfl⟩⟩, 0, ?_⟩
      intro h
      have hv := congrFun (congrArg Subtype.val h) ⟨2, by decide⟩
      norm_num [w] at hv
    omega
  have hWperpS : subspaceCoordRank (PaperLib.Matrix.dotOrthogonal W) S = 2 := by
    have hdual := orthogonalComplement_dualMatroidRank W S
    rw [subspaceCoordRank_univ, hW, hWSc] at hdual
    have hcard : S.card = 2 := by decide
    omega
  exact ⟨hW, hWperp, hWperpS, hWSc⟩

/-- Concrete witness achieving exact equality (`10 = 10`) in `ingletonInequality_fourSubspaces`
via the four coordinate lines in `Fin 4 → ℚ`. -/
private theorem witness_ingleton_equality_rat4 :
    let e : Fin 4 → (Fin 4 → ℚ) := fun i ↦ Pi.single i (1 : ℚ)
    let A : Submodule ℚ (Fin 4 → ℚ) :=
      Submodule.span ℚ (e '' (({0} : Finset (Fin 4)) : Set (Fin 4)))
    let B : Submodule ℚ (Fin 4 → ℚ) :=
      Submodule.span ℚ (e '' (({1} : Finset (Fin 4)) : Set (Fin 4)))
    let C : Submodule ℚ (Fin 4 → ℚ) :=
      Submodule.span ℚ (e '' (({2} : Finset (Fin 4)) : Set (Fin 4)))
    let D : Submodule ℚ (Fin 4 → ℚ) :=
      Submodule.span ℚ (e '' (({3} : Finset (Fin 4)) : Set (Fin 4)))
    Module.finrank ℚ ↥A + Module.finrank ℚ ↥B + Module.finrank ℚ ↥(A ⊔ B ⊔ C) +
      Module.finrank ℚ ↥(A ⊔ B ⊔ D) + Module.finrank ℚ ↥(C ⊔ D) =
    Module.finrank ℚ ↥(A ⊔ B) + Module.finrank ℚ ↥(A ⊔ C) + Module.finrank ℚ ↥(A ⊔ D) +
      Module.finrank ℚ ↥(B ⊔ C) + Module.finrank ℚ ↥(B ⊔ D) := by
  dsimp only
  simp only [← finrank_span_union_union, ← finrank_span_union, finrank_span_stdBasis_subset]
  decide

/-- Concrete witness achieving strict inequality (`14 < 16`) in `ingletonInequality_fourSubspaces`
via four coordinate planes in `Fin 4 → ℚ`. -/
private theorem witness_ingleton_strict_rat4 :
    let e : Fin 4 → (Fin 4 → ℚ) := fun i ↦ Pi.single i (1 : ℚ)
    let A : Submodule ℚ (Fin 4 → ℚ) :=
      Submodule.span ℚ (e '' (({0, 1} : Finset (Fin 4)) : Set (Fin 4)))
    let B : Submodule ℚ (Fin 4 → ℚ) :=
      Submodule.span ℚ (e '' (({0, 2} : Finset (Fin 4)) : Set (Fin 4)))
    let C : Submodule ℚ (Fin 4 → ℚ) :=
      Submodule.span ℚ (e '' (({1, 2} : Finset (Fin 4)) : Set (Fin 4)))
    let D : Submodule ℚ (Fin 4 → ℚ) :=
      Submodule.span ℚ (e '' (({2, 3} : Finset (Fin 4)) : Set (Fin 4)))
    Module.finrank ℚ ↥A + Module.finrank ℚ ↥B + Module.finrank ℚ ↥(A ⊔ B ⊔ C) +
      Module.finrank ℚ ↥(A ⊔ B ⊔ D) + Module.finrank ℚ ↥(C ⊔ D) <
    Module.finrank ℚ ↥(A ⊔ B) + Module.finrank ℚ ↥(A ⊔ C) + Module.finrank ℚ ↥(A ⊔ D) +
      Module.finrank ℚ ↥(B ⊔ C) + Module.finrank ℚ ↥(B ⊔ D) := by
  dsimp only
  simp only [← finrank_span_union_union, ← finrank_span_union, finrank_span_stdBasis_subset]
  decide

end Witnesses

end PaperLib.LinearAlgebra.LinearIndependent
