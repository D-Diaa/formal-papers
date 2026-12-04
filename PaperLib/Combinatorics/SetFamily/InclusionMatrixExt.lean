module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Powerset

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Subset Inclusion Operators and Gottlieb's Full-Rank Theorem

This module develops the real Hilbert-space linear algebra of downward margin and upward spread
inclusion operators on fixed-cardinality subset spaces
`EuclideanSpace ℝ {s : Finset V // s.card = r}` for a finite ground type `V`, culminating in a
self-contained proof of Gottlieb's full-rank theorem (1966) under standard Lean axioms.

1. **Slice cardinality and dimension**: `Finset.card_subtype_card_eq` and
   `Finset.finrank_euclideanSpace_subtype_card_eq` identifying the cardinality of
   `{s : Finset V // s.card = r}` and the real dimension of
   `EuclideanSpace ℝ {s : Finset V // s.card = r}` with `(Fintype.card V).choose r`.
2. **Margin and spread operators**: `Finset.subsetMargin` ($D_{j,r}$, summing coordinates over
   $r$-sets containing a given $j$-set) and `Finset.subsetSpread` ($D_{j,r}^*$, summing
   coordinates over $j$-sets contained in a given $r$-set), together with definitional unfolding,
   evaluation, diagonal identity, and vanishing-above-range lemmas.
3. **Adjoint duality and fundamental subspaces**: inner-product duality
   (`Finset.inner_subsetMargin_left`, `Finset.inner_subsetSpread_right`), `LinearMap.adjoint`
   identifications (`Finset.adjoint_subsetMargin`, `Finset.adjoint_subsetSpread`), symmetry of
   `subsetSpread ∘ₗ subsetMargin`, and orthogonal complementation between `range (subsetSpread)`
   and `ker (subsetMargin)`.
4. **Transitivity / nesting laws**: `Finset.subsetMargin_comp_subsetMargin` and
   `Finset.subsetSpread_comp_subsetSpread` with multiplicity `((r - j).choose (k - j) : ℝ)`, and
   range/kernel monotonicity corollaries.
5. **Gottlieb's rank theorem (1966)**: whenever `j ≤ r` and `j + r ≤ Fintype.card V`,
   `Finset.subsetSpread_injective`, `Finset.subsetMargin_surjective`,
   `Finset.finrank_range_subsetSpread`, and `Finset.finrank_ker_subsetMargin`.
6. **Non-vacuity and sharpness witnesses**: an explicit nonzero kernel vector on `Fin 4`
   (`j = 1`, `r = 2`) where `finrank ℝ (ker (subsetMargin (Fin 4) 1 2)) = 2`, and a sharpness
   counterexample on `Fin 3` (`j = 1`, `r = 3`, `j + r > 3`) where injectivity of `subsetSpread`
   and surjectivity of `subsetMargin` both fail.

## Main declarations

* `Finset.card_subtype_card_eq`, `Finset.finrank_euclideanSpace_subtype_card_eq`: slice
  cardinality and Euclidean space finrank.
* `Finset.subsetMargin`, `Finset.subsetSpread`, `Finset.subsetMargin_def`,
  `Finset.subsetSpread_def`, `Finset.subsetMargin_apply`, `Finset.subsetSpread_apply`,
  `Finset.subsetMargin_self`, `Finset.subsetSpread_self`, `Finset.subsetMargin_of_gt`,
  `Finset.subsetSpread_of_gt`: downward margin and upward spread operators and basic API.
* `Finset.inner_subsetMargin_left`, `Finset.inner_subsetMargin_right`,
  `Finset.inner_subsetSpread_left`, `Finset.inner_subsetSpread_right`,
  `Finset.adjoint_subsetMargin`, `Finset.adjoint_subsetSpread`,
  `Finset.isSymmetric_subsetSpread_comp_subsetMargin`,
  `Finset.isSymmetric_subsetMargin_comp_subsetSpread`, `Finset.orthogonal_range_subsetSpread`,
  `Finset.orthogonal_ker_subsetMargin`, `Finset.orthogonal_range_subsetMargin`,
  `Finset.orthogonal_ker_subsetSpread`: inner-product duality and fundamental subspaces.
* `Finset.subsetMargin_comp_subsetMargin`, `Finset.subsetSpread_comp_subsetSpread`,
  `Finset.range_subsetSpread_le`, `Finset.ker_subsetMargin_le`,
  `Finset.subsetMargin_eq_zero_of_mem_ker`: composition and nesting laws.
* `Finset.subsetSpread_injective`, `Finset.subsetMargin_surjective`,
  `Finset.finrank_range_subsetSpread`, `Finset.finrank_ker_subsetMargin`: Gottlieb's rank theorem.
* `Finset.finrank_ker_subsetMargin_fin_four`,
  `Finset.exists_ne_zero_mem_ker_subsetMargin_fin_four`,
  `Finset.not_injective_subsetSpread_fin_three`, `Finset.not_surjective_subsetMargin_fin_three`:
  non-vacuity and sharpness witnesses.
-/

public section

namespace Finset

open scoped RealInnerProductSpace

/-! ### 1. Slice cardinality and Euclidean dimension -/

section Dimension

/-- The number of `r`-element subsets of a finite ground type `V` equals
`(Fintype.card V).choose r`. -/
theorem card_subtype_card_eq (V : Type*) [Fintype V] (r : ℕ) :
    Fintype.card {s : Finset V // s.card = r} = (Fintype.card V).choose r :=
  Fintype.card_finset_len r

/-- The real dimension of `EuclideanSpace ℝ {s : Finset V // s.card = r}` equals
`(Fintype.card V).choose r`. -/
theorem finrank_euclideanSpace_subtype_card_eq (V : Type*) [Fintype V] (r : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ {s : Finset V // s.card = r}) =
      (Fintype.card V).choose r := by
  rw [finrank_euclideanSpace, card_subtype_card_eq]

end Dimension

/-! ### 2. Downward margin and upward spread operators -/

section Operators

/-- Downward margin operator `D_{j,r}` mapping `A` on `r`-element subsets to the function on
`j`-element subsets whose value at `J` is
`∑ I : {s : Finset V // s.card = r}, if J.1 ⊆ I.1 then A I else 0`. -/
@[expose] noncomputable def subsetMargin (V : Type*) [Fintype V] (j r : ℕ) :
    EuclideanSpace ℝ {s : Finset V // s.card = r} →ₗ[ℝ]
      EuclideanSpace ℝ {t : Finset V // t.card = j} where
  toFun A := WithLp.toLp 2 fun J ↦
    ∑ I : {s : Finset V // s.card = r}, @ite ℝ (J.1 ⊆ I.1) (Classical.propDecidable _) (A I) 0
  map_add' A B := by
    ext J; simp only [WithLp.ofLp_add, Pi.add_apply]; rw [← sum_add_distrib]
    exact sum_congr rfl fun I _ ↦ by split_ifs <;> simp
  map_smul' c A := by
    ext J; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun I _ ↦ by split_ifs <;> simp

/-- Upward spread operator `D_{j,r}^*` mapping `f` on `j`-element subsets to the function on
`r`-element subsets whose value at `I` is
`∑ J : {t : Finset V // t.card = j}, if J.1 ⊆ I.1 then f J else 0`. -/
@[expose] noncomputable def subsetSpread (V : Type*) [Fintype V] (j r : ℕ) :
    EuclideanSpace ℝ {t : Finset V // t.card = j} →ₗ[ℝ]
      EuclideanSpace ℝ {s : Finset V // s.card = r} where
  toFun f := WithLp.toLp 2 fun I ↦
    ∑ J : {t : Finset V // t.card = j}, @ite ℝ (J.1 ⊆ I.1) (Classical.propDecidable _) (f J) 0
  map_add' f g := by
    ext I; simp only [WithLp.ofLp_add, Pi.add_apply]; rw [← sum_add_distrib]
    exact sum_congr rfl fun J _ ↦ by split_ifs <;> simp
  map_smul' c f := by
    ext I; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun J _ ↦ by split_ifs <;> simp

/-- Definitional unfolding of `Finset.subsetMargin`. -/
theorem subsetMargin_def (V : Type*) [Fintype V] (j r : ℕ)
    (A : EuclideanSpace ℝ {s : Finset V // s.card = r}) :
    subsetMargin V j r A = WithLp.toLp 2 fun J ↦
      ∑ I : {s : Finset V // s.card = r},
        @ite ℝ (J.1 ⊆ I.1) (Classical.propDecidable _) (A I) 0 := rfl

/-- Definitional unfolding of `Finset.subsetSpread`. -/
theorem subsetSpread_def (V : Type*) [Fintype V] (j r : ℕ)
    (f : EuclideanSpace ℝ {t : Finset V // t.card = j}) :
    subsetSpread V j r f = WithLp.toLp 2 fun I ↦
      ∑ J : {t : Finset V // t.card = j},
        @ite ℝ (J.1 ⊆ I.1) (Classical.propDecidable _) (f J) 0 := rfl

/-- Coordinate evaluation of `Finset.subsetMargin`. -/
@[simp, grind =]
theorem subsetMargin_apply (V : Type*) [Fintype V] (j r : ℕ)
    (A : EuclideanSpace ℝ {s : Finset V // s.card = r}) (J : {t : Finset V // t.card = j}) :
    subsetMargin V j r A J =
      ∑ I : {s : Finset V // s.card = r},
        @ite ℝ (J.1 ⊆ I.1) (Classical.propDecidable _) (A I) 0 := rfl

/-- Coordinate evaluation of `Finset.subsetSpread`. -/
@[simp, grind =]
theorem subsetSpread_apply (V : Type*) [Fintype V] (j r : ℕ)
    (f : EuclideanSpace ℝ {t : Finset V // t.card = j}) (I : {s : Finset V // s.card = r}) :
    subsetSpread V j r f I =
      ∑ J : {t : Finset V // t.card = j},
        @ite ℝ (J.1 ⊆ I.1) (Classical.propDecidable _) (f J) 0 := rfl

/-- On the diagonal `j = r`, `Finset.subsetMargin` is the identity operator. -/
@[simp]
theorem subsetMargin_self (V : Type*) [Fintype V] (r : ℕ) :
    subsetMargin V r r = LinearMap.id := by
  ext A J; rw [subsetMargin_apply, LinearMap.id_apply]
  refine (sum_eq_single J (fun I _ hIJ ↦ ?_) (fun hJ ↦ absurd (mem_univ J) hJ)).trans (by simp)
  split_ifs with hsub
  · exact absurd (Subtype.ext (eq_of_subset_of_card_le hsub (by rw [I.2, J.2])).symm) hIJ
  · rfl

/-- On the diagonal `j = r`, `Finset.subsetSpread` is the identity operator. -/
@[simp]
theorem subsetSpread_self (V : Type*) [Fintype V] (r : ℕ) :
    subsetSpread V r r = LinearMap.id := by
  ext f I; rw [subsetSpread_apply, LinearMap.id_apply]
  refine (sum_eq_single I (fun J _ hJI ↦ ?_) (fun hI ↦ absurd (mem_univ I) hI)).trans (by simp)
  split_ifs with hsub
  · exact absurd (Subtype.ext (eq_of_subset_of_card_le hsub (by rw [J.2, I.2]))) hJI
  · rfl

/-- When `r < j`, no `r`-element set can contain a `j`-element set, so
`subsetMargin V j r = 0`. -/
theorem subsetMargin_of_gt {V : Type*} [Fintype V] {j r : ℕ} (h : r < j) :
    subsetMargin V j r = 0 := by
  ext A J; rw [subsetMargin_apply, LinearMap.zero_apply, WithLp.ofLp_zero, Pi.zero_apply]
  exact sum_eq_zero fun I _ ↦ by
    split_ifs with hsub
    · have hc := card_le_card hsub; rw [J.2, I.2] at hc; omega
    · rfl

/-- When `r < j`, no `j`-element set can be contained in an `r`-element set, so
`subsetSpread V j r = 0`. -/
theorem subsetSpread_of_gt {V : Type*} [Fintype V] {j r : ℕ} (h : r < j) :
    subsetSpread V j r = 0 := by
  ext f I; rw [subsetSpread_apply, LinearMap.zero_apply, WithLp.ofLp_zero, Pi.zero_apply]
  exact sum_eq_zero fun J _ ↦ by
    split_ifs with hsub
    · have hc := card_le_card hsub; rw [J.2, I.2] at hc; omega
    · rfl

end Operators

/-! ### 3. Inner-product duality, adjointness, and fundamental subspaces -/

section Duality

private theorem inner_euclideanSpace_eq {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫ = ∑ i : ι, x i * y i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [dotProduct, star_trivial]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Inner-product duality between `subsetMargin` on the left and `subsetSpread` on the right. -/
theorem inner_subsetMargin_left {V : Type*} [Fintype V] (j r : ℕ)
    (A : EuclideanSpace ℝ {s : Finset V // s.card = r})
    (f : EuclideanSpace ℝ {t : Finset V // t.card = j}) :
    ⟪subsetMargin V j r A, f⟫ = ⟪A, subsetSpread V j r f⟫ := by
  simp only [inner_euclideanSpace_eq, subsetMargin_apply, subsetSpread_apply, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun I _ ↦ sum_congr rfl fun J _ ↦ by split_ifs <;> ring

/-- Inner-product duality between `subsetMargin` on the right and `subsetSpread` on the left. -/
theorem inner_subsetMargin_right {V : Type*} [Fintype V] (j r : ℕ)
    (f : EuclideanSpace ℝ {t : Finset V // t.card = j})
    (A : EuclideanSpace ℝ {s : Finset V // s.card = r}) :
    ⟪f, subsetMargin V j r A⟫ = ⟪subsetSpread V j r f, A⟫ := by
  rw [real_inner_comm, inner_subsetMargin_left, real_inner_comm]

/-- Inner-product duality with `subsetSpread` on the left and `subsetMargin` on the right. -/
theorem inner_subsetSpread_left {V : Type*} [Fintype V] (j r : ℕ)
    (f : EuclideanSpace ℝ {t : Finset V // t.card = j})
    (A : EuclideanSpace ℝ {s : Finset V // s.card = r}) :
    ⟪subsetSpread V j r f, A⟫ = ⟪f, subsetMargin V j r A⟫ :=
  (inner_subsetMargin_right j r f A).symm

/-- Inner-product duality with `subsetSpread` on the right and `subsetMargin` on the left. -/
theorem inner_subsetSpread_right {V : Type*} [Fintype V] (j r : ℕ)
    (A : EuclideanSpace ℝ {s : Finset V // s.card = r})
    (f : EuclideanSpace ℝ {t : Finset V // t.card = j}) :
    ⟪A, subsetSpread V j r f⟫ = ⟪subsetMargin V j r A, f⟫ :=
  (inner_subsetMargin_left j r A f).symm

/-- The Hilbert-space adjoint of `subsetMargin V j r` is `subsetSpread V j r`. -/
@[simp]
theorem adjoint_subsetMargin (V : Type*) [Fintype V] (j r : ℕ) :
    (subsetMargin V j r).adjoint = subsetSpread V j r :=
  ((LinearMap.eq_adjoint_iff (subsetSpread V j r) (subsetMargin V j r)).mpr
    fun f A ↦ inner_subsetSpread_left j r f A).symm

/-- The Hilbert-space adjoint of `subsetSpread V j r` is `subsetMargin V j r`. -/
@[simp]
theorem adjoint_subsetSpread (V : Type*) [Fintype V] (j r : ℕ) :
    (subsetSpread V j r).adjoint = subsetMargin V j r :=
  ((LinearMap.eq_adjoint_iff (subsetMargin V j r) (subsetSpread V j r)).mpr
    fun A f ↦ inner_subsetMargin_left j r A f).symm

/-- The composite operator `subsetSpread V j r ∘ₗ subsetMargin V j r` is symmetric. -/
theorem isSymmetric_subsetSpread_comp_subsetMargin (V : Type*) [Fintype V] (j r : ℕ) :
    (subsetSpread V j r ∘ₗ subsetMargin V j r).IsSymmetric := by
  intro A B
  simp only [LinearMap.coe_comp, Function.comp_apply]
  rw [inner_subsetSpread_left, inner_subsetSpread_right]

/-- The composite operator `subsetMargin V j r ∘ₗ subsetSpread V j r` is symmetric. -/
theorem isSymmetric_subsetMargin_comp_subsetSpread (V : Type*) [Fintype V] (j r : ℕ) :
    (subsetMargin V j r ∘ₗ subsetSpread V j r).IsSymmetric := by
  intro f g
  simp only [LinearMap.coe_comp, Function.comp_apply]
  rw [inner_subsetMargin_left, inner_subsetMargin_right]

/-- The orthogonal complement of `range (subsetSpread V j r)` is `ker (subsetMargin V j r)`. -/
theorem orthogonal_range_subsetSpread (V : Type*) [Fintype V] (j r : ℕ) :
    (LinearMap.range (subsetSpread V j r))ᗮ = LinearMap.ker (subsetMargin V j r) := by
  rw [LinearMap.orthogonal_range, adjoint_subsetSpread]

/-- The orthogonal complement of `ker (subsetMargin V j r)` is `range (subsetSpread V j r)`. -/
theorem orthogonal_ker_subsetMargin (V : Type*) [Fintype V] (j r : ℕ) :
    (LinearMap.ker (subsetMargin V j r))ᗮ = LinearMap.range (subsetSpread V j r) := by
  rw [LinearMap.orthogonal_ker, adjoint_subsetMargin]

/-- The orthogonal complement of `range (subsetMargin V j r)` is `ker (subsetSpread V j r)`. -/
theorem orthogonal_range_subsetMargin (V : Type*) [Fintype V] (j r : ℕ) :
    (LinearMap.range (subsetMargin V j r))ᗮ = LinearMap.ker (subsetSpread V j r) := by
  rw [LinearMap.orthogonal_range, adjoint_subsetMargin]

/-- The orthogonal complement of `ker (subsetSpread V j r)` is `range (subsetMargin V j r)`. -/
theorem orthogonal_ker_subsetSpread (V : Type*) [Fintype V] (j r : ℕ) :
    (LinearMap.ker (subsetSpread V j r))ᗮ = LinearMap.range (subsetMargin V j r) := by
  rw [LinearMap.orthogonal_ker, adjoint_subsetSpread]

end Duality

/-! ### 4. Composition and nesting identities -/

section Composition

private lemma card_subtype_between {V : Type*} [Fintype V] [DecidableEq V] {J I : Finset V}
    (hJI : J ⊆ I) (k : ℕ) (hk : J.card ≤ k) :
    #(univ.filter fun K : {s : Finset V // s.card = k} ↦ J ⊆ K.1 ∧ K.1 ⊆ I) =
      (I.card - J.card).choose (k - J.card) := by
  have h1 :
      #(univ.filter fun K : {s : Finset V // s.card = k} ↦ J ⊆ K.1 ∧ K.1 ⊆ I) =
        #((I.powersetCard k).filter (J ⊆ ·)) := by
    refine Finset.card_bij (fun K _ ↦ K.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro K hK
      simp only [mem_filter, mem_univ, true_and, mem_powersetCard] at hK ⊢
      exact ⟨⟨hK.2, K.2⟩, hK.1⟩
    · intro K hK
      simp only [mem_filter, mem_powersetCard] at hK
      exact ⟨⟨K, hK.1.2⟩, by simp [hK.1.1, hK.2], rfl⟩
  rw [h1, card_filter_powersetCard_subset J I k hJI hk]

/-- Transitivity of downward margin operators:
`subsetMargin V j k ∘ₗ subsetMargin V k r = ((r - j).choose (k - j) : ℝ) • subsetMargin V j r`
for `j ≤ k ≤ r`. -/
theorem subsetMargin_comp_subsetMargin {V : Type*} [Fintype V] {j k r : ℕ}
    (hjk : j ≤ k) (hkr : k ≤ r) :
    subsetMargin V j k ∘ₗ subsetMargin V k r =
      ((r - j).choose (k - j) : ℝ) • subsetMargin V j r := by
  have hjr : j ≤ r := hjk.trans hkr
  clear hjr
  ext A J
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, subsetMargin_apply, mul_sum]
  have hswap :
      ∀ K : {s : Finset V // s.card = k},
        @ite ℝ (J.1 ⊆ K.1) (Classical.propDecidable _)
          (∑ I : {s : Finset V // s.card = r},
            @ite ℝ (K.1 ⊆ I.1) (Classical.propDecidable _) (A I) 0) 0 =
        ∑ I : {s : Finset V // s.card = r},
          @ite ℝ (J.1 ⊆ K.1 ∧ K.1 ⊆ I.1) (Classical.propDecidable _) (A I) 0 := fun K ↦ by
    by_cases hJK : J.1 ⊆ K.1
    · rw [(@ite_eq_left_iff ℝ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hJK h]
      refine sum_congr rfl fun I _ ↦ ?_
      by_cases hKI : K.1 ⊆ I.1
      · rw [(@ite_eq_left_iff ℝ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hKI h,
          (@ite_eq_left_iff ℝ _ (Classical.propDecidable _) _ _).mpr fun h ↦
            absurd ⟨hJK, hKI⟩ h]
      · rw [(@ite_eq_right_iff ℝ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hKI,
          (@ite_eq_right_iff ℝ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h.2 hKI]
    · rw [(@ite_eq_right_iff ℝ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hJK]
      exact (sum_eq_zero fun I _ ↦
        (@ite_eq_right_iff ℝ _ (Classical.propDecidable _) _ _).mpr fun h ↦
          absurd h.1 hJK).symm
  trans ∑ K : {s : Finset V // s.card = k}, ∑ I : {s : Finset V // s.card = r},
      @ite ℝ (J.1 ⊆ K.1 ∧ K.1 ⊆ I.1) (Classical.propDecidable _) (A I) 0
  · exact sum_congr rfl fun K _ ↦ hswap K
  rw [sum_comm]
  refine sum_congr rfl fun I _ ↦ ?_
  by_cases hJI : J.1 ⊆ I.1
  · rw [(@ite_eq_left_iff ℝ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hJI h]
    classical
    have hite :
        (∑ K : {s : Finset V // s.card = k},
          @ite ℝ (J.1 ⊆ K.1 ∧ K.1 ⊆ I.1) (Classical.propDecidable _) (A I) 0) =
        ∑ K : {s : Finset V // s.card = k}, if J.1 ⊆ K.1 ∧ K.1 ⊆ I.1 then A I else 0 :=
      sum_congr rfl fun K _ ↦ by
        by_cases hcond : J.1 ⊆ K.1 ∧ K.1 ⊆ I.1
        · rw [(@ite_eq_left_iff ℝ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hcond h,
            ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
        · rw [(@ite_eq_right_iff ℝ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hcond,
            ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    rw [hite, ← sum_filter, sum_const, nsmul_eq_mul,
      card_subtype_between hJI k (by rw [J.2]; exact hjk), J.2, I.2]
  · rw [(@ite_eq_right_iff ℝ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hJI,
      mul_zero]
    exact sum_eq_zero fun K _ ↦
      (@ite_eq_right_iff ℝ _ (Classical.propDecidable _) _ _).mpr fun h ↦
        absurd (h.1.trans h.2) hJI

/-- Transitivity of upward spread operators:
`subsetSpread V k r ∘ₗ subsetSpread V j k = ((r - j).choose (k - j) : ℝ) • subsetSpread V j r`
for `j ≤ k ≤ r`. -/
theorem subsetSpread_comp_subsetSpread {V : Type*} [Fintype V] {j k r : ℕ}
    (hjk : j ≤ k) (hkr : k ≤ r) :
    subsetSpread V k r ∘ₗ subsetSpread V j k =
      ((r - j).choose (k - j) : ℝ) • subsetSpread V j r := by
  have hadj : (subsetSpread V k r ∘ₗ subsetSpread V j k).adjoint =
      (((r - j).choose (k - j) : ℝ) • subsetSpread V j r).adjoint := by
    rw [LinearMap.adjoint_comp, adjoint_subsetSpread, adjoint_subsetSpread,
      map_smulₛₗ, starRingEnd_apply, star_trivial, adjoint_subsetSpread]
    exact subsetMargin_comp_subsetMargin hjk hkr
  simpa only [LinearMap.adjoint_adjoint] using congrArg LinearMap.adjoint hadj

/-- Monotonicity of ranges of `subsetSpread`: for `j ≤ k ≤ r`,
`range (subsetSpread V j r) ≤ range (subsetSpread V k r)`. -/
theorem range_subsetSpread_le {V : Type*} [Fintype V] {j k r : ℕ}
    (hjk : j ≤ k) (hkr : k ≤ r) :
    LinearMap.range (subsetSpread V j r) ≤ LinearMap.range (subsetSpread V k r) := by
  rintro _ ⟨f, rfl⟩
  have hpos : (0 : ℝ) < ((r - j).choose (k - j) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hkr j)
  refine ⟨((r - j).choose (k - j) : ℝ)⁻¹ • subsetSpread V j k f, ?_⟩
  rw [map_smul]
  have hcomp := congrArg (fun T ↦ T f) (subsetSpread_comp_subsetSpread (V := V) hjk hkr)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply] at hcomp
  rw [hcomp, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

/-- Monotonicity of kernels of `subsetMargin`: for `j ≤ k ≤ r`,
`ker (subsetMargin V k r) ≤ ker (subsetMargin V j r)`. -/
theorem ker_subsetMargin_le {V : Type*} [Fintype V] {j k r : ℕ}
    (hjk : j ≤ k) (hkr : k ≤ r) :
    LinearMap.ker (subsetMargin V k r) ≤ LinearMap.ker (subsetMargin V j r) := by
  intro A hA
  rw [LinearMap.mem_ker] at hA ⊢
  have hcomp := congrArg (fun T ↦ T A) (subsetMargin_comp_subsetMargin (V := V) hjk hkr)
  simp only [LinearMap.coe_comp, Function.comp_apply, hA, map_zero, LinearMap.smul_apply] at hcomp
  have hpos : (0 : ℝ) < ((r - j).choose (k - j) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hkr j)
  exact (smul_eq_zero.mp hcomp.symm).resolve_left hpos.ne'

/-- Explicit vanishing form of `ker_subsetMargin_le`: if `A ∈ ker (subsetMargin V k r)` and
`j ≤ k ≤ r`, then `subsetMargin V j r A = 0`. -/
theorem subsetMargin_eq_zero_of_mem_ker {V : Type*} [Fintype V] {j k r : ℕ}
    (hjk : j ≤ k) (hkr : k ≤ r) {A : EuclideanSpace ℝ {s : Finset V // s.card = r}}
    (hA : A ∈ LinearMap.ker (subsetMargin V k r)) :
    subsetMargin V j r A = 0 :=
  LinearMap.mem_ker.mp (ker_subsetMargin_le hjk hkr hA)

end Composition

/-! ### 5. Gottlieb's Rank Theorem (1966) -/

section Gottlieb

private lemma sum_disjoint_of_subsetSpread_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {j r : ℕ} (hjr : j ≤ r) (hcard : j + r ≤ Fintype.card V)
    {f : EuclideanSpace ℝ {t : Finset V // t.card = j}} (hf : subsetSpread V j r f = 0)
    (C : Finset V) (hC : C.card = j) :
    ∑ K : {t : Finset V // t.card = j}, (if Disjoint C K.1 then f K else 0) = 0 := by
  have hcomp := congrArg (fun T ↦ T f)
    (subsetSpread_comp_subsetSpread (V := V) hjr (by omega : r ≤ Fintype.card V - j))
  simp only [LinearMap.coe_comp, Function.comp_apply, hf, map_zero, LinearMap.smul_apply] at hcomp
  have hpos : (0 : ℝ) < ((Fintype.card V - j - j).choose (r - j) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have h0 : subsetSpread V j (Fintype.card V - j) f = 0 :=
    (smul_eq_zero.mp hcomp.symm).resolve_left hpos.ne'
  let Uc : Finset V := univ \ C
  have hUc : Uc.card = Fintype.card V - j := by
    rw [card_sdiff_of_subset (subset_univ C), card_univ, hC]
  have heval := congrArg (fun x : EuclideanSpace ℝ {s : Finset V // s.card = Fintype.card V - j} ↦
    x ⟨Uc, hUc⟩) h0
  simp only [subsetSpread_apply, WithLp.ofLp_zero, Pi.zero_apply] at heval
  refine Eq.trans ?_ heval
  refine sum_congr rfl fun K _ ↦ ?_
  have hiff : K.1 ⊆ Uc ↔ Disjoint C K.1 := by
    rw [subset_sdiff]
    exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨subset_univ K.1, h.symm⟩⟩
  by_cases hCK : Disjoint C K.1
  · have hKU : K.1 ⊆ Uc := hiff.mpr hCK
    exact (ite_eq_left_iff.mpr fun h ↦ absurd hCK h).trans
      ((ite_eq_left_iff.mpr fun h ↦ absurd hKU h).symm)
  · have hKU : ¬ K.1 ⊆ Uc := fun h ↦ hCK (hiff.mp h)
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h hCK).trans
      ((ite_eq_right_iff.mpr fun h ↦ absurd h hKU).symm)

private lemma sum_disjoint_of_card_le {V : Type*} [Fintype V] [DecidableEq V] {j r : ℕ}
    (hjr : j ≤ r) (hcard : j + r ≤ Fintype.card V)
    {f : EuclideanSpace ℝ {t : Finset V // t.card = j}} (hf : subsetSpread V j r f = 0) :
    ∀ m : ℕ, ∀ C : Finset V, C.card ≤ j → j - C.card = m →
      ∑ K : {t : Finset V // t.card = j}, (if Disjoint C K.1 then f K else 0) = 0 := by
  intro m
  induction m with
  | zero => intro C hCj hm; exact sum_disjoint_of_subsetSpread_eq_zero hjr hcard hf C (by omega)
  | succ m ih =>
    intro C hCj hm
    have hClt : C.card < j := by omega
    have hsum_ins :
        ∑ x ∈ (univ \ C : Finset V),
          ∑ K : {t : Finset V // t.card = j},
            (if Disjoint (insert x C) K.1 then f K else 0) = 0 := by
      refine sum_eq_zero fun x hx ↦ ?_
      have hcard_ins : (insert x C).card = C.card + 1 :=
        card_insert_of_notMem (mem_sdiff.mp hx).2
      exact ih (insert x C) (by omega) (by omega)
    rw [sum_comm] at hsum_ins
    have hcount :
        ∀ K : {t : Finset V // t.card = j},
          (∑ x ∈ (univ \ C : Finset V), if Disjoint (insert x C) K.1 then f K else 0) =
          ((Fintype.card V - C.card - j : ℕ) : ℝ) * (if Disjoint C K.1 then f K else 0) := by
      intro K
      by_cases hCK : Disjoint C K.1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hCK h]
        have hfilt :
            (univ \ C : Finset V).filter (fun x ↦ Disjoint (insert x C) K.1) =
              univ \ (C ∪ K.1) := by
          ext x
          simp only [mem_filter, mem_sdiff, mem_univ, true_and, disjoint_insert_left, mem_union,
            not_or]
          exact ⟨fun ⟨hxC, hxK, _⟩ ↦ ⟨hxC, hxK⟩, fun ⟨hxC, hxK⟩ ↦ ⟨hxC, hxK, hCK⟩⟩
        have hcard_sdiff : #(univ \ (C ∪ K.1)) = Fintype.card V - C.card - j := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, card_union_of_disjoint hCK, K.2]
          omega
        rw [← sum_filter, hfilt, sum_const, nsmul_eq_mul, hcard_sdiff]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hCK, mul_zero]
        exact sum_eq_zero fun x _ ↦
          ite_eq_right_iff.mpr fun h ↦ absurd (h.mono_left (subset_insert x C)) hCK
    simp_rw [hcount, ← mul_sum] at hsum_ins
    have hpos : (0 : ℝ) < ((Fintype.card V - C.card - j : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < Fintype.card V - C.card - j)
    exact (mul_eq_zero.mp hsum_ins).resolve_left hpos.ne'

private lemma sum_subset_and_disjoint_eq_zero {V : Type*} [Fintype V] [DecidableEq V] {j r : ℕ}
    (hjr : j ≤ r) (hcard : j + r ≤ Fintype.card V)
    {f : EuclideanSpace ℝ {t : Finset V // t.card = j}} (hf : subsetSpread V j r f = 0) :
    ∀ k : ℕ, ∀ A C : Finset V, A.card = k → Disjoint A C → A.card + C.card ≤ j →
      ∑ K : {t : Finset V // t.card = j}, (if A ⊆ K.1 ∧ Disjoint C K.1 then f K else 0) = 0 := by
  intro k
  induction k with
  | zero =>
    intro A C hA _ hAC
    obtain rfl : A = ∅ := card_eq_zero.mp hA
    simp only [empty_subset, true_and]
    exact sum_disjoint_of_card_le hjr hcard hf (j - C.card) C (by simpa using hAC) rfl
  | succ k ih =>
    intro A C hA hdisj hAC
    obtain ⟨a, haA⟩ := card_pos.mp (by omega : 0 < A.card)
    let A' : Finset V := A.erase a
    have hcard_erase : A'.card + 1 = A.card := card_erase_add_one haA
    have hA' : A'.card = k := by omega
    have haC : a ∉ C := disjoint_left.mp hdisj haA
    have hdisj1 : Disjoint A' C := hdisj.mono_left (erase_subset a A)
    have hdisj2 : Disjoint A' (insert a C) :=
      disjoint_insert_right.mpr ⟨notMem_erase a A, hdisj1⟩
    have h1 := ih A' C hA' hdisj1 (by omega)
    have h2 := ih A' (insert a C) hA' hdisj2 (by rw [card_insert_of_notMem haC]; omega)
    have hsplit :
        ∀ K : {t : Finset V // t.card = j},
          (if A ⊆ K.1 ∧ Disjoint C K.1 then f K else 0) +
            (if A' ⊆ K.1 ∧ Disjoint (insert a C) K.1 then f K else 0) =
          (if A' ⊆ K.1 ∧ Disjoint C K.1 then f K else 0) := by
      intro K
      have hA_eq : insert a A' = A := insert_erase haA
      by_cases hcond : A' ⊆ K.1 ∧ Disjoint C K.1
      · by_cases haK : a ∈ K.1
        · have hleft : A ⊆ K.1 ∧ Disjoint C K.1 := by
            rw [← hA_eq, insert_subset_iff]
            exact ⟨⟨haK, hcond.1⟩, hcond.2⟩
          have hright : ¬ (A' ⊆ K.1 ∧ Disjoint (insert a C) K.1) := fun h ↦
            (disjoint_insert_left.mp h.2).1 haK
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hleft h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hright,
            ite_eq_left_iff.mpr fun h ↦ absurd hcond h, add_zero]
        · have hleft : ¬ (A ⊆ K.1 ∧ Disjoint C K.1) := fun h ↦ haK (h.1 haA)
          have hright : A' ⊆ K.1 ∧ Disjoint (insert a C) K.1 :=
            ⟨hcond.1, disjoint_insert_left.mpr ⟨haK, hcond.2⟩⟩
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hleft,
            ite_eq_left_iff.mpr fun h ↦ absurd hright h,
            ite_eq_left_iff.mpr fun h ↦ absurd hcond h, zero_add]
      · have hleft : ¬ (A ⊆ K.1 ∧ Disjoint C K.1) := fun h ↦
          hcond ⟨(erase_subset a A).trans h.1, h.2⟩
        have hright : ¬ (A' ⊆ K.1 ∧ Disjoint (insert a C) K.1) := fun h ↦
          hcond ⟨h.1, h.2.mono_left (subset_insert a C)⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hleft,
          ite_eq_right_iff.mpr fun h ↦ absurd h hright,
          ite_eq_right_iff.mpr fun h ↦ absurd h hcond, add_zero]
    have hsum_eq :
        (∑ K : {t : Finset V // t.card = j}, if A ⊆ K.1 ∧ Disjoint C K.1 then f K else 0) +
        (∑ K : {t : Finset V // t.card = j},
          if A' ⊆ K.1 ∧ Disjoint (insert a C) K.1 then f K else 0) =
        ∑ K : {t : Finset V // t.card = j}, if A' ⊆ K.1 ∧ Disjoint C K.1 then f K else 0 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun K _ ↦ hsplit K
    linarith

/-- **Gottlieb's full-rank theorem (1966)**, injectivity form: whenever `j ≤ r` and
`j + r ≤ Fintype.card V`, the upward spread operator `Finset.subsetSpread V j r` is injective. -/
theorem subsetSpread_injective {V : Type*} [Fintype V] {j r : ℕ}
    (hjr : j ≤ r) (hcard : j + r ≤ Fintype.card V) :
    Function.Injective (subsetSpread V j r) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro f hf
  ext K₀
  have hsingle := sum_subset_and_disjoint_eq_zero hjr hcard hf j K₀.1 ∅ K₀.2
    (disjoint_empty_right K₀.1) (by simp [K₀.2])
  have hsum :
      (∑ K : {t : Finset V // t.card = j}, if K₀.1 ⊆ K.1 ∧ Disjoint ∅ K.1 then f K else 0) =
        f K₀ := by
    refine (sum_eq_single K₀ (fun K _ hK ↦ ?_) (fun h ↦ absurd (mem_univ K₀) h)).trans ?_
    · exact ite_eq_right_iff.mpr fun h ↦
        absurd (Subtype.ext (eq_of_subset_of_card_le h.1 (by rw [K.2, K₀.2])).symm) hK
    · simp
  rw [hsum] at hsingle
  exact hsingle

/-- **Gottlieb's full-rank theorem (1966)**, surjectivity form: whenever `j ≤ r` and
`j + r ≤ Fintype.card V`, the downward margin operator `Finset.subsetMargin V j r` is
surjective. -/
theorem subsetMargin_surjective {V : Type*} [Fintype V] {j r : ℕ}
    (hjr : j ≤ r) (hcard : j + r ≤ Fintype.card V) :
    Function.Surjective (subsetMargin V j r) := by
  rw [← LinearMap.range_eq_top, ← Submodule.orthogonal_eq_bot_iff,
    orthogonal_range_subsetMargin, LinearMap.ker_eq_bot]
  exact subsetSpread_injective hjr hcard

/-- Under Gottlieb's hypotheses `j ≤ r` and `j + r ≤ Fintype.card V`, the image of
`subsetSpread V j r` has dimension `(Fintype.card V).choose j`. -/
theorem finrank_range_subsetSpread {V : Type*} [Fintype V] {j r : ℕ}
    (hjr : j ≤ r) (hcard : j + r ≤ Fintype.card V) :
    Module.finrank ℝ (LinearMap.range (subsetSpread V j r)) = (Fintype.card V).choose j := by
  rw [LinearMap.finrank_range_of_inj (subsetSpread_injective hjr hcard),
    finrank_euclideanSpace_subtype_card_eq]

/-- Under Gottlieb's hypotheses `j ≤ r` and `j + r ≤ Fintype.card V`, the kernel of
`subsetMargin V j r` has dimension `(Fintype.card V).choose r - (Fintype.card V).choose j`. -/
theorem finrank_ker_subsetMargin {V : Type*} [Fintype V] {j r : ℕ}
    (hjr : j ≤ r) (hcard : j + r ≤ Fintype.card V) :
    Module.finrank ℝ (LinearMap.ker (subsetMargin V j r)) =
      (Fintype.card V).choose r - (Fintype.card V).choose j := by
  have hadd :=
    Submodule.finrank_add_finrank_orthogonal (LinearMap.range (subsetSpread V j r))
  rw [orthogonal_range_subsetSpread, finrank_range_subsetSpread hjr hcard,
    finrank_euclideanSpace_subtype_card_eq] at hadd
  omega

end Gottlieb

/-! ### 6. Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def finFourKerWitness :
    EuclideanSpace ℝ {s : Finset (Fin 4) // s.card = 2} :=
  WithLp.toLp 2 fun s ↦
    @ite ℝ (s.1 = ({0, 1} : Finset (Fin 4))) (Classical.propDecidable _) 1
      (@ite ℝ (s.1 = ({2, 3} : Finset (Fin 4))) (Classical.propDecidable _) 1
        (@ite ℝ (s.1 = ({0, 2} : Finset (Fin 4))) (Classical.propDecidable _) (-1)
          (@ite ℝ (s.1 = ({1, 3} : Finset (Fin 4))) (Classical.propDecidable _) (-1) 0)))

private lemma finFourKerWitness_mem_ker :
    finFourKerWitness ∈ LinearMap.ker (subsetMargin (Fin 4) 1 2) := by
  classical
  rw [LinearMap.mem_ker]
  ext J
  rw [subsetMargin_apply, WithLp.ofLp_zero, Pi.zero_apply]
  rcases card_eq_one.mp J.2 with ⟨x, hx⟩
  let s01 : {s : Finset (Fin 4) // s.card = 2} := ⟨{0, 1}, by decide⟩
  let s23 : {s : Finset (Fin 4) // s.card = 2} := ⟨{2, 3}, by decide⟩
  let s02 : {s : Finset (Fin 4) // s.card = 2} := ⟨{0, 2}, by decide⟩
  let s13 : {s : Finset (Fin 4) // s.card = 2} := ⟨{1, 3}, by decide⟩
  have hzero : ∀ I ∈ (univ : Finset {s : Finset (Fin 4) // s.card = 2}),
      I ∉ ({s01, s23, s02, s13} : Finset _) →
      @ite ℝ (J.1 ⊆ I.1) (Classical.propDecidable _) (finFourKerWitness I) 0 = 0 := by
    intro I _ hI
    simp only [mem_insert, mem_singleton, not_or] at hI
    have hne : I.1 ≠ {0, 1} ∧ I.1 ≠ {2, 3} ∧ I.1 ≠ {0, 2} ∧ I.1 ≠ {1, 3} :=
      ⟨fun h ↦ hI.1 (Subtype.ext h), fun h ↦ hI.2.1 (Subtype.ext h),
        fun h ↦ hI.2.2.1 (Subtype.ext h), fun h ↦ hI.2.2.2 (Subtype.ext h)⟩
    simp only [finFourKerWitness, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, ↓reduceIte, ite_self]
  rw [← sum_subset (subset_univ ({s01, s23, s02, s13} : Finset _)) hzero,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  have hif :
      ∀ I : {s : Finset (Fin 4) // s.card = 2},
        @ite ℝ (J.1 ⊆ I.1) (Classical.propDecidable _) (finFourKerWitness I) 0 =
          if x ∈ I.1 then finFourKerWitness I else 0 := fun I ↦ by
    have hiff : J.1 ⊆ I.1 ↔ x ∈ I.1 := by rw [hx, singleton_subset_iff]
    by_cases hxI : x ∈ I.1
    · have hJI : J.1 ⊆ I.1 := hiff.mpr hxI
      simp only [hxI, hJI, ↓reduceIte]
    · have hJI : ¬ J.1 ⊆ I.1 := fun h ↦ hxI (hiff.mp h)
      simp only [hxI, hJI, ↓reduceIte]
  rw [hif s01, hif s23, hif s02, hif s13]
  have hval : finFourKerWitness s01 = 1 ∧ finFourKerWitness s23 = 1 ∧
      finFourKerWitness s02 = -1 ∧ finFourKerWitness s13 = -1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [finFourKerWitness, s01, s23, s02, s13,
      show ({2, 3} : Finset (Fin 4)) ≠ {0, 1} by decide,
      show ({0, 2} : Finset (Fin 4)) ≠ {0, 1} by decide,
      show ({0, 2} : Finset (Fin 4)) ≠ {2, 3} by decide,
      show ({1, 3} : Finset (Fin 4)) ≠ {0, 1} by decide,
      show ({1, 3} : Finset (Fin 4)) ≠ {2, 3} by decide,
      show ({1, 3} : Finset (Fin 4)) ≠ {0, 2} by decide]
  rw [hval.1, hval.2.1, hval.2.2.1, hval.2.2.2]
  fin_cases x <;> norm_num [s01, s23, s02, s13]

/-- Non-vacuity witness on `Fin 4` (`j = 1`, `r = 2`):
`Module.finrank ℝ (LinearMap.ker (subsetMargin (Fin 4) 1 2)) = 2`. -/
theorem finrank_ker_subsetMargin_fin_four :
    Module.finrank ℝ (LinearMap.ker (subsetMargin (Fin 4) 1 2)) = 2 := by
  have h := finrank_ker_subsetMargin (V := Fin 4) (j := 1) (r := 2) (by decide) (by simp)
  rw [Fintype.card_fin] at h
  norm_num at h
  exact h

/-- Non-vacuity witness on `Fin 4` (`j = 1`, `r = 2`): there exists an explicit nonzero vector in
`LinearMap.ker (subsetMargin (Fin 4) 1 2)`. -/
theorem exists_ne_zero_mem_ker_subsetMargin_fin_four :
    ∃ A : EuclideanSpace ℝ {s : Finset (Fin 4) // s.card = 2},
      A ≠ 0 ∧ A ∈ LinearMap.ker (subsetMargin (Fin 4) 1 2) := by
  refine ⟨finFourKerWitness, ?_, finFourKerWitness_mem_ker⟩
  intro h0
  have hval := congrArg (fun x : EuclideanSpace ℝ {s : Finset (Fin 4) // s.card = 2} ↦
    x ⟨{0, 1}, by decide⟩) h0
  simp [finFourKerWitness] at hval

/-- Sharpness witness for `j + r > Fintype.card V`: on `Fin 3` with `j = 1` and `r = 3`
(`j ≤ r` and `j + r = 4 > 3`), `subsetSpread (Fin 3) 1 3` is not injective. -/
theorem not_injective_subsetSpread_fin_three :
    ¬ Function.Injective (subsetSpread (Fin 3) 1 3) := by
  intro hinj
  have hfin := LinearMap.finrank_range_of_inj hinj
  have hle : Module.finrank ℝ (LinearMap.range (subsetSpread (Fin 3) 1 3)) ≤
      Module.finrank ℝ (EuclideanSpace ℝ {s : Finset (Fin 3) // s.card = 3}) :=
    Submodule.finrank_le _
  rw [hfin, finrank_euclideanSpace_subtype_card_eq, finrank_euclideanSpace_subtype_card_eq,
    Fintype.card_fin] at hle
  norm_num at hle

/-- Sharpness witness for `j + r > Fintype.card V`: on `Fin 3` with `j = 1` and `r = 3`
(`j ≤ r` and `j + r = 4 > 3`), `subsetMargin (Fin 3) 1 3` is not surjective. -/
theorem not_surjective_subsetMargin_fin_three :
    ¬ Function.Surjective (subsetMargin (Fin 3) 1 3) := by
  intro hsurj
  rw [← LinearMap.range_eq_top, ← Submodule.orthogonal_eq_bot_iff,
    orthogonal_range_subsetMargin, LinearMap.ker_eq_bot] at hsurj
  exact not_injective_subsetSpread_fin_three hsurj

end Witnesses

end Finset
