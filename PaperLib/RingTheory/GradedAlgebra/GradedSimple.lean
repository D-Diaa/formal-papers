module

public import PaperLib.RingTheory.GradedAlgebra.GradedWedderburn

import TauCeti.RingTheory.Idempotents.Conjugate
import TauCeti.RingTheory.Idempotents.Primitive.Basic
import TauCeti.RingTheory.Idempotents.Matrix
import TauCeti.RingTheory.SimpleRing.Pi
import TauCeti.RingTheory.Semisimple.MatrixDivisionRing
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Grouped Block Form and Classification of Graded-Simple Algebras

This module builds on the Graded Wedderburn–Artin theorem (`GradedWedderburn`) and induced matrix
gradings (`MatrixGrading`) to establish the grouped block normal form and isomorphism
classification of finite-dimensional graded-simple algebras over an arbitrary field `K`
(Elduque–Kochetov Definition 2.11, Corollary 2.12; Bahturin–Zaicev 2002):

1. **Reindexing equivalence** (`matrixGradingEquivReindex`): any bijection `e : Fin t' ≃ Fin t`
   induces a graded `K`-algebra isomorphism `matrixGrading 𝒟 γ ≃ₐᵍ[K] matrixGrading 𝒟 (γ ∘ e)`.
2. **Grouped block form** (`exists_gradedAlgEquiv_matrixBlockTensorGrading`,
   `exists_gradedAlgEquiv_matrixBlockGrading`): for an arbitrary group `G` (in particular any
   abelian group `G`), every finite-dimensional `G`-graded simple `K`-algebra `(A, 𝒜)` is
   graded-isomorphic to `matrixBlockTensorGrading 𝒟 κ γ` with `0 < s`, `∀ i, 0 < κ i`,
   `Antitone κ`, and pairwise distinct cosets `(γ i)⁻¹ * γ j ∉ hdiv.supportSubgroup 𝒟` for `i ≠ j`.
3. **Abelian isomorphism classification** (`nonempty_gradedAlgEquiv_matrixBlockTensorGrading_iff`,
   `nonempty_gradedAlgEquiv_matrixBlockGrading_iff`): when `G` is abelian and `0 < s, s'`, two
   grouped matrix-tensor gradings `matrixBlockTensorGrading 𝒟 κ γ` and
   `matrixBlockTensorGrading 𝒟' κ' γ'` (with positive block sizes and pairwise distinct cosets
   modulo the support subgroups) are graded-isomorphic if and only if `𝒟 ≃ₐᵍ[K] 𝒟'` and there
   exist `hs : s = s'`, `g : G`, `π : Equiv.Perm (Fin s)`, and `h : Fin s → G` with
   `∀ i, h i ∈ hdiv.supportSubgroup 𝒟` such that
   `κ' (Fin.cast hs i) = κ (π i)` and `γ' (Fin.cast hs i) = γ (π i) * h i * g` for all `i`.

## Main declarations

- `GradedAlgebra.matrixGradingEquivReindex`
- `GradedAlgebra.exists_gradedAlgEquiv_matrixBlockGrading`
- `GradedAlgebra.exists_gradedAlgEquiv_matrixBlockTensorGrading`
- `GradedAlgebra.nonempty_gradedAlgEquiv_matrixBlockGrading_iff`
- `GradedAlgebra.nonempty_gradedAlgEquiv_matrixBlockTensorGrading_iff`
-/

public section

namespace GradedAlgebra

/-! ### 1. Matrix reindexing and grouped block normal form -/

section GroupedBlockForm

variable {K G D : Type*} [CommSemiring K] [Group G] [DecidableEq G] [Ring D] [Algebra K D]

/-- Reindexing the matrix rows and columns by a bijection `e : Fin t' ≃ Fin t` induces a graded
`K`-algebra isomorphism `matrixGrading 𝒟 γ ≃ₐᵍ[K] matrixGrading 𝒟 (γ ∘ e)`. -/
@[expose]
def matrixGradingEquivReindex (𝒟 : Additive G → Submodule K D) [GradedAlgebra 𝒟]
    {t t' : ℕ} (γ : Fin t → G) (e : Fin t' ≃ Fin t) :
    matrixGrading 𝒟 γ ≃ₐᵍ[K] matrixGrading 𝒟 (γ ∘ e) :=
  let eAlg : Matrix (Fin t) (Fin t) D ≃ₐ[K] Matrix (Fin t') (Fin t') D :=
    Matrix.reindexAlgEquiv K D e.symm
  { eAlg, eAlg.toAlgHom with
    map_mem := fun {_ M} hM i j ↦ by
      change M (e i) (e j) ∈ 𝒟 (Additive.ofMul ((γ (e i))⁻¹ * _ * γ (e j)))
      exact hM (e i) (e j) }

@[simp]
theorem matrixGradingEquivReindex_apply (𝒟 : Additive G → Submodule K D) [GradedAlgebra 𝒟]
    {t t' : ℕ} (γ : Fin t → G) (e : Fin t' ≃ Fin t)
    (M : Matrix (Fin t) (Fin t) D) (i j : Fin t') :
    (matrixGradingEquivReindex 𝒟 γ e M) i j = M (e i) (e j) := rfl

end GroupedBlockForm

section ExistsGroupedBlockForm

universe u

variable {K G : Type*} {A : Type u} [Field K] [Group G] [DecidableEq G] [Ring A] [Algebra K A]
  {𝒜 : Additive G → Submodule K A} [GradedAlgebra 𝒜]

/-- **Existence of grouped block form (matrix version)**: every finite-dimensional `G`-graded
simple `K`-algebra `(A, 𝒜)` is graded-isomorphic to `matrixBlockGrading 𝒟 κ γ` with `0 < s`,
positive non-increasing block sizes `κ : Fin s → ℕ` (`∀ i, 0 < κ i`, `Antitone κ`), and block
representatives `γ : Fin s → G` lying in pairwise distinct left cosets of
`hdiv.supportSubgroup 𝒟`. -/
theorem exists_gradedAlgEquiv_matrixBlockGrading [FiniteDimensional K A]
    (hgs : IsGradedSimple 𝒜) :
    ∃ (s : ℕ) (_ : 0 < s) (D : Type u) (_ : Ring D) (_ : Algebra K D) (_ : FiniteDimensional K D)
      (𝒟 : Additive G → Submodule K D) (_ : GradedAlgebra 𝒟) (hdiv : IsGradedDivision 𝒟)
      (κ : Fin s → ℕ) (γ : Fin s → G),
      (∀ i, 0 < κ i) ∧ Antitone κ ∧
      (∀ i j : Fin s, i ≠ j → (γ i)⁻¹ * γ j ∉ hdiv.supportSubgroup 𝒟) ∧
      Nonempty (𝒜 ≃ₐᵍ[K] matrixBlockGrading 𝒟 κ γ) := by
  classical
  obtain ⟨t, ht, D, _, _, _, 𝒟, _, hdiv, γ₀, ⟨e₀⟩⟩ := exists_gradedAlgEquiv_matrixGrading hgs
  let H : Subgroup G := hdiv.supportSubgroup 𝒟
  let q : Fin t → G ⧸ H := fun i ↦ QuotientGroup.mk (γ₀ i)
  let Q : Finset (G ⧸ H) := Finset.univ.image q
  let s : ℕ := Q.card
  have hs_pos : 0 < s := by
    refine Finset.card_pos.mpr ⟨q ⟨0, ht⟩, Finset.mem_image.mpr ⟨⟨0, ht⟩, Finset.mem_univ _, rfl⟩⟩
  let fiber : (G ⧸ H) → Finset (Fin t) := fun c ↦ Finset.univ.filter (fun i ↦ q i = c)
  let eQ₀ : Fin s ≃ Q := Q.equivFin.symm
  let cnt₀ : Fin s → ℕ := fun l ↦ (fiber (eQ₀ l).1).card
  let π : Equiv.Perm (Fin s) := Tuple.sortDesc cnt₀
  let c : Fin s → G ⧸ H := fun l ↦ (eQ₀ (π l)).1
  have hc_inj : Function.Injective c := fun i j hij ↦
    π.injective (eQ₀.injective (Subtype.ext hij))
  have hc_mem : ∀ l : Fin s, c l ∈ Q := fun l ↦ (eQ₀ (π l)).2
  let κ : Fin s → ℕ := fun l ↦ (fiber (c l)).card
  have hκ_anti : Antitone κ := Tuple.antitone_sortDesc cnt₀
  have hfiber_ne : ∀ l : Fin s, (fiber (c l)).Nonempty := fun l ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hc_mem l)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hκ_pos : ∀ l : Fin s, 0 < κ l := fun l ↦ Finset.card_pos.mpr (hfiber_ne l)
  let rep : Fin s → Fin t := fun l ↦ (hfiber_ne l).choose
  have hrep_q : ∀ l : Fin s, q (rep l) = c l := fun l ↦
    (Finset.mem_filter.mp (hfiber_ne l).choose_spec).2
  let γ : Fin s → G := fun l ↦ γ₀ (rep l)
  have hγ_dist : ∀ i j : Fin s, i ≠ j → (γ i)⁻¹ * γ j ∉ H := fun i j hij hmem ↦ by
    have hqeq : QuotientGroup.mk (s := H) (γ i) = QuotientGroup.mk (s := H) (γ j) :=
      QuotientGroup.eq.mpr hmem
    have hceq : c i = c j := by
      rw [← hrep_q i, ← hrep_q j]
      exact hqeq
    exact hij (hc_inj hceq)
  -- Build the partition equivalence `τ : Fin (∑ l, κ l) ≃ Fin t` grouping each coset fiber.
  let eQ : Fin s ≃ Q := π.trans eQ₀
  have heQ_val : ∀ l : Fin s, (eQ l).1 = c l := fun _ ↦ rfl
  let fibIdx : Fin t → Fin s := fun k ↦
    eQ.symm ⟨q k, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
  have hfibIdx_c : ∀ k : Fin t, c (fibIdx k) = q k := fun k ↦ by
    rw [← heQ_val, Equiv.apply_symm_apply]
  have hfibIdx_mem : ∀ k : Fin t, k ∈ fiber (c (fibIdx k)) := fun k ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, (hfibIdx_c k).symm⟩
  let σPart : (Σ l : Fin s, ↥(fiber (c l))) ≃ Fin t :=
    { toFun := fun x ↦ x.2.1
      invFun := fun k ↦ ⟨fibIdx k, ⟨k, hfibIdx_mem k⟩⟩
      left_inv := fun ⟨l, ⟨k, hk⟩⟩ ↦ by
        have hqk : q k = c l := (Finset.mem_filter.mp hk).2
        have hl : fibIdx k = l := hc_inj ((hfibIdx_c k).trans hqk)
        subst hl
        rfl
      right_inv := fun _ ↦ rfl }
  let τ : Fin (∑ l, κ l) ≃ Fin t :=
    finSigmaFinEquiv.symm.trans
      ((Equiv.sigmaCongrRight (fun l ↦ (fiber (c l)).equivFin.symm)).trans σPart)
  have hτ_q : ∀ p : Fin (∑ l, κ l), q (τ p) = c (blockIndex κ p) := fun p ↦ by
    change q ((fiber (c (blockIndex κ p))).equivFin.symm (finSigmaFinEquiv.symm p).2).1 =
      c (blockIndex κ p)
    exact (Finset.mem_filter.mp ((fiber (c (blockIndex κ p))).equivFin.symm _).2).2
  let h : Fin (∑ l, κ l) → G := fun p ↦ (γ₀ (τ p))⁻¹ * blockTuple κ γ p
  have hh : ∀ p : Fin (∑ l, κ l), h p ∈ H := fun p ↦ by
    apply QuotientGroup.eq.mp
    change q (τ p) = q (rep (blockIndex κ p))
    rw [hτ_q p, hrep_q]
  have htuple : (fun p ↦ (γ₀ ∘ τ) p * h p) = blockTuple κ γ := by
    funext p
    simp [h]
  let e1 : matrixGrading 𝒟 γ₀ ≃ₐᵍ[K] matrixGrading 𝒟 (γ₀ ∘ τ) :=
    matrixGradingEquivReindex 𝒟 γ₀ τ
  let e2 : matrixGrading 𝒟 (γ₀ ∘ τ) ≃ₐᵍ[K] matrixGrading 𝒟 (fun p ↦ (γ₀ ∘ τ) p * h p) :=
    matrixGradingEquivMulSupport hdiv (γ₀ ∘ τ) h hh
  let e3 : matrixGrading 𝒟 (fun p ↦ (γ₀ ∘ τ) p * h p) ≃ₐᵍ[K] matrixBlockGrading 𝒟 κ γ :=
    { AlgEquiv.refl, (AlgEquiv.refl (R := K)).toAlgHom with
      map_mem := fun {_ M} hM ↦ by rwa [htuple] at hM }
  exact ⟨s, hs_pos, D, inferInstance, inferInstance, inferInstance, 𝒟, inferInstance, hdiv, κ, γ,
    hκ_pos, hκ_anti, hγ_dist, ⟨(e₀.trans e1).trans (e2.trans e3)⟩⟩

/-- **Existence of grouped block form (matrix-tensor version)**: every finite-dimensional
`G`-graded simple `K`-algebra `(A, 𝒜)` is graded-isomorphic to `matrixBlockTensorGrading 𝒟 κ γ`
with `0 < s`, positive non-increasing block sizes `κ : Fin s → ℕ` (`∀ i, 0 < κ i`, `Antitone κ`),
and block representatives `γ : Fin s → G` lying in pairwise distinct left cosets of
`hdiv.supportSubgroup 𝒟`. -/
theorem exists_gradedAlgEquiv_matrixBlockTensorGrading [FiniteDimensional K A]
    (hgs : IsGradedSimple 𝒜) :
    ∃ (s : ℕ) (_ : 0 < s) (D : Type u) (_ : Ring D) (_ : Algebra K D) (_ : FiniteDimensional K D)
      (𝒟 : Additive G → Submodule K D) (_ : GradedAlgebra 𝒟) (hdiv : IsGradedDivision 𝒟)
      (κ : Fin s → ℕ) (γ : Fin s → G),
      (∀ i, 0 < κ i) ∧ Antitone κ ∧
      (∀ i j : Fin s, i ≠ j → (γ i)⁻¹ * γ j ∉ hdiv.supportSubgroup 𝒟) ∧
      Nonempty (𝒜 ≃ₐᵍ[K] matrixBlockTensorGrading 𝒟 κ γ) := by
  obtain ⟨s, hs, D, _, _, _, 𝒟, _, hdiv, κ, γ, hκ, hanti, hdist, ⟨e⟩⟩ :=
    exists_gradedAlgEquiv_matrixBlockGrading hgs
  exact ⟨s, hs, D, inferInstance, inferInstance, inferInstance, 𝒟, inferInstance, hdiv, κ, γ,
    hκ, hanti, hdist, ⟨e.trans (matrixBlockTensorGradingEquiv 𝒟 κ γ).symm⟩⟩

end ExistsGroupedBlockForm

/-! ### 2. Abelian isomorphism classification of graded-simple algebras -/

section AbelianClassification

private lemma completeOrthogonalIdempotents_single {n : ℕ} {F : Type*} [Ring F] :
    CompleteOrthogonalIdempotents (fun i : Fin n ↦ Matrix.single i i (1 : F)) where
  idem i := Matrix.isIdempotentElem_single_one i
  ortho i j hij := by
    change Matrix.single i i (1 : F) * Matrix.single j j (1 : F) = 0
    ext r c
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [hij.symm]
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  complete := Matrix.sum_single_one

private lemma isSimpleModule_ideal_span_single {n : ℕ} (hn : 0 < n) {F : Type*} [DivisionRing F]
    (i : Fin n) :
    IsSimpleModule (Matrix (Fin n) (Fin n) F)
      (Ideal.span ({Matrix.single i i (1 : F)} : Set (Matrix (Fin n) (Fin n) F)) :
        Ideal (Matrix (Fin n) (Fin n) F)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let eMod : (Ideal.span ({Matrix.single i i (1 : F)} : Set (Matrix (Fin n) (Fin n) F)) :
      Ideal (Matrix (Fin n) (Fin n) F)) ≃ₗ[Matrix (Fin n) (Fin n) F] (Fin n → F) :=
    { toFun := fun M r ↦ M.1 r i
      invFun := fun v ↦ ⟨Matrix.of fun r c ↦ if c = i then v r else 0, by
        rw [TauCeti.mem_span_singleton_iff_mul_eq_self (Matrix.isIdempotentElem_single_one i)]
        ext r c
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · simp only [Matrix.of_apply, ↓reduceIte, Matrix.single_apply, true_and]
          by_cases hci : c = i
          · subst hci; simp
          · simp [hci, Ne.symm hci]
        · intro k _ hki
          simp [hki.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun A M ↦ by
        ext r
        change (A * M.1) r i = (A.mulVec fun k ↦ M.1 k i) r
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      left_inv := fun M ↦ Subtype.ext <| by
        ext r c
        have hM : M.1 * Matrix.single i i (1 : F) = M.1 :=
          (TauCeti.mem_span_singleton_iff_mul_eq_self (Matrix.isIdempotentElem_single_one i)).mp M.2
        change (if c = i then M.1 r i else 0) = M.1 r c
        rw [← hM, Matrix.mul_apply, Finset.sum_eq_single i]
        · by_cases hci : c = i
          · subst hci; simp
          · simp [hci]
        · intro k _ hki
          simp [hki.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      right_inv := fun v ↦ by
        ext r
        simp }
  exact eMod.isSimpleModule_iff.mpr (TauCeti.Matrix.isSimpleModule_pi (ι := Fin n) (D := F))

private lemma isPrimitiveIdempotent_single_one {n : ℕ} {F : Type*} [DivisionRing F] (i : Fin n) :
    TauCeti.IsPrimitiveIdempotent (Matrix.single i i (1 : F)) := by
  refine TauCeti.isPrimitiveIdempotent_of_eq_zero_or_eq (Matrix.isIdempotentElem_single_one i)
    (fun h ↦ one_ne_zero (α := F)
      (by simpa using congrArg (fun M : Matrix (Fin n) (Fin n) F ↦ M i i) h)) ?_
  intro f hf hlf hrf
  have hmem : f ∈ Subsemigroup.corner (Matrix.single i i (1 : F)) :=
    (Subsemigroup.mem_corner_iff (Matrix.isIdempotentElem_single_one i)).mpr ⟨hlf, hrf⟩
  have hsingle : Matrix.single i i (f i i) = f := Matrix.single_apply_eq_of_mem_corner hmem
  have hmul : f i i * f i i = f i i := by
    have := congrArg (fun M : Matrix (Fin n) (Fin n) F ↦ M i i) hf.eq
    conv_lhs at this => rw [← hsingle]
    simpa using this
  have h01 : f i i = 0 ∨ f i i = 1 := by
    by_cases h0 : f i i = 0
    · exact Or.inl h0
    · right
      exact mul_left_cancel₀ h0 (by simpa [mul_one] using hmul)
  rcases h01 with h0 | h1
  · left; rw [← hsingle, h0, Matrix.single_zero]
  · right; rw [← hsingle, h1]

private lemma exists_unit_conj_single_zero {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    {F F' : Type*} [DivisionRing F] [DivisionRing F'] [Algebra K F] [Algebra K F']
    (e : Matrix (Fin n) (Fin n) F ≃ₐ[K] Matrix (Fin n) (Fin n) F') :
    ∃ u : (Matrix (Fin n) (Fin n) F')ˣ,
      (u : Matrix (Fin n) (Fin n) F') * e (Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ 1) *
        (↑u⁻¹ : Matrix (Fin n) (Fin n) F') = Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ 1 := by
  let i0 : Fin n := ⟨0, hn⟩
  let x : Matrix (Fin n) (Fin n) F' := e (Matrix.single i0 i0 1)
  have hprim_x : TauCeti.IsPrimitiveIdempotent x :=
    (isPrimitiveIdempotent_single_one i0).map e.toRingEquiv
  have hcomp : CompleteOrthogonalIdempotents (fun i : Fin n ↦ Matrix.single i i (1 : F')) :=
    completeOrthogonalIdempotents_single
  obtain ⟨S, v, hv⟩ := hcomp.exists_units_mul_mul_eq_sum
    (fun i ↦ isSimpleModule_ideal_span_single hn i) hprim_x.isIdempotentElem
  let conjV : Matrix (Fin n) (Fin n) F' ≃+* Matrix (Fin n) (Fin n) F' :=
    { toFun := fun M ↦ (v : Matrix (Fin n) (Fin n) F') * M * (↑v⁻¹ : Matrix (Fin n) (Fin n) F')
      invFun := fun M ↦ (↑v⁻¹ : Matrix (Fin n) (Fin n) F') * M * (v : Matrix (Fin n) (Fin n) F')
      left_inv := fun M ↦ by simp [mul_assoc]
      right_inv := fun M ↦ by simp [mul_assoc]
      map_mul' := fun M N ↦ by simp [mul_assoc]
      map_add' := fun M N ↦ by simp [mul_add, add_mul] }
  have hsum_eq : ∑ i ∈ S, Matrix.single i i (1 : F') = conjV x := by
    have hval :
        conjV x = (v : Matrix (Fin n) (Fin n) F') * x * (↑v⁻¹ : Matrix (Fin n) (Fin n) F') := rfl
    rw [hval, ← hv]
    simp [mul_assoc]
  have hprim_S : TauCeti.IsPrimitiveIdempotent (∑ i ∈ S, Matrix.single i i (1 : F')) := by
    rw [hsum_eq]
    exact hprim_x.map conjV
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hprim_S
    exact hprim_S.ne_zero rfl
  obtain ⟨a, haS⟩ := hS_ne
  have hS_eq : S = {a} := by
    ext b
    simp only [Finset.mem_singleton]
    constructor
    · intro hbS
      by_contra hba
      let e₁ : Matrix (Fin n) (Fin n) F' := Matrix.single a a 1
      let e₂ : Matrix (Fin n) (Fin n) F' := ∑ i ∈ S.erase a, Matrix.single i i 1
      have h1_idem : IsIdempotentElem e₁ := Matrix.isIdempotentElem_single_one a
      have h2_idem : IsIdempotentElem e₂ := hcomp.toOrthogonalIdempotents.isIdempotentElem_sum
      have h12 : e₁ * e₂ = 0 :=
        hcomp.toOrthogonalIdempotents.mul_sum_of_notMem (Finset.notMem_erase a S)
      have h21 : e₂ * e₁ = 0 := by
        simp only [e₂, e₁, Finset.sum_mul]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        exact hcomp.ortho (Finset.ne_of_mem_erase hj)
      have hsum : e₁ + e₂ = ∑ i ∈ S, Matrix.single i i 1 :=
        Finset.add_sum_erase S (fun i ↦ Matrix.single i i (1 : F')) haS
      have h1_ne : e₁ ≠ 0 := fun h0 ↦
        one_ne_zero (α := F')
          (by simpa [e₁] using congrArg (fun M : Matrix (Fin n) (Fin n) F' ↦ M a a) h0)
      have h2_ne : e₂ ≠ 0 := fun h0 ↦ by
        have hbb := congrArg (fun M : Matrix (Fin n) (Fin n) F' ↦ M b b) h0
        simp only [e₂, Matrix.sum_apply, Matrix.zero_apply] at hbb
        rw [Finset.sum_eq_single b] at hbb
        · simp at hbb
        · intro j _ hjb; simp [hjb]
        · intro hb_not; exact absurd (Finset.mem_erase.mpr ⟨hba, hbS⟩) hb_not
      rcases hprim_S.eq_zero_or_eq_zero_of_add h1_idem h2_idem h12 h21 hsum with h10 | h20
      · exact h1_ne h10
      · exact h2_ne h20
    · rintro rfl; exact haS
  -- Conjugate `Matrix.single a a 1` to `Matrix.single i0 i0 1` by the swap matrix `P`.
  let σ : Equiv.Perm (Fin n) := Equiv.swap a i0
  let P : Matrix (Fin n) (Fin n) F' := Matrix.of fun r c ↦ if σ c = r then 1 else 0
  have hP_sq : P * P = 1 := by
    ext r c
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ r)]
    · have hσσ : σ (σ r) = r := Equiv.swap_apply_self a i0 r
      simp only [P, Matrix.of_apply, hσσ, ↓reduceIte, one_mul, Matrix.one_apply]
      by_cases hrc : r = c
      · subst hrc; simp
      · have hne : σ c ≠ σ r := fun h ↦ hrc (σ.injective h).symm
        simp [hrc, hne]
    · intro k _ hkr
      have hne : σ k ≠ r := fun h ↦ hkr (by rw [← h, Equiv.swap_apply_self])
      simp [P, hne]
    · intro hr; exact absurd (Finset.mem_univ _) hr
  let pUnit : (Matrix (Fin n) (Fin n) F')ˣ := ⟨P, P, hP_sq, hP_sq⟩
  have hswap : P * Matrix.single a a (1 : F') * P = Matrix.single i0 i0 1 := by
    ext r c
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · simp only [P, Matrix.of_apply, Matrix.single_apply, true_and, ↓reduceIte, mul_one]
        have hσa : σ a = i0 := Equiv.swap_apply_left a i0
        rw [hσa]
        by_cases hr : r = i0 <;> by_cases hc : c = i0
        · subst hr hc; simp [σ]
        · subst hr
          have hσc : σ c ≠ a := fun h ↦ hc (by simpa [σ] using congrArg σ h)
          simp [Ne.symm hc, hσc]
        · subst hc
          simp [Ne.symm hr]
        · simp [Ne.symm hr]
      · intro k _ hka
        simp [hka.symm]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro k _ hka
      have h0 : (P * Matrix.single a a (1 : F')) r k = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [hka.symm]
      rw [h0, zero_mul]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  refine ⟨pUnit * v, ?_⟩
  have hvx : (v : Matrix (Fin n) (Fin n) F') * x * (↑v⁻¹ : Matrix (Fin n) (Fin n) F') =
      Matrix.single a a 1 := by
    change conjV x = Matrix.single a a 1
    rw [← hsum_eq, hS_eq, Finset.sum_singleton]
  calc ((pUnit * v : (Matrix (Fin n) (Fin n) F')ˣ) : Matrix (Fin n) (Fin n) F') * x *
        (((pUnit * v)⁻¹ : (Matrix (Fin n) (Fin n) F')ˣ) : Matrix (Fin n) (Fin n) F')
      = P * ((v : _) * x * (↑v⁻¹ : _)) * P := by
        simp only [Units.val_mul, mul_inv_rev, pUnit, mul_assoc]
        rfl
    _ = P * Matrix.single a a 1 * P := by rw [hvx]
    _ = Matrix.single i0 i0 1 := hswap

private def conjByDegZeroUnit {K G R : Type*} [CommSemiring K] [AddMonoid G] [DecidableEq G]
    [Ring R] [Algebra K R] (ℛ : G → Submodule K R) [GradedAlgebra ℛ] (U : Rˣ)
    (hU : (U : R) ∈ ℛ 0) (hUinv : (↑U⁻¹ : R) ∈ ℛ 0) :
    ℛ ≃ₐᵍ[K] ℛ :=
  let eAlg : R ≃ₐ[K] R :=
    { toFun := fun x ↦ (U : R) * x * (↑U⁻¹ : R)
      invFun := fun x ↦ (↑U⁻¹ : R) * x * (U : R)
      left_inv := fun x ↦ by simp [mul_assoc]
      right_inv := fun x ↦ by simp [mul_assoc]
      map_mul' := fun x y ↦ by simp [mul_assoc]
      map_add' := fun x y ↦ by simp [mul_add, add_mul]
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, Units.mul_inv] }
  { eAlg, eAlg.toAlgHom with
    map_mem := fun {_ _} hx ↦ by
      have h1 := SetLike.mul_mem_graded hU hx
      have h2 := SetLike.mul_mem_graded h1 hUinv
      rwa [zero_add, add_zero] at h2 }

private lemma single_eq_of_mul_single_eq {n : ℕ} {D : Type*} [Ring D]
    {p q : Fin n} {M : Matrix (Fin n) (Fin n) D}
    (h : Matrix.single p p (1 : D) * M * Matrix.single q q 1 = M) :
    Matrix.single p q (M p q) = M := by
  calc Matrix.single p q (M p q)
      = Matrix.single p p (1 : D) * M * Matrix.single q q 1 := by
        rw [Matrix.single_mul_mul_single, one_mul, mul_one]
    _ = M := h

variable {K G D D' : Type*} [Field K] [CommGroup G] [DecidableEq G]
  [Ring D] [Algebra K D] [Ring D'] [Algebra K D']

/-- **Isomorphism classification of grouped graded-simple matrix algebras over an abelian group
`G`**: for positive block counts `0 < s`, `0 < s'`, positive block sizes `κ, κ'`, and block degree
tuples `γ, γ'` lying in pairwise distinct cosets of the respective support subgroups, two grouped
matrix gradings `matrixBlockGrading 𝒟 κ γ` and `matrixBlockGrading 𝒟' κ' γ'` are graded-isomorphic
if and only if `𝒟 ≃ₐᵍ[K] 𝒟'` and `(κ', γ')` is obtained from `(κ, γ)` by permuting blocks,
multiplying each representative by an element of `hdiv.supportSubgroup 𝒟`, and shifting all
representatives by a common element `g : G`. -/
theorem nonempty_gradedAlgEquiv_matrixBlockGrading_iff
    {𝒟 : Additive G → Submodule K D} [GradedAlgebra 𝒟] (hdiv : IsGradedDivision 𝒟)
    {𝒟' : Additive G → Submodule K D'} [GradedAlgebra 𝒟'] (hdiv' : IsGradedDivision 𝒟')
    {s s' : ℕ} (hs_pos : 0 < s) (hs'_pos : 0 < s')
    (κ : Fin s → ℕ) (hκ : ∀ i, 0 < κ i) (γ : Fin s → G)
    (hγ : ∀ i j : Fin s, i ≠ j → (γ i)⁻¹ * γ j ∉ hdiv.supportSubgroup 𝒟)
    (κ' : Fin s' → ℕ) (hκ' : ∀ i, 0 < κ' i) (γ' : Fin s' → G)
    (hγ' : ∀ i j : Fin s', i ≠ j → (γ' i)⁻¹ * γ' j ∉ hdiv'.supportSubgroup 𝒟') :
    Nonempty (matrixBlockGrading 𝒟 κ γ ≃ₐᵍ[K] matrixBlockGrading 𝒟' κ' γ') ↔
      Nonempty (𝒟 ≃ₐᵍ[K] 𝒟') ∧
        ∃ (hs : s = s') (g : G) (π : Equiv.Perm (Fin s)) (h : Fin s → G),
          (∀ i, h i ∈ hdiv.supportSubgroup 𝒟) ∧
          ∀ i : Fin s, κ' (Fin.cast hs i) = κ (π i) ∧
            γ' (Fin.cast hs i) = γ (π i) * h i * g := by
  classical
  constructor
  · rintro ⟨Φ⟩
    let _ : DivisionRing ↥(𝒟 0) := hdiv.instDivisionRingGradeZero
    let _ : DivisionRing ↥(𝒟' 0) := hdiv'.instDivisionRingGradeZero
    let e0A := matrixGradingZeroBlockEquiv 𝒟 hdiv κ γ hγ
    let e0B := matrixGradingZeroBlockEquiv 𝒟' hdiv' κ' γ' hγ'
    let Ψ₀ : (∀ l : Fin s, Matrix (Fin (κ l)) (Fin (κ l)) ↥(𝒟 0)) ≃ₐ[K]
        (∀ l' : Fin s', Matrix (Fin (κ' l')) (Fin (κ' l')) ↥(𝒟' 0)) :=
      e0A.symm.trans (Φ.gradedZeroAlgEquiv.trans e0B)
    have : ∀ l : Fin s, Nonempty (Fin (κ l)) := fun l ↦ ⟨⟨0, hκ l⟩⟩
    have : ∀ l' : Fin s', Nonempty (Fin (κ' l')) := fun l' ↦ ⟨⟨0, hκ' l'⟩⟩
    have : ∀ l : Fin s, IsSimpleRing (Matrix (Fin (κ l)) (Fin (κ l)) ↥(𝒟 0)) :=
      fun _ ↦ inferInstance
    have : ∀ l' : Fin s', IsSimpleRing (Matrix (Fin (κ' l')) (Fin (κ' l')) ↥(𝒟' 0)) :=
      fun _ ↦ inferInstance
    obtain ⟨σ, hσ⟩ := Ψ₀.exists_equiv_factors
    have hs : s = s' := by
      have hcard := Fintype.card_congr σ
      simpa only [Fintype.card_fin] using hcard
    subst hs
    let π : Equiv.Perm (Fin s) := σ.symm
    choose eFac heFac using hσ
    have hκ_eq : ∀ l : Fin s, κ l = κ' (σ l) := fun l ↦ by
      have hcard := (TauCeti.nonempty_algEquiv_matrix_iff.mp ⟨eFac l⟩).1
      simpa only [Fintype.card_fin] using hcard
    -- Conjugate each target block `l'` so it fixes the `(0, 0)` diagonal matrix unit.
    have hκ'_eq : ∀ l' : Fin s, κ (π l') = κ' l' := fun l' ↦ by
      simpa [π] using hκ_eq (π l')
    have hu_ex : ∀ l' : Fin s, ∃ u : (Matrix (Fin (κ' l')) (Fin (κ' l')) ↥(𝒟' 0))ˣ,
        (u : Matrix (Fin (κ' l')) (Fin (κ' l')) ↥(𝒟' 0)) *
          Ψ₀ (Pi.single (π l') (Matrix.single ⟨0, hκ (π l')⟩ ⟨0, hκ (π l')⟩ (1 : ↥(𝒟 0)))) l' *
          (↑u⁻¹ : Matrix (Fin (κ' l')) (Fin (κ' l')) ↥(𝒟' 0)) =
          Matrix.single ⟨0, hκ' l'⟩ ⟨0, hκ' l'⟩ 1 := fun l' ↦ by
      let eReidx : Matrix (Fin (κ' l')) (Fin (κ' l')) ↥(𝒟 0) ≃ₐ[K]
          Matrix (Fin (κ (π l'))) (Fin (κ (π l'))) ↥(𝒟 0) :=
        Matrix.reindexAlgEquiv K ↥(𝒟 0) (finCongr (hκ'_eq l').symm)
      let eCast : Matrix (Fin (κ' (σ (π l')))) (Fin (κ' (σ (π l')))) ↥(𝒟' 0) ≃ₐ[K]
          Matrix (Fin (κ' l')) (Fin (κ' l')) ↥(𝒟' 0) :=
        Matrix.reindexAlgEquiv K ↥(𝒟' 0) (finCongr (congrArg κ' (σ.apply_symm_apply l')))
      obtain ⟨u, hu⟩ :=
        exists_unit_conj_single_zero (hκ' l') ((eReidx.trans (eFac (π l'))).trans eCast)
      refine ⟨u, ?_⟩
      have hsingle : eReidx (Matrix.single ⟨0, hκ' l'⟩ ⟨0, hκ' l'⟩ (1 : ↥(𝒟 0))) =
          Matrix.single ⟨0, hκ (π l')⟩ ⟨0, hκ (π l')⟩ 1 := by
        ext a b
        simp only [eReidx, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply]
        by_cases ha : a = ⟨0, hκ (π l')⟩ <;> by_cases hb : b = ⟨0, hκ (π l')⟩
        · subst ha hb; simp
        · subst ha
          have hb' : Fin.cast (hκ'_eq l') b ≠ ⟨0, hκ' l'⟩ := fun h ↦
            hb (Fin.ext (by simpa [Fin.ext_iff] using h))
          simp [Ne.symm hb, Ne.symm hb']
        · have ha' : Fin.cast (hκ'_eq l') a ≠ ⟨0, hκ' l'⟩ := fun h ↦
            ha (Fin.ext (by simpa [Fin.ext_iff] using h))
          simp [Ne.symm ha, Ne.symm ha']
        · have ha' : Fin.cast (hκ'_eq l') a ≠ ⟨0, hκ' l'⟩ := fun h ↦
            ha (Fin.ext (by simpa [Fin.ext_iff] using h))
          simp [Ne.symm ha, Ne.symm ha']
      have hcast_eq :
          eCast (eFac (π l') (Matrix.single ⟨0, hκ (π l')⟩ ⟨0, hκ (π l')⟩ (1 : ↥(𝒟 0)))) =
            Ψ₀ (Pi.single (π l')
              (Matrix.single ⟨0, hκ (π l')⟩ ⟨0, hκ (π l')⟩ (1 : ↥(𝒟 0)))) l' := by
        let X0 : ∀ i : Fin s, Matrix (Fin (κ i)) (Fin (κ i)) ↥(𝒟 0) :=
          Pi.single (π l') (Matrix.single ⟨0, hκ (π l')⟩ ⟨0, hκ (π l')⟩ (1 : ↥(𝒟 0)))
        have hfac : Ψ₀ X0 (σ (π l')) =
            eFac (π l') (Matrix.single ⟨0, hκ (π l')⟩ ⟨0, hκ (π l')⟩ (1 : ↥(𝒟 0))) := by
          have := heFac (π l') X0
          simpa [X0] using this
        rw [← hfac]
        have hgen : ∀ (l'' : Fin s) (hl : l'' = l'),
            Matrix.reindexAlgEquiv K ↥(𝒟' 0) (finCongr (congrArg κ' hl)) (Ψ₀ X0 l'') =
              Ψ₀ X0 l' := by
          rintro _ rfl
          ext a b
          rfl
        exact hgen (σ (π l')) (σ.apply_symm_apply l')
      simpa only [AlgEquiv.trans_apply, hsingle, hcast_eq] using hu
    choose uBlock huBlock using hu_ex
    -- Assemble the per-block units into a single degree-`0` unit `U` of the target matrix algebra.
    let U0 : ↥(matrixBlockGrading 𝒟' κ' γ' 0) :=
      e0B.symm (fun l' ↦ (uBlock l' : Matrix (Fin (κ' l')) (Fin (κ' l')) ↥(𝒟' 0)))
    let U0inv : ↥(matrixBlockGrading 𝒟' κ' γ' 0) :=
      e0B.symm (fun l' ↦ (↑(uBlock l')⁻¹ : Matrix (Fin (κ' l')) (Fin (κ' l')) ↥(𝒟' 0)))
    have hU0_mul : U0 * U0inv = 1 := by
      apply e0B.injective
      rw [map_mul, map_one]
      funext l'
      change (e0B U0 l') * (e0B U0inv l') = 1
      simp only [U0, U0inv, AlgEquiv.apply_symm_apply, Units.mul_inv]
    have hU0inv_mul : U0inv * U0 = 1 := by
      apply e0B.injective
      rw [map_mul, map_one]
      funext l'
      change (e0B U0inv l') * (e0B U0 l') = 1
      simp only [U0, U0inv, AlgEquiv.apply_symm_apply, Units.inv_mul]
    let U : (Matrix (Fin (∑ i, κ' i)) (Fin (∑ i, κ' i)) D')ˣ :=
      ⟨U0.1, U0inv.1, congrArg Subtype.val hU0_mul, congrArg Subtype.val hU0inv_mul⟩
    let Φ' : matrixBlockGrading 𝒟 κ γ ≃ₐᵍ[K] matrixBlockGrading 𝒟' κ' γ' :=
      Φ.trans (conjByDegZeroUnit (matrixBlockGrading 𝒟' κ' γ') U U0.2 U0inv.2)
    -- Define the `(0, 0)` block diagonal matrix units `E l` and `F l'`.
    let p : Fin s → Fin (∑ i, κ i) := fun l ↦ finSigmaFinEquiv ⟨l, ⟨0, hκ l⟩⟩
    let q : Fin s → Fin (∑ i, κ' i) := fun l' ↦ finSigmaFinEquiv ⟨l', ⟨0, hκ' l'⟩⟩
    let E : Fin s → Matrix (Fin (∑ i, κ i)) (Fin (∑ i, κ i)) D :=
      fun l ↦ Matrix.single (p l) (p l) 1
    let F : Fin s → Matrix (Fin (∑ i, κ' i)) (Fin (∑ i, κ' i)) D' :=
      fun l' ↦ Matrix.single (q l') (q l') 1
    have hE0 : ∀ l : Fin s, E l ∈ matrixBlockGrading 𝒟 κ γ 0 := fun l ↦ by
      rw [single_mem_matrixGrading_iff]
      have hdeg : Additive.ofMul ((blockTuple κ γ (p l))⁻¹ * Additive.toMul (0 : Additive G) *
          blockTuple κ γ (p l)) = 0 := by simp
      rw [hdeg]
      exact SetLike.one_mem_graded 𝒟
    have hF0 : ∀ l' : Fin s, F l' ∈ matrixBlockGrading 𝒟' κ' γ' 0 := fun l' ↦ by
      rw [single_mem_matrixGrading_iff]
      have hdeg : Additive.ofMul ((blockTuple κ' γ' (q l'))⁻¹ * Additive.toMul (0 : Additive G) *
          blockTuple κ' γ' (q l')) = 0 := by simp
      rw [hdeg]
      exact SetLike.one_mem_graded 𝒟'
    have he0A_E : ∀ l : Fin s, e0A ⟨E l, hE0 l⟩ =
        Pi.single (M := fun i ↦ Matrix (Fin (κ i)) (Fin (κ i)) ↥(𝒟 0)) l
          (Matrix.single ⟨0, hκ l⟩ ⟨0, hκ l⟩ (1 : ↥(𝒟 0))) := fun l ↦ by
      funext l₁
      ext a b
      change Matrix.single (p l) (p l) (1 : D)
          (finSigmaFinEquiv ⟨l₁, a⟩) (finSigmaFinEquiv ⟨l₁, b⟩) =
        ((Pi.single (M := fun i ↦ Matrix (Fin (κ i)) (Fin (κ i)) ↥(𝒟 0)) l
          (Matrix.single ⟨0, hκ l⟩ ⟨0, hκ l⟩ (1 : ↥(𝒟 0))) l₁) a b : D)
      by_cases hl : l₁ = l
      · subst hl
        simp only [Pi.single_eq_same, Matrix.single_apply]
        by_cases ha : a = ⟨0, hκ l₁⟩ <;> by_cases hb : b = ⟨0, hκ l₁⟩
        · subst ha hb; simp [p]
        · subst ha
          have hne : p l₁ ≠ finSigmaFinEquiv ⟨l₁, b⟩ := fun h ↦
            hb (eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective h)).2).symm
          simp [Ne.symm hb, hne]
        · have hne : p l₁ ≠ finSigmaFinEquiv ⟨l₁, a⟩ := fun h ↦
            ha (eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective h)).2).symm
          simp [Ne.symm ha, hne]
        · have hne : p l₁ ≠ finSigmaFinEquiv ⟨l₁, a⟩ := fun h ↦
            ha (eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective h)).2).symm
          simp [Ne.symm ha, hne]
      · have hne : p l ≠ finSigmaFinEquiv ⟨l₁, a⟩ := fun h ↦
          hl (Sigma.mk.inj (finSigmaFinEquiv.injective h)).1.symm
        simp [Pi.single_eq_of_ne hl, hne]
    have he0B_F : ∀ l' : Fin s, e0B ⟨F l', hF0 l'⟩ =
        Pi.single (M := fun i ↦ Matrix (Fin (κ' i)) (Fin (κ' i)) ↥(𝒟' 0)) l'
          (Matrix.single ⟨0, hκ' l'⟩ ⟨0, hκ' l'⟩ (1 : ↥(𝒟' 0))) := fun l' ↦ by
      funext l₁
      ext a b
      change Matrix.single (q l') (q l') (1 : D')
          (finSigmaFinEquiv ⟨l₁, a⟩) (finSigmaFinEquiv ⟨l₁, b⟩) =
        ((Pi.single (M := fun i ↦ Matrix (Fin (κ' i)) (Fin (κ' i)) ↥(𝒟' 0)) l'
          (Matrix.single ⟨0, hκ' l'⟩ ⟨0, hκ' l'⟩ (1 : ↥(𝒟' 0))) l₁) a b : D')
      by_cases hl : l₁ = l'
      · subst hl
        simp only [Pi.single_eq_same, Matrix.single_apply]
        by_cases ha : a = ⟨0, hκ' l₁⟩ <;> by_cases hb : b = ⟨0, hκ' l₁⟩
        · subst ha hb; simp [q]
        · subst ha
          have hne : q l₁ ≠ finSigmaFinEquiv ⟨l₁, b⟩ := fun h ↦
            hb (eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective h)).2).symm
          simp [Ne.symm hb, hne]
        · have hne : q l₁ ≠ finSigmaFinEquiv ⟨l₁, a⟩ := fun h ↦
            ha (eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective h)).2).symm
          simp [Ne.symm ha, hne]
        · have hne : q l₁ ≠ finSigmaFinEquiv ⟨l₁, a⟩ := fun h ↦
            ha (eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective h)).2).symm
          simp [Ne.symm ha, hne]
      · have hne : q l' ≠ finSigmaFinEquiv ⟨l₁, a⟩ := fun h ↦
          hl (Sigma.mk.inj (finSigmaFinEquiv.injective h)).1.symm
        simp [Pi.single_eq_of_ne hl, hne]
    have hΦ'_E : ∀ l : Fin s, Φ' (E l) = F (σ l) := fun l ↦ by
      have h0 : Φ'.gradedZeroAlgEquiv ⟨E l, hE0 l⟩ = ⟨F (σ l), hF0 (σ l)⟩ := by
        apply e0B.injective
        funext l'
        have hstep : e0B (Φ'.gradedZeroAlgEquiv ⟨E l, hE0 l⟩) l' =
            (uBlock l' : Matrix (Fin (κ' l')) (Fin (κ' l')) ↥(𝒟' 0)) *
              (Ψ₀ (e0A ⟨E l, hE0 l⟩) l') *
              (↑(uBlock l')⁻¹ : Matrix (Fin (κ' l')) (Fin (κ' l')) ↥(𝒟' 0)) := by
          have hmul : Φ'.gradedZeroAlgEquiv ⟨E l, hE0 l⟩ =
              U0 * Φ.gradedZeroAlgEquiv ⟨E l, hE0 l⟩ * U0inv := Subtype.ext rfl
          rw [hmul, map_mul, map_mul]
          change (e0B U0 l') * (e0B (Φ.gradedZeroAlgEquiv ⟨E l, hE0 l⟩) l') * (e0B U0inv l') = _
          simp only [U0, U0inv, AlgEquiv.apply_symm_apply, Ψ₀, AlgEquiv.trans_apply,
            AlgEquiv.symm_apply_apply]
        rw [hstep, he0B_F (σ l)]
        by_cases hl' : l' = σ l
        · subst hl'
          rw [Pi.single_eq_same, he0A_E l]
          have hgen : ∀ (l₁ : Fin s) (h1 : l₁ = l),
              (uBlock (σ l) : Matrix (Fin (κ' (σ l))) (Fin (κ' (σ l))) ↥(𝒟' 0)) *
                Ψ₀ (Pi.single l₁ (Matrix.single ⟨0, hκ l₁⟩ ⟨0, hκ l₁⟩ (1 : ↥(𝒟 0)))) (σ l) *
                (↑(uBlock (σ l))⁻¹ : Matrix (Fin (κ' (σ l))) (Fin (κ' (σ l))) ↥(𝒟' 0)) =
                Matrix.single ⟨0, hκ' (σ l)⟩ ⟨0, hκ' (σ l)⟩ 1 →
              (uBlock (σ l) : Matrix (Fin (κ' (σ l))) (Fin (κ' (σ l))) ↥(𝒟' 0)) *
                Ψ₀ (Pi.single l (Matrix.single ⟨0, hκ l⟩ ⟨0, hκ l⟩ (1 : ↥(𝒟 0)))) (σ l) *
                (↑(uBlock (σ l))⁻¹ : Matrix (Fin (κ' (σ l))) (Fin (κ' (σ l))) ↥(𝒟' 0)) =
                Matrix.single ⟨0, hκ' (σ l)⟩ ⟨0, hκ' (σ l)⟩ 1 := by
            rintro _ rfl h; exact h
          exact hgen (π (σ l)) (σ.symm_apply_apply l) (huBlock (σ l))
        · have hne : π l' ≠ l := fun h ↦ hl' (by rw [← h]; exact (σ.apply_symm_apply l').symm)
          have hzero : Ψ₀ (e0A ⟨E l, hE0 l⟩) l' = 0 := by
            have hgen : ∀ (l'' : Fin s) (hl : l'' = l'),
                Ψ₀ (e0A ⟨E l, hE0 l⟩) l'' = 0 → Ψ₀ (e0A ⟨E l, hE0 l⟩) l' = 0 := by
              rintro _ rfl h; exact h
            refine hgen (σ (π l')) (σ.apply_symm_apply l') ?_
            rw [heFac (π l') (e0A ⟨E l, hE0 l⟩), he0A_E l, Pi.single_eq_of_ne hne, map_zero]
          rw [Pi.single_eq_of_ne hl', hzero, mul_zero, zero_mul]
      exact congrArg Subtype.val h0
    -- Recover the graded equivalence `eD : 𝒟 ≃ₐᵍ[K] 𝒟'` from the corner of `E l₀`.
    let l₀ : Fin s := ⟨0, hs_pos⟩
    have hΦ'_single : ∀ (l₁ l₂ : Fin s) (d : D),
        Φ' (Matrix.single (p l₁) (p l₂) d) =
          Matrix.single (q (σ l₁)) (q (σ l₂))
            ((Φ' (Matrix.single (p l₁) (p l₂) d)) (q (σ l₁)) (q (σ l₂))) := fun l₁ l₂ d ↦ by
      symm
      apply single_eq_of_mul_single_eq
      change F (σ l₁) * Φ' (Matrix.single (p l₁) (p l₂) d) * F (σ l₂) = _
      rw [← hΦ'_E l₁, ← hΦ'_E l₂, ← map_mul, ← map_mul]
      congr 1
      simp [E]
    have hΦ'symm_single : ∀ (l₁ l₂ : Fin s) (d' : D'),
        Φ'.symm (Matrix.single (q (σ l₁)) (q (σ l₂)) d') =
          Matrix.single (p l₁) (p l₂)
            ((Φ'.symm (Matrix.single (q (σ l₁)) (q (σ l₂)) d')) (p l₁) (p l₂)) := fun l₁ l₂ d' ↦ by
      symm
      apply single_eq_of_mul_single_eq
      have hsymm : ∀ l : Fin s, Φ'.symm (F (σ l)) = E l := fun l ↦ by
        rw [← hΦ'_E l, GradedAlgEquiv.symm_apply_apply]
      change E l₁ * Φ'.symm (Matrix.single (q (σ l₁)) (q (σ l₂)) d') * E l₂ = _
      rw [← hsymm l₁, ← hsymm l₂, ← map_mul, ← map_mul]
      congr 1
      simp [F]
    let eDAlg : D ≃ₐ[K] D' :=
      { toFun := fun d ↦ (Φ' (Matrix.single (p l₀) (p l₀) d)) (q (σ l₀)) (q (σ l₀))
        invFun := fun d' ↦ (Φ'.symm (Matrix.single (q (σ l₀)) (q (σ l₀)) d')) (p l₀) (p l₀)
        left_inv := fun d ↦ by
          have h1 := hΦ'_single l₀ l₀ d
          have h2 := congrArg (fun M ↦ (Φ'.symm M) (p l₀) (p l₀)) h1.symm
          simpa using h2
        right_inv := fun d' ↦ by
          have h1 := hΦ'symm_single l₀ l₀ d'
          have h2 := congrArg (fun M ↦ (Φ' M) (q (σ l₀)) (q (σ l₀))) h1.symm
          simpa using h2
        map_mul' := fun d₁ d₂ ↦ by
          have hmul : Matrix.single (p l₀) (p l₀) (d₁ * d₂) =
              Matrix.single (p l₀) (p l₀) d₁ * Matrix.single (p l₀) (p l₀) d₂ := by simp
          rw [hmul, map_mul, hΦ'_single l₀ l₀ d₁, hΦ'_single l₀ l₀ d₂]
          simp
        map_add' := fun d₁ d₂ ↦ by
          have hadd : Matrix.single (p l₀) (p l₀) (d₁ + d₂) =
              Matrix.single (p l₀) (p l₀) d₁ + Matrix.single (p l₀) (p l₀) d₂ :=
            Matrix.single_add (p l₀) (p l₀) d₁ d₂
          rw [hadd, map_add, Matrix.add_apply]
        commutes' := fun c ↦ by
          have hsc : Matrix.single (p l₀) (p l₀) (algebraMap K D c) =
              c • Matrix.single (p l₀) (p l₀) (1 : D) := by
            ext r c'
            rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.single_apply,
              Matrix.single_apply, smul_ite, smul_zero]
          rw [hsc, map_smul, show Matrix.single (p l₀) (p l₀) (1 : D) = E l₀ from rfl, hΦ'_E l₀]
          simp [F, Algebra.algebraMap_eq_smul_one] }
    let eD : 𝒟 ≃ₐᵍ[K] 𝒟' :=
      { eDAlg, eDAlg.toAlgHom with
        map_mem := fun {g d} hd ↦ by
          have hM : Matrix.single (p l₀) (p l₀) d ∈ matrixBlockGrading 𝒟 κ γ g := by
            rw [single_mem_matrixGrading_iff]
            have hdeg : Additive.ofMul ((blockTuple κ γ (p l₀))⁻¹ * Additive.toMul g *
                blockTuple κ γ (p l₀)) = g := by
              rw [mul_comm ((blockTuple κ γ (p l₀))⁻¹ * Additive.toMul g), ← mul_assoc,
                mul_inv_cancel, one_mul, ofMul_toMul]
            rwa [hdeg]
          have hΦM := Φ'.map_mem hM (q (σ l₀)) (q (σ l₀))
          have hdeg' : Additive.ofMul ((blockTuple κ' γ' (q (σ l₀)))⁻¹ * Additive.toMul g *
              blockTuple κ' γ' (q (σ l₀))) = g := by
            rw [mul_comm ((blockTuple κ' γ' (q (σ l₀)))⁻¹ * Additive.toMul g), ← mul_assoc,
              mul_inv_cancel, one_mul, ofMul_toMul]
          rwa [hdeg'] at hΦM }
    -- Show `hdiv'.supportSubgroup 𝒟' = hdiv.supportSubgroup 𝒟`.
    have hsupp : ∀ x : G, x ∈ hdiv'.supportSubgroup 𝒟' ↔ x ∈ hdiv.supportSubgroup 𝒟 := fun x ↦ by
      rw [IsGradedDivision.mem_supportSubgroup_iff, IsGradedDivision.mem_supportSubgroup_iff]
      constructor
      · intro hne hbot
        apply hne
        rw [Submodule.eq_bot_iff]
        intro d' hd'
        have hd : eD.symm d' ∈ 𝒟 (Additive.ofMul x) := eD.symm.map_mem hd'
        rw [hbot, Submodule.mem_bot] at hd
        simpa using congrArg eD hd
      · intro hne hbot
        apply hne
        rw [Submodule.eq_bot_iff]
        intro d hd
        have hd' : eD d ∈ 𝒟' (Additive.ofMul x) := eD.map_mem hd
        rw [hbot, Submodule.mem_bot] at hd'
        simpa using congrArg eD.symm hd'
    -- Recover the global shift `g` and per-block support elements `h i ∈ supp(D)`.
    let g : G := (γ l₀)⁻¹ * γ' (σ l₀)
    let h : Fin s → G := fun i ↦ (γ (π i))⁻¹ * γ' i * g⁻¹
    have hh : ∀ i : Fin s, h i ∈ hdiv.supportSubgroup 𝒟 := fun i ↦ by
      let l : Fin s := π i
      have hσl : σ l = i := σ.apply_symm_apply i
      let X : Matrix (Fin (∑ j, κ j)) (Fin (∑ j, κ j)) D := Matrix.single (p l) (p l₀) 1
      have hX_mem : X ∈ matrixBlockGrading 𝒟 κ γ (Additive.ofMul (γ l * (γ l₀)⁻¹)) := by
        rw [single_mem_matrixGrading_iff]
        have hdeg : Additive.ofMul ((blockTuple κ γ (p l))⁻¹ *
            Additive.toMul (Additive.ofMul (γ l * (γ l₀)⁻¹)) * blockTuple κ γ (p l₀)) = 0 := by
          simp only [p, blockTuple_finSigmaFinEquiv, toMul_ofMul]
          rw [← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel]
          rfl
        rw [hdeg]
        exact SetLike.one_mem_graded 𝒟
      have hΦX := Φ'.map_mem hX_mem (q i) (q (σ l₀))
      have hΦX_eq : Φ' X = Matrix.single (q i) (q (σ l₀)) ((Φ' X) (q i) (q (σ l₀))) := by
        have := hΦ'_single l l₀ 1
        rwa [hσl] at this
      have hd'_ne : (Φ' X) (q i) (q (σ l₀)) ≠ 0 := fun h0 ↦ by
        have hΦX0 : Φ' X = 0 := by rw [hΦX_eq, h0, Matrix.single_zero]
        have hX0 : X = 0 := Φ'.toAlgEquiv.injective (by rw [show Φ'.toAlgEquiv X = Φ' X from rfl,
          hΦX0, map_zero])
        have h10 := congrArg (fun M : Matrix (Fin (∑ j, κ j)) (Fin (∑ j, κ j)) D ↦ M (p l) (p l₀))
          hX0
        have : Nontrivial D := hdiv.nontrivial
        simp [X] at h10
      have hdeg_mem : (γ' i)⁻¹ * (γ l * (γ l₀)⁻¹) * γ' (σ l₀) ∈ hdiv'.supportSubgroup 𝒟' := by
        rw [IsGradedDivision.mem_supportSubgroup_iff]
        intro hbot
        have hmem' : (Φ' X) (q i) (q (σ l₀)) ∈
            𝒟' (Additive.ofMul ((γ' i)⁻¹ * (γ l * (γ l₀)⁻¹) * γ' (σ l₀))) := by
          simpa [q, blockTuple_finSigmaFinEquiv] using hΦX
        rw [hbot, Submodule.mem_bot] at hmem'
        exact hd'_ne hmem'
      have hdeg_in_D : (γ' i)⁻¹ * (γ l * (γ l₀)⁻¹) * γ' (σ l₀) ∈ hdiv.supportSubgroup 𝒟 :=
        (hsupp _).mp hdeg_mem
      have hinv_eq : ((γ' i)⁻¹ * (γ l * (γ l₀)⁻¹) * γ' (σ l₀))⁻¹ = h i := by
        simp only [h, l, g, mul_inv_rev, inv_inv]
        rw [mul_comm (γ (π i))⁻¹ (γ' i), mul_comm (γ' (σ l₀))⁻¹ (γ l₀)]
        ac_rfl
      rw [← hinv_eq]
      exact (hdiv.supportSubgroup 𝒟).inv_mem hdeg_in_D
    refine ⟨⟨eD⟩, rfl, g, π, h, hh, fun i ↦ ⟨?_, ?_⟩⟩
    · simpa [π] using (hκ_eq (π i)).symm
    · simp only [Fin.cast_refl, id_eq, h]
      group
  · rintro ⟨⟨eD⟩, hs, g, π, h, hh, hdata⟩
    subst hs
    let τ : Fin (∑ i, κ' i) ≃ Fin (∑ i, κ i) :=
      finSigmaFinEquiv.symm.trans
        ((Equiv.sigmaCongr π (fun i ↦ finCongr (hdata i).1)).trans finSigmaFinEquiv)
    have hτ_tuple : blockTuple κ γ ∘ τ = blockTuple κ' (γ ∘ π) := by
      funext p
      change blockTuple κ γ (finSigmaFinEquiv ⟨π (finSigmaFinEquiv.symm p).1,
        Fin.cast (hdata (finSigmaFinEquiv.symm p).1).1 (finSigmaFinEquiv.symm p).2⟩) =
        γ (π (blockIndex κ' p))
      rw [blockTuple_finSigmaFinEquiv]
      rfl
    let e1 : matrixBlockGrading 𝒟 κ γ ≃ₐᵍ[K] matrixGrading 𝒟 (blockTuple κ γ ∘ τ) :=
      matrixGradingEquivReindex 𝒟 (blockTuple κ γ) τ
    let e2 : matrixGrading 𝒟 (blockTuple κ γ ∘ τ) ≃ₐᵍ[K] matrixGrading 𝒟 (blockTuple κ' (γ ∘ π)) :=
      { AlgEquiv.refl, (AlgEquiv.refl (R := K)).toAlgHom with
        map_mem := fun {_ M} hM ↦ by rwa [hτ_tuple] at hM }
    let e3 : matrixGrading 𝒟 (blockTuple κ' (γ ∘ π)) ≃ₐᵍ[K]
        matrixGrading 𝒟 (fun p ↦ blockTuple κ' (γ ∘ π) p * blockTuple κ' h p) :=
      matrixGradingEquivMulSupport hdiv (blockTuple κ' (γ ∘ π)) (blockTuple κ' h)
        (fun p ↦ hh (blockIndex κ' p))
    have hshift : matrixGrading 𝒟 (fun p ↦ blockTuple κ' (γ ∘ π) p * blockTuple κ' h p) =
        matrixBlockGrading 𝒟 κ' γ' := by
      have hmul : (fun p ↦ (blockTuple κ' (γ ∘ π) p * blockTuple κ' h p) * g) =
          blockTuple κ' γ' := by
        funext p
        change γ (π (blockIndex κ' p)) * h (blockIndex κ' p) * g = γ' (blockIndex κ' p)
        exact (hdata (blockIndex κ' p)).2.symm
      rw [← matrixGrading_mul_const 𝒟 (fun p ↦ blockTuple κ' (γ ∘ π) p * blockTuple κ' h p) g,
        hmul]
    let e4 : matrixGrading 𝒟 (fun p ↦ blockTuple κ' (γ ∘ π) p * blockTuple κ' h p) ≃ₐᵍ[K]
        matrixBlockGrading 𝒟 κ' γ' :=
      { AlgEquiv.refl, (AlgEquiv.refl (R := K)).toAlgHom with
        map_mem := fun {_ M} hM ↦ by rwa [hshift] at hM }
    let e5 : matrixBlockGrading 𝒟 κ' γ' ≃ₐᵍ[K] matrixBlockGrading 𝒟' κ' γ' :=
      matrixGradingEquivCongr eD (blockTuple κ' γ')
    exact ⟨((e1.trans e2).trans (e3.trans e4)).trans e5⟩

/-- **Isomorphism classification of grouped graded-simple matrix-tensor algebras over an abelian
group `G`**: for positive block counts `0 < s`, `0 < s'`, positive block sizes `κ, κ'`, and block
degree tuples `γ, γ'` lying in pairwise distinct cosets of the respective support subgroups, two
grouped matrix-tensor gradings `matrixBlockTensorGrading 𝒟 κ γ` and
`matrixBlockTensorGrading 𝒟' κ' γ'` are graded-isomorphic if and only if `𝒟 ≃ₐᵍ[K] 𝒟'` and
`(κ', γ')` is obtained from `(κ, γ)` by permuting blocks, multiplying each representative by an
element of `hdiv.supportSubgroup 𝒟`, and shifting all representatives by a common element
`g : G`. -/
theorem nonempty_gradedAlgEquiv_matrixBlockTensorGrading_iff
    {𝒟 : Additive G → Submodule K D} [GradedAlgebra 𝒟] (hdiv : IsGradedDivision 𝒟)
    {𝒟' : Additive G → Submodule K D'} [GradedAlgebra 𝒟'] (hdiv' : IsGradedDivision 𝒟')
    {s s' : ℕ} (hs_pos : 0 < s) (hs'_pos : 0 < s')
    (κ : Fin s → ℕ) (hκ : ∀ i, 0 < κ i) (γ : Fin s → G)
    (hγ : ∀ i j : Fin s, i ≠ j → (γ i)⁻¹ * γ j ∉ hdiv.supportSubgroup 𝒟)
    (κ' : Fin s' → ℕ) (hκ' : ∀ i, 0 < κ' i) (γ' : Fin s' → G)
    (hγ' : ∀ i j : Fin s', i ≠ j → (γ' i)⁻¹ * γ' j ∉ hdiv'.supportSubgroup 𝒟') :
    Nonempty (matrixBlockTensorGrading 𝒟 κ γ ≃ₐᵍ[K] matrixBlockTensorGrading 𝒟' κ' γ') ↔
      Nonempty (𝒟 ≃ₐᵍ[K] 𝒟') ∧
        ∃ (hs : s = s') (g : G) (π : Equiv.Perm (Fin s)) (h : Fin s → G),
          (∀ i, h i ∈ hdiv.supportSubgroup 𝒟) ∧
          ∀ i : Fin s, κ' (Fin.cast hs i) = κ (π i) ∧
            γ' (Fin.cast hs i) = γ (π i) * h i * g := by
  have hbridge :
      Nonempty (matrixBlockTensorGrading 𝒟 κ γ ≃ₐᵍ[K] matrixBlockTensorGrading 𝒟' κ' γ') ↔
        Nonempty (matrixBlockGrading 𝒟 κ γ ≃ₐᵍ[K] matrixBlockGrading 𝒟' κ' γ') :=
    ⟨fun ⟨e⟩ ↦ ⟨((matrixBlockTensorGradingEquiv 𝒟 κ γ).symm.trans e).trans
        (matrixBlockTensorGradingEquiv 𝒟' κ' γ')⟩,
     fun ⟨e⟩ ↦ ⟨((matrixBlockTensorGradingEquiv 𝒟 κ γ).trans e).trans
        (matrixBlockTensorGradingEquiv 𝒟' κ' γ').symm⟩⟩
  rw [hbridge]
  exact nonempty_gradedAlgEquiv_matrixBlockGrading_iff hdiv hdiv' hs_pos hs'_pos
    κ hκ γ hγ κ' hκ' γ' hγ'

end AbelianClassification

end GradedAlgebra
