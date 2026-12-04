module

public import PaperLib.Optimization.LatticeFree.Gauge
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Simplex Facet Duality, Barycentric Coordinates, and Cut-Facet Rank Equivalence

Paired vertex–half-space representations, barycentric coordinates, and matrix-rank cut-facet
characterizations for full-dimensional simplices $K \subseteq \mathbb{R}^n$:

1. **Paired simplex representations**: every full-dimensional simplex `K ⊆ (Fin n → ℝ)`
   (`IsFullDimSimplex K`, `[NeZero n]`) admits a simultaneously paired affinely independent vertex
   family `v` and irredundant half-space representation `(a, c)` where each facet
   `halfspaceFacet a c i` is the convex hull of `{v j | j ≠ i}`
   (`IsFullDimSimplex.exists_barycentricRep`), and when `0 ∈ interior K`, normalized to unit
   right-hand side `c = 1` (`IsFullDimSimplex.exists_barycentricRep_one_of_zero_mem_interior`).
2. **Barycentric coordinate API**: every point `x : Fin n → ℝ` has unique barycentric
   coordinates `simplexCoords hv x : Fin (n + 1) → ℝ` with respect to an affinely independent
   family `v : Fin (n + 1) → Fin n → ℝ` (`exists_unique_simplexCoords`), nonnegative precisely
   on `convexHull ℝ (Set.range v)` (`simplexCoords_nonneg_of_mem`), vanishing on the opposite
   facet (`simplexCoords_eq_zero_of_mem_halfspaceFacet`), and strictly positive on all other
   vertices for points in a facet's intrinsic interior
   (`simplexCoords_pos_of_mem_intrinsicInterior_halfspaceFacet`).
3. **Augmented matrix rank identity and cut-facet equivalence** (`\label{lem:linear-algebra}`):
   applying `rank_mul_eq_right_of_full_col_rank` to the augmented vertex matrix gives that a
   full-dimensional simplex `K = convexHull ℝ (Set.range v)` admits `n + 1` feasible barycentric
   coordinate vectors in `continuousFeasibleSet S v` whose column matrix has full rank `n + 1` if
   and only if `affineSpan ℝ (K ∩ S) = ⊤`
   (`IsFullDimSimplex.exists_dotProduct_eq_one_matrix_rank_iff`), which immediately characterizes
   when `∑ i, s i ≥ 1` defines a cut facet of `continuousFeasibleSet S v`
   (`IsFullDimSimplex.isCutFacet_continuousFeasibleSet_iff_affineSpan_eq_top`).

## Main declarations

- `Optimization.LatticeFree.IsFullDimSimplex.affineIndependent_of_eq_convexHull_range`,
  `Optimization.LatticeFree.IsFullDimSimplex.exists_barycentricRep`,
  `Optimization.LatticeFree.IsFullDimSimplex.exists_barycentricRep_one_of_zero_mem_interior`
- `Optimization.LatticeFree.simplexCoords`,
  `Optimization.LatticeFree.simplexCoords_def`,
  `Optimization.LatticeFree.exists_unique_simplexCoords`,
  `Optimization.LatticeFree.simplexCoords_nonneg_iff_mem`,
  `Optimization.LatticeFree.simplexCoords_nonneg_of_mem`,
  `Optimization.LatticeFree.simplexCoords_eq_zero_of_mem_halfspaceFacet`,
  `Optimization.LatticeFree.simplexCoords_pos_of_mem_intrinsicInterior_halfspaceFacet`
- `Optimization.LatticeFree.IsFullDimSimplex.exists_dotProduct_eq_one_matrix_rank_iff`,
  `Optimization.LatticeFree.IsFullDimSimplex.isCutFacet_continuousFeasibleSet_iff_affineSpan_eq_top`
-/

@[expose] public section

open Set PaperLib.Optimization.CutGenerating
open scoped Matrix

namespace Optimization.LatticeFree

/-! ### Private affine-basis and augmented-matrix helpers -/

section Helpers

private noncomputable def simplexAffineBasis {n : ℕ} {v : Fin (n + 1) → Fin n → ℝ}
    (hv : AffineIndependent ℝ v) : AffineBasis (Fin (n + 1)) ℝ (Fin n → ℝ) :=
  ⟨v, hv, (AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one hv).mpr (by simp)⟩

private lemma coe_simplexAffineBasis {n : ℕ} {v : Fin (n + 1) → Fin n → ℝ}
    (hv : AffineIndependent ℝ v) : ⇑(simplexAffineBasis hv) = v := rfl

private lemma mem_convexHull_range_iff_exists_weights {k : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] {r : Fin k → E} {q : E} :
    q ∈ convexHull ℝ (Set.range r) ↔
      ∃ α : Fin k → ℝ,
        (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧ ∑ i, α i • r i = q := by
  let C : Set E :=
    {x | ∃ α : Fin k → ℝ,
      (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧ ∑ i, α i • r i = x}
  have hC_conv : Convex ℝ C := by
    rintro x₁ ⟨α₁, hα₁, hs₁, rfl⟩ x₂ ⟨α₂, hα₂, hs₂, rfl⟩ a b ha hb hab
    refine ⟨fun i ↦ a * α₁ i + b * α₂ i,
      fun i ↦ add_nonneg (mul_nonneg ha (hα₁ i)) (mul_nonneg hb (hα₂ i)), ?_, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs₁, hs₂]; linarith
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  have hr_sub : Set.range r ⊆ C := by
    classical
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i (1 : ℝ), fun j ↦ by by_cases hj : j = i <;> simp [hj], by simp, ?_⟩
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]; simp
  refine ⟨fun hq ↦ convexHull_min hr_sub hC_conv hq, fun ⟨α, hα, hsum, hcomb⟩ ↦ ?_⟩
  rw [← hcomb]
  exact (convex_convexHull ℝ (Set.range r)).sum_mem (fun i _ ↦ hα i) hsum
    fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩

private def augMatrix {n p : ℕ} (z : Fin p → Fin n → ℝ) :
    Matrix (Fin (n + 1)) (Fin p) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (1 : ℝ) (fun k ↦ z j k) i

private lemma augMatrix_mul_eq {n p : ℕ} (v : Fin (n + 1) → Fin n → ℝ)
    (s : Fin p → Fin (n + 1) → ℝ) (z : Fin p → Fin n → ℝ)
    (hsum : ∀ j, ∑ i, s j i = 1) (hrep : ∀ j, ∑ i, s j i • v i = z j) :
    augMatrix v * Matrix.of (fun i j ↦ s j i) = augMatrix z := by
  ext r j
  simp only [Matrix.mul_apply, augMatrix, Matrix.of_apply]
  refine Fin.lastCases ?_ (fun k ↦ ?_) r
  · simpa [Fin.lastCases_last] using hsum j
  · simp only [Fin.lastCases_castSucc]
    have hk := congrFun (hrep j) k
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hk

private lemma ker_augMatrix_eq_bot_iff {n p : ℕ} (z : Fin p → Fin n → ℝ) :
    LinearMap.ker (augMatrix z).mulVecLin = ⊥ ↔ AffineIndependent ℝ z := by
  rw [Submodule.eq_bot_iff, affineIndependent_iff_of_fintype]
  constructor
  · intro hker w hw_sum hcomb
    have hsum0 : ∑ j : Fin p, w j • z j = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw_sum
        (0 : Fin n → ℝ), Finset.weightedVSubOfPoint_apply] at hcomb
      simpa using hcomb
    have hmem : w ∈ LinearMap.ker (augMatrix z).mulVecLin := by
      rw [LinearMap.mem_ker]; ext r
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, augMatrix, Matrix.of_apply,
        Pi.zero_apply]
      refine Fin.lastCases ?_ (fun k ↦ ?_) r
      · simpa [Fin.lastCases_last] using hw_sum
      · simp only [Fin.lastCases_castSucc]
        have hk := congrFun hsum0 k
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hk
    exact congrFun (hker w hmem)
  · intro haff w hw
    have hmul : (augMatrix z) *ᵥ w = 0 := LinearMap.mem_ker.mp hw
    have hw_sum : ∑ j : Fin p, w j = 0 := by
      have hlast := congrFun hmul (Fin.last n)
      simpa [Matrix.mulVec, dotProduct, augMatrix, Fin.lastCases_last] using hlast
    have hsum0 : ∑ j : Fin p, w j • z j = 0 := by
      ext k
      have hk := congrFun hmul (Fin.castSucc k)
      simpa [Matrix.mulVec, dotProduct, augMatrix, Fin.lastCases_castSucc, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm] using hk
    have hcomb : Finset.univ.weightedVSub z w = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw_sum
        (0 : Fin n → ℝ), Finset.weightedVSubOfPoint_apply]
      simpa using hsum0
    exact funext (haff w hw_sum hcomb)

private lemma rank_augMatrix_eq_iff {n p : ℕ} (z : Fin p → Fin n → ℝ) :
    (augMatrix z).rank = p ↔ AffineIndependent ℝ z := by
  rw [← ker_augMatrix_eq_bot_iff z]
  have hsum := LinearMap.finrank_range_add_finrank_ker (augMatrix z).mulVecLin
  change (augMatrix z).rank + Module.finrank ℝ (LinearMap.ker (augMatrix z).mulVecLin) =
    Module.finrank ℝ (Fin p → ℝ) at hsum
  rw [Module.finrank_pi, Fintype.card_fin] at hsum
  constructor
  · intro hr; exact Submodule.finrank_eq_zero.mp (by omega)
  · intro hker; rw [hker, finrank_bot, add_zero] at hsum; exact hsum

private lemma rank_colMatrix_eq_iff_linearIndependent {m p : ℕ} (s : Fin p → Fin m → ℝ) :
    (Matrix.of fun i j ↦ s j i).rank = p ↔ LinearIndependent ℝ s := by
  set X : Matrix (Fin m) (Fin p) ℝ := Matrix.of fun i j ↦ s j i
  have hmul (w : Fin p → ℝ) : X.mulVecLin w = ∑ j : Fin p, w j • s j := by
    ext i
    simp [X, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hker_iff : LinearMap.ker X.mulVecLin = ⊥ ↔ LinearIndependent ℝ s := by
    rw [Submodule.eq_bot_iff, Fintype.linearIndependent_iff]
    constructor
    · intro hker w hw; exact congrFun (hker w (by rw [LinearMap.mem_ker, hmul, hw]))
    · intro hlin w hw
      rw [LinearMap.mem_ker, hmul] at hw
      exact funext (hlin w hw)
  rw [← hker_iff]
  have hsum := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  change X.rank + Module.finrank ℝ (LinearMap.ker X.mulVecLin) =
    Module.finrank ℝ (Fin p → ℝ) at hsum
  rw [Module.finrank_pi, Fintype.card_fin] at hsum
  constructor
  · intro hr; exact Submodule.finrank_eq_zero.mp (by omega)
  · intro hker; rw [hker, finrank_bot, add_zero] at hsum; exact hsum

private lemma exists_affineIndependent_of_affineSpan_eq_top {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : affineSpan ℝ P = ⊤) :
    ∃ z : Fin (n + 1) → Fin n → ℝ, (∀ j, z j ∈ P) ∧ AffineIndependent ℝ z := by
  classical
  obtain ⟨t, htP, ht_span, ht_ind, ht_ncard⟩ :=
    exists_affineIndependent_of_finiteDimensional ℝ (Fin n → ℝ) P
  have ht_top : affineSpan ℝ t = ⊤ := ht_span.trans hP
  have ht_fin : t.Finite := Set.finite_of_ncard_ne_zero (by rw [ht_ncard, hP]; simp)
  let _ := ht_fin.fintype
  have ht_card : Fintype.card t = n + 1 := by
    have h := (AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one ht_ind).mp
      (by simpa only [Subtype.range_coe] using ht_top)
    simpa [Module.finrank_pi, Fintype.card_fin] using h
  let e : Fin (n + 1) ≃ t := (Fintype.equivFinOfCardEq ht_card).symm
  refine ⟨fun j ↦ (e j).1, fun j ↦ htP (e j).2, ?_⟩
  exact ht_ind.comp_embedding e.toEmbedding

end Helpers

/-! ### 1. Paired vertex–half-space representations of full-dimensional simplices -/

section BarycentricRep

/-- Any `(n + 1)`-element vertex enumeration `v` of a full-dimensional simplex
`K = convexHull ℝ (Set.range v)` is affinely independent. -/
theorem IsFullDimSimplex.affineIndependent_of_eq_convexHull_range {n : ℕ}
    {K : Set (Fin n → ℝ)} (hK : IsFullDimSimplex K) {v : Fin (n + 1) → Fin n → ℝ}
    (hKv : K = convexHull ℝ (Set.range v)) :
    AffineIndependent ℝ v := by
  classical
  obtain ⟨w, hw, hKw⟩ := isFullDimSimplex_iff.mp hK
  have hrange : Set.range v = Set.range w := by
    rw [← hK.extremePoints_eq_range hKv, hK.extremePoints_eq_range hKw]
  have hsurj : ∀ i : Fin (n + 1), ∃ j : Fin (n + 1), w j = v i := fun i ↦ by
    have hi : v i ∈ Set.range w := hrange ▸ ⟨i, rfl⟩
    exact hi
  choose σ hσ using hsurj
  have hσ_surj : Function.Surjective σ := by
    intro j
    have hj : w j ∈ Set.range v := hrange.symm ▸ ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := hj
    exact ⟨i, hw.injective ((hσ i).trans hi)⟩
  have hσ_inj : Function.Injective σ := Finite.injective_iff_surjective.mpr hσ_surj
  have hv_eq : v = w ∘ σ := funext fun i ↦ (hσ i).symm
  rw [hv_eq]
  exact hw.comp_embedding ⟨σ, hσ_inj⟩

/-- **Paired simplex representation**: in positive dimension `[NeZero n]`, every full-dimensional
simplex `K ⊆ (Fin n → ℝ)` admits a paired affinely independent vertex family `v` and an
irredundant half-space representation `(a, c)` such that each facet `halfspaceFacet a c i` is the
convex hull of the opposite vertices `{v j | j ≠ i}`, with `a i ⬝ᵥ v i < c i` and
`a j ⬝ᵥ v i = c j` for `j ≠ i`. -/
theorem IsFullDimSimplex.exists_barycentricRep {n : ℕ} [NeZero n] {K : Set (Fin n → ℝ)}
    (hK : IsFullDimSimplex K) :
    ∃ (v a : Fin (n + 1) → Fin n → ℝ) (c : Fin (n + 1) → ℝ),
      AffineIndependent ℝ v ∧
      IsIrredundantHalfspaceRep a c ∧
      K = convexHull ℝ (Set.range v) ∧
      K = halfspaceInter a c ∧
      (∀ i : Fin (n + 1), halfspaceFacet a c i = convexHull ℝ (v '' {j | j ≠ i})) ∧
      (∀ i : Fin (n + 1), a i ⬝ᵥ v i < c i) ∧
      (∀ i j : Fin (n + 1), j ≠ i → a j ⬝ᵥ v i = c j) := by
  obtain ⟨a, c, hirr, hKac⟩ :=
    (isFullDimSimplex_iff_exists_irredundant_halfspaceInter hK.isCompact.isBounded).mp hK
  obtain ⟨v, hv, hrange, hfac⟩ :=
    exists_affineIndependent_convexHull_of_isIrredundantHalfspaceRep_fin_succ hirr
      (hKac ▸ hK.isCompact.isBounded)
  have hv_act : ∀ i j : Fin (n + 1), j ≠ i → a j ⬝ᵥ v i = c j := fun i j hji ↦ by
    have hmem : v i ∈ halfspaceFacet a c j := by
      rw [hfac j]; exact subset_convexHull ℝ _ ⟨i, hji.symm, rfl⟩
    exact (mem_halfspaceFacet_iff.mp hmem).2
  have hv_lt : ∀ i : Fin (n + 1), a i ⬝ᵥ v i < c i := fun i ↦ by
    have hv_mem : v i ∈ halfspaceInter a c := hrange ▸ subset_convexHull ℝ _ ⟨i, rfl⟩
    refine lt_of_le_of_ne (mem_halfspaceInter_iff.mp hv_mem i) fun heq ↦ ?_
    obtain ⟨x₀, hx₀⟩ := (isIrredundantHalfspaceRep_iff.mp hirr).2.1
    have hK_sub : halfspaceInter a c ⊆ {x | a i ⬝ᵥ x = c i} := by
      rw [hrange]
      refine convexHull_min ?_ ?_
      · rintro _ ⟨j, rfl⟩
        by_cases hji : j = i
        · subst hji; exact heq
        · exact hv_act j i (Ne.symm hji)
      · intro x hx y hy t₁ t₂ _ _ h12
        have hx' : a i ⬝ᵥ x = c i := hx
        have hy' : a i ⬝ᵥ y = c i := hy
        change a i ⬝ᵥ (t₁ • x + t₂ • y) = c i
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hx', hy',
          ← add_mul, h12, one_mul]
    have hx₀_eq : a i ⬝ᵥ x₀ = c i :=
      hK_sub (mem_halfspaceInter_iff.mpr fun j ↦ (hx₀ j).le)
    exact (hx₀ i).ne hx₀_eq
  exact ⟨v, a, c, hv, hirr, hKac.trans hrange, hKac, hfac, hv_lt, hv_act⟩

/-- **Unit-RHS paired simplex representation**: if `K ⊆ (Fin n → ℝ)` (`[NeZero n]`) is a
full-dimensional simplex containing `0 ∈ interior K`, it admits paired vertices `v` and an
irredundant unit-RHS half-space representation `K = halfspaceInter a (fun _ ↦ 1)` with each facet
`halfspaceFacet a (fun _ ↦ 1) i = convexHull ℝ (v '' {j | j ≠ i})`, `a i ⬝ᵥ v i < 1`, and
`a j ⬝ᵥ v i = 1` for `j ≠ i`. -/
theorem IsFullDimSimplex.exists_barycentricRep_one_of_zero_mem_interior {n : ℕ} [NeZero n]
    {K : Set (Fin n → ℝ)} (hK : IsFullDimSimplex K) (h0 : (0 : Fin n → ℝ) ∈ interior K) :
    ∃ v a : Fin (n + 1) → Fin n → ℝ,
      AffineIndependent ℝ v ∧
      IsIrredundantHalfspaceRep a (fun _ ↦ 1) ∧
      K = convexHull ℝ (Set.range v) ∧
      K = halfspaceInter a (fun _ ↦ 1) ∧
      (∀ i : Fin (n + 1),
        halfspaceFacet a (fun _ ↦ 1) i = convexHull ℝ (v '' {j | j ≠ i})) ∧
      (∀ i : Fin (n + 1), a i ⬝ᵥ v i < 1) ∧
      (∀ i j : Fin (n + 1), j ≠ i → a j ⬝ᵥ v i = 1) := by
  obtain ⟨v, a, c, hv, hirr, hKv, hKac, hfac, hv_lt, hv_act⟩ := hK.exists_barycentricRep
  have hc_pos : ∀ i : Fin (n + 1), 0 < c i := fun i ↦ by
    have h0' : (0 : Fin n → ℝ) ∈ interior (halfspaceInter a c) := hKac ▸ h0
    rw [interior_halfspaceInter_eq (isIrredundantHalfspaceRep_iff.mp hirr).2.1] at h0'
    simpa using h0' i
  let a' : Fin (n + 1) → Fin n → ℝ := fun i ↦ (c i)⁻¹ • a i
  refine ⟨v, a', hv, isIrredundantHalfspaceRep_normalize_one hirr hc_pos, hKv,
    hKac.trans (halfspaceInter_normalize_one hc_pos).symm, fun i ↦ ?_, fun i ↦ ?_,
    fun i j hji ↦ ?_⟩
  · rw [halfspaceFacet_normalize_one hc_pos i]; exact hfac i
  · dsimp only [a']
    rw [smul_dotProduct, smul_eq_mul, inv_mul_lt_iff₀ (hc_pos i), mul_one]
    exact hv_lt i
  · dsimp only [a']
    rw [smul_dotProduct, smul_eq_mul, hv_act i j hji, inv_mul_cancel₀ (hc_pos j).ne']

end BarycentricRep

/-! ### 2. Barycentric coordinates and facet sign characterization -/

section SimplexCoords

/-- The barycentric coordinate vector of `x : Fin n → ℝ` with respect to an affinely independent
vertex family `v : Fin (n + 1) → Fin n → ℝ`. -/
noncomputable def simplexCoords {n : ℕ} {v : Fin (n + 1) → Fin n → ℝ}
    (hv : AffineIndependent ℝ v) (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  fun i ↦
    (⟨v, hv,
      (AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one hv).mpr (by simp)⟩ :
      AffineBasis (Fin (n + 1)) ℝ (Fin n → ℝ)).coord i x

lemma simplexCoords_def {n : ℕ} {v : Fin (n + 1) → Fin n → ℝ}
    (hv : AffineIndependent ℝ v) (x : Fin n → ℝ) :
    simplexCoords hv x = fun i ↦
      (⟨v, hv,
        (AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one hv).mpr (by simp)⟩ :
        AffineBasis (Fin (n + 1)) ℝ (Fin n → ℝ)).coord i x := rfl

@[simp, grind =]
lemma sum_simplexCoords {n : ℕ} {v : Fin (n + 1) → Fin n → ℝ}
    (hv : AffineIndependent ℝ v) (x : Fin n → ℝ) :
    ∑ i : Fin (n + 1), simplexCoords hv x i = 1 :=
  (simplexAffineBasis hv).sum_coord_apply_eq_one x

@[simp, grind =]
lemma dotProduct_one_simplexCoords {n : ℕ} {v : Fin (n + 1) → Fin n → ℝ}
    (hv : AffineIndependent ℝ v) (x : Fin n → ℝ) :
    (fun _ : Fin (n + 1) ↦ (1 : ℝ)) ⬝ᵥ simplexCoords hv x = 1 := by
  simp [dotProduct]

@[simp]
lemma sum_simplexCoords_smul {n : ℕ} {v : Fin (n + 1) → Fin n → ℝ}
    (hv : AffineIndependent ℝ v) (x : Fin n → ℝ) :
    ∑ i : Fin (n + 1), simplexCoords hv x i • v i = x :=
  (simplexAffineBasis hv).linear_combination_coord_eq_self x

@[simp]
lemma simplexCoords_vertex {n : ℕ} {v : Fin (n + 1) → Fin n → ℝ}
    (hv : AffineIndependent ℝ v) (i j : Fin (n + 1)) :
    simplexCoords hv (v i) j = if j = i then 1 else 0 := by
  classical
  change (simplexAffineBasis hv).coord j (simplexAffineBasis hv i) = _
  rw [(simplexAffineBasis hv).coord_apply]

/-- Uniqueness of barycentric coordinates: any weight vector `s : Fin (n + 1) → ℝ` with unit sum
and `∑ i, s i • v i = x` coincides with `simplexCoords hv x`. -/
theorem simplexCoords_eq_of_sum_eq_one {n : ℕ} {v : Fin (n + 1) → Fin n → ℝ}
    (hv : AffineIndependent ℝ v) {x : Fin n → ℝ} {s : Fin (n + 1) → ℝ}
    (hsum : ∑ i : Fin (n + 1), s i = 1) (hrep : ∑ i : Fin (n + 1), s i • v i = x) :
    s = simplexCoords hv x := by
  have hdiff_sum : ∑ i : Fin (n + 1), (s i - simplexCoords hv x i) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sum_simplexCoords, sub_self]
  have hdiff_rep : ∑ i : Fin (n + 1), (s i - simplexCoords hv x i) • v i = 0 := by
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib, hrep, sum_simplexCoords_smul, sub_self]
  have hcomb : Finset.univ.weightedVSub v (fun i ↦ s i - simplexCoords hv x i) = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hdiff_sum
      (0 : Fin n → ℝ), Finset.weightedVSubOfPoint_apply]
    simpa using hdiff_rep
  funext i
  exact sub_eq_zero.mp ((affineIndependent_iff_of_fintype (k := ℝ) (p := v)).mp hv _ hdiff_sum
    hcomb i)

/-- Every point `x : Fin n → ℝ` admits a unique barycentric coordinate vector
`s : Fin (n + 1) → ℝ` with respect to an affinely independent vertex family
`v : Fin (n + 1) → Fin n → ℝ`. -/
theorem exists_unique_simplexCoords {n : ℕ} {v : Fin (n + 1) → Fin n → ℝ}
    (hv : AffineIndependent ℝ v) (x : Fin n → ℝ) :
    ∃! s : Fin (n + 1) → ℝ,
      (∑ i : Fin (n + 1), s i = 1) ∧ ∑ i : Fin (n + 1), s i • v i = x :=
  ⟨simplexCoords hv x, ⟨sum_simplexCoords hv x, sum_simplexCoords_smul hv x⟩,
    fun _ ⟨hsum, hrep⟩ ↦ simplexCoords_eq_of_sum_eq_one hv hsum hrep⟩

/-- A point `x : Fin n → ℝ` lies in the simplex `convexHull ℝ (Set.range v)` if and only if
all of its barycentric coordinates `simplexCoords hv x` are nonnegative. -/
theorem simplexCoords_nonneg_iff_mem {n : ℕ} {v : Fin (n + 1) → Fin n → ℝ}
    (hv : AffineIndependent ℝ v) {x : Fin n → ℝ} :
    (∀ i : Fin (n + 1), 0 ≤ simplexCoords hv x i) ↔ x ∈ convexHull ℝ (Set.range v) := by
  have h := (simplexAffineBasis hv).convexHull_eq_nonneg_coord
  rw [coe_simplexAffineBasis hv] at h
  rw [h]; rfl

/-- Every point in `convexHull ℝ (Set.range v)` has nonnegative barycentric coordinates. -/
theorem simplexCoords_nonneg_of_mem {n : ℕ} {v : Fin (n + 1) → Fin n → ℝ}
    (hv : AffineIndependent ℝ v) {x : Fin n → ℝ} (hx : x ∈ convexHull ℝ (Set.range v))
    (i : Fin (n + 1)) :
    0 ≤ simplexCoords hv x i :=
  (simplexCoords_nonneg_iff_mem hv).mpr hx i

/-- Every point on the `i`-th facet `halfspaceFacet a c i = convexHull ℝ (v '' {j | j ≠ i})` has
vanishing `i`-th barycentric coordinate. -/
theorem simplexCoords_eq_zero_of_mem_halfspaceFacet {n : ℕ}
    {a : Fin (n + 1) → Fin n → ℝ} {c : Fin (n + 1) → ℝ}
    {v : Fin (n + 1) → Fin n → ℝ} (hv : AffineIndependent ℝ v) {i : Fin (n + 1)}
    (hfac : halfspaceFacet a c i = convexHull ℝ (v '' {j | j ≠ i}))
    {x : Fin n → ℝ} (hx : x ∈ halfspaceFacet a c i) :
    simplexCoords hv x i = 0 := by
  classical
  have hx' : x ∈ convexHull ℝ (v '' {j | j ≠ i}) := hfac ▸ hx
  have hsub : convexHull ℝ (v '' {j | j ≠ i}) ⊆ {y | simplexCoords hv y i = 0} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨j, hji, rfl⟩
      simp [Ne.symm hji]
    · intro y₁ hy₁ y₂ hy₂ t₁ t₂ _ _ h12
      have hy₁' : simplexCoords hv y₁ i = 0 := hy₁
      have hy₂' : simplexCoords hv y₂ i = 0 := hy₂
      have hs : simplexCoords hv (t₁ • y₁ + t₂ • y₂) =
          fun k ↦ t₁ * simplexCoords hv y₁ k + t₂ * simplexCoords hv y₂ k :=
        (simplexCoords_eq_of_sum_eq_one hv
          (by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_simplexCoords,
              sum_simplexCoords]; linarith)
          (by
            simp_rw [add_smul, mul_smul]
            rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
              sum_simplexCoords_smul, sum_simplexCoords_smul])).symm
      change simplexCoords hv (t₁ • y₁ + t₂ • y₂) i = 0
      rw [hs]; simp [hy₁', hy₂']
  exact hsub hx'

/-- Every point in the intrinsic interior of the `i`-th facet `halfspaceFacet a c i` has strictly
positive `j`-th barycentric coordinate for every `j ≠ i`. -/
theorem simplexCoords_pos_of_mem_intrinsicInterior_halfspaceFacet {n : ℕ}
    {a : Fin (n + 1) → Fin n → ℝ} {c : Fin (n + 1) → ℝ}
    (hirr : IsIrredundantHalfspaceRep a c)
    {v : Fin (n + 1) → Fin n → ℝ} (hv : AffineIndependent ℝ v)
    (hfac : ∀ k : Fin (n + 1), halfspaceFacet a c k = convexHull ℝ (v '' {j | j ≠ k}))
    {i : Fin (n + 1)} {x : Fin n → ℝ}
    (hx : x ∈ intrinsicInterior ℝ (halfspaceFacet a c i))
    {j : Fin (n + 1)} (hji : j ≠ i) :
    0 < simplexCoords hv x j := by
  classical
  have hx_fac : x ∈ halfspaceFacet a c i := intrinsicInterior_subset hx
  have hx_hull : x ∈ convexHull ℝ (Set.range v) := by
    have hmem : x ∈ convexHull ℝ (v '' {k | k ≠ i}) := hfac i ▸ hx_fac
    exact convexHull_mono (Set.image_subset_range v _) hmem
  have hnn : ∀ k, 0 ≤ simplexCoords hv x k := simplexCoords_nonneg_of_mem hv hx_hull
  refine lt_of_le_of_ne (hnn j) fun h0 ↦ ?_
  have hx_j : x ∈ halfspaceFacet a c j := by
    rw [hfac j]
    have hsum_er : ∑ k ∈ Finset.univ.erase j, simplexCoords hv x k = 1 := by
      have h1 := sum_simplexCoords hv x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← h0, zero_add] at h1
      exact h1
    have hrep_er : ∑ k ∈ Finset.univ.erase j, simplexCoords hv x k • v k = x := by
      have h1 := sum_simplexCoords_smul hv x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← h0, zero_smul, zero_add] at h1
      exact h1
    rw [← hrep_er]
    exact (convex_convexHull ℝ _).sum_mem (fun k _ ↦ hnn k) hsum_er fun k hk ↦
      subset_convexHull ℝ _ ⟨k, Finset.ne_of_mem_erase hk, rfl⟩
  have hlt : a j ⬝ᵥ x < c j := ((mem_intrinsicInterior_halfspaceFacet_iff hirr i).mp hx).2 j hji
  exact hlt.ne (mem_halfspaceFacet_iff.mp hx_j).2

end SimplexCoords

/-! ### 3. Augmented matrix rank identity and cut-facet equivalence -/

section MatrixRankAndCutFacet

/-- **Simplex barycentric coordinate matrix rank equivalence**: for a full-dimensional simplex
`K = convexHull ℝ (Set.range v)` and any subset `S ⊆ (Fin n → ℝ)`, there exist `n + 1` feasible
points `s j ∈ continuousFeasibleSet S v` with `(fun _ ↦ 1) ⬝ᵥ s j = 1` whose column matrix has
full rank `n + 1` if and only if `affineSpan ℝ (K ∩ S) = ⊤`. -/
theorem IsFullDimSimplex.exists_dotProduct_eq_one_matrix_rank_iff {n : ℕ}
    {K S : Set (Fin n → ℝ)} (hK : IsFullDimSimplex K)
    {v : Fin (n + 1) → Fin n → ℝ} (hKv : K = convexHull ℝ (Set.range v)) :
    (∃ s : Fin (n + 1) → Fin (n + 1) → ℝ,
        (∀ j, s j ∈ continuousFeasibleSet S v ∧ (fun _ ↦ (1 : ℝ)) ⬝ᵥ s j = 1) ∧
        (Matrix.of fun i j ↦ s j i).rank = n + 1) ↔
      affineSpan ℝ (K ∩ S) = ⊤ := by
  have hv : AffineIndependent ℝ v := hK.affineIndependent_of_eq_convexHull_range hKv
  have hRv_rank : (augMatrix v).rank = n + 1 := (rank_augMatrix_eq_iff v).mpr hv
  constructor
  · rintro ⟨s, hs, hrank⟩
    let z : Fin (n + 1) → Fin n → ℝ := fun j ↦ ∑ i, s j i • v i
    have hsum1 : ∀ j, ∑ i, s j i = 1 := fun j ↦ by
      simpa [dotProduct] using (hs j).2
    have hZ_eq : augMatrix v * Matrix.of (fun i j ↦ s j i) = augMatrix z :=
      augMatrix_mul_eq v s z hsum1 (fun _ ↦ rfl)
    have hz_rank : (augMatrix z).rank = n + 1 := by
      rw [← hZ_eq, rank_mul_eq_right_of_full_col_rank _ hRv_rank, hrank]
    have hz_ind : AffineIndependent ℝ z := (rank_augMatrix_eq_iff z).mp hz_rank
    have hz_top : affineSpan ℝ (Set.range z) = ⊤ :=
      (AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one hz_ind).mpr (by simp)
    have hz_sub : Set.range z ⊆ K ∩ S := by
      rintro _ ⟨j, rfl⟩
      have hj := mem_continuousFeasibleSet_iff.mp (hs j).1
      exact ⟨hKv ▸ mem_convexHull_range_iff_exists_weights.mpr ⟨s j, hj.1, hsum1 j, rfl⟩,
        hj.2⟩
    exact top_unique (hz_top.symm ▸ affineSpan_mono ℝ hz_sub)
  · intro htop
    obtain ⟨z, hz_mem, hz_ind⟩ := exists_affineIndependent_of_affineSpan_eq_top htop
    let s : Fin (n + 1) → Fin (n + 1) → ℝ := fun j ↦ simplexCoords hv (z j)
    refine ⟨s, fun j ↦ ⟨mem_continuousFeasibleSet_iff.mpr
      ⟨simplexCoords_nonneg_of_mem hv (hKv ▸ (hz_mem j).1),
        by simpa [s] using (hz_mem j).2⟩,
      dotProduct_one_simplexCoords hv (z j)⟩, ?_⟩
    have hZ_eq : augMatrix v * Matrix.of (fun i j ↦ s j i) = augMatrix z :=
      augMatrix_mul_eq v s z (fun j ↦ sum_simplexCoords hv (z j))
        (fun j ↦ sum_simplexCoords_smul hv (z j))
    rw [← rank_mul_eq_right_of_full_col_rank (Matrix.of fun i j ↦ s j i) hRv_rank, hZ_eq]
    exact (rank_augMatrix_eq_iff z).mpr hz_ind

/-- **Simplex cut-facet equivalence**: for a full-dimensional simplex
`K = convexHull ℝ (Set.range v)` and any subset `S ⊆ (Fin n → ℝ)` such that
`∑ i, s i ≥ 1` is a valid cut inequality on `continuousFeasibleSet S v`, it defines a cut
facet if and only if `affineSpan ℝ (K ∩ S) = ⊤`. -/
theorem IsFullDimSimplex.isCutFacet_continuousFeasibleSet_iff_affineSpan_eq_top {n : ℕ}
    {K S : Set (Fin n → ℝ)} (hK : IsFullDimSimplex K)
    {v : Fin (n + 1) → Fin n → ℝ} (hKv : K = convexHull ℝ (Set.range v))
    (hvalid : IsCutIneq (continuousFeasibleSet S v) (fun _ ↦ 1)) :
    IsCutFacet (continuousFeasibleSet S v) (fun _ ↦ 1) ↔
      affineSpan ℝ (K ∩ S) = ⊤ := by
  rw [isCutFacet_iff, ← hK.exists_dotProduct_eq_one_matrix_rank_iff hKv]
  refine ⟨fun ⟨_, s, hs, hlin⟩ ↦
      ⟨s, hs, (rank_colMatrix_eq_iff_linearIndependent s).mpr hlin⟩,
    fun ⟨s, hs, hrank⟩ ↦
      ⟨hvalid, s, hs, (rank_colMatrix_eq_iff_linearIndependent s).mp hrank⟩⟩

end MatrixRankAndCutFacet

end Optimization.LatticeFree
