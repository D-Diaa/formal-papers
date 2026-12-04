/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.DotProduct

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Antipodal-Free Subsets of Signed Hypercubes

This module establishes the affine-dimension cardinality bound for antipodal-free subsets of the
signed Boolean hypercube `{0, 1}^d ∪ {0, -1}^d` (Kupavskii and Weltge, *J. Combin. Theory Ser. B*
**156** (2022), Lemma 1), together with its inner-product evaluation corollary used to bound
orthogonal projection fibers of binary scalar product pairs:

1. **Ambient signed hypercube bound** (`Convex.card_le_two_pow_of_signedBinary_antipodalFree`):
   any finite antipodal-free subset `X ⊆ {0, 1}^ι ∪ {0, -1}^ι` has cardinality at most `2 ^ |ι|`.
2. **Affine-dimension signed hypercube bound**
   (`Convex.card_le_two_pow_finrank_vectorSpan_of_signedBinary`): any finite antipodal-free subset
   `X ⊆ {0, 1}^ι ∪ {0, -1}^ι` satisfies
   `X.card ≤ 2 ^ Module.finrank ℝ (vectorSpan ℝ (X : Set (ι → ℝ)))`.
3. **Inner-product evaluation corollary**
   (`Convex.card_le_two_pow_finrank_vectorSpan_of_signedInner`): if a finite family of test vectors
   separates `Z ⊆ E` with inner products in `{0, 1}` or `{0, -1}` per point and no opposite nonzero
   sign patterns, then `Z.card ≤ 2 ^ Module.finrank ℝ (vectorSpan ℝ (Z : Set E))`.

## Main declarations

- `Convex.IsSignedBinaryVector`, `Convex.isSignedBinaryVector_def`,
  `Convex.isSignedBinaryVector_iff`.
- `Convex.IsAntipodalFree`, `Convex.isAntipodalFree_def`, `Convex.isAntipodalFree_iff`.
- `Convex.card_le_two_pow_of_signedBinary_antipodalFree`,
  `Convex.card_le_two_pow_finrank_vectorSpan_of_signedBinary`,
  `Convex.card_le_two_pow_finrank_vectorSpan_of_signedInner`.
-/

public section

open scoped RealInnerProductSpace

namespace Convex

/-! ### 1. Signed binary vectors and antipodal-free sets -/

section Definitions

/-- A coordinate vector `x : ι → R` is a **signed binary vector** if either all entries lie in
`{0, 1}` or all entries lie in `{0, -1}`. -/
def IsSignedBinaryVector {ι R : Type*} [Zero R] [One R] [Neg R] (x : ι → R) : Prop :=
  (∀ i, x i = 0 ∨ x i = 1) ∨ (∀ i, x i = 0 ∨ x i = -1)

/-- Definitional expansion of `Convex.IsSignedBinaryVector`. -/
theorem isSignedBinaryVector_def {ι R : Type*} [Zero R] [One R] [Neg R] (x : ι → R) :
    IsSignedBinaryVector x = ((∀ i, x i = 0 ∨ x i = 1) ∨ (∀ i, x i = 0 ∨ x i = -1)) := by
  unfold IsSignedBinaryVector
  rfl

/-- Elementwise characterization of `Convex.IsSignedBinaryVector`. -/
theorem isSignedBinaryVector_iff {ι R : Type*} [Zero R] [One R] [Neg R] {x : ι → R} :
    IsSignedBinaryVector x ↔ (∀ i, x i = 0 ∨ x i = 1) ∨ (∀ i, x i = 0 ∨ x i = -1) := by
  unfold IsSignedBinaryVector
  exact Iff.rfl

/-- The zero vector is a signed binary vector. -/
theorem IsSignedBinaryVector.zero {ι R : Type*} [Zero R] [One R] [Neg R] :
    IsSignedBinaryVector (0 : ι → R) :=
  Or.inl fun _ ↦ Or.inl rfl

/-- Negation preserves `Convex.IsSignedBinaryVector`. -/
theorem IsSignedBinaryVector.neg {ι R : Type*} [AddGroup R] [One R] {x : ι → R}
    (hx : IsSignedBinaryVector x) : IsSignedBinaryVector (-x) := by
  rw [isSignedBinaryVector_iff] at hx ⊢
  rcases hx with hpos | hneg
  · right
    intro i
    rcases hpos i with h0 | h1
    · left; simp [h0]
    · right; simp [h1]
  · left
    intro i
    rcases hneg i with h0 | hm1
    · left; simp [h0]
    · right; simp [hm1]

/-- Reindexing coordinates preserves `Convex.IsSignedBinaryVector`. -/
theorem IsSignedBinaryVector.comp {ι κ R : Type*} [Zero R] [One R] [Neg R] {x : ι → R}
    (hx : IsSignedBinaryVector x) (f : κ → ι) : IsSignedBinaryVector (x ∘ f) := by
  rw [isSignedBinaryVector_iff] at hx ⊢
  rcases hx with hpos | hneg
  · exact Or.inl fun k ↦ hpos (f k)
  · exact Or.inr fun k ↦ hneg (f k)

/-- A subset `X ⊆ E` is **antipodal-free** (contains no opposite nonzero points) if `x ∈ X` and
`-x ∈ X` imply `x = 0`. -/
def IsAntipodalFree {E : Type*} [Zero E] [Neg E] (X : Set E) : Prop :=
  ∀ x ∈ X, -x ∈ X → x = 0

/-- Definitional expansion of `Convex.IsAntipodalFree`. -/
theorem isAntipodalFree_def {E : Type*} [Zero E] [Neg E] (X : Set E) :
    IsAntipodalFree X = ∀ x ∈ X, -x ∈ X → x = 0 := by
  unfold IsAntipodalFree
  rfl

/-- Elementwise characterization of `Convex.IsAntipodalFree`. -/
theorem isAntipodalFree_iff {E : Type*} [Zero E] [Neg E] {X : Set E} :
    IsAntipodalFree X ↔ ∀ x ∈ X, -x ∈ X → x = 0 := by
  unfold IsAntipodalFree
  exact Iff.rfl

/-- Subsets of antipodal-free sets are antipodal-free. -/
theorem IsAntipodalFree.mono {E : Type*} [Zero E] [Neg E] {X Y : Set E} (hXY : X ⊆ Y)
    (hY : IsAntipodalFree Y) : IsAntipodalFree X :=
  fun x hx hnx ↦ hY x (hXY hx) (hXY hnx)

/-- The empty set is antipodal-free. -/
theorem IsAntipodalFree.empty {E : Type*} [Zero E] [Neg E] : IsAntipodalFree (∅ : Set E) :=
  fun _ hx _ ↦ hx.elim

end Definitions

/-! ### 2. Ambient and affine-dimension bounds on `{0, 1}^d ∪ {0, -1}^d` -/

section Bounds

/-- Any finite antipodal-free subset of `{0, 1}^ι ∪ {0, -1}^ι` has cardinality at most `2 ^ |ι|`. -/
theorem card_le_two_pow_of_signedBinary_antipodalFree {ι : Type*} [Fintype ι]
    {X : Finset (ι → ℝ)} (hbin : ∀ x ∈ X, IsSignedBinaryVector x)
    (hant : IsAntipodalFree (X : Set (ι → ℝ))) :
    X.card ≤ 2 ^ Fintype.card ι := by
  classical
  let supp : X → (ι → Bool) := fun x i ↦ decide (x.1 i ≠ 0)
  have hsupp_inj : Function.Injective supp := by
    intro x y hxy
    apply Subtype.ext
    have hiff : ∀ i, x.1 i = 0 ↔ y.1 i = 0 := fun i ↦ by
      have hi := congrFun hxy i
      simpa [supp] using hi
    rcases (isSignedBinaryVector_iff.mp (hbin x.1 x.2)) with hx_pos | hx_neg <;>
      rcases (isSignedBinaryVector_iff.mp (hbin y.1 y.2)) with hy_pos | hy_neg
    · ext i
      rcases hx_pos i with hx0 | hx1 <;> rcases hy_pos i with hy0 | hy1
      · rw [hx0, hy0]
      · exact absurd ((hiff i).mp hx0) (by rw [hy1]; exact one_ne_zero)
      · exact absurd ((hiff i).mpr hy0) (by rw [hx1]; exact one_ne_zero)
      · rw [hx1, hy1]
    · have hy_neg_x : y.1 = -x.1 := by
        ext i
        rcases hx_pos i with hx0 | hx1 <;> rcases hy_neg i with hy0 | hym1
        · simp [hx0, hy0]
        · exact absurd ((hiff i).mp hx0) (by rw [hym1]; norm_num)
        · exact absurd ((hiff i).mpr hy0) (by rw [hx1]; exact one_ne_zero)
        · simp [hx1, hym1]
      have hx0 : x.1 = 0 := (isAntipodalFree_iff.mp hant) x.1 x.2 (hy_neg_x ▸ y.2)
      rw [hy_neg_x, hx0, neg_zero]
    · have hx_neg_y : x.1 = -y.1 := by
        ext i
        rcases hx_neg i with hx0 | hxm1 <;> rcases hy_pos i with hy0 | hy1
        · simp [hx0, hy0]
        · exact absurd ((hiff i).mp hx0) (by rw [hy1]; exact one_ne_zero)
        · exact absurd ((hiff i).mpr hy0) (by rw [hxm1]; norm_num)
        · simp [hxm1, hy1]
      have hy0 : y.1 = 0 := (isAntipodalFree_iff.mp hant) y.1 y.2 (hx_neg_y ▸ x.2)
      rw [hx_neg_y, hy0, neg_zero]
    · ext i
      rcases hx_neg i with hx0 | hxm1 <;> rcases hy_neg i with hy0 | hym1
      · rw [hx0, hy0]
      · exact absurd ((hiff i).mp hx0) (by rw [hym1]; norm_num)
      · exact absurd ((hiff i).mpr hy0) (by rw [hxm1]; norm_num)
      · rw [hxm1, hym1]
  calc X.card
      = Fintype.card X := (Fintype.card_coe X).symm
    _ ≤ Fintype.card (ι → Bool) := Fintype.card_le_of_injective supp hsupp_inj
    _ = 2 ^ Fintype.card ι := by simp [Fintype.card_bool]

private lemma finrank_vectorSpan_image_linearMap_le {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] F) (S : Set E) :
    Module.finrank ℝ (vectorSpan ℝ (f '' S)) ≤ Module.finrank ℝ (vectorSpan ℝ S) := by
  have hmap : vectorSpan ℝ (f '' S) = (vectorSpan ℝ S).map f := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    · rw [vectorSpan_eq_span_vsub_set_right ℝ hx₀,
        vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_image_of_mem f hx₀), Submodule.map_span]
      congr 1
      ext y
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x -ᵥ x₀, ⟨x, hx, rfl⟩, map_sub f x x₀⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨f x, Set.mem_image_of_mem f hx, (map_sub f x x₀).symm⟩
  have hrange : (vectorSpan ℝ S).map f = LinearMap.range (f.comp (vectorSpan ℝ S).subtype) := by
    ext y
    simp
  rw [hmap, hrange]
  exact LinearMap.finrank_range_le (f.comp (vectorSpan ℝ S).subtype)

private lemma exists_nonzero_orth_vectorSpan {m : ℕ} {S : Set (Fin m → ℝ)}
    (hlt : Module.finrank ℝ (vectorSpan ℝ S) < m) :
    ∃ c : Fin m → ℝ, c ≠ 0 ∧ ∀ v ∈ vectorSpan ℝ S, c ⬝ᵥ v = 0 := by
  let e : (Fin m → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearEquiv
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    (vectorSpan ℝ S).map (e : (Fin m → ℝ) →ₗ[ℝ] _)
  have hW_dim : Module.finrank ℝ W = Module.finrank ℝ (vectorSpan ℝ S) :=
    LinearEquiv.finrank_map_eq e (vectorSpan ℝ S)
  have hsum := Submodule.finrank_add_finrank_orthogonal W
  rw [finrank_euclideanSpace_fin, hW_dim] at hsum
  have hpos : 0 < Module.finrank ℝ Wᗮ := by omega
  have hne_bot : Wᗮ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hpos
    omega
  obtain ⟨w, hwW, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  refine ⟨e.symm w, fun h0 ↦ hw_ne (e.symm.injective (h0.trans (map_zero _).symm)), fun v hv ↦ ?_⟩
  have hinner : ⟪w, e v⟫ = 0 := (Submodule.mem_orthogonal' W w).mp hwW (e v)
    (Submodule.mem_map_of_mem hv)
  have hdot : (e.symm w) ⬝ᵥ v = ⟪w, e v⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl
  exact hdot.trans hinner

private lemma exists_coord_ne_zero_and_abs_ne_two {m : ℕ} {c x₀ : Fin m → ℝ}
    (hx₀ : IsSignedBinaryVector x₀) (hdot : c ⬝ᵥ x₀ = 1) :
    ∃ i : Fin m, c i ≠ 0 ∧ c i ≠ 2 ∧ c i ≠ -2 := by
  by_contra! hall
  have hterm : ∀ i : Fin m, ∃ z : ℤ, c i * x₀ i = 2 * (z : ℝ) := fun i ↦ by
    by_cases hci : c i = 0
    · exact ⟨0, by simp [hci]⟩
    · have h2 := hall i hci
      have hx_cases : x₀ i = 0 ∨ x₀ i = 1 ∨ x₀ i = -1 := by
        rcases isSignedBinaryVector_iff.mp hx₀ with hp | hn
        · rcases hp i with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        · rcases hn i with h0 | hm1
          · exact Or.inl h0
          · exact Or.inr (Or.inr hm1)
      by_cases hc2 : c i = 2
      · rcases hx_cases with h0 | h1 | hm1
        · exact ⟨0, by simp [hc2, h0]⟩
        · exact ⟨1, by norm_num [hc2, h1]⟩
        · exact ⟨-1, by norm_num [hc2, hm1]⟩
      · have hcm2 : c i = -2 := h2 hc2
        rcases hx_cases with h0 | h1 | hm1
        · exact ⟨0, by simp [hcm2, h0]⟩
        · exact ⟨-1, by norm_num [hcm2, h1]⟩
        · exact ⟨1, by norm_num [hcm2, hm1]⟩
  choose z hz using hterm
  have hsum_eq : c ⬝ᵥ x₀ = 2 * ((∑ i : Fin m, z i : ℤ) : ℝ) := by
    rw [dotProduct, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hz i
  rw [hdot] at hsum_eq
  set Z : ℤ := ∑ i : Fin m, z i
  rcases le_or_gt Z 0 with hle | hgt
  · have hleR : (Z : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle
    linarith
  · have hge1 : 1 ≤ Z := hgt
    have hgeR : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hge1
    linarith

private def dropCoordLinear (n : ℕ) (i₀ : Fin (n + 1)) :
    (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x j := x (i₀.succAbove j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
private lemma dropCoordLinear_apply (n : ℕ) (i₀ : Fin (n + 1)) (x : Fin (n + 1) → ℝ) (j : Fin n) :
    dropCoordLinear n i₀ x j = x (i₀.succAbove j) :=
  rfl

private lemma dotProduct_sub_eq_succAbove {n : ℕ} (c x y : Fin (n + 1) → ℝ) (i₀ : Fin (n + 1)) :
    c ⬝ᵥ x - c ⬝ᵥ y =
      c i₀ * (x i₀ - y i₀) +
        ∑ j : Fin n, c (i₀.succAbove j) * (x (i₀.succAbove j) - y (i₀.succAbove j)) := by
  simp only [dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
  exact Fin.sum_univ_succAbove (fun i ↦ c i * (x i - y i)) i₀

private lemma dotProduct_add_eq_succAbove {n : ℕ} (c x y : Fin (n + 1) → ℝ) (i₀ : Fin (n + 1)) :
    c ⬝ᵥ x + c ⬝ᵥ y =
      c i₀ * (x i₀ + y i₀) +
        ∑ j : Fin n, c (i₀.succAbove j) * (x (i₀.succAbove j) + y (i₀.succAbove j)) := by
  simp only [dotProduct, ← Finset.sum_add_distrib, ← mul_add]
  exact Fin.sum_univ_succAbove (fun i ↦ c i * (x i + y i)) i₀

private lemma card_le_two_pow_finrank_vectorSpan_fin :
    ∀ (n : ℕ) {X : Finset (Fin n → ℝ)},
      (∀ x ∈ X, IsSignedBinaryVector x) →
      IsAntipodalFree (X : Set (Fin n → ℝ)) →
      X.card ≤ 2 ^ Module.finrank ℝ (vectorSpan ℝ (X : Set (Fin n → ℝ)))
  | 0, X, hbin, hant => by
      have hcard := card_le_two_pow_of_signedBinary_antipodalFree hbin hant
      rw [Fintype.card_fin, pow_zero] at hcard
      exact hcard.trans Nat.one_le_two_pow
  | n + 1, X, hbin, hant => by
      classical
      rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
      · simp
      · set k := Module.finrank ℝ (vectorSpan ℝ (X : Set (Fin (n + 1) → ℝ)))
        have hk_le : k ≤ n + 1 := by
          have h := Submodule.finrank_le (vectorSpan ℝ (X : Set (Fin (n + 1) → ℝ)))
          rwa [Module.finrank_fin_fun] at h
        rcases eq_or_lt_of_le hk_le with hk_eq | hk_lt
        · have hcard := card_le_two_pow_of_signedBinary_antipodalFree hbin hant
          rw [Fintype.card_fin] at hcard
          exact hk_eq.symm ▸ hcard
        · obtain ⟨c, hc_ne, hc_orth⟩ := exists_nonzero_orth_vectorSpan hk_lt
          have hc_const : ∀ x ∈ X, c ⬝ᵥ x = c ⬝ᵥ x₀ := fun x hx ↦ by
            have hsub : x - x₀ ∈ vectorSpan ℝ (X : Set (Fin (n + 1) → ℝ)) :=
              vsub_mem_vectorSpan ℝ hx hx₀
            have h0 := hc_orth (x - x₀) hsub
            rw [dotProduct_sub] at h0
            exact sub_eq_zero.mp h0
          by_cases hδ : c ⬝ᵥ x₀ = 0
          · have hex_i : ∃ i₀ : Fin (n + 1), c i₀ ≠ 0 := by
              by_contra! hall
              exact hc_ne (funext hall)
            obtain ⟨i₀, hi₀⟩ := hex_i
            let π := dropCoordLinear n i₀
            let X' : Finset (Fin n → ℝ) := X.image π
            have hπ_inj : Set.InjOn π (X : Set (Fin (n + 1) → ℝ)) := by
              intro x hx y hy hxy
              have hdiff := dotProduct_sub_eq_succAbove c x y i₀
              rw [hc_const x hx, hc_const y hy, sub_self] at hdiff
              have hsum0 : ∑ j : Fin n,
                  c (i₀.succAbove j) * (x (i₀.succAbove j) - y (i₀.succAbove j)) = 0 := by
                refine Finset.sum_eq_zero fun j _ ↦ ?_
                have hj : x (i₀.succAbove j) = y (i₀.succAbove j) := congrFun hxy j
                simp [hj]
              rw [hsum0, add_zero] at hdiff
              have hxi₀ : x i₀ = y i₀ :=
                sub_eq_zero.mp ((mul_eq_zero.mp hdiff.symm).resolve_left hi₀)
              ext i
              exact Fin.succAboveCases i₀ hxi₀ (fun j ↦ congrFun hxy j) i
            have hbin' : ∀ u ∈ X', IsSignedBinaryVector u := by
              intro u hu
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
              exact (hbin x hx).comp i₀.succAbove
            have hant' : IsAntipodalFree (X' : Set (Fin n → ℝ)) := by
              rw [isAntipodalFree_iff]
              intro u hu hnu
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
              obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hnu)
              have hsum := dotProduct_add_eq_succAbove c x y i₀
              rw [hc_const x hx, hc_const y hy, hδ, add_zero] at hsum
              have hsum0 : ∑ j : Fin n,
                  c (i₀.succAbove j) * (x (i₀.succAbove j) + y (i₀.succAbove j)) = 0 := by
                refine Finset.sum_eq_zero fun j _ ↦ ?_
                have hj : y (i₀.succAbove j) = -x (i₀.succAbove j) := congrFun hy_eq j
                simp [hj]
              rw [hsum0, add_zero] at hsum
              have hxyi₀ : y i₀ = -x i₀ :=
                eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hsum.symm).resolve_left hi₀)
              have hy_neg_x : y = -x := by
                ext i
                exact Fin.succAboveCases i₀ hxyi₀ (fun j ↦ congrFun hy_eq j) i
              have hx0_eq : x = 0 := (isAntipodalFree_iff.mp hant) x hx (hy_neg_x ▸ hy)
              simp [hx0_eq]
            have hih := card_le_two_pow_finrank_vectorSpan_fin n hbin' hant'
            have hcard_eq : X'.card = X.card := Finset.card_image_of_injOn hπ_inj
            have hdim_le : Module.finrank ℝ (vectorSpan ℝ (X' : Set (Fin n → ℝ))) ≤ k := by
              rw [Finset.coe_image]
              exact finrank_vectorSpan_image_linearMap_le π (X : Set (Fin (n + 1) → ℝ))
            exact (hcard_eq.symm.trans_le hih).trans (Nat.pow_le_pow_right (by omega) hdim_le)
          · let c' : Fin (n + 1) → ℝ := (c ⬝ᵥ x₀)⁻¹ • c
            have hc'_const : ∀ x ∈ X, c' ⬝ᵥ x = 1 := fun x hx ↦ by
              rw [smul_dotProduct, smul_eq_mul, hc_const x hx, inv_mul_cancel₀ hδ]
            obtain ⟨i₀, hi₀_ne0, hi₀_ne2, hi₀_nem2⟩ :=
              exists_coord_ne_zero_and_abs_ne_two (hbin x₀ hx₀) (hc'_const x₀ hx₀)
            let π := dropCoordLinear n i₀
            let X' : Finset (Fin n → ℝ) := X.image π
            have hπ_inj : Set.InjOn π (X : Set (Fin (n + 1) → ℝ)) := by
              intro x hx y hy hxy
              have hdiff := dotProduct_sub_eq_succAbove c' x y i₀
              rw [hc'_const x hx, hc'_const y hy, sub_self] at hdiff
              have hsum0 : ∑ j : Fin n,
                  c' (i₀.succAbove j) * (x (i₀.succAbove j) - y (i₀.succAbove j)) = 0 := by
                refine Finset.sum_eq_zero fun j _ ↦ ?_
                have hj : x (i₀.succAbove j) = y (i₀.succAbove j) := congrFun hxy j
                simp [hj]
              rw [hsum0, add_zero] at hdiff
              have hxi₀ : x i₀ = y i₀ :=
                sub_eq_zero.mp ((mul_eq_zero.mp hdiff.symm).resolve_left hi₀_ne0)
              ext i
              exact Fin.succAboveCases i₀ hxi₀ (fun j ↦ congrFun hxy j) i
            have hbin' : ∀ u ∈ X', IsSignedBinaryVector u := by
              intro u hu
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
              exact (hbin x hx).comp i₀.succAbove
            have hant' : IsAntipodalFree (X' : Set (Fin n → ℝ)) := by
              rw [isAntipodalFree_iff]
              intro u hu hnu
              by_contra hu_ne
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
              obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hnu)
              have hex_j : ∃ j : Fin n, x (i₀.succAbove j) ≠ 0 := by
                by_contra! hj0
                exact hu_ne (funext fun j ↦ hj0 j)
              obtain ⟨j, hj_ne⟩ := hex_j
              have hyj : y (i₀.succAbove j) = -x (i₀.succAbove j) := congrFun hy_eq j
              have hxy_sum_i₀ : x i₀ + y i₀ = 0 ∨ x i₀ + y i₀ = 1 ∨ x i₀ + y i₀ = -1 := by
                rcases isSignedBinaryVector_iff.mp (hbin x hx) with hxp | hxn <;>
                  rcases isSignedBinaryVector_iff.mp (hbin y hy) with hyp | hyn
                · exfalso
                  rcases hxp (i₀.succAbove j) with h0 | h1 <;>
                    rcases hyp (i₀.succAbove j) with h0' | h1'
                  · exact hj_ne h0
                  · linarith
                  · linarith
                  · linarith
                · rcases hxp i₀ with hx0 | hx1 <;> rcases hyn i₀ with hy0 | hym1
                  · left; linarith
                  · right; right; linarith
                  · right; left; linarith
                  · left; linarith
                · rcases hxn i₀ with hx0 | hxm1 <;> rcases hyp i₀ with hy0 | hy1
                  · left; linarith
                  · right; left; linarith
                  · right; right; linarith
                  · left; linarith
                · exfalso
                  rcases hxn (i₀.succAbove j) with h0 | hm1 <;>
                    rcases hyn (i₀.succAbove j) with h0' | hm1'
                  · exact hj_ne h0
                  · linarith
                  · linarith
                  · linarith
              have hsum := dotProduct_add_eq_succAbove c' x y i₀
              rw [hc'_const x hx, hc'_const y hy] at hsum
              have hsum0 : ∑ l : Fin n,
                  c' (i₀.succAbove l) * (x (i₀.succAbove l) + y (i₀.succAbove l)) = 0 := by
                refine Finset.sum_eq_zero fun l _ ↦ ?_
                have hl : y (i₀.succAbove l) = -x (i₀.succAbove l) := congrFun hy_eq l
                simp [hl]
              rw [hsum0, add_zero] at hsum
              rcases hxy_sum_i₀ with h0 | h1 | hm1
              · rw [h0, mul_zero] at hsum; norm_num at hsum
              · rw [h1, mul_one] at hsum; exact hi₀_ne2 (by linarith)
              · rw [hm1] at hsum; exact hi₀_nem2 (by linarith)
            have hih := card_le_two_pow_finrank_vectorSpan_fin n hbin' hant'
            have hcard_eq : X'.card = X.card := Finset.card_image_of_injOn hπ_inj
            have hdim_le : Module.finrank ℝ (vectorSpan ℝ (X' : Set (Fin n → ℝ))) ≤ k := by
              rw [Finset.coe_image]
              exact finrank_vectorSpan_image_linearMap_le π (X : Set (Fin (n + 1) → ℝ))
            exact (hcard_eq.symm.trans_le hih).trans (Nat.pow_le_pow_right (by omega) hdim_le)

/-- **Kupavskii–Weltge Signed Hypercube Bound** (A. Kupavskii and S. Weltge, *Binary scalar
products*, J. Combin. Theory Ser. B **156** (2022), Lemma 1): any finite antipodal-free subset
`X ⊆ {0, 1}^ι ∪ {0, -1}^ι` has cardinality at most `2 ^ dim(affspan X)`. -/
theorem card_le_two_pow_finrank_vectorSpan_of_signedBinary {ι : Type*} [Finite ι]
    {X : Finset (ι → ℝ)} (hbin : ∀ x ∈ X, IsSignedBinaryVector x)
    (hant : IsAntipodalFree (X : Set (ι → ℝ))) :
    X.card ≤ 2 ^ Module.finrank ℝ (vectorSpan ℝ (X : Set (ι → ℝ))) := by
  classical
  let _ := Fintype.ofFinite ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let L : (ι → ℝ) →ₗ[ℝ] (Fin (Fintype.card ι) → ℝ) :=
    { toFun := fun x i ↦ x (e i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hL_inj : Function.Injective L := fun x y hxy ↦ funext fun i ↦ by
    have h := congrFun hxy (e.symm i)
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk] at h
    rwa [e.apply_symm_apply] at h
  let X' : Finset (Fin (Fintype.card ι) → ℝ) := X.image L
  have hbin' : ∀ u ∈ X', IsSignedBinaryVector u := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    exact (hbin x hx).comp e
  have hant' : IsAntipodalFree (X' : Set (Fin (Fintype.card ι) → ℝ)) := by
    rw [isAntipodalFree_iff]
    intro u hu hnu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hnu)
    have hy_neg : y = -x := hL_inj (by rwa [← map_neg] at hy_eq)
    have hx0 : x = 0 := (isAntipodalFree_iff.mp hant) x hx (hy_neg ▸ hy)
    simp [hx0]
  have hfin := card_le_two_pow_finrank_vectorSpan_fin (Fintype.card ι) hbin' hant'
  rw [Finset.card_image_of_injective _ hL_inj] at hfin
  have hdim : Module.finrank ℝ (vectorSpan ℝ (X' : Set (Fin (Fintype.card ι) → ℝ))) ≤
      Module.finrank ℝ (vectorSpan ℝ (X : Set (ι → ℝ))) := by
    rw [Finset.coe_image]
    exact finrank_vectorSpan_image_linearMap_le L (X : Set (ι → ℝ))
  exact hfin.trans (Nat.pow_le_pow_right (by omega) hdim)

/-- **Inner-Product Signed Hypercube Fiber Bound**: if a finite family `S : Finset E` in a
finite-dimensional real inner product space `E` evaluates on every `z ∈ Z` with inner products
all in `{0, 1}` or all in `{0, -1}`, separates points of `Z`, and produces an antipodal-free set of
sign vectors, then `Z.card ≤ 2 ^ Module.finrank ℝ (vectorSpan ℝ (Z : Set E))`. -/
theorem card_le_two_pow_finrank_vectorSpan_of_signedInner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (S : Finset E) {Z : Finset E}
    (hbin : ∀ z ∈ Z, (∀ s ∈ S, ⟪s, z⟫ = 0 ∨ ⟪s, z⟫ = 1) ∨ (∀ s ∈ S, ⟪s, z⟫ = 0 ∨ ⟪s, z⟫ = -1))
    (hinj : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, (∀ s ∈ S, ⟪s, z₁⟫ = ⟪s, z₂⟫) → z₁ = z₂)
    (hant : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, (∀ s ∈ S, ⟪s, z₁⟫ = -⟪s, z₂⟫) → ∀ s ∈ S, ⟪s, z₁⟫ = 0) :
    Z.card ≤ 2 ^ Module.finrank ℝ (vectorSpan ℝ (Z : Set E)) := by
  classical
  let enc : E →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun z s ↦ ⟪(s : E), z⟫
      map_add' := fun _ _ ↦ funext fun _ ↦ inner_add_right _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ real_inner_smul_right _ _ _ }
  let X : Finset (S → ℝ) := Z.image enc
  have henc_inj : Set.InjOn enc (Z : Set E) := fun z₁ hz₁ z₂ hz₂ heq ↦
    hinj z₁ hz₁ z₂ hz₂ fun s hs ↦ congrFun heq ⟨s, hs⟩
  have hX_bin : ∀ u ∈ X, IsSignedBinaryVector u := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
    rw [isSignedBinaryVector_iff]
    rcases hbin z hz with hpos | hneg
    · exact Or.inl fun s ↦ hpos s.1 s.2
    · exact Or.inr fun s ↦ hneg s.1 s.2
  have hX_ant : IsAntipodalFree (X : Set (S → ℝ)) := by
    rw [isAntipodalFree_iff]
    intro u hu hnu
    obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨z₂, hz₂, heq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hnu)
    have h0 := hant z₁ hz₁ z₂ hz₂ fun s hs ↦ by
      have hs_eq := congrFun heq ⟨s, hs⟩
      dsimp only [enc, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply] at hs_eq
      linarith
    ext s
    exact h0 s.1 s.2
  have hle : X.card ≤ 2 ^ Module.finrank ℝ (vectorSpan ℝ (X : Set (S → ℝ))) :=
    card_le_two_pow_finrank_vectorSpan_of_signedBinary hX_bin hX_ant
  rw [Finset.card_image_of_injOn henc_inj] at hle
  have hdim : Module.finrank ℝ (vectorSpan ℝ (X : Set (S → ℝ))) ≤
      Module.finrank ℝ (vectorSpan ℝ (Z : Set E)) := by
    rw [Finset.coe_image]
    exact finrank_vectorSpan_image_linearMap_le enc (Z : Set E)
  exact hle.trans (Nat.pow_le_pow_right (by omega) hdim)

end Bounds

end Convex
