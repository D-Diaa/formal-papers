module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Indexed
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

import Mathlib.Topology.Algebra.Monoid
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex

/-!
# Explicit Affine Single-Double-Point Model of `[3]^{*(n+1)}`

This module constructs a recursive simplex-wise affine map from the geometric realization of the
`(n + 1)`-fold join `TauCeti.indexedJoin (fun _ : Fin (n + 1) ↦ Fin 3)` of a `3`-point discrete
space into `EuclideanSpace ℝ (Fin (2 * n))` (`n ≥ 1`), having a unique transverse double point
located in the open interiors of a prescribed pair of disjoint `n`-simplices.

As an immediate corollary, every proper subcomplex of `[3]^{*(n+1)}` admits a simplex-wise affine
topological embedding into `ℝ^{2n}` (Grünbaum's critical embeddability property).

## Main declarations

- `AlgebraicTopology.joinSingleDoublePointCenter`,
  `AlgebraicTopology.joinSingleDoublePointVertex`,
  `AlgebraicTopology.joinSingleDoublePointMap`,
  `AlgebraicTopology.joinSingleDoublePointMap_def`,
  `AlgebraicTopology.continuous_joinSingleDoublePointMap`,
  `AlgebraicTopology.joinModelFace0`, `AlgebraicTopology.joinModelFace1`:
  recursive vertex placement, double-point image, continuous simplex-wise affine map on
  `[3]^{*(n+1)}`, and its two intersecting `n`-faces.
- `AlgebraicTopology.exists_unique_doublePoint_joinSingleDoublePointMap`,
  `AlgebraicTopology.exists_affine_singleDoublePoint_joinComplex`,
  `AlgebraicTopology.exists_affine_isEmbedding_of_lt_joinComplex`,
  `AlgebraicTopology.exists_isEmbedding_of_lt_joinComplex`:
  uniqueness, affine independence on every simplex, and transversality of the double-point pair,
  relabeling to any pair of disjoint `n`-simplices, and affine embeddability of every proper
  subcomplex into `ℝ^{2n}`.
-/

public section

noncomputable section

open AbstractSimplicialComplex Finset Module Set Topology

namespace AlgebraicTopology

/-! ### 1. General private helpers and Euclidean pair appending -/

section JoinHelpers

private lemma continuous_affineExtension {ι : Type*} [Fintype ι]
    {K : AbstractSimplicialComplex ι} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] (p : ι → E) :
    Continuous (fun x : K.Realization ↦ ∑ i : ι, x.1 i • p i) :=
  continuous_finsetSum Finset.univ fun i _ ↦
    ((continuous_apply i).comp K.continuous_realization_coe).smul continuous_const

private lemma affineExtension_comp_simplicialMap {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (e : ι ≃ κ)
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : ∀ i, f i = e i) (p : κ → E) (x : K.Realization) :
    (∑ j : κ, (f.realizationMap x).1 j • p j) = ∑ i : ι, x.1 i • p (e i) := by
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
  have hf_eq : (f : ι → κ) = e := funext hf
  rw [hf_eq]
  refine Fintype.sum_equiv e.symm _ _ fun j ↦ ?_
  rw [← Finsupp.equivMapDomain_eq_mapDomain (f := e), Finsupp.equivMapDomain_apply]
  simp

private lemma affineIndependent_of_disjoint_doublePoints {ι : Type*} [Fintype ι]
    {K : AbstractSimplicialComplex ι} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ι → E)
    (hdisj : ∀ x y : K.Realization, x ≠ y →
      (∑ i : ι, x.1 i • p i) = (∑ i : ι, y.1 i • p i) →
      Disjoint x.1.support y.1.support) :
    ∀ τ ∈ K, AffineIndependent ℝ (fun a : τ ↦ p a.1) := by
  classical
  intro τ hτ
  rw [affineIndependent_iff]
  intro s w hsum hwsum
  by_contra hne
  push Not at hne
  obtain ⟨a₀, ha₀s, hwa₀⟩ := hne
  let w' : ι → ℝ := fun i ↦ if h : i ∈ τ then (if ⟨i, h⟩ ∈ s then w ⟨i, h⟩ else 0) else 0
  have hw'_zero : ∀ i, i ∉ τ → w' i = 0 := fun i hi ↦ by simp [w', hi]
  have hw'_a₀ : w' a₀.1 ≠ 0 := by simp [w', a₀.2, ha₀s, hwa₀]
  have hsum' : ∑ i ∈ τ, w' i = 0 := by
    rw [← Finset.sum_coe_sort τ]
    have h1 : ∑ a : τ, w' a.1 = ∑ a : τ, if a ∈ s then w a else 0 :=
      Finset.sum_congr rfl fun a _ ↦ by simp [w', a.2]
    rw [h1, Finset.sum_ite_mem, Finset.univ_inter]; exact hsum
  have hwsum' : ∑ i ∈ τ, w' i • p i = 0 := by
    rw [← Finset.sum_coe_sort τ]
    have h1 : ∑ a : τ, w' a.1 • p a.1 = ∑ a : τ, (if a ∈ s then w a else 0) • p a.1 :=
      Finset.sum_congr rfl fun a _ ↦ by simp [w', a.2]
    rw [h1]; simp_rw [ite_smul, zero_smul]; rw [Finset.sum_ite_mem, Finset.univ_inter]; exact hwsum
  have hτ_ne : τ.Nonempty := (K.isRelLowerSet_faces hτ).1
  have hcard_pos : (0 : ℝ) < (τ.card : ℝ) := Nat.cast_pos.mpr hτ_ne.card_pos
  let absw : ι → ℝ := fun i ↦ |w' i|
  let M : ℝ := (τ.image absw).max' (hτ_ne.image absw)
  have hM_ge : ∀ i ∈ τ, |w' i| ≤ M := fun i hi ↦
    Finset.le_max' (τ.image absw) (absw i) (Finset.mem_image_of_mem absw hi)
  have hM_pos : 0 < M := lt_of_lt_of_le (abs_pos.mpr hw'_a₀) (hM_ge a₀.1 a₀.2)
  let ε : ℝ := (2 * (τ.card : ℝ) * M)⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr (by positivity)
  have hbound : ∀ i ∈ τ, ε * |w' i| ≤ (2 * (τ.card : ℝ))⁻¹ := fun i hi ↦
    (mul_le_mul_of_nonneg_left (hM_ge i hi) hε_pos.le).trans_eq (by
      dsimp [ε]; field_simp [hM_pos.ne', hcard_pos.ne'])
  have hhalf : (2 * (τ.card : ℝ))⁻¹ < (τ.card : ℝ)⁻¹ := by
    rw [inv_lt_inv₀ (by positivity) hcard_pos]; linarith
  have hmk : ∀ sgn : ℝ, |sgn| ≤ 1 →
      ∃ z : K.Realization, z.1.support = τ ∧
        ∀ i : ι, z.1 i = if i ∈ τ then (τ.card : ℝ)⁻¹ + sgn * (ε * w' i) else 0 := by
    intro sgn hsgn
    let f : ι →₀ ℝ := Finsupp.onFinset τ
      (fun i ↦ if i ∈ τ then (τ.card : ℝ)⁻¹ + sgn * (ε * w' i) else 0)
      (fun i hi ↦ by by_contra h; simp [h] at hi)
    have hf_pos : ∀ i ∈ τ, 0 < f i := fun i hi ↦ by
      have hb : |sgn * (ε * w' i)| ≤ (2 * (τ.card : ℝ))⁻¹ := by
        rw [abs_mul, abs_mul, abs_of_pos hε_pos]
        exact (mul_le_of_le_one_left (by positivity) hsgn).trans (hbound i hi)
      have hlo := (abs_le.mp hb).1
      simp only [f, Finsupp.onFinset_apply, hi, ↓reduceIte]; linarith
    have hf_supp : f.support = τ := by
      ext i; rw [Finsupp.mem_support_iff]
      by_cases hi : i ∈ τ
      · simp only [hi, iff_true]; exact (hf_pos i hi).ne'
      · simp only [f, Finsupp.onFinset_apply, hi, ↓reduceIte, ne_eq, not_true_eq_false]
    have hf_sum : f.sum (fun _ r ↦ r) = 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
        ← Finset.sum_subset (Finset.subset_univ τ)
          (fun i _ hi ↦ by simp only [f, Finsupp.onFinset_apply, hi, ↓reduceIte])]
      calc ∑ i ∈ τ, f i
          = ∑ i ∈ τ, ((τ.card : ℝ)⁻¹ + sgn * (ε * w' i)) :=
            Finset.sum_congr rfl fun i hi ↦ by simp only [f, Finsupp.onFinset_apply, hi, ↓reduceIte]
        _ = (τ.card : ℝ) * (τ.card : ℝ)⁻¹ + (sgn * ε) * ∑ i ∈ τ, w' i := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 1 := by rw [hsum', mul_zero, add_zero, mul_inv_cancel₀ hcard_pos.ne']
    refine ⟨⟨f, ?_⟩, hf_supp, fun i ↦ rfl⟩
    rw [mem_realization_iff]; refine ⟨τ, hτ, ?_⟩
    convert (mem_standardSimplex_iff (σ := τ) (x := f)).mpr ?_
    · ext u; simp
    · refine ⟨fun i ↦ ?_, hf_sum, hf_supp.le⟩
      by_cases hi : i ∈ τ
      · exact (hf_pos i hi).le
      · simp only [f, Finsupp.onFinset_apply, hi, ↓reduceIte, le_refl]
  obtain ⟨x, hx_supp, hx_val⟩ := hmk 1 (by norm_num)
  obtain ⟨y, hy_supp, hy_val⟩ := hmk (-1) (by norm_num)
  have hxy_ne : x ≠ y := by
    intro hxy
    have hval := congrArg (fun z : K.Realization ↦ z.1 a₀.1) hxy
    rw [hx_val, hy_val] at hval
    simp only [a₀.2, ↓reduceIte] at hval
    rcases mul_eq_zero.mp (by linarith : ε * w' a₀.1 = 0) with h1 | h2
    · exact hε_pos.ne' h1
    · exact hw'_a₀ h2
  have hxy_eq : (∑ i : ι, x.1 i • p i) = ∑ i : ι, y.1 i • p i := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    have hsub : ∀ i : ι, x.1 i • p i - y.1 i • p i = (2 * ε) • (w' i • p i) := fun i ↦ by
      rw [hx_val, hy_val]
      by_cases hi : i ∈ τ
      · simp only [hi, ↓reduceIte, ← sub_smul, smul_smul]; congr 1; ring
      · simp [hi, hw'_zero i hi]
    simp_rw [hsub, ← Finset.smul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ τ) (fun i _ hi ↦ by simp [hw'_zero i hi]),
      hwsum', smul_zero]
  have hd := hdisj x y hxy_ne hxy_eq
  rw [hx_supp, hy_supp] at hd
  exact hτ_ne.ne_empty (disjoint_self.mp hd)

private lemma isEmbedding_of_avoid_unique_doublePoint {ι : Type*} [Finite ι]
    {K N : AbstractSimplicialComplex ι} (hN : N ≤ K)
    {E : Type*} [TopologicalSpace E] [T2Space E]
    (φ : K.Realization → E) (hφ : Continuous φ)
    {x₀ y₀ : K.Realization} (hx₀ : x₀.1.support ∉ N)
    (huniq : ∀ x y : K.Realization, x ≠ y → φ x = φ y →
      (x = x₀ ∧ y = y₀) ∨ (x = y₀ ∧ y = x₀)) :
    Topology.IsEmbedding (φ ∘ AbstractSimplicialComplex.realizationMap hN) := by
  have hcont : Continuous (φ ∘ AbstractSimplicialComplex.realizationMap hN) :=
    hφ.comp (AbstractSimplicialComplex.continuous_realizationMap hN)
  have hinj : Function.Injective (φ ∘ AbstractSimplicialComplex.realizationMap hN) := by
    intro a b hab
    by_contra hne
    have hne' : AbstractSimplicialComplex.realizationMap hN a ≠
        AbstractSimplicialComplex.realizationMap hN b :=
      fun h ↦ hne (AbstractSimplicialComplex.realizationMap_injective hN h)
    rcases huniq _ _ hne' hab with ⟨ha, _⟩ | ⟨_, hb⟩
    · exact hx₀ ((by rw [← ha, AbstractSimplicialComplex.realizationMap_val] :
        x₀.1.support = a.1.support) ▸ N.support_mem a)
    · exact hx₀ ((by rw [← hb, AbstractSimplicialComplex.realizationMap_val] :
        x₀.1.support = b.1.support) ▸ N.support_mem b)
  exact (hcont.isClosedEmbedding hinj).isEmbedding

/-- Append `(u, w)` to a vector in `ℝ^{2n}` to form a vector in `ℝ^{2(n+1)}`. -/
private def appendPair {n : ℕ} (v : EuclideanSpace ℝ (Fin (2 * n))) (u w : ℝ) :
    EuclideanSpace ℝ (Fin (2 * (n + 1))) :=
  WithLp.toLp 2 fun i : Fin (2 * (n + 1)) ↦
    if h1 : i.1 < 2 * n then v.ofLp ⟨i.1, h1⟩ else if i.1 = 2 * n then u else w

private lemma appendPair_of_lt {n : ℕ} (v : EuclideanSpace ℝ (Fin (2 * n))) (u w : ℝ)
    (i : Fin (2 * (n + 1))) (hi : i.1 < 2 * n) :
    (appendPair v u w).ofLp i = v.ofLp ⟨i.1, hi⟩ := by simp [appendPair, hi]

private lemma appendPair_first {n : ℕ} (v : EuclideanSpace ℝ (Fin (2 * n))) (u w : ℝ) :
    (appendPair v u w).ofLp ⟨2 * n, by omega⟩ = u := by simp [appendPair]

private lemma appendPair_second {n : ℕ} (v : EuclideanSpace ℝ (Fin (2 * n))) (u w : ℝ) :
    (appendPair v u w).ofLp ⟨2 * n + 1, by omega⟩ = w := by
  have h1 : ¬ (2 * n + 1 < 2 * n) := by omega
  simp [appendPair, h1]

private lemma appendPair_zero {n : ℕ} :
    appendPair (0 : EuclideanSpace ℝ (Fin (2 * n))) 0 0 = 0 := by
  ext i; by_cases h1 : i.1 < 2 * n <;> simp [appendPair]

private lemma appendPair_add {n : ℕ} (v₁ v₂ : EuclideanSpace ℝ (Fin (2 * n))) (u₁ u₂ w₁ w₂ : ℝ) :
    appendPair v₁ u₁ w₁ + appendPair v₂ u₂ w₂ = appendPair (v₁ + v₂) (u₁ + u₂) (w₁ + w₂) := by
  ext i; by_cases h1 : i.1 < 2 * n
  · simp [appendPair, h1]
  · by_cases h2 : i.1 = 2 * n <;> simp [appendPair, h1, h2]

private lemma appendPair_sub {n : ℕ} (v₁ v₂ : EuclideanSpace ℝ (Fin (2 * n))) (u₁ u₂ w₁ w₂ : ℝ) :
    appendPair v₁ u₁ w₁ - appendPair v₂ u₂ w₂ = appendPair (v₁ - v₂) (u₁ - u₂) (w₁ - w₂) := by
  ext i; by_cases h1 : i.1 < 2 * n
  · simp [appendPair, h1]
  · by_cases h2 : i.1 = 2 * n <;> simp [appendPair, h1, h2]

private lemma appendPair_smul {n : ℕ} (r : ℝ) (v : EuclideanSpace ℝ (Fin (2 * n))) (u w : ℝ) :
    r • appendPair v u w = appendPair (r • v) (r * u) (r * w) := by
  ext i; by_cases h1 : i.1 < 2 * n
  · simp [appendPair, h1]
  · by_cases h2 : i.1 = 2 * n <;> simp [appendPair, h1, h2]

private lemma appendPair_sum {α : Type*} {n : ℕ} (s : Finset α)
    (v : α → EuclideanSpace ℝ (Fin (2 * n))) (u w : α → ℝ) :
    (∑ a ∈ s, appendPair (v a) (u a) (w a)) =
      appendPair (∑ a ∈ s, v a) (∑ a ∈ s, u a) (∑ a ∈ s, w a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [appendPair_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
      ih, appendPair_add]

private lemma appendPair_inj {n : ℕ} {v₁ v₂ : EuclideanSpace ℝ (Fin (2 * n))}
    {u₁ u₂ w₁ w₂ : ℝ} :
    appendPair v₁ u₁ w₁ = appendPair v₂ u₂ w₂ ↔ v₁ = v₂ ∧ u₁ = u₂ ∧ w₁ = w₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ ↦ by rw [h1, h2, h3]⟩
  · ext i
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin (2 * (n + 1))) ↦ z.ofLp ⟨i.1, by omega⟩) h
    simpa [appendPair_of_lt _ _ _ ⟨i.1, by omega⟩ i.2] using hi
  · simpa [appendPair_first] using
      congrArg (fun z : EuclideanSpace ℝ (Fin (2 * (n + 1))) ↦ z.ofLp ⟨2 * n, by omega⟩) h
  · simpa [appendPair_second] using
      congrArg (fun z : EuclideanSpace ℝ (Fin (2 * (n + 1))) ↦ z.ofLp ⟨2 * n + 1, by omega⟩) h

private lemma appendPair_surj {n : ℕ} (z : EuclideanSpace ℝ (Fin (2 * (n + 1)))) :
    ∃ (v : EuclideanSpace ℝ (Fin (2 * n))) (u w : ℝ), z = appendPair v u w := by
  refine ⟨WithLp.toLp 2 fun i : Fin (2 * n) ↦ z.ofLp ⟨i.1, by omega⟩,
    z.ofLp ⟨2 * n, by omega⟩, z.ofLp ⟨2 * n + 1, by omega⟩, ?_⟩
  ext i; by_cases h1 : i.1 < 2 * n
  · simp [appendPair, h1]
  · by_cases h2 : i.1 = 2 * n
    · rw [show i = ⟨2 * n, by omega⟩ from Fin.ext h2, appendPair_first]
    · rw [show i = ⟨2 * n + 1, by omega⟩ from Fin.ext (by change i.1 = 2 * n + 1; omega),
        appendPair_second]

end JoinHelpers

/-! ### 2. Recursive single-double-point affine model of `[3]^{*(n+1)}` -/

section JoinComplexModel

/-- The unique double-point image `p_n* ∈ ℝ^{2n}` of the recursive affine single-double-point
model of `[3]^{*(n+1)}` (`n ≥ 1`). -/
def joinSingleDoublePointCenter : (n : ℕ) → EuclideanSpace ℝ (Fin (2 * n))
  | 0 => 0
  | 1 => 0
  | m + 2 => appendPair (joinSingleDoublePointCenter (m + 1)) ((2 : ℝ)⁻¹ ^ (m + 2)) (1 / 2)

/-- Base value of `joinSingleDoublePointCenter` at `n = 1`. -/
@[simp]
theorem joinSingleDoublePointCenter_one :
    joinSingleDoublePointCenter 1 = 0 := by
  rfl

/-- First `2 * (m + 1)` coordinates of `joinSingleDoublePointCenter (m + 2)`. -/
@[simp]
theorem joinSingleDoublePointCenter_succ_succ_of_lt (m : ℕ) (i : Fin (2 * (m + 2)))
    (hi : i.1 < 2 * (m + 1)) :
    (joinSingleDoublePointCenter (m + 2)).ofLp i =
      (joinSingleDoublePointCenter (m + 1)).ofLp ⟨i.1, hi⟩ := by
  exact appendPair_of_lt _ _ _ i hi

/-- Penultimate coordinate of `joinSingleDoublePointCenter (m + 2)`. -/
@[simp]
theorem joinSingleDoublePointCenter_succ_succ_penultimate (m : ℕ) :
    (joinSingleDoublePointCenter (m + 2)).ofLp ⟨2 * (m + 1), by omega⟩ = (2 : ℝ)⁻¹ ^ (m + 2) := by
  exact appendPair_first _ _ _

/-- Last coordinate of `joinSingleDoublePointCenter (m + 2)`. -/
@[simp]
theorem joinSingleDoublePointCenter_succ_succ_last (m : ℕ) :
    (joinSingleDoublePointCenter (m + 2)).ofLp ⟨2 * (m + 1) + 1, by omega⟩ = 1 / 2 := by
  exact appendPair_second _ _ _

/-- Recursive vertex placement `(Σ _ : Fin (n + 1), Fin 3) → ℝ^{2n}` whose affine extension to
`TauCeti.indexedJoin (fun _ : Fin (n + 1) ↦ Fin 3)` has a unique transverse double point (for
`n ≥ 1`). -/
def joinSingleDoublePointVertex :
    (n : ℕ) → (Σ _ : Fin (n + 1), Fin 3) → EuclideanSpace ℝ (Fin (2 * n))
  | 0, _ => 0
  | 1, ⟨q, j⟩ =>
      if q = 0 then
        match j with
        | ⟨0, _⟩ => WithLp.toLp 2 ![-1, 0]
        | ⟨1, _⟩ => WithLp.toLp 2 ![0, -1]
        | ⟨2, _⟩ => WithLp.toLp 2 ![-1, 3]
      else
        match j with
        | ⟨0, _⟩ => WithLp.toLp 2 ![1, 0]
        | ⟨1, _⟩ => WithLp.toLp 2 ![0, 1]
        | ⟨2, _⟩ => WithLp.toLp 2 ![-3, 1]
  | m + 2, ⟨q, j⟩ =>
      Fin.lastCases
        (match j with
          | ⟨0, _⟩ => appendPair (joinSingleDoublePointCenter (m + 1)) 0 1
          | ⟨1, _⟩ => appendPair (joinSingleDoublePointCenter (m + 1)) ((2 : ℝ)⁻¹ ^ (m + 1)) 1
          | ⟨2, _⟩ => appendPair (joinSingleDoublePointCenter (m + 1)) 0 (-1))
        (fun q' ↦
          appendPair (joinSingleDoublePointVertex (m + 1) ⟨q', j⟩)
            (if q' = 0 ∧ j = 0 then 1 else 0) 0)
        q

/-- Evaluation of `joinSingleDoublePointVertex 1` at `⟨0, 0⟩`. -/
@[simp]
theorem joinSingleDoublePointVertex_one_00 :
    joinSingleDoublePointVertex 1 ⟨0, 0⟩ = WithLp.toLp 2 ![-1, 0] := by
  rfl

/-- Evaluation of `joinSingleDoublePointVertex 1` at `⟨0, 1⟩`. -/
@[simp]
theorem joinSingleDoublePointVertex_one_01 :
    joinSingleDoublePointVertex 1 ⟨0, 1⟩ = WithLp.toLp 2 ![0, -1] := by
  rfl

/-- Evaluation of `joinSingleDoublePointVertex 1` at `⟨0, 2⟩`. -/
@[simp]
theorem joinSingleDoublePointVertex_one_02 :
    joinSingleDoublePointVertex 1 ⟨0, 2⟩ = WithLp.toLp 2 ![-1, 3] := by
  rfl

/-- Evaluation of `joinSingleDoublePointVertex 1` at `⟨1, 0⟩`. -/
@[simp]
theorem joinSingleDoublePointVertex_one_10 :
    joinSingleDoublePointVertex 1 ⟨1, 0⟩ = WithLp.toLp 2 ![1, 0] := by
  rfl

/-- Evaluation of `joinSingleDoublePointVertex 1` at `⟨1, 1⟩`. -/
@[simp]
theorem joinSingleDoublePointVertex_one_11 :
    joinSingleDoublePointVertex 1 ⟨1, 1⟩ = WithLp.toLp 2 ![0, 1] := by
  rfl

/-- Evaluation of `joinSingleDoublePointVertex 1` at `⟨1, 2⟩`. -/
@[simp]
theorem joinSingleDoublePointVertex_one_12 :
    joinSingleDoublePointVertex 1 ⟨1, 2⟩ = WithLp.toLp 2 ![-3, 1] := by
  rfl

private lemma joinSingleDoublePointVertex_step_castSucc (m : ℕ) (q' : Fin (m + 2)) (j : Fin 3) :
    joinSingleDoublePointVertex (m + 2) ⟨q'.castSucc, j⟩ =
      appendPair (joinSingleDoublePointVertex (m + 1) ⟨q', j⟩)
        (if q' = 0 ∧ j = 0 then 1 else 0) 0 := by
  simp [joinSingleDoublePointVertex]

private lemma joinSingleDoublePointVertex_step_last0 (m : ℕ) :
    joinSingleDoublePointVertex (m + 2) ⟨Fin.last (m + 2), 0⟩ =
      appendPair (joinSingleDoublePointCenter (m + 1)) 0 1 := by
  simp [joinSingleDoublePointVertex]

private lemma joinSingleDoublePointVertex_step_last1 (m : ℕ) :
    joinSingleDoublePointVertex (m + 2) ⟨Fin.last (m + 2), 1⟩ =
      appendPair (joinSingleDoublePointCenter (m + 1)) ((2 : ℝ)⁻¹ ^ (m + 1)) 1 := by
  simp [joinSingleDoublePointVertex]

private lemma joinSingleDoublePointVertex_step_last2 (m : ℕ) :
    joinSingleDoublePointVertex (m + 2) ⟨Fin.last (m + 2), 2⟩ =
      appendPair (joinSingleDoublePointCenter (m + 1)) 0 (-1) := by
  simp [joinSingleDoublePointVertex]

/-- Simplex-wise affine extension of `joinSingleDoublePointVertex n` to the geometric realization
of `TauCeti.indexedJoin (fun _ : Fin (n + 1) ↦ Fin 3)`. -/
def joinSingleDoublePointMap (n : ℕ) :
    (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).Realization →
      EuclideanSpace ℝ (Fin (2 * n)) :=
  fun x ↦ ∑ v : (Σ _ : Fin (n + 1), Fin 3), x.1 v • joinSingleDoublePointVertex n v

/-- Definitional unfolding of `AlgebraicTopology.joinSingleDoublePointMap`. -/
theorem joinSingleDoublePointMap_def (n : ℕ)
    (x : (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).Realization) :
    joinSingleDoublePointMap n x =
      ∑ v : (Σ _ : Fin (n + 1), Fin 3), x.1 v • joinSingleDoublePointVertex n v := by
  rfl

/-- Continuity of `AlgebraicTopology.joinSingleDoublePointMap`. -/
theorem continuous_joinSingleDoublePointMap (n : ℕ) :
    Continuous (joinSingleDoublePointMap n) :=
  continuous_affineExtension (joinSingleDoublePointVertex n)

/-- Action of `AlgebraicTopology.joinSingleDoublePointMap` on vertices. -/
@[simp]
theorem joinSingleDoublePointMap_vertex (n : ℕ) (v : Σ _ : Fin (n + 1), Fin 3) :
    joinSingleDoublePointMap n
        ((TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).vertex v) =
      joinSingleDoublePointVertex n v := by
  classical
  simp [joinSingleDoublePointMap, AbstractSimplicialComplex.vertex_val, Finsupp.single_apply]

/-- The `0`-labeled intersecting `n`-face `{⟨q, 0⟩ | q : Fin (n + 1)}` of `[3]^{*(n+1)}`. -/
def joinModelFace0 (n : ℕ) : Finset (Σ _ : Fin (n + 1), Fin 3) :=
  Finset.univ.image fun q : Fin (n + 1) ↦ (⟨q, 0⟩ : Σ _ : Fin (n + 1), Fin 3)

/-- Definitional unfolding of `AlgebraicTopology.joinModelFace0`. -/
theorem joinModelFace0_def (n : ℕ) :
    joinModelFace0 n =
      Finset.univ.image fun q : Fin (n + 1) ↦ (⟨q, 0⟩ : Σ _ : Fin (n + 1), Fin 3) := by
  rfl

/-- Membership characterization of `AlgebraicTopology.joinModelFace0`. -/
@[simp]
theorem mem_joinModelFace0 {n : ℕ} {v : Σ _ : Fin (n + 1), Fin 3} :
    v ∈ joinModelFace0 n ↔ v.2 = 0 := by
  rcases v with ⟨q, j⟩
  simp only [joinModelFace0, Finset.mem_image, Finset.mem_univ, true_and, Sigma.mk.inj_iff,
    heq_eq_eq]
  exact ⟨by rintro ⟨q', rfl, rfl⟩; rfl, fun h ↦ ⟨q, rfl, h.symm⟩⟩

/-- Cardinality of `AlgebraicTopology.joinModelFace0`. -/
theorem card_joinModelFace0 (n : ℕ) : (joinModelFace0 n).card = n + 1 := by
  rw [joinModelFace0, Finset.card_image_of_injective _ (fun a b h ↦ by
    simpa using congrArg Sigma.fst h), Finset.card_univ, Fintype.card_fin]

/-- The `1`-labeled intersecting `n`-face `{⟨q, 1⟩ | q : Fin (n + 1)}` of `[3]^{*(n+1)}`. -/
def joinModelFace1 (n : ℕ) : Finset (Σ _ : Fin (n + 1), Fin 3) :=
  Finset.univ.image fun q : Fin (n + 1) ↦ (⟨q, 1⟩ : Σ _ : Fin (n + 1), Fin 3)

/-- Definitional unfolding of `AlgebraicTopology.joinModelFace1`. -/
theorem joinModelFace1_def (n : ℕ) :
    joinModelFace1 n =
      Finset.univ.image fun q : Fin (n + 1) ↦ (⟨q, 1⟩ : Σ _ : Fin (n + 1), Fin 3) := by
  rfl

/-- Membership characterization of `AlgebraicTopology.joinModelFace1`. -/
@[simp]
theorem mem_joinModelFace1 {n : ℕ} {v : Σ _ : Fin (n + 1), Fin 3} :
    v ∈ joinModelFace1 n ↔ v.2 = 1 := by
  rcases v with ⟨q, j⟩
  simp only [joinModelFace1, Finset.mem_image, Finset.mem_univ, true_and, Sigma.mk.inj_iff,
    heq_eq_eq]
  exact ⟨by rintro ⟨q', rfl, rfl⟩; rfl, fun h ↦ ⟨q, rfl, h.symm⟩⟩

/-- Cardinality of `AlgebraicTopology.joinModelFace1`. -/
theorem card_joinModelFace1 (n : ℕ) : (joinModelFace1 n).card = n + 1 := by
  rw [joinModelFace1, Finset.card_image_of_injective _ (fun a b h ↦ by
    simpa using congrArg Sigma.fst h), Finset.card_univ, Fintype.card_fin]

/-- Disjointness of `joinModelFace0 n` and `joinModelFace1 n`. -/
theorem disjoint_joinModelFace0_face1 (n : ℕ) : Disjoint (joinModelFace0 n) (joinModelFace1 n) := by
  rw [Finset.disjoint_left]; intro v h0 h1
  rw [mem_joinModelFace0] at h0; rw [mem_joinModelFace1] at h1
  exact absurd (h0.symm.trans h1) (by decide)

/-! ### 3. Base case `n = 1` (`K_{3,3}`) and inductive step `m + 1 → m + 2` -/

private lemma k33_edge_eq_of_eq (i j : Fin 3) {t s : ℝ}
    (heq : t • joinSingleDoublePointVertex 1 ⟨0, i⟩ +
        (1 - t) • joinSingleDoublePointVertex 1 ⟨1, j⟩ =
      s • joinSingleDoublePointVertex 1 ⟨0, i⟩ +
        (1 - s) • joinSingleDoublePointVertex 1 ⟨1, j⟩) :
    t = s := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) heq
  fin_cases i <;> fin_cases j <;> simp [joinSingleDoublePointVertex] at h0 h1 <;> linarith

private lemma k33_edge_eq_of_fst_eq (i j j' : Fin 3) (hjj : j ≠ j') {t s : ℝ}
    (heq : t • joinSingleDoublePointVertex 1 ⟨0, i⟩ +
        (1 - t) • joinSingleDoublePointVertex 1 ⟨1, j⟩ =
      s • joinSingleDoublePointVertex 1 ⟨0, i⟩ +
        (1 - s) • joinSingleDoublePointVertex 1 ⟨1, j'⟩) :
    t = 1 ∧ s = 1 := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) heq
  fin_cases i <;> fin_cases j <;> fin_cases j' <;>
    simp [joinSingleDoublePointVertex] at h0 h1 hjj <;> exact ⟨by linarith, by linarith⟩

private lemma k33_edge_eq_of_snd_eq (i i' j : Fin 3) (hii : i ≠ i') {t s : ℝ}
    (heq : t • joinSingleDoublePointVertex 1 ⟨0, i⟩ +
        (1 - t) • joinSingleDoublePointVertex 1 ⟨1, j⟩ =
      s • joinSingleDoublePointVertex 1 ⟨0, i'⟩ +
        (1 - s) • joinSingleDoublePointVertex 1 ⟨1, j⟩) :
    t = 0 ∧ s = 0 := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) heq
  fin_cases i <;> fin_cases i' <;> fin_cases j <;>
    simp [joinSingleDoublePointVertex] at h0 h1 hii <;> exact ⟨by linarith, by linarith⟩

private lemma k33_edge_eq_of_disj (i j i' j' : Fin 3) (hii : i ≠ i') (hjj : j ≠ j')
    {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (heq : t • joinSingleDoublePointVertex 1 ⟨0, i⟩ +
        (1 - t) • joinSingleDoublePointVertex 1 ⟨1, j⟩ =
      s • joinSingleDoublePointVertex 1 ⟨0, i'⟩ +
        (1 - s) • joinSingleDoublePointVertex 1 ⟨1, j'⟩) :
    (i = 0 ∧ j = 0 ∧ i' = 1 ∧ j' = 1 ∧ t = 1 / 2 ∧ s = 1 / 2) ∨
      (i = 1 ∧ j = 1 ∧ i' = 0 ∧ j' = 0 ∧ t = 1 / 2 ∧ s = 1 / 2) := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) heq
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
    simp [joinSingleDoublePointVertex] at h0 h1 hii hjj <;>
    first
    | exact Or.inl ⟨rfl, rfl, rfl, rfl, by linarith, by linarith⟩
    | exact Or.inr ⟨rfl, rfl, rfl, rfl, by linarith, by linarith⟩
    | linarith

private lemma k33_edge_eq_cases (i j i' j' : Fin 3) {t s : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (heq : t • joinSingleDoublePointVertex 1 ⟨0, i⟩ +
        (1 - t) • joinSingleDoublePointVertex 1 ⟨1, j⟩ =
      s • joinSingleDoublePointVertex 1 ⟨0, i'⟩ +
        (1 - s) • joinSingleDoublePointVertex 1 ⟨1, j'⟩) :
    (i = i' ∧ j = j' ∧ t = s) ∨ (i = i' ∧ t = 1 ∧ s = 1) ∨ (j = j' ∧ t = 0 ∧ s = 0) ∨
      (i = 0 ∧ j = 0 ∧ i' = 1 ∧ j' = 1 ∧ t = 1 / 2 ∧ s = 1 / 2) ∨
      (i = 1 ∧ j = 1 ∧ i' = 0 ∧ j' = 0 ∧ t = 1 / 2 ∧ s = 1 / 2) := by
  by_cases hii : i = i'
  · subst hii
    by_cases hjj : j = j'
    · subst hjj; exact Or.inl ⟨rfl, rfl, k33_edge_eq_of_eq i j heq⟩
    · have h := k33_edge_eq_of_fst_eq i j j' hjj heq
      exact Or.inr (Or.inl ⟨rfl, h.1, h.2⟩)
  · by_cases hjj : j = j'
    · subst hjj
      have h := k33_edge_eq_of_snd_eq i i' j hii heq
      exact Or.inr (Or.inr (Or.inl ⟨rfl, h.1, h.2⟩))
    · rcases k33_edge_eq_of_disj i j i' j' hii hjj ht0 ht1 hs0 hs1 heq with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

private lemma k33_point_decomp
    (x : (TauCeti.indexedJoin fun _ : Fin 2 ↦ Fin 3).Realization) :
    ∃ (i j : Fin 3) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
      (∀ i' : Fin 3, x.1 ⟨0, i'⟩ = if i' = i then t else 0) ∧
      (∀ j' : Fin 3, x.1 ⟨1, j'⟩ = if j' = j then 1 - t else 0) ∧
      joinSingleDoublePointMap 1 x =
        t • joinSingleDoublePointVertex 1 ⟨0, i⟩ +
          (1 - t) • joinSingleDoublePointVertex 1 ⟨1, j⟩ := by
  have hex : ∀ q : Fin 2, ∃ k : Fin 3, ∀ k' : Fin 3, k' ≠ k → x.1 ⟨q, k'⟩ = 0 := fun q ↦ by
    by_cases h : ∃ k : Fin 3, x.1 ⟨q, k⟩ ≠ 0
    · obtain ⟨k, hk⟩ := h
      refine ⟨k, fun k' hk' ↦ ?_⟩
      have hne : (⟨q, k⟩ : Σ _ : Fin 2, Fin 3) ≠ ⟨q, k'⟩ := fun heq ↦
        hk' (show k = k' by simpa using heq).symm
      rcases TauCeti.realization_apply_eq_zero_of_fst_eq
          (x := x) (v := (⟨q, k⟩ : Σ _ : Fin 2, Fin 3)) (w := ⟨q, k'⟩) rfl hne with h0 | h0
      · exact absurd h0 hk
      · exact h0
    · push Not at h
      exact ⟨0, fun k' _ ↦ h k'⟩
  obtain ⟨i, hi⟩ := hex 0
  obtain ⟨j, hj⟩ := hex 1
  let t : ℝ := x.1 ⟨0, i⟩
  have hsum : ∑ v : (Σ _ : Fin 2, Fin 3), x.1 v = 1 := by
    simpa [Finsupp.sum_fintype] using Realization.sum_eq_one _ x
  rw [Fintype.sum_sigma, Fin.sum_univ_two] at hsum
  have hs0 : ∑ i' : Fin 3, x.1 ⟨0, i'⟩ = t := by
    rw [Finset.sum_eq_single i (fun b _ hb ↦ hi b hb) (by simp)]
  have hs1 : ∑ j' : Fin 3, x.1 ⟨1, j'⟩ = x.1 ⟨1, j⟩ := by
    rw [Finset.sum_eq_single j (fun b _ hb ↦ hj b hb) (by simp)]
  rw [hs0, hs1] at hsum
  have h1t : x.1 ⟨1, j⟩ = 1 - t := by linarith
  have ht0 : 0 ≤ t := Realization.nonneg _ x ⟨0, i⟩
  have ht1 : t ≤ 1 := by linarith [Realization.nonneg _ x ⟨1, j⟩]
  refine ⟨i, j, t, ht0, ht1, ?_, ?_, ?_⟩
  · intro i'; by_cases h : i' = i
    · subst h; simp [t]
    · simp [h, hi i' h]
  · intro j'; by_cases h : j' = j
    · subst h; simp [h1t]
    · simp [h, hj j' h]
  · rw [joinSingleDoublePointMap_def, Fintype.sum_sigma, Fin.sum_univ_two]
    have hm0 : ∑ i' : Fin 3, x.1 ⟨0, i'⟩ • joinSingleDoublePointVertex 1 ⟨0, i'⟩ =
        t • joinSingleDoublePointVertex 1 ⟨0, i⟩ := by
      rw [Finset.sum_eq_single i (fun b _ hb ↦ by simp [hi b hb]) (by simp)]
    have hm1 : ∑ j' : Fin 3, x.1 ⟨1, j'⟩ • joinSingleDoublePointVertex 1 ⟨1, j'⟩ =
        (1 - t) • joinSingleDoublePointVertex 1 ⟨1, j⟩ := by
      rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [hj b hb]) (by simp), h1t]
    rw [hm0, hm1]

/-- Base case `n = 1` of the unique transverse double-point theorem for `[3]^{*2} = K_{3,3}`. -/
private lemma joinSingleDoublePoint_base :
    ∃ x₀ y₀ : (TauCeti.indexedJoin fun _ : Fin 2 ↦ Fin 3).Realization,
      x₀.1.support = joinModelFace0 1 ∧
      y₀.1.support = joinModelFace1 1 ∧
      x₀.1 ⟨0, 0⟩ = (2 : ℝ)⁻¹ ^ 1 ∧
      joinSingleDoublePointMap 1 x₀ = joinSingleDoublePointCenter 1 ∧
      joinSingleDoublePointMap 1 y₀ = joinSingleDoublePointCenter 1 ∧
      (∀ x y, x ≠ y → joinSingleDoublePointMap 1 x = joinSingleDoublePointMap 1 y →
        (x = x₀ ∧ y = y₀) ∨ (x = y₀ ∧ y = x₀)) ∧
      vectorSpan ℝ (Set.range fun a : joinModelFace0 1 ↦
          joinSingleDoublePointVertex 1 a.1) ⊔
        vectorSpan ℝ (Set.range fun b : joinModelFace1 1 ↦
          joinSingleDoublePointVertex 1 b.1) = ⊤ := by
  let mkMid : Fin 3 → (TauCeti.indexedJoin fun _ : Fin 2 ↦ Fin 3).Realization := fun j₀ ↦
    let f : (Σ _ : Fin 2, Fin 3) →₀ ℝ :=
      Finsupp.single ⟨0, j₀⟩ (1 / 2) + Finsupp.single ⟨1, j₀⟩ (1 / 2)
    have hf : ∀ v : Σ _ : Fin 2, Fin 3, f v = if v.2 = j₀ then 1 / 2 else 0 := by
      rintro ⟨q, j⟩; fin_cases q <;> fin_cases j <;> fin_cases j₀ <;> simp [f]
    ⟨f, by
      rw [TauCeti.mem_indexedJoin_realization_iff]
      refine ⟨fun v ↦ by rw [hf]; split_ifs <;> norm_num, ?_, fun v w hv hw hfst ↦ ?_⟩
      · rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_sigma, Fin.sum_univ_two]
        fin_cases j₀ <;> simp [hf] <;> norm_num
      · rw [hf] at hv hw
        have hv0 : v.2 = j₀ := by by_contra h; simp [h] at hv
        have hw0 : w.2 = j₀ := by by_contra h; simp [h] at hw
        cases v; cases w; dsimp at hfst hv0 hw0; subst hfst; subst hv0; subst hw0; rfl⟩
  let x₀ := mkMid 0; let y₀ := mkMid 1
  have hfx₀_apply : ∀ v : Σ _ : Fin 2, Fin 3, x₀.1 v = if v.2 = 0 then 1 / 2 else 0 := by
    rintro ⟨q, j⟩; fin_cases q <;> fin_cases j <;> simp [x₀, mkMid]
  have hfy₀_apply : ∀ v : Σ _ : Fin 2, Fin 3, y₀.1 v = if v.2 = 1 then 1 / 2 else 0 := by
    rintro ⟨q, j⟩; fin_cases q <;> fin_cases j <;> simp [y₀, mkMid]
  have hfx₀_supp : x₀.1.support = joinModelFace0 1 := by
    ext v; rw [Finsupp.mem_support_iff, mem_joinModelFace0, hfx₀_apply]
    by_cases h : v.2 = 0 <;> simp [h]
  have hfy₀_supp : y₀.1.support = joinModelFace1 1 := by
    ext v; rw [Finsupp.mem_support_iff, mem_joinModelFace1, hfy₀_apply]
    by_cases h : v.2 = 1 <;> simp [h]
  have hx₀_map : joinSingleDoublePointMap 1 x₀ = joinSingleDoublePointCenter 1 := by
    rw [joinSingleDoublePointMap_def, Fintype.sum_sigma, Fin.sum_univ_two]
    ext k; fin_cases k <;> simp [hfx₀_apply]
  have hy₀_map : joinSingleDoublePointMap 1 y₀ = joinSingleDoublePointCenter 1 := by
    rw [joinSingleDoublePointMap_def, Fintype.sum_sigma, Fin.sum_univ_two]
    ext k; fin_cases k <;> simp [hfy₀_apply]
  have huniq : ∀ x y : (TauCeti.indexedJoin fun _ : Fin 2 ↦ Fin 3).Realization,
      x ≠ y → joinSingleDoublePointMap 1 x = joinSingleDoublePointMap 1 y →
      (x = x₀ ∧ y = y₀) ∨ (x = y₀ ∧ y = x₀) := by
    intro x y hne heq
    obtain ⟨i, j, t, ht0, ht1, hx0, hx1, hxm⟩ := k33_point_decomp x
    obtain ⟨i', j', s, hs0, hs1, hy0, hy1, hym⟩ := k33_point_decomp y
    rw [hxm, hym] at heq
    have hcases := k33_edge_eq_cases i j i' j' ht0 ht1 hs0 hs1 heq
    have hxy_of : ∀ (h0 : ∀ k, x.1 ⟨0, k⟩ = y.1 ⟨0, k⟩) (h1 : ∀ k, x.1 ⟨1, k⟩ = y.1 ⟨1, k⟩),
        x = y := fun h0 h1 ↦
      Subtype.ext (Finsupp.ext fun ⟨q, k⟩ ↦ by fin_cases q <;> [exact h0 k; exact h1 k])
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact absurd (hxy_of (fun k ↦ by rw [hx0, hy0]) (fun k ↦ by rw [hx1, hy1])) hne
    · exact absurd (hxy_of (fun k ↦ by rw [hx0, hy0]) (fun k ↦ by rw [hx1, hy1]; simp)) hne
    · exact absurd (hxy_of (fun k ↦ by rw [hx0, hy0]; simp) (fun k ↦ by rw [hx1, hy1])) hne
    · left; constructor
      · apply Subtype.ext; ext ⟨q, k⟩
        fin_cases q <;> fin_cases k <;> simp [hx0, hx1, x₀, hfx₀_apply]; norm_num
      · apply Subtype.ext; ext ⟨q, k⟩
        fin_cases q <;> fin_cases k <;> simp [hy0, hy1, y₀, hfy₀_apply]; norm_num
    · right; constructor
      · apply Subtype.ext; ext ⟨q, k⟩
        fin_cases q <;> fin_cases k <;> simp [hx0, hx1, y₀, hfy₀_apply]; norm_num
      · apply Subtype.ext; ext ⟨q, k⟩
        fin_cases q <;> fin_cases k <;> simp [hy0, hy1, x₀, hfx₀_apply]; norm_num
  have htrans :
      vectorSpan ℝ (Set.range fun a : joinModelFace0 1 ↦
          joinSingleDoublePointVertex 1 a.1) ⊔
        vectorSpan ℝ (Set.range fun b : joinModelFace1 1 ↦
          joinSingleDoublePointVertex 1 b.1) = ⊤ := by
    let W := vectorSpan ℝ (Set.range fun a : joinModelFace0 1 ↦
        joinSingleDoublePointVertex 1 a.1) ⊔
      vectorSpan ℝ (Set.range fun b : joinModelFace1 1 ↦
        joinSingleDoublePointVertex 1 b.1)
    have hv0 : joinSingleDoublePointVertex 1 ⟨1, 0⟩ -ᵥ
        joinSingleDoublePointVertex 1 ⟨0, 0⟩ ∈ W :=
      Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ
        ⟨⟨⟨1, 0⟩, by simp⟩, rfl⟩ ⟨⟨⟨0, 0⟩, by simp⟩, rfl⟩)
    have hv1 : joinSingleDoublePointVertex 1 ⟨1, 1⟩ -ᵥ
        joinSingleDoublePointVertex 1 ⟨0, 1⟩ ∈ W :=
      Submodule.mem_sup_right (vsub_mem_vectorSpan ℝ
        ⟨⟨⟨1, 1⟩, by simp⟩, rfl⟩ ⟨⟨⟨0, 1⟩, by simp⟩, rfl⟩)
    rw [eq_top_iff]
    intro z _
    have hz : z = (z.ofLp 0 / 2) •
          (joinSingleDoublePointVertex 1 ⟨1, 0⟩ -ᵥ joinSingleDoublePointVertex 1 ⟨0, 0⟩) +
        (z.ofLp 1 / 2) •
          (joinSingleDoublePointVertex 1 ⟨1, 1⟩ -ᵥ joinSingleDoublePointVertex 1 ⟨0, 1⟩) := by
      ext k; fin_cases k <;> simp [vsub_eq_sub] <;> ring
    rw [hz]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hv0) (Submodule.smul_mem _ _ hv1)
  refine ⟨x₀, y₀, hfx₀_supp, hfy₀_supp, ?_, hx₀_map, hy₀_map, huniq, htrans⟩
  simp [x₀, hfx₀_apply]

/-- Lift a point `z ∈ |[3]^{*(m+2)}|` together with a chosen vertex `j₀ : Fin 3` in the new last
coordinate to the midpoint `½ z + ½ ⟨last, j₀⟩ ∈ |[3]^{*(m+3)}|`. -/
private def liftMidpoint (m : ℕ)
    (z : (TauCeti.indexedJoin fun _ : Fin (m + 2) ↦ Fin 3).Realization) (j₀ : Fin 3) :
    (TauCeti.indexedJoin fun _ : Fin (m + 3) ↦ Fin 3).Realization := by
  let f : (Σ _ : Fin (m + 3), Fin 3) →₀ ℝ :=
    Finsupp.onFinset Finset.univ
      (fun v ↦ Fin.lastCases (if v.2 = j₀ then (1 / 2 : ℝ) else 0)
        (fun q' ↦ (1 / 2 : ℝ) * z.1 ⟨q', v.2⟩) v.1)
      (fun _ _ ↦ Finset.mem_univ _)
  have hf_cast : ∀ (q' : Fin (m + 2)) (j : Fin 3),
      f ⟨q'.castSucc, j⟩ = (1 / 2 : ℝ) * z.1 ⟨q', j⟩ := fun q' j ↦ by
    simp [f]
  have hf_last : ∀ j : Fin 3,
      f ⟨Fin.last (m + 2), j⟩ = if j = j₀ then (1 / 2 : ℝ) else 0 := fun j ↦ by
    simp [f]
  refine ⟨f, ?_⟩
  rw [TauCeti.mem_indexedJoin_realization_iff]
  refine ⟨fun ⟨q, j⟩ ↦ ?_, ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun q' ↦ ?_) q
    · rw [hf_last]; split_ifs <;> norm_num
    · rw [hf_cast]; exact mul_nonneg (by norm_num) (Realization.nonneg _ z ⟨q', j⟩)
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_sigma, Fin.sum_univ_castSucc]
    have h1 : ∑ q' : Fin (m + 2), ∑ j : Fin 3, f ⟨q'.castSucc, j⟩ = (1 / 2 : ℝ) := by
      have hz1 : ∑ q' : Fin (m + 2), ∑ j : Fin 3, z.1 ⟨q', j⟩ = 1 := by
        simpa [Finsupp.sum_fintype, Fintype.sum_sigma] using Realization.sum_eq_one _ z
      calc ∑ q' : Fin (m + 2), ∑ j : Fin 3, f ⟨q'.castSucc, j⟩
          = ∑ q' : Fin (m + 2), ∑ j : Fin 3, (1 / 2 : ℝ) * z.1 ⟨q', j⟩ := by
            simp_rw [hf_cast]
        _ = (1 / 2 : ℝ) * ∑ q' : Fin (m + 2), ∑ j : Fin 3, z.1 ⟨q', j⟩ := by
            simp_rw [← Finset.mul_sum]
        _ = 1 / 2 := by rw [hz1, mul_one]
    have h2 : ∑ j : Fin 3, f ⟨Fin.last (m + 2), j⟩ = (1 / 2 : ℝ) := by
      simp_rw [hf_last]; simp
    rw [h1, h2]; norm_num
  · rintro ⟨q₁, j₁⟩ ⟨q₂, j₂⟩ h1 h2 hfst
    dsimp only at hfst; subst hfst
    revert h1 h2
    refine Fin.lastCases (fun h1 h2 ↦ ?_) (fun q' h1 h2 ↦ ?_) q₁
    · rw [hf_last] at h1 h2
      have hj1 : j₁ = j₀ := by by_contra h; simp [h] at h1
      have hj2 : j₂ = j₀ := by by_contra h; simp [h] at h2
      subst hj1; subst hj2; rfl
    · rw [hf_cast] at h1 h2
      have hz1 : z.1 ⟨q', j₁⟩ ≠ 0 := fun h ↦ h1 (by simp [h])
      have hz2 : z.1 ⟨q', j₂⟩ ≠ 0 := fun h ↦ h2 (by simp [h])
      have hmem := TauCeti.mem_indexedJoin_realization_iff.mp z.2
      have heq := hmem.2.2 ⟨q', j₁⟩ ⟨q', j₂⟩ hz1 hz2 rfl
      simpa using heq

private lemma liftMidpoint_castSucc (m : ℕ)
    (z : (TauCeti.indexedJoin fun _ : Fin (m + 2) ↦ Fin 3).Realization)
    (j₀ : Fin 3) (q' : Fin (m + 2)) (j : Fin 3) :
    (liftMidpoint m z j₀).1 ⟨q'.castSucc, j⟩ = (1 / 2 : ℝ) * z.1 ⟨q', j⟩ := by
  simp [liftMidpoint]

private lemma liftMidpoint_last (m : ℕ)
    (z : (TauCeti.indexedJoin fun _ : Fin (m + 2) ↦ Fin 3).Realization)
    (j₀ j : Fin 3) :
    (liftMidpoint m z j₀).1 ⟨Fin.last (m + 2), j⟩ = if j = j₀ then (1 / 2 : ℝ) else 0 := by
  simp [liftMidpoint]

private lemma joinSingleDoublePointMap_step_eq (m : ℕ)
    (x : (TauCeti.indexedJoin fun _ : Fin (m + 3) ↦ Fin 3).Realization) :
    joinSingleDoublePointMap (m + 2) x =
      appendPair
        ((∑ q' : Fin (m + 2), ∑ j : Fin 3,
            x.1 ⟨q'.castSucc, j⟩ • joinSingleDoublePointVertex (m + 1) ⟨q', j⟩) +
          (x.1 ⟨Fin.last (m + 2), 0⟩ + x.1 ⟨Fin.last (m + 2), 1⟩ +
            x.1 ⟨Fin.last (m + 2), 2⟩) • joinSingleDoublePointCenter (m + 1))
        (x.1 ⟨0, 0⟩ + x.1 ⟨Fin.last (m + 2), 1⟩ * (2 : ℝ)⁻¹ ^ (m + 1))
        (x.1 ⟨Fin.last (m + 2), 0⟩ + x.1 ⟨Fin.last (m + 2), 1⟩ -
          x.1 ⟨Fin.last (m + 2), 2⟩) := by
  rw [joinSingleDoublePointMap_def, Fintype.sum_sigma, Fin.sum_univ_castSucc]
  have h1 : (∑ q' : Fin (m + 2), ∑ j : Fin 3,
        x.1 ⟨q'.castSucc, j⟩ • joinSingleDoublePointVertex (m + 2) ⟨q'.castSucc, j⟩) =
      appendPair
        (∑ q' : Fin (m + 2), ∑ j : Fin 3,
          x.1 ⟨q'.castSucc, j⟩ • joinSingleDoublePointVertex (m + 1) ⟨q', j⟩)
        (x.1 ⟨0, 0⟩) 0 := by
    have hinner : ∀ q' : Fin (m + 2),
        (∑ j : Fin 3, x.1 ⟨q'.castSucc, j⟩ •
          joinSingleDoublePointVertex (m + 2) ⟨q'.castSucc, j⟩) =
        appendPair
          (∑ j : Fin 3, x.1 ⟨q'.castSucc, j⟩ • joinSingleDoublePointVertex (m + 1) ⟨q', j⟩)
          (∑ j : Fin 3, x.1 ⟨q'.castSucc, j⟩ * (if q' = 0 ∧ j = 0 then 1 else 0)) 0 := by
      intro q'
      simp_rw [joinSingleDoublePointVertex_step_castSucc, appendPair_smul, mul_zero]
      rw [appendPair_sum]
      simp
    simp_rw [hinner]
    rw [appendPair_sum]
    congr 1
    · rw [Finset.sum_eq_single (0 : Fin (m + 2))]
      · rw [Finset.sum_eq_single (0 : Fin 3)]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      · intro q' _ hq'; simp [hq']
      · simp
    · simp
  have h2 : (∑ j : Fin 3, x.1 ⟨Fin.last (m + 2), j⟩ •
        joinSingleDoublePointVertex (m + 2) ⟨Fin.last (m + 2), j⟩) =
      appendPair
        ((x.1 ⟨Fin.last (m + 2), 0⟩ + x.1 ⟨Fin.last (m + 2), 1⟩ +
          x.1 ⟨Fin.last (m + 2), 2⟩) • joinSingleDoublePointCenter (m + 1))
        (x.1 ⟨Fin.last (m + 2), 1⟩ * (2 : ℝ)⁻¹ ^ (m + 1))
        (x.1 ⟨Fin.last (m + 2), 0⟩ + x.1 ⟨Fin.last (m + 2), 1⟩ -
          x.1 ⟨Fin.last (m + 2), 2⟩) := by
    rw [Fin.sum_univ_three, joinSingleDoublePointVertex_step_last0,
      joinSingleDoublePointVertex_step_last1, joinSingleDoublePointVertex_step_last2]
    simp_rw [appendPair_smul, appendPair_add]
    congr 1
    · rw [add_smul, add_smul]
    · ring
    · ring
  rw [h1, h2, appendPair_add, zero_add]

/-- Normalized projection of a realization point in `[3]^{*(m+3)}` onto `[3]^{*(m+2)}` when the
first `m + 2` factors carry positive total weight `w`. -/
private noncomputable def normProj (m : ℕ)
    (z : (TauCeti.indexedJoin fun _ : Fin (m + 3) ↦ Fin 3).Realization)
    {w : ℝ} (hw : 0 < w)
    (hsum : ∑ q' : Fin (m + 2), ∑ j : Fin 3, z.1 ⟨q'.castSucc, j⟩ = w) :
    (TauCeti.indexedJoin fun _ : Fin (m + 2) ↦ Fin 3).Realization :=
  ⟨Finsupp.onFinset Finset.univ (fun v ↦ z.1 ⟨v.1.castSucc, v.2⟩ / w)
      (fun _ _ ↦ Finset.mem_univ _), by
    rw [TauCeti.mem_indexedJoin_realization_iff]
    refine ⟨fun _ ↦ div_nonneg (Realization.nonneg _ z _) hw.le, ?_, ?_⟩
    · rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_sigma]
      simp only [Finsupp.onFinset_apply, ← Finset.sum_div, hsum]
      exact div_self hw.ne'
    · rintro ⟨q₁, j₁⟩ ⟨q₂, j₂⟩ h1 h2 hfst
      dsimp only at hfst; subst hfst
      simp only [Finsupp.onFinset_apply, div_ne_zero_iff] at h1 h2
      have hm := (TauCeti.mem_indexedJoin_realization_iff.mp z.2).2.2
        ⟨q₁.castSucc, j₁⟩ ⟨q₁.castSucc, j₂⟩ h1.1 h2.1 rfl
      simpa using hm⟩

private lemma normProj_apply (m : ℕ)
    (z : (TauCeti.indexedJoin fun _ : Fin (m + 3) ↦ Fin 3).Realization)
    {w : ℝ} (hw : 0 < w)
    (hsum : ∑ q' : Fin (m + 2), ∑ j : Fin 3, z.1 ⟨q'.castSucc, j⟩ = w)
    (q' : Fin (m + 2)) (j : Fin 3) :
    (normProj m z hw hsum).1 ⟨q', j⟩ = z.1 ⟨q'.castSucc, j⟩ / w :=
  rfl

private lemma normProj_sum_vertex (m : ℕ)
    (z : (TauCeti.indexedJoin fun _ : Fin (m + 3) ↦ Fin 3).Realization)
    {w : ℝ} (hw : 0 < w)
    (hsum : ∑ q' : Fin (m + 2), ∑ j : Fin 3, z.1 ⟨q'.castSucc, j⟩ = w) :
    (∑ q' : Fin (m + 2), ∑ j : Fin 3,
        z.1 ⟨q'.castSucc, j⟩ • joinSingleDoublePointVertex (m + 1) ⟨q', j⟩) =
      w • joinSingleDoublePointMap (m + 1) (normProj m z hw hsum) := by
  rw [joinSingleDoublePointMap_def, Fintype.sum_sigma, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q' _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [normProj_apply, smul_smul, mul_div_cancel₀ _ hw.ne']

/-- Recursive existence, uniqueness, and transversality of the double point of
`joinSingleDoublePointMap (m + 1)` for all `m : ℕ`. -/
private lemma joinSingleDoublePoint_ind (m : ℕ) :
    ∃ x₀ y₀ : (TauCeti.indexedJoin fun _ : Fin (m + 2) ↦ Fin 3).Realization,
      x₀.1.support = joinModelFace0 (m + 1) ∧
      y₀.1.support = joinModelFace1 (m + 1) ∧
      x₀.1 ⟨0, 0⟩ = (2 : ℝ)⁻¹ ^ (m + 1) ∧
      joinSingleDoublePointMap (m + 1) x₀ = joinSingleDoublePointCenter (m + 1) ∧
      joinSingleDoublePointMap (m + 1) y₀ = joinSingleDoublePointCenter (m + 1) ∧
      (∀ x y, x ≠ y →
        joinSingleDoublePointMap (m + 1) x = joinSingleDoublePointMap (m + 1) y →
        (x = x₀ ∧ y = y₀) ∨ (x = y₀ ∧ y = x₀)) ∧
      vectorSpan ℝ (Set.range fun a : joinModelFace0 (m + 1) ↦
          joinSingleDoublePointVertex (m + 1) a.1) ⊔
        vectorSpan ℝ (Set.range fun b : joinModelFace1 (m + 1) ↦
          joinSingleDoublePointVertex (m + 1) b.1) = ⊤ := by
  induction m with
  | zero => exact joinSingleDoublePoint_base
  | succ m ih =>
    obtain ⟨xₙ, yₙ, hxₙ_supp, hyₙ_supp, hxₙ_00, hxₙ_map, hyₙ_map, huniqₙ, htransₙ⟩ := ih
    let lam : ℝ := (2 : ℝ)⁻¹ ^ (m + 1)
    have hlam_pos : 0 < lam := by positivity
    let x₀ := liftMidpoint m xₙ 0
    let y₀ := liftMidpoint m yₙ 1
    have hsupp_lift : ∀ (z : (TauCeti.indexedJoin fun _ : Fin (m + 2) ↦ Fin 3).Realization)
        (j₀ : Fin 3),
        (∀ q' j, z.1 ⟨q', j⟩ ≠ 0 ↔ j = j₀) →
        ∀ v, (liftMidpoint m z j₀).1 v ≠ 0 ↔ v.2 = j₀ := by
      intro z j₀ hz ⟨q, j⟩
      refine Fin.lastCases ?_ (fun q' ↦ ?_) q
      · rw [liftMidpoint_last]; by_cases hj : j = j₀ <;> simp [hj]
      · rw [liftMidpoint_castSucc]
        exact ⟨fun h ↦ (hz q' j).mp fun h0 ↦ h (by simp [h0]),
          fun hj ↦ mul_ne_zero (by norm_num) ((hz q' j).mpr hj)⟩
    have hx₀_supp : x₀.1.support = joinModelFace0 (m + 2) := by
      ext v; rw [Finsupp.mem_support_iff, mem_joinModelFace0]
      exact hsupp_lift xₙ 0 (fun q' j ↦ by
        simpa [hxₙ_supp] using (Finsupp.mem_support_iff (f := xₙ.1) (a := ⟨q', j⟩)).symm) v
    have hy₀_supp : y₀.1.support = joinModelFace1 (m + 2) := by
      ext v; rw [Finsupp.mem_support_iff, mem_joinModelFace1]
      exact hsupp_lift yₙ 1 (fun q' j ↦ by
        simpa [hyₙ_supp] using (Finsupp.mem_support_iff (f := yₙ.1) (a := ⟨q', j⟩)).symm) v
    have hx₀_00 : x₀.1 ⟨0, 0⟩ = (2 : ℝ)⁻¹ ^ (m + 2) := by
      have h0 : (0 : Fin (m + 3)) = (0 : Fin (m + 2)).castSucc := rfl
      rw [h0, liftMidpoint_castSucc, hxₙ_00, pow_succ']; ring
    have hyₙ_00 : yₙ.1 ⟨0, 0⟩ = 0 := by
      rw [← Finsupp.notMem_support_iff, hyₙ_supp, mem_joinModelFace1]; exact Fin.zero_ne_one
    have hlift_sum : ∀ (z : (TauCeti.indexedJoin fun _ : Fin (m + 2) ↦ Fin 3).Realization)
        (j₀ : Fin 3),
        (∑ q' : Fin (m + 2), ∑ j : Fin 3,
            (liftMidpoint m z j₀).1 ⟨q'.castSucc, j⟩ •
              joinSingleDoublePointVertex (m + 1) ⟨q', j⟩) =
          (1 / 2 : ℝ) • joinSingleDoublePointMap (m + 1) z := by
      intro z j₀
      rw [joinSingleDoublePointMap_def, Fintype.sum_sigma, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q' _ ↦ ?_
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [liftMidpoint_castSucc, smul_smul]
    have hx₀_map : joinSingleDoublePointMap (m + 2) x₀ = joinSingleDoublePointCenter (m + 2) := by
      rw [joinSingleDoublePointMap_step_eq, hlift_sum, hxₙ_map,
        liftMidpoint_last, liftMidpoint_last, liftMidpoint_last, hx₀_00]
      change appendPair _ _ _ = appendPair _ _ _; rw [appendPair_inj]
      exact ⟨by simp [← add_smul]; norm_num, by simp, by norm_num⟩
    have hy₀_map : joinSingleDoublePointMap (m + 2) y₀ = joinSingleDoublePointCenter (m + 2) := by
      have hy₀_00 : y₀.1 ⟨0, 0⟩ = 0 := by
        rw [show (0 : Fin (m + 3)) = (0 : Fin (m + 2)).castSucc from rfl,
          liftMidpoint_castSucc, hyₙ_00, mul_zero]
      rw [joinSingleDoublePointMap_step_eq, hlift_sum, hyₙ_map,
        liftMidpoint_last, liftMidpoint_last, liftMidpoint_last, hy₀_00]
      change appendPair _ _ _ = appendPair _ _ _; rw [appendPair_inj]
      exact ⟨by simp [← add_smul]; norm_num, by simp [pow_succ'], by norm_num⟩
    have huniq : ∀ x y : (TauCeti.indexedJoin fun _ : Fin (m + 3) ↦ Fin 3).Realization,
        x ≠ y → joinSingleDoublePointMap (m + 2) x = joinSingleDoublePointMap (m + 2) y →
        (x = x₀ ∧ y = y₀) ∨ (x = y₀ ∧ y = x₀) := by
      have hhalf_case : ∀ x y : (TauCeti.indexedJoin fun _ : Fin (m + 3) ↦ Fin 3).Realization,
          joinSingleDoublePointMap (m + 2) x = joinSingleDoublePointMap (m + 2) y →
          ∀ {t : ℝ} (ht1 : 0 < 1 - t)
            (htx : x.1 ⟨Fin.last (m + 2), 0⟩ + x.1 ⟨Fin.last (m + 2), 1⟩ +
              x.1 ⟨Fin.last (m + 2), 2⟩ = t)
            (hx_sum : ∑ q' : Fin (m + 2), ∑ j : Fin 3, x.1 ⟨q'.castSucc, j⟩ = 1 - t)
            (hy_sum : ∑ q' : Fin (m + 2), ∑ j : Fin 3, y.1 ⟨q'.castSucc, j⟩ = 1 - t),
          normProj m x ht1 hx_sum = xₙ →
          normProj m y ht1 hy_sum = yₙ →
          x = x₀ ∧ y = y₀ := by
        intro x y heq t h1t_pos htx hx_sum hy_sum hxb hyb
        rw [joinSingleDoublePointMap_step_eq, joinSingleDoublePointMap_step_eq,
          appendPair_inj] at heq
        obtain ⟨_, hu, hw⟩ := heq
        set a := x.1 ⟨Fin.last (m + 2), 0⟩; set b := x.1 ⟨Fin.last (m + 2), 1⟩
        set c := x.1 ⟨Fin.last (m + 2), 2⟩; set a' := y.1 ⟨Fin.last (m + 2), 0⟩
        set b' := y.1 ⟨Fin.last (m + 2), 1⟩; set c' := y.1 ⟨Fin.last (m + 2), 2⟩
        have ha0 : 0 ≤ a := Realization.nonneg _ x _
        have hb0 : 0 ≤ b := Realization.nonneg _ x _
        have hc0 : 0 ≤ c := Realization.nonneg _ x _
        have ha'0 : 0 ≤ a' := Realization.nonneg _ y _
        have hb'0 : 0 ≤ b' := Realization.nonneg _ y _
        have hc'0 : 0 ≤ c' := Realization.nonneg _ y _
        have hab : a = 0 ∨ b = 0 := TauCeti.realization_apply_eq_zero_of_fst_eq rfl (by simp)
        have hac : a = 0 ∨ c = 0 := TauCeti.realization_apply_eq_zero_of_fst_eq rfl (by simp)
        have hbc : b = 0 ∨ c = 0 := TauCeti.realization_apply_eq_zero_of_fst_eq rfl (by simp)
        have hab' : a' = 0 ∨ b' = 0 := TauCeti.realization_apply_eq_zero_of_fst_eq rfl (by simp)
        have hac' : a' = 0 ∨ c' = 0 := TauCeti.realization_apply_eq_zero_of_fst_eq rfl (by simp)
        have hbc' : b' = 0 ∨ c' = 0 := TauCeti.realization_apply_eq_zero_of_fst_eq rfl (by simp)
        have hcc' : c = c' := by
          rcases hac with ha | hc <;> rcases hbc with hb | hc' <;>
            rcases hac' with ha' | hcc <;> rcases hbc' with hb' | hcc' <;> linarith
        have hx00 : x.1 ⟨0, 0⟩ = (1 - t) * lam := by
          have := congrArg (fun z : _ ↦ z.1 ⟨0, 0⟩) hxb
          rw [normProj_apply, hxₙ_00] at this
          exact ((div_eq_iff h1t_pos.ne').mp this).trans (mul_comm _ _)
        have hy00 : y.1 ⟨0, 0⟩ = 0 := by
          have := congrArg (fun z : _ ↦ z.1 ⟨0, 0⟩) hyb
          rw [normProj_apply, hyₙ_00] at this
          exact (div_eq_zero_iff.mp this).resolve_right h1t_pos.ne'
        rw [hx00, hy00, zero_add] at hu
        change (1 - t) * lam + b * lam = b' * lam at hu
        have hlin : (1 - t) + b = b' :=
          mul_right_cancel₀ hlam_pos.ne' (by linarith [add_mul (1 - t) b lam])
        have hb'_pos : 0 < b' := by linarith
        have ha'0_eq : a' = 0 := hab'.resolve_right hb'_pos.ne'
        have hc'0_eq : c' = 0 := hbc'.resolve_left hb'_pos.ne'
        have hc0_eq : c = 0 := by linarith
        have hb0_eq : b = 0 := by
          by_contra hbn; have ha0_eq : a = 0 := hab.resolve_right hbn; linarith
        have ht_half : t = 1 / 2 := by linarith
        have ha_half : a = 1 / 2 := by linarith
        have hb'_half : b' = 1 / 2 := by linarith
        constructor
        · apply Subtype.ext; ext ⟨q, j⟩
          refine Fin.lastCases ?_ (fun q' ↦ ?_) q
          · rw [liftMidpoint_last]; fin_cases j <;> simp [a, b, c, ha_half, hb0_eq, hc0_eq]
          · rw [liftMidpoint_castSucc]
            have := congrArg (fun z : _ ↦ z.1 ⟨q', j⟩) hxb
            rw [normProj_apply] at this; rw [(div_eq_iff h1t_pos.ne').mp this, ht_half]; ring
        · apply Subtype.ext; ext ⟨q, j⟩
          refine Fin.lastCases ?_ (fun q' ↦ ?_) q
          · rw [liftMidpoint_last]; fin_cases j <;> simp [a', b', c', ha'0_eq, hb'_half, hc'0_eq]
          · rw [liftMidpoint_castSucc]
            have := congrArg (fun z : _ ↦ z.1 ⟨q', j⟩) hyb
            rw [normProj_apply] at this; rw [(div_eq_iff h1t_pos.ne').mp this, ht_half]; ring
      intro x y hne heq
      have heq_orig := heq
      rw [joinSingleDoublePointMap_step_eq, joinSingleDoublePointMap_step_eq, appendPair_inj] at heq
      obtain ⟨hvec, hu, hw⟩ := heq
      set a := x.1 ⟨Fin.last (m + 2), 0⟩; set b := x.1 ⟨Fin.last (m + 2), 1⟩
      set c := x.1 ⟨Fin.last (m + 2), 2⟩; set a' := y.1 ⟨Fin.last (m + 2), 0⟩
      set b' := y.1 ⟨Fin.last (m + 2), 1⟩; set c' := y.1 ⟨Fin.last (m + 2), 2⟩
      have ha0 : 0 ≤ a := Realization.nonneg _ x _; have hb0 : 0 ≤ b := Realization.nonneg _ x _
      have hc0 : 0 ≤ c := Realization.nonneg _ x _; have ha'0 : 0 ≤ a' := Realization.nonneg _ y _
      have hb'0 : 0 ≤ b' := Realization.nonneg _ y _; have hc'0 : 0 ≤ c' := Realization.nonneg _ y _
      have hac : a = 0 ∨ c = 0 := TauCeti.realization_apply_eq_zero_of_fst_eq rfl (by simp)
      have hbc : b = 0 ∨ c = 0 := TauCeti.realization_apply_eq_zero_of_fst_eq rfl (by simp)
      have hac' : a' = 0 ∨ c' = 0 := TauCeti.realization_apply_eq_zero_of_fst_eq rfl (by simp)
      have hbc' : b' = 0 ∨ c' = 0 := TauCeti.realization_apply_eq_zero_of_fst_eq rfl (by simp)
      have hcc' : c = c' := by
        rcases hac with ha | hc <;> rcases hbc with hb | hc' <;>
          rcases hac' with ha' | hcc <;> rcases hbc' with hb' | hcc' <;> linarith
      have hab_eq : a + b = a' + b' := by linarith
      set t := a + b + c
      have hts : t = a' + b' + c' := by dsimp [t]; linarith
      have hx_old_sum : ∑ q' : Fin (m + 2), ∑ j : Fin 3, x.1 ⟨q'.castSucc, j⟩ = 1 - t := by
        have hx1 : ∑ v : (Σ _ : Fin (m + 3), Fin 3), x.1 v = 1 := by
          simpa [Finsupp.sum_fintype] using Realization.sum_eq_one _ x
        rw [Fintype.sum_sigma, Fin.sum_univ_castSucc, Fin.sum_univ_three] at hx1; linarith
      have hy_old_sum : ∑ q' : Fin (m + 2), ∑ j : Fin 3, y.1 ⟨q'.castSucc, j⟩ = 1 - t := by
        have hy1 : ∑ v : (Σ _ : Fin (m + 3), Fin 3), y.1 v = 1 := by
          simpa [Finsupp.sum_fintype] using Realization.sum_eq_one _ y
        rw [Fintype.sum_sigma, Fin.sum_univ_castSucc, Fin.sum_univ_three] at hy1; linarith
      have ht_le : t ≤ 1 := by
        have hnn : 0 ≤ ∑ q' : Fin (m + 2), ∑ j : Fin 3, x.1 ⟨q'.castSucc, j⟩ :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Realization.nonneg _ x _
        linarith
      by_cases ht1 : t = 1
      · have hold0 : ∀ (z : (TauCeti.indexedJoin fun _ : Fin (m + 3) ↦ Fin 3).Realization),
            (∑ q' : Fin (m + 2), ∑ j : Fin 3, z.1 ⟨q'.castSucc, j⟩ = 0) →
            ∀ (q' : Fin (m + 2)) (j : Fin 3), z.1 ⟨q'.castSucc, j⟩ = 0 := fun z hz q' j ↦ by
          have hq := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ Realization.nonneg _ z _)).mp hz q' (Finset.mem_univ _)
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Realization.nonneg _ z _)).mp
            hq j (Finset.mem_univ _)
        have hx_old0 := hold0 x (by linarith); have hy_old0 := hold0 y (by linarith)
        have h00x : x.1 ⟨0, 0⟩ = 0 := hx_old0 0 0; have h00y : y.1 ⟨0, 0⟩ = 0 := hy_old0 0 0
        rw [h00x, h00y, zero_add, zero_add] at hu
        have hbb' : b = b' := mul_right_cancel₀ hlam_pos.ne' hu
        have haa' : a = a' := by linarith
        refine absurd (Subtype.ext (Finsupp.ext fun ⟨q, j⟩ ↦ ?_)) hne
        refine Fin.lastCases ?_ (fun q' ↦ by rw [hx_old0, hy_old0]) q
        fin_cases j <;> assumption
      · have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht_le ht1)
        let xb := normProj m x h1t_pos hx_old_sum; let yb := normProj m y h1t_pos hy_old_sum
        rw [normProj_sum_vertex m x h1t_pos hx_old_sum,
          normProj_sum_vertex m y h1t_pos hy_old_sum, ← hts] at hvec
        have hmap_bar : joinSingleDoublePointMap (m + 1) xb = joinSingleDoublePointMap (m + 1) yb :=
          smul_right_injective _ h1t_pos.ne' (add_right_cancel hvec)
        by_cases hbar : xb = yb
        · have hold_eq : ∀ (q' : Fin (m + 2)) (j : Fin 3),
              x.1 ⟨q'.castSucc, j⟩ = y.1 ⟨q'.castSucc, j⟩ := fun q' j ↦ by
            have := congrArg (fun z : _ ↦ z.1 ⟨q', j⟩) hbar
            rw [normProj_apply, normProj_apply] at this
            exact (div_left_inj₀ h1t_pos.ne').mp this
          have h00 : x.1 ⟨0, 0⟩ = y.1 ⟨0, 0⟩ := hold_eq 0 0
          rw [h00] at hu
          have hbb' : b = b' := mul_right_cancel₀ hlam_pos.ne' (add_left_cancel hu)
          have haa' : a = a' := by linarith
          refine absurd (Subtype.ext (Finsupp.ext fun ⟨q, j⟩ ↦ ?_)) hne
          refine Fin.lastCases ?_ (fun q' ↦ hold_eq q' j) q
          fin_cases j <;> assumption
        · rcases huniqₙ xb yb hbar hmap_bar with ⟨hxb, hyb⟩ | ⟨hxb, hyb⟩
          · exact Or.inl (hhalf_case x y heq_orig h1t_pos rfl hx_old_sum hy_old_sum hxb hyb)
          · obtain ⟨hy0, hx0⟩ :=
              hhalf_case y x heq_orig.symm h1t_pos hts.symm hy_old_sum hx_old_sum hyb hxb
            exact Or.inr ⟨hx0, hy0⟩
    -- Inductive step for transversality.
    have htrans :
        vectorSpan ℝ (Set.range fun a : joinModelFace0 (m + 2) ↦
            joinSingleDoublePointVertex (m + 2) a.1) ⊔
          vectorSpan ℝ (Set.range fun b : joinModelFace1 (m + 2) ↦
            joinSingleDoublePointVertex (m + 2) b.1) = ⊤ := by
      let V₀ := vectorSpan ℝ (Set.range fun a : joinModelFace0 (m + 2) ↦
        joinSingleDoublePointVertex (m + 2) a.1)
      let V₁ := vectorSpan ℝ (Set.range fun b : joinModelFace1 (m + 2) ↦
        joinSingleDoublePointVertex (m + 2) b.1)
      have hface_sum : ∀ (z : (TauCeti.indexedJoin fun _ : Fin (m + 2) ↦ Fin 3).Realization)
          (j₀ : Fin 3), (∀ q' j, j ≠ j₀ → z.1 ⟨q', j⟩ = 0) →
          ∑ q' : Fin (m + 2), z.1 ⟨q', j₀⟩ = 1 := fun z j₀ hz ↦ by
        have h1 : ∑ v : (Σ _ : Fin (m + 2), Fin 3), z.1 v = 1 := by
          simpa [Finsupp.sum_fintype] using Realization.sum_eq_one _ z
        rw [Fintype.sum_sigma] at h1; rw [← h1]
        exact Finset.sum_congr rfl fun q' _ ↦
          (Finset.sum_eq_single j₀ (fun j _ hj ↦ hz q' j hj) (by simp)).symm
      have hface_map : ∀ (z : (TauCeti.indexedJoin fun _ : Fin (m + 2) ↦ Fin 3).Realization)
          (j₀ : Fin 3), (∀ q' j, j ≠ j₀ → z.1 ⟨q', j⟩ = 0) →
          (∑ q' : Fin (m + 2), z.1 ⟨q', j₀⟩ • joinSingleDoublePointVertex (m + 1) ⟨q', j₀⟩) =
            joinSingleDoublePointMap (m + 1) z := fun z j₀ hz ↦ by
        rw [joinSingleDoublePointMap_def, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun q' _ ↦ Eq.symm ?_
        exact Finset.sum_eq_single j₀ (fun j _ hj ↦ by rw [hz q' j hj, zero_smul])
          (fun h ↦ (h (Finset.mem_univ _)).elim)
      have hxₙ_zero : ∀ q' j, j ≠ (0 : Fin 3) → xₙ.1 ⟨q', j⟩ = 0 := fun q' j hj ↦ by
        rw [← Finsupp.notMem_support_iff, hxₙ_supp, mem_joinModelFace0]; exact hj
      have hyₙ_zero : ∀ q' j, j ≠ (1 : Fin 3) → yₙ.1 ⟨q', j⟩ = 0 := fun q' j hj ↦ by
        rw [← Finsupp.notMem_support_iff, hyₙ_supp, mem_joinModelFace1]; exact hj
      have hvec0_mem : appendPair (0 : EuclideanSpace ℝ (Fin (2 * (m + 1)))) (-lam) 1 ∈ V₀ := by
        have hcomb : appendPair (joinSingleDoublePointCenter (m + 1)) lam 0 =
            ∑ q' : Fin (m + 2),
              xₙ.1 ⟨q', 0⟩ • joinSingleDoublePointVertex (m + 2) ⟨q'.castSucc, 0⟩ := by
          simp_rw [joinSingleDoublePointVertex_step_castSucc, appendPair_smul, mul_zero]
          rw [appendPair_sum]; congr 1
          · rw [hface_map xₙ 0 hxₙ_zero, hxₙ_map]
          · rw [Finset.sum_eq_single (0 : Fin (m + 2)) (fun _ _ hq' ↦ by simp [hq']) (by simp)]
            simp [hxₙ_00, lam]
          · simp
        have heq_sub : appendPair (0 : EuclideanSpace ℝ (Fin (2 * (m + 1)))) (-lam) 1 =
            ∑ q' : Fin (m + 2), xₙ.1 ⟨q', 0⟩ •
              (joinSingleDoublePointVertex (m + 2) ⟨Fin.last (m + 2), 0⟩ -ᵥ
                joinSingleDoublePointVertex (m + 2) ⟨q'.castSucc, 0⟩) := by
          simp_rw [vsub_eq_sub, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
            hface_sum xₙ 0 hxₙ_zero, one_smul, ← hcomb, joinSingleDoublePointVertex_step_last0,
            appendPair_sub]; simp
        rw [heq_sub]
        exact Submodule.sum_mem _ fun q' _ ↦ Submodule.smul_mem _ _
          (vsub_mem_vectorSpan ℝ ⟨⟨⟨Fin.last (m + 2), 0⟩, by simp⟩, rfl⟩
            ⟨⟨⟨q'.castSucc, 0⟩, by simp⟩, rfl⟩)
      have hvec1_mem : appendPair (0 : EuclideanSpace ℝ (Fin (2 * (m + 1)))) lam 1 ∈ V₁ := by
        have hcomb : appendPair (joinSingleDoublePointCenter (m + 1)) 0 0 =
            ∑ q' : Fin (m + 2),
              yₙ.1 ⟨q', 1⟩ • joinSingleDoublePointVertex (m + 2) ⟨q'.castSucc, 1⟩ := by
          simp_rw [joinSingleDoublePointVertex_step_castSucc, appendPair_smul, mul_zero]
          rw [appendPair_sum]; congr 1
          · rw [hface_map yₙ 1 hyₙ_zero, hyₙ_map]
          · simp
          · simp
        have heq_sub : appendPair (0 : EuclideanSpace ℝ (Fin (2 * (m + 1)))) lam 1 =
            ∑ q' : Fin (m + 2), yₙ.1 ⟨q', 1⟩ •
              (joinSingleDoublePointVertex (m + 2) ⟨Fin.last (m + 2), 1⟩ -ᵥ
                joinSingleDoublePointVertex (m + 2) ⟨q'.castSucc, 1⟩) := by
          simp_rw [vsub_eq_sub, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
            hface_sum yₙ 1 hyₙ_zero, one_smul, ← hcomb, joinSingleDoublePointVertex_step_last1,
            appendPair_sub]; simp [lam]
        rw [heq_sub]
        exact Submodule.sum_mem _ fun q' _ ↦ Submodule.smul_mem _ _
          (vsub_mem_vectorSpan ℝ ⟨⟨⟨Fin.last (m + 2), 1⟩, by simp⟩, rfl⟩
            ⟨⟨⟨q'.castSucc, 1⟩, by simp⟩, rfl⟩)
      have he_w : appendPair (0 : EuclideanSpace ℝ (Fin (2 * (m + 1)))) 0 1 ∈ V₀ ⊔ V₁ := by
        have hsm := Submodule.smul_mem _ (1 / 2 : ℝ) (Submodule.add_mem _
          (Submodule.mem_sup_left hvec0_mem) (Submodule.mem_sup_right hvec1_mem))
        rwa [appendPair_add, appendPair_smul, add_zero, smul_zero, neg_add_cancel, mul_zero,
          show (1 / 2 : ℝ) * (1 + 1) = 1 by norm_num] at hsm
      have he_u : appendPair (0 : EuclideanSpace ℝ (Fin (2 * (m + 1)))) 1 0 ∈ V₀ ⊔ V₁ := by
        have hsm := Submodule.smul_mem _ ((2 * lam)⁻¹) (Submodule.sub_mem _
          (Submodule.mem_sup_right hvec1_mem) (Submodule.mem_sup_left hvec0_mem))
        rwa [appendPair_sub, appendPair_smul, sub_zero, smul_zero, sub_self, mul_zero,
          show (2 * lam)⁻¹ * (lam - -lam) = 1 by field_simp [hlam_pos.ne']; ring] at hsm
      have hlift_mem : ∀ v : EuclideanSpace ℝ (Fin (2 * (m + 1))), appendPair v 0 0 ∈ V₀ ⊔ V₁ := by
        let φL : EuclideanSpace ℝ (Fin (2 * (m + 1))) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin (2 * (m + 2))) :=
          { toFun := fun v ↦ appendPair v 0 0
            map_add' := fun _ _ ↦ by simp [appendPair_add]
            map_smul' := fun _ _ ↦ by simp [appendPair_smul] }
        have hle0 : vectorSpan ℝ (Set.range fun a : joinModelFace0 (m + 1) ↦
            joinSingleDoublePointVertex (m + 1) a.1) ≤ (V₀ ⊔ V₁).comap φL := by
          rw [vectorSpan_def, Submodule.span_le]
          rintro w ⟨p, ⟨⟨⟨q₁, j₁⟩, h₁⟩, rfl⟩, q, ⟨⟨⟨q₂, j₂⟩, h₂⟩, rfl⟩, rfl⟩
          rw [mem_joinModelFace0] at h₁ h₂; dsimp only at h₁ h₂; subst h₁; subst h₂
          change appendPair (joinSingleDoublePointVertex (m + 1) ⟨q₁, 0⟩ -ᵥ
            joinSingleDoublePointVertex (m + 1) ⟨q₂, 0⟩) 0 0 ∈ V₀ ⊔ V₁
          have hmem_step : joinSingleDoublePointVertex (m + 2) ⟨q₁.castSucc, 0⟩ -ᵥ
              joinSingleDoublePointVertex (m + 2) ⟨q₂.castSucc, 0⟩ ∈ V₀ ⊔ V₁ :=
            Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ
              ⟨⟨⟨q₁.castSucc, 0⟩, by simp⟩, rfl⟩ ⟨⟨⟨q₂.castSucc, 0⟩, by simp⟩, rfl⟩)
          let d : ℝ := (if q₁ = 0 ∧ (0 : Fin 3) = 0 then 1 else 0) -
            (if q₂ = 0 ∧ (0 : Fin 3) = 0 then 1 else 0)
          have hdiff : appendPair (joinSingleDoublePointVertex (m + 1) ⟨q₁, 0⟩ -ᵥ
              joinSingleDoublePointVertex (m + 1) ⟨q₂, 0⟩) 0 0 =
              (joinSingleDoublePointVertex (m + 2) ⟨q₁.castSucc, 0⟩ -ᵥ
                joinSingleDoublePointVertex (m + 2) ⟨q₂.castSucc, 0⟩) -
              d • appendPair (0 : EuclideanSpace ℝ (Fin (2 * (m + 1)))) 1 0 := by
            rw [vsub_eq_sub, vsub_eq_sub, joinSingleDoublePointVertex_step_castSucc,
              joinSingleDoublePointVertex_step_castSucc, appendPair_sub, appendPair_smul,
              appendPair_sub, smul_zero, sub_zero, mul_one, mul_zero, sub_self, sub_zero]; simp
          rw [hdiff]
          exact Submodule.sub_mem _ hmem_step (Submodule.smul_mem _ d he_u)
        have hle1 : vectorSpan ℝ (Set.range fun b : joinModelFace1 (m + 1) ↦
            joinSingleDoublePointVertex (m + 1) b.1) ≤ (V₀ ⊔ V₁).comap φL := by
          rw [vectorSpan_def, Submodule.span_le]
          rintro w ⟨p, ⟨⟨⟨q₁, j₁⟩, h₁⟩, rfl⟩, q, ⟨⟨⟨q₂, j₂⟩, h₂⟩, rfl⟩, rfl⟩
          rw [mem_joinModelFace1] at h₁ h₂; dsimp only at h₁ h₂; subst h₁; subst h₂
          change appendPair (joinSingleDoublePointVertex (m + 1) ⟨q₁, 1⟩ -ᵥ
            joinSingleDoublePointVertex (m + 1) ⟨q₂, 1⟩) 0 0 ∈ V₀ ⊔ V₁
          have hmem_step : joinSingleDoublePointVertex (m + 2) ⟨q₁.castSucc, 1⟩ -ᵥ
              joinSingleDoublePointVertex (m + 2) ⟨q₂.castSucc, 1⟩ ∈ V₀ ⊔ V₁ :=
            Submodule.mem_sup_right (vsub_mem_vectorSpan ℝ
              ⟨⟨⟨q₁.castSucc, 1⟩, by simp⟩, rfl⟩ ⟨⟨⟨q₂.castSucc, 1⟩, by simp⟩, rfl⟩)
          have heq : appendPair (joinSingleDoublePointVertex (m + 1) ⟨q₁, 1⟩ -ᵥ
              joinSingleDoublePointVertex (m + 1) ⟨q₂, 1⟩) 0 0 =
              joinSingleDoublePointVertex (m + 2) ⟨q₁.castSucc, 1⟩ -ᵥ
                joinSingleDoublePointVertex (m + 2) ⟨q₂.castSucc, 1⟩ := by
            rw [vsub_eq_sub, vsub_eq_sub, joinSingleDoublePointVertex_step_castSucc,
              joinSingleDoublePointVertex_step_castSucc, appendPair_sub]; simp
          rwa [heq]
        have htop : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin (2 * (m + 1))))) ≤ (V₀ ⊔ V₁).comap φL :=
          htransₙ ▸ sup_le hle0 hle1
        exact fun v ↦ htop (Submodule.mem_top : v ∈ ⊤)
      rw [eq_top_iff]; intro z _
      obtain ⟨v, u, w, rfl⟩ := appendPair_surj z
      have hdecomp : appendPair v u w =
          appendPair v 0 0 +
            u • appendPair (0 : EuclideanSpace ℝ (Fin (2 * (m + 1)))) 1 0 +
            w • appendPair (0 : EuclideanSpace ℝ (Fin (2 * (m + 1)))) 0 1 := by
        rw [appendPair_smul, appendPair_smul, appendPair_add, appendPair_add]; simp
      rw [hdecomp]
      exact Submodule.add_mem _ (Submodule.add_mem _ (hlift_mem v) (Submodule.smul_mem _ u he_u))
        (Submodule.smul_mem _ w he_w)
    exact ⟨x₀, y₀, hx₀_supp, hy₀_supp, hx₀_00, hx₀_map, hy₀_map, huniq, htrans⟩

/-- The recursive affine map `joinSingleDoublePointMap n` (`n ≥ 1`) on `[3]^{*(n+1)}` is affinely
independent on every simplex and has a unique, transverse double point located in the open
interiors of `joinModelFace0 n` and `joinModelFace1 n`. -/
theorem exists_unique_doublePoint_joinSingleDoublePointMap {n : ℕ} (hn : 1 ≤ n) :
    ∃ x₀ y₀ : (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).Realization,
      x₀.1.support = joinModelFace0 n ∧
      y₀.1.support = joinModelFace1 n ∧
      x₀.1 ⟨0, 0⟩ = (2 : ℝ)⁻¹ ^ n ∧
      joinSingleDoublePointMap n x₀ = joinSingleDoublePointCenter n ∧
      joinSingleDoublePointMap n y₀ = joinSingleDoublePointCenter n ∧
      (∀ x y, x ≠ y →
        joinSingleDoublePointMap n x = joinSingleDoublePointMap n y →
        (x = x₀ ∧ y = y₀) ∨ (x = y₀ ∧ y = x₀)) ∧
      (∀ τ ∈ TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3,
        AffineIndependent ℝ (fun a : τ ↦ joinSingleDoublePointVertex n a.1)) ∧
      vectorSpan ℝ (Set.range fun a : joinModelFace0 n ↦
          joinSingleDoublePointVertex n a.1) ⊔
        vectorSpan ℝ (Set.range fun b : joinModelFace1 n ↦
          joinSingleDoublePointVertex n b.1) = ⊤ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨x₀, y₀, hx₀_supp, hy₀_supp, hx₀_00, hx₀_map, hy₀_map, huniq, htrans⟩ :=
    joinSingleDoublePoint_ind m
  have hind : ∀ τ ∈ TauCeti.indexedJoin fun _ : Fin (m + 2) ↦ Fin 3,
      AffineIndependent ℝ (fun a : τ ↦ joinSingleDoublePointVertex (m + 1) a.1) := by
    refine affineIndependent_of_disjoint_doublePoints (joinSingleDoublePointVertex (m + 1)) ?_
    intro x y hne heq
    rcases huniq x y hne heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hx₀_supp, hy₀_supp]; exact disjoint_joinModelFace0_face1 (m + 1)
    · rw [hx₀_supp, hy₀_supp]; exact (disjoint_joinModelFace0_face1 (m + 1)).symm
  exact ⟨x₀, y₀, hx₀_supp, hy₀_supp, hx₀_00, hx₀_map, hy₀_map, huniq, hind, htrans⟩

/-! ### 4. Relabeling to arbitrary disjoint `n`-simplices and Grünbaum embeddability -/

/-- Given distinct `a, b : Fin 3`, construct a permutation of `Fin 3` sending `a ↦ 0` and
`b ↦ 1`. -/
private def equivFin3OfNe {a b : Fin 3} (h : a ≠ b) : Fin 3 ≃ Fin 3 :=
  let c : Fin 3 := if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2
  { toFun := fun j ↦ if j = a then 0 else if j = b then 1 else 2
    invFun := fun k ↦ match k with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c
    left_inv := fun j ↦ by
      revert h; fin_cases a <;> fin_cases b <;> fin_cases j <;> decide
    right_inv := fun k ↦ by
      revert h; fin_cases a <;> fin_cases b <;> fin_cases k <;> decide }

private lemma equivFin3OfNe_fst {a b : Fin 3} (h : a ≠ b) : equivFin3OfNe h a = 0 := by
  simp [equivFin3OfNe]

private lemma equivFin3OfNe_snd {a b : Fin 3} (h : a ≠ b) : equivFin3OfNe h b = 1 := by
  simp [equivFin3OfNe, h.symm]

/-- Relabeled affine single-double-point model of `[3]^{*(n+1)}` for any prescribed pair of
disjoint `n`-simplices `s, s'`. -/
theorem exists_affine_singleDoublePoint_joinComplex {n : ℕ} (hn : 1 ≤ n)
    {s s' : Finset (Σ _ : Fin (n + 1), Fin 3)}
    (hs : s ∈ TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3)
    (hs' : s' ∈ TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3)
    (hcard : s.card = n + 1) (hcard' : s'.card = n + 1)
    (hdisj : Disjoint s s') :
    ∃ (p : (Σ _ : Fin (n + 1), Fin 3) → EuclideanSpace ℝ (Fin (2 * n)))
      (φ : (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).Realization →
        EuclideanSpace ℝ (Fin (2 * n))),
      (∀ x, φ x = ∑ v, x.1 v • p v) ∧
      Continuous φ ∧
      (∀ τ ∈ TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3,
        AffineIndependent ℝ (fun a : τ ↦ p a.1)) ∧
      ∃ x₀ y₀,
        x₀.1.support = s ∧
        y₀.1.support = s' ∧
        φ x₀ = φ y₀ ∧
        (∀ x y, x ≠ y → φ x = φ y → (x = x₀ ∧ y = y₀) ∨ (x = y₀ ∧ y = x₀)) ∧
        vectorSpan ℝ (Set.range fun a : s ↦ p a.1) ⊔
          vectorSpan ℝ (Set.range fun b : s' ↦ p b.1) = ⊤ := by
  have himg_s : s.image Sigma.fst = Finset.univ :=
    Finset.eq_univ_of_card _ (by
      have := TauCeti.card_image_fst_eq_of_mem_indexedJoin hs
      convert this.trans (hcard.trans (Fintype.card_fin _).symm))
  have himg_s' : s'.image Sigma.fst = Finset.univ :=
    Finset.eq_univ_of_card _ (by
      have := TauCeti.card_image_fst_eq_of_mem_indexedJoin hs'
      convert this.trans (hcard'.trans (Fintype.card_fin _).symm))
  have hex_s : ∀ q : Fin (n + 1), ∃ a : Fin 3, (⟨q, a⟩ : Σ _ : Fin (n + 1), Fin 3) ∈ s := fun q ↦ by
    have hq : q ∈ s.image Sigma.fst := himg_s ▸ Finset.mem_univ q
    obtain ⟨⟨q', a⟩, hmem, hq'⟩ := Finset.mem_image.mp hq
    dsimp only at hq'; subst hq'; exact ⟨a, hmem⟩
  have hex_s' : ∀ q : Fin (n + 1), ∃ b : Fin 3, (⟨q, b⟩ : Σ _ : Fin (n + 1), Fin 3) ∈ s' :=
    fun q ↦ by
      have hq : q ∈ s'.image Sigma.fst := himg_s' ▸ Finset.mem_univ q
      obtain ⟨⟨q', b⟩, hmem, hq'⟩ := Finset.mem_image.mp hq
      dsimp only at hq'; subst hq'; exact ⟨b, hmem⟩
  let a : Fin (n + 1) → Fin 3 := fun q ↦ (hex_s q).choose
  let b : Fin (n + 1) → Fin 3 := fun q ↦ (hex_s' q).choose
  have ha_mem : ∀ q, (⟨q, a q⟩ : Σ _ : Fin (n + 1), Fin 3) ∈ s := fun q ↦ (hex_s q).choose_spec
  have hb_mem : ∀ q, (⟨q, b q⟩ : Σ _ : Fin (n + 1), Fin 3) ∈ s' := fun q ↦ (hex_s' q).choose_spec
  have hab_ne : ∀ q, a q ≠ b q := fun q h ↦ by
    have h1 : (⟨q, a q⟩ : Σ _ : Fin (n + 1), Fin 3) ∈ s' := h ▸ hb_mem q
    exact Finset.disjoint_left.mp hdisj (ha_mem q) h1
  let σ : Fin (n + 1) → (Fin 3 ≃ Fin 3) := fun q ↦ equivFin3OfNe (hab_ne q)
  let e : (Σ _ : Fin (n + 1), Fin 3) ≃ (Σ _ : Fin (n + 1), Fin 3) :=
    Equiv.sigmaCongrRight σ
  have hface_img : ∀ (t : Finset (Σ _ : Fin (n + 1), Fin 3))
      (ht : t ∈ TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3)
      (c : Fin (n + 1) → Fin 3) (hc : ∀ q, (⟨q, c q⟩ : Σ _ : Fin (n + 1), Fin 3) ∈ t)
      (j₀ : Fin 3) (hσ : ∀ q, σ q (c q) = j₀),
      t.image e = Finset.univ.image fun q : Fin (n + 1) ↦ (⟨q, j₀⟩ : Σ _ : Fin (n + 1), Fin 3) := by
    intro t ht c hc j₀ hσ
    ext ⟨q, j⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨q', k⟩, hmem, heq⟩
      have hfst : q' = q := by simpa [e] using congrArg Sigma.fst heq
      subst hfst
      have hkeq : k = c q' := by
        simpa using TauCeti.eq_of_mem_indexedJoin ht hmem (hc q') rfl
      subst hkeq
      have hj : σ q' (c q') = j := by simpa [e] using heq
      exact ⟨q', by rw [← hj, hσ]⟩
    · rintro ⟨q', heq⟩
      have hfst : q' = q := by simpa using congrArg Sigma.fst heq
      subst hfst
      have hj : j₀ = j := by simpa using heq
      subst hj
      exact ⟨⟨q', c q'⟩, hc q', by simp [e, hσ]⟩
  have he_s : s.image e = joinModelFace0 n :=
    hface_img s hs a ha_mem 0 (fun q ↦ equivFin3OfNe_fst (hab_ne q))
  have he_s' : s'.image e = joinModelFace1 n :=
    hface_img s' hs' b hb_mem 1 (fun q ↦ equivFin3OfNe_snd (hab_ne q))
  have hmap_face : ∀ (e' : (Σ _ : Fin (n + 1), Fin 3) ≃ (Σ _ : Fin (n + 1), Fin 3)),
      (∀ v, (e' v).1 = v.1) →
      ∀ τ ∈ TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3,
        τ.image e' ∈ TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3 := fun e' he' τ hτ ↦ by
    rw [TauCeti.mem_indexedJoin_iff] at hτ ⊢
    refine ⟨hτ.1.image _, fun u hu v hv hfst ↦ ?_⟩
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    exact congrArg e' (hτ.2 hu' hv' (by simpa [he'] using hfst))
  let f : PreAbstractSimplicialComplex.SimplicialMap
      (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).toPreAbstractSimplicialComplex
      (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).toPreAbstractSimplicialComplex :=
    ⟨e, hmap_face e (fun _ ↦ rfl)⟩
  let g : PreAbstractSimplicialComplex.SimplicialMap
      (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).toPreAbstractSimplicialComplex
      (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).toPreAbstractSimplicialComplex :=
    ⟨e.symm, hmap_face e.symm (fun _ ↦ rfl)⟩
  have hgf : g.comp f = PreAbstractSimplicialComplex.SimplicialMap.id _ :=
    PreAbstractSimplicialComplex.SimplicialMap.ext (funext fun v ↦ by
      change (g.comp f) v = PreAbstractSimplicialComplex.SimplicialMap.id _ v
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        PreAbstractSimplicialComplex.SimplicialMap.id_apply]
      exact e.symm_apply_apply v)
  have hfg : f.comp g = PreAbstractSimplicialComplex.SimplicialMap.id _ :=
    PreAbstractSimplicialComplex.SimplicialMap.ext (funext fun v ↦ by
      change (f.comp g) v = PreAbstractSimplicialComplex.SimplicialMap.id _ v
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        PreAbstractSimplicialComplex.SimplicialMap.id_apply]
      exact e.apply_symm_apply v)
  let H := PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph f g hgf hfg
  let p : (Σ _ : Fin (n + 1), Fin 3) → EuclideanSpace ℝ (Fin (2 * n)) :=
    fun v ↦ joinSingleDoublePointVertex n (e v)
  let φ : (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).Realization →
      EuclideanSpace ℝ (Fin (2 * n)) := fun x ↦ ∑ v, x.1 v • p v
  have hφ_comp : ∀ x, φ x = joinSingleDoublePointMap n (H x) := fun x ↦ by
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_apply,
      joinSingleDoublePointMap_def]
    exact (affineExtension_comp_simplicialMap e f (fun ⟨_, _⟩ ↦ rfl) _ x).symm
  obtain ⟨xStar, yStar, hxStar_supp, hyStar_supp, _, hxStar_map, hyStar_map,
      huniqStar, hindStar, htransStar⟩ := exists_unique_doublePoint_joinSingleDoublePointMap hn
  have hsupp_pull : ∀ (z : (TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3).Realization)
      (t u : Finset (Σ _ : Fin (n + 1), Fin 3)),
      z.1.support = u → t.image e = u → (H.symm z).1.support = t := fun z t u hz ht ↦ by
    have hsupp : (H (H.symm z)).1.support = (H.symm z).1.support.image e := by
      rw [PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_apply]; simp [f]
    rw [H.apply_symm_apply] at hsupp
    exact Finset.image_injective e.injective ((hsupp.symm.trans hz).trans ht.symm)
  have hrange_eq : ∀ (t u : Finset (Σ _ : Fin (n + 1), Fin 3)), t.image e = u →
      (Set.range fun a : t ↦ p a.1) =
        Set.range fun a : u ↦ joinSingleDoublePointVertex n a.1 := fun t u ht ↦ by
    ext v; simp only [Set.mem_range, Subtype.exists, p]
    exact ⟨by rintro ⟨w, hw, rfl⟩; exact ⟨e w, ht ▸ Finset.mem_image_of_mem e hw, rfl⟩,
      by rintro ⟨w, hw, rfl⟩; rw [← ht] at hw
         obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw; exact ⟨w', hw', rfl⟩⟩
  refine ⟨p, φ, fun _ ↦ rfl, continuous_affineExtension p, ?_, H.symm xStar, H.symm yStar,
    hsupp_pull xStar s (joinModelFace0 n) hxStar_supp he_s,
    hsupp_pull yStar s' (joinModelFace1 n) hyStar_supp he_s',
    by rw [hφ_comp, hφ_comp, H.apply_symm_apply, H.apply_symm_apply, hxStar_map, hyStar_map],
    ?_, by rw [hrange_eq s _ he_s, hrange_eq s' _ he_s']; exact htransStar⟩
  · intro τ hτ
    have hτe : τ.image e ∈ TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3 := by
      simpa [f, e] using f.map_face hτ
    let emb : ↥τ ↪ ↥(τ.image e) :=
      ⟨fun a ↦ ⟨e a.1, Finset.mem_image_of_mem e a.2⟩,
        fun a b hab ↦ Subtype.ext (e.injective (congrArg Subtype.val hab))⟩
    exact (hindStar (τ.image e) hτe).comp_embedding emb
  · intro x y hne heq
    rw [hφ_comp, hφ_comp] at heq
    rcases huniqStar (H x) (H y) (fun h ↦ hne (H.injective h)) heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · left; exact ⟨H.injective (by simp [hx]), H.injective (by simp [hy])⟩
    · right; exact ⟨H.injective (by simp [hx]), H.injective (by simp [hy])⟩

/-- Grünbaum embeddability for `[3]^{*(n+1)}`: every proper subcomplex admits a simplex-wise
affine topological embedding into `ℝ^{2n}`. -/
theorem exists_affine_isEmbedding_of_lt_joinComplex {n : ℕ} (hn : 1 ≤ n)
    {N : AbstractSimplicialComplex (Σ _ : Fin (n + 1), Fin 3)}
    (hN : N < TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3) :
    ∃ (p : (Σ _ : Fin (n + 1), Fin 3) → EuclideanSpace ℝ (Fin (2 * n)))
      (f : N.Realization → EuclideanSpace ℝ (Fin (2 * n))),
      (∀ x, f x = ∑ v, x.1 v • p v) ∧ Topology.IsEmbedding f := by
  let K := TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3
  have hle : N ≤ K := le_of_lt hN
  obtain ⟨τ, hτK, hτN⟩ : ∃ τ ∈ K, τ ∉ N := by
    by_contra hall; push Not at hall; exact (ne_of_lt hN) (le_antisymm hle hall)
  classical
  let chooseVal : Fin (n + 1) → Fin 3 := fun q ↦
    if h : ∃ j : Fin 3, (⟨q, j⟩ : Σ _ : Fin (n + 1), Fin 3) ∈ τ then h.choose else 0
  let mkFace : (Fin (n + 1) → Fin 3) → Finset (Σ _ : Fin (n + 1), Fin 3) := fun g ↦
    Finset.univ.image fun q : Fin (n + 1) ↦ (⟨q, g q⟩ : Σ _ : Fin (n + 1), Fin 3)
  have hmk_card : ∀ g, (mkFace g).card = n + 1 := fun g ↦ by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by simpa using congrArg Sigma.fst h),
      Finset.card_univ, Fintype.card_fin]
  have hmk_mem : ∀ g, mkFace g ∈ K := fun g ↦ by
    rw [TauCeti.mem_indexedJoin_iff]
    refine ⟨by rw [← Finset.card_pos, hmk_card]; omega, fun u hu v hv hfst ↦ ?_⟩
    obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    dsimp only at hfst; subst hfst; rfl
  let s := mkFace chooseVal
  let s' := mkFace (fun q ↦ chooseVal q + 1)
  have hτ_sub : τ ⊆ s := by
    rintro ⟨q, j⟩ hmem
    have hex : ∃ j' : Fin 3, (⟨q, j'⟩ : Σ _ : Fin (n + 1), Fin 3) ∈ τ := ⟨j, hmem⟩
    have hc : (⟨q, chooseVal q⟩ : Σ _ : Fin (n + 1), Fin 3) ∈ τ := by
      simp only [chooseVal, hex, ↓reduceDIte]; exact hex.choose_spec
    rw [TauCeti.eq_of_mem_indexedJoin hτK hmem hc rfl]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ q)
  have hdisj : Disjoint s s' := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨q₂, _, heq⟩ := Finset.mem_image.mp h2
    have hfst : q₂ = q₁ := by simpa using congrArg Sigma.fst heq
    subst hfst; simp at heq
  have hs_notN : s ∉ N := fun hsN ↦
    hτN ((N.isRelLowerSet_faces hsN).2 hτ_sub (K.isRelLowerSet_faces hτK).1)
  obtain ⟨p, φ, hφ_aff, hφ_cont, _, x₀, y₀, hx₀_supp, _, _, huniq, _⟩ :=
    exists_affine_singleDoublePoint_joinComplex hn (hmk_mem _) (hmk_mem _) (hmk_card _)
      (hmk_card _) hdisj
  refine ⟨p, φ ∘ AbstractSimplicialComplex.realizationMap hle, fun x ↦ ?_,
    isEmbedding_of_avoid_unique_doublePoint hle φ hφ_cont (hx₀_supp ▸ hs_notN) huniq⟩
  simp [hφ_aff, AbstractSimplicialComplex.realizationMap_val]

/-- Every proper subcomplex of `[3]^{*(n+1)}` (`n ≥ 1`) embeds topologically into `ℝ^{2n}`. -/
theorem exists_isEmbedding_of_lt_joinComplex {n : ℕ} (hn : 1 ≤ n)
    {N : AbstractSimplicialComplex (Σ _ : Fin (n + 1), Fin 3)}
    (hN : N < TauCeti.indexedJoin fun _ : Fin (n + 1) ↦ Fin 3) :
    ∃ f : N.Realization → EuclideanSpace ℝ (Fin (2 * n)), Topology.IsEmbedding f := by
  obtain ⟨_, f, _, hf⟩ := exists_affine_isEmbedding_of_lt_joinComplex hn hN
  exact ⟨f, hf⟩

end JoinComplexModel

end AlgebraicTopology
