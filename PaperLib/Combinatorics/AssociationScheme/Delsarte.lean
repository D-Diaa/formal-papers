module

public import PaperLib.Combinatorics.AssociationScheme.Eigenmatrix
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Delsarte Inner Distributions, MacWilliams Positivity, and Linear Programming Bounds

This module develops Delsarte's inner distribution and MacWilliams transform on finite commutative
association schemes, Delsarte's linear programming and clique--coclique bounds, formally self-dual
and additive translation schemes, and constant-relation and two-relation Delsarte upper bounds:

1. **Inner distributions and MacWilliams positivity**: `AssociationScheme.innerDist`
   ($a_i(Y) = |Y|^{-1} \mathbf{1}_Y^{\mathsf{T}} A_i \mathbf{1}_Y$),
   `AssociationScheme.macWilliamsTransform` ($(a(Y) Q)_j = \sum_i a_i(Y) Q_{i, j}$),
   `AssociationScheme.IsSchemeCode`, inner distribution sum identities ($a_{i_0}(Y) = 1$,
   $\sum_i a_i(Y) = |Y|$, $(a(Y) Q)_{j_0} = |Y|$), and the spectral positivity identity
   $(a(Y) Q)_j = |X| / |Y| \cdot \|E_j \mathbf{1}_Y\|_2^2 \in \mathbb{R}_{\ge 0}$.
2. **Delsarte linear programming and clique--coclique bounds**: `delsarte_lp_bound`
   ($|C| \le \sum_j \alpha_j m_j$) and `clique_coclique_bound` ($|C| \cdot |D| \le |X|$, with
   exact equality characterization $(a(C) Q)_j (a(D) Q)_j = 0$ for all $j \ne j_0$).
3. **Formally self-dual and additive translation schemes**:
   `IsAssociationScheme.IsPrimitiveIdempotentBasis.IsFormallySelfDual` ($P = Q$), real reciprocity
   $k_j P_{j, i} = k_i P_{i, j}$ and $P_{j, i} / k_i = P_{i, j} / k_j$, and
   `AssociationScheme.translationSchemeAdj` on finite additive abelian groups with symmetric
   nondegenerate bicharacter self-duality.
4. **One-relation and two-relation Delsarte bounds**: unconditional (no `Y.Nonempty` hypothesis)
   constant-relation bound $|Y| \le 1 - m_j / \mathrm{Re}(Q_{k, j})$ (and self-dual forms
   $|Y| \le 1 - k_i / P_{k, i} = 1 - k_k / P_{i, k}$), and two-relation bound with quantitative
   slack in $a_{k_1}(Y)$ and equality forcing $a_{k_1}(Y) = 0$ and constant relation $k_2$.
5. **Concrete witnesses**: positive and negative `IsSchemeCode` witnesses, self-duality of
   `completeSchemeAdj` and `cycleFourSchemeAdj`, and tight one- and two-relation bound evaluations
   on `cycleFourSchemeAdj`.

## Main declarations

* `AssociationScheme.innerDist`, `AssociationScheme.macWilliamsTransform`,
  `AssociationScheme.IsSchemeCode`: inner distribution, MacWilliams transform, and $M$-codes.
* `IsAssociationScheme.innerDist_i₀`, `IsAssociationScheme.sum_innerDist`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.macWilliamsTransform_j₀`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.macWilliamsTransform_eq_norm_sq`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.re_macWilliamsTransform_nonneg`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.im_macWilliamsTransform_eq_zero`: inner
  distribution identities and MacWilliams positivity.
* `IsAssociationScheme.IsPrimitiveIdempotentBasis.delsarte_lp_bound`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.clique_coclique_bound`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.clique_coclique_eq_iff`: Delsarte LP and
  clique--coclique bounds.
* `IsAssociationScheme.IsPrimitiveIdempotentBasis.IsFormallySelfDual`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.IsFormallySelfDual.reciprocity_real`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.IsFormallySelfDual.div_valency_symm`,
  `AssociationScheme.translationSchemeAdj`, `AssociationScheme.translationSchemeIdempotent`,
  `AssociationScheme.isPrimitiveIdempotentBasis_translationScheme`: self-dual and translation
  schemes.
* `IsAssociationScheme.IsPrimitiveIdempotentBasis.ncard_le_one_sub_div_of_constant_rel`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.IsFormallySelfDual.ncard_le_one_sub_div`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.IsFormallySelfDual.ncard_le_one_sub_div_swap`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.ncard_le_two_rel_sub`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.ncard_le_two_rel`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.innerDist_eq_zero_of_two_rel_eq`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.rel_second_of_two_rel_eq`: one-relation and
  two-relation Delsarte bounds without `Y.Nonempty` extra hypotheses.
-/

@[expose] public section

open scoped Matrix
open AssociationScheme

section InnerDistributionDefs

namespace AssociationScheme

/-- The inner distribution $a_i(Y) = |Y|^{-1} \sum_{x, y \in Y} \mathbf{1}_{A_i(x, y) = 1}$
of a subset $Y \subseteq X$ (taking value $0$ on $Y = \emptyset$). -/
noncomputable def innerDist {X I : Type*} [Fintype X] (A : I → Matrix X X ℂ)
    (Y : Set X) (i : I) : ℝ :=
  @dite ℝ Y.Nonempty (Classical.propDecidable _)
    (fun _ ↦ ((@Finset.filter (X × X) (fun p ↦ p.1 ∈ Y ∧ p.2 ∈ Y ∧ A i p.1 p.2 = 1)
      (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) / (Y.ncard : ℝ))
    (fun _ ↦ 0)

/-- Definitional unfolding of `AssociationScheme.innerDist`. -/
lemma innerDist_def {X I : Type*} [Fintype X] (A : I → Matrix X X ℂ) (Y : Set X) (i : I) :
    innerDist A Y i = @dite ℝ Y.Nonempty (Classical.propDecidable _)
      (fun _ ↦ ((@Finset.filter (X × X) (fun p ↦ p.1 ∈ Y ∧ p.2 ∈ Y ∧ A i p.1 p.2 = 1)
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) / (Y.ncard : ℝ))
      (fun _ ↦ 0) := rfl

/-- The inner distribution of the empty set vanishes. -/
@[simp, grind =] lemma innerDist_empty {X I : Type*} [Fintype X] (A : I → Matrix X X ℂ) (i : I) :
    innerDist A ∅ i = 0 := by simp [innerDist_def]

/-- Every inner distribution entry $a_i(Y)$ is nonnegative. -/
lemma innerDist_nonneg {X I : Type*} [Fintype X] (A : I → Matrix X X ℂ) (Y : Set X) (i : I) :
    0 ≤ innerDist A Y i := by
  rw [innerDist_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- Explicit pair-count formula for `innerDist A Y i` on a nonempty subset `Y`. -/
lemma innerDist_of_nonempty {X I : Type*} [Fintype X] (A : I → Matrix X X ℂ) {Y : Set X}
    (hY : Y.Nonempty) (i : I) [DecidablePred fun p : X × X ↦ p.1 ∈ Y ∧ p.2 ∈ Y ∧ A i p.1 p.2 = 1] :
    innerDist A Y i =
      ((Finset.univ.filter fun p : X × X ↦ p.1 ∈ Y ∧ p.2 ∈ Y ∧ A i p.1 p.2 = 1).card : ℝ) /
        (Y.ncard : ℝ) := by
  rw [innerDist_def, dite_eq_left hY]
  have hfilt : @Finset.filter (X × X) (fun p ↦ p.1 ∈ Y ∧ p.2 ∈ Y ∧ A i p.1 p.2 = 1)
      (fun _ ↦ Classical.propDecidable _) Finset.univ =
      Finset.univ.filter fun p : X × X ↦ p.1 ∈ Y ∧ p.2 ∈ Y ∧ A i p.1 p.2 = 1 := by
    ext p; simp
  rw [hfilt]

/-- The MacWilliams transform $(a(Y) Q)_j = \sum_{i \in I} a_i(Y) Q_{i, j}$. -/
noncomputable def macWilliamsTransform {X I J : Type*} [Fintype X] [Fintype I]
    (A : I → Matrix X X ℂ) (E : J → Matrix X X ℂ) (Y : Set X) (j : J) : ℂ :=
  ∑ i, (innerDist A Y i : ℂ) * secondEigenmatrix A E i j

/-- Definitional unfolding of `AssociationScheme.macWilliamsTransform`. -/
lemma macWilliamsTransform_def {X I J : Type*} [Fintype X] [Fintype I]
    (A : I → Matrix X X ℂ) (E : J → Matrix X X ℂ) (Y : Set X) (j : J) :
    macWilliamsTransform A E Y j = ∑ i, (innerDist A Y i : ℂ) * secondEigenmatrix A E i j := rfl

/-- Evaluation of `AssociationScheme.macWilliamsTransform` on the empty set is `0`. -/
@[simp, grind =] lemma macWilliamsTransform_empty {X I J : Type*} [Fintype X] [Fintype I]
    (A : I → Matrix X X ℂ) (E : J → Matrix X X ℂ) (j : J) :
    macWilliamsTransform A E ∅ j = 0 := by simp [macWilliamsTransform_def]

/-- An $M$-code in an association scheme $(A_i)_{i \in I}$ (with $M \subseteq I \setminus \{i_0\}$)
is a nonempty subset $C \subseteq X$ such that no pair of elements of $C$ lies in a relation
outside $\{i_0\} \cup M$. -/
def IsSchemeCode {X I : Type*} (i₀ : I) (A : I → Matrix X X ℂ) (M : Set I) (C : Set X) : Prop :=
  C.Nonempty ∧ ∀ i, i ≠ i₀ → i ∉ M → ∀ x ∈ C, ∀ y ∈ C, A i x y ≠ 1

/-- Unfolding characterization of `AssociationScheme.IsSchemeCode`. -/
@[simp, grind =] lemma isSchemeCode_iff {X I : Type*} {i₀ : I} {A : I → Matrix X X ℂ}
    {M : Set I} {C : Set X} :
    IsSchemeCode i₀ A M C ↔
      C.Nonempty ∧ ∀ i, i ≠ i₀ → i ∉ M → ∀ x ∈ C, ∀ y ∈ C, A i x y ≠ 1 := Iff.rfl

/-- On an $M$-code $C$, $a_i(C) = 0$ for every $i \notin \{i_0\} \cup M$. -/
lemma IsSchemeCode.innerDist_eq_zero {X I : Type*} [Fintype X] {i₀ : I} {A : I → Matrix X X ℂ}
    {M : Set I} {C : Set X} (hC : IsSchemeCode i₀ A M C) {i : I} (hi₀ : i ≠ i₀) (hiM : i ∉ M) :
    innerDist A C i = 0 := by
  classical
  rw [innerDist_of_nonempty A hC.1 i]
  have hemp : (Finset.univ.filter fun p : X × X ↦ p.1 ∈ C ∧ p.2 ∈ C ∧ A i p.1 p.2 = 1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ _ ⟨hx, hy, hA⟩
    exact hC.2 i hi₀ hiM x hx y hy hA
  simp [hemp]

/-- Conversely, for a nonempty subset $C \subseteq X$, $a_i(C) = 0$ forces no pair in $C \times C$
to lie in relation $i$. -/
lemma apply_ne_one_of_innerDist_eq_zero {X I : Type*} [Fintype X] {A : I → Matrix X X ℂ}
    {Y : Set X} (hY : Y.Nonempty) {i : I} (h0 : innerDist A Y i = 0)
    {x y : X} (hx : x ∈ Y) (hy : y ∈ Y) : A i x y ≠ 1 := by
  classical
  rw [innerDist_of_nonempty A hY i] at h0
  have hcard_pos : (0 : ℝ) < (Y.ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite Y)).mpr hY)
  have hnum0 : ((Finset.univ.filter fun p : X × X ↦ p.1 ∈ Y ∧ p.2 ∈ Y ∧ A i p.1 p.2 = 1).card : ℝ) =
      0 := (div_eq_zero_iff.mp h0).resolve_right hcard_pos.ne'
  have hemp : (Finset.univ.filter fun p : X × X ↦ p.1 ∈ Y ∧ p.2 ∈ Y ∧ A i p.1 p.2 = 1) = ∅ :=
    Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hnum0)
  intro h1
  exact Finset.notMem_empty (x, y) (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hy, h1⟩)

end AssociationScheme

end InnerDistributionDefs

section MacWilliamsAndLP

variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I] [Fintype J] [DecidableEq J]
  {i₀ : I} {A : I → Matrix X X ℂ} {hA : IsAssociationScheme i₀ A} {j₀ : J} {E : J → Matrix X X ℂ}

namespace IsAssociationScheme

/-- Quadratic-form identity: $\sum_{x, y \in X} \mathbf{1}_Y(x) A_i(x, y) \mathbf{1}_Y(y) =
|Y| a_i(Y)$. -/
lemma indicator_dotProduct_mulVec (hA : IsAssociationScheme i₀ A) (Y : Set X) (i : I) :
    (fun x ↦ @ite ℂ (x ∈ Y) (Classical.propDecidable _) 1 0) ⬝ᵥ
      (A i *ᵥ fun x ↦ @ite ℂ (x ∈ Y) (Classical.propDecidable _) 1 0) =
      (((Y.ncard : ℝ) * innerDist A Y i : ℝ) : ℂ) := by
  classical
  set v : X → ℂ := fun x ↦ @ite ℂ (x ∈ Y) (Classical.propDecidable _) 1 0
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · simp [v, dotProduct, Matrix.mulVec]
  · have hcard_pos : (0 : ℝ) < (Y.ncard : ℝ) :=
      Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite Y)).mpr hY)
    rw [innerDist_of_nonempty A hY i, mul_div_cancel₀ _ hcard_pos.ne']
    have hsum : v ⬝ᵥ (A i *ᵥ v) =
        ∑ p : X × X, v p.1 * A i p.1 p.2 * v p.2 := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hsum]
    have hterm : ∀ p : X × X, v p.1 * A i p.1 p.2 * v p.2 =
        if p.1 ∈ Y ∧ p.2 ∈ Y ∧ A i p.1 p.2 = 1 then (1 : ℂ) else 0 := fun ⟨x, y⟩ ↦ by
      dsimp only [v]
      by_cases hx : x ∈ Y <;> by_cases hy : y ∈ Y
      · rcases hA.isZeroOneMatrix i x y with hval | hval <;> simp [hx, hy, hval]
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]
    simp_rw [hterm, Finset.sum_boole]
    simp

/-- For every nonempty $Y \subseteq X$, $a_{i_0}(Y) = 1$. -/
lemma innerDist_i₀ (hA : IsAssociationScheme i₀ A) {Y : Set X} (hY : Y.Nonempty) :
    innerDist A Y i₀ = 1 := by
  classical
  have hcard_pos : (0 : ℝ) < (Y.ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite Y)).mpr hY)
  have hq := hA.indicator_dotProduct_mulVec Y i₀
  rw [hA.apply_i₀, Matrix.one_mulVec] at hq
  have hlhs : (fun x : X ↦ @ite ℂ (x ∈ Y) (Classical.propDecidable _) 1 0) ⬝ᵥ
      (fun x : X ↦ @ite ℂ (x ∈ Y) (Classical.propDecidable _) 1 0) = (Y.ncard : ℂ) := by
    simp only [dotProduct]
    have hterm : ∀ x : X, (@ite ℂ (x ∈ Y) (Classical.propDecidable _) 1 0) *
        (@ite ℂ (x ∈ Y) (Classical.propDecidable _) 1 0) =
        if x ∈ Y then (1 : ℂ) else 0 := fun x ↦ by by_cases hx : x ∈ Y <;> simp [hx]
    simp_rw [hterm, Finset.sum_boole]
    have hcard : (Finset.univ.filter fun x : X ↦ x ∈ Y).card = Y.ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1; ext x; simp
    rw [hcard]
  rw [hlhs] at hq
  have hreal : (Y.ncard : ℝ) = (Y.ncard : ℝ) * innerDist A Y i₀ := by exact_mod_cast hq
  exact mul_left_cancel₀ hcard_pos.ne' (by linarith)

/-- For every subset $Y \subseteq X$, $\sum_{i \in I} a_i(Y) = |Y|$. -/
lemma sum_innerDist (hA : IsAssociationScheme i₀ A) (Y : Set X) :
    ∑ i, innerDist A Y i = (Y.ncard : ℝ) := by
  classical
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · simp
  · have hcard_pos : (0 : ℝ) < (Y.ncard : ℝ) :=
      Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite Y)).mpr hY)
    let v : X → ℂ := fun x ↦ @ite ℂ (x ∈ Y) (Classical.propDecidable _) 1 0
    have hsum_v : ∑ x : X, v x = (Y.ncard : ℂ) := by
      have hterm : ∀ x : X, v x = if x ∈ Y then (1 : ℂ) else 0 := fun x ↦ by
        by_cases hx : x ∈ Y <;> simp [v, hx]
      simp_rw [hterm, Finset.sum_boole]
      have hcard : (Finset.univ.filter fun x : X ↦ x ∈ Y).card = Y.ncard := by
        rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
      rw [hcard]
    have hlhs : v ⬝ᵥ (allOnes X ℂ *ᵥ v) = (Y.ncard : ℂ) * (Y.ncard : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, allOnes_apply, one_mul, ← Finset.sum_mul, hsum_v]
    have hrhs : v ⬝ᵥ (allOnes X ℂ *ᵥ v) = (((Y.ncard : ℝ) * ∑ i, innerDist A Y i : ℝ) : ℂ) := by
      rw [← hA.sum_eq_allOnes, Matrix.sum_mulVec, dotProduct_sum]
      have hterm : ∀ i : I, v ⬝ᵥ (A i *ᵥ v) = (((Y.ncard : ℝ) * innerDist A Y i : ℝ) : ℂ) :=
        fun i ↦ hA.indicator_dotProduct_mulVec Y i
      simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.mul_sum]
    have hreal : (Y.ncard : ℝ) * (Y.ncard : ℝ) = (Y.ncard : ℝ) * ∑ i, innerDist A Y i := by
      exact_mod_cast hlhs.symm.trans hrhs
    exact (mul_left_cancel₀ hcard_pos.ne' hreal).symm

namespace IsPrimitiveIdempotentBasis

/-- The trivial MacWilliams entry equals $|Y|$: $(a(Y) Q)_{j_0} = |Y|$. -/
lemma macWilliamsTransform_j₀ (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (Y : Set X) :
    macWilliamsTransform A E Y j₀ = (Y.ncard : ℂ) := by
  rw [macWilliamsTransform_def]
  simp_rw [hE.secondEigenmatrix_j₀, mul_one, ← Complex.ofReal_sum, hA.sum_innerDist]
  simp

/-- **MacWilliams spectral identity**: for every nonempty $Y \subseteq X$ and $j \in J$,
$(a(Y) Q)_j = \frac{|X|}{|Y|} \|E_j \mathbf{1}_Y\|_2^2$. -/
theorem macWilliamsTransform_eq_norm_sq (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    {Y : Set X} (hY : Y.Nonempty) (j : J) :
    macWilliamsTransform A E Y j =
      (((Fintype.card X : ℝ) / (Y.ncard : ℝ)) *
        ‖WithLp.toLp 2
          (E j *ᵥ fun x ↦ @ite ℂ (x ∈ Y) (Classical.propDecidable _) 1 0)‖ ^ 2 : ℝ) := by
  set v : X → ℂ := fun x ↦ @ite ℂ (x ∈ Y) (Classical.propDecidable _) 1 0
  have hcardY_pos : (0 : ℝ) < (Y.ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite Y)).mpr hY)
  have hcardX_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
  have hv_star : star v = v := funext fun x ↦ by
    by_cases hx : x ∈ Y <;> simp [v, hx]
  have hnorm_eq : ((‖WithLp.toLp 2 (E j *ᵥ v)‖ ^ 2 : ℝ) : ℂ) = v ⬝ᵥ (E j *ᵥ v) := by
    have hinner : ((‖WithLp.toLp 2 (E j *ᵥ v)‖ ^ 2 : ℝ) : ℂ) =
        @inner ℂ _ _ (WithLp.toLp 2 (E j *ᵥ v)) (WithLp.toLp 2 (E j *ᵥ v)) := by
      rw [Complex.ofReal_pow]
      exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 (E j *ᵥ v))).symm
    rw [hinner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, WithLp.ofLp_toLp,
      Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
    have hEE : (E j)ᴴ * E j = E j := by
      calc (E j)ᴴ * E j = E j * E j := by rw [(hE.isHermitian j).eq]
        _ = E j := hE.mul_self j
    rw [Matrix.mulVec_mulVec, hEE, hv_star]
  have hquad : v ⬝ᵥ (E j *ᵥ v) =
      ((Fintype.card X : ℂ)⁻¹) * (Y.ncard : ℂ) * macWilliamsTransform A E Y j := by
    rw [hE.idempotent_eq_sum_secondEigenmatrix j, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.sum_mulVec, dotProduct_sum, macWilliamsTransform_def, Finset.mul_sum]
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hA.indicator_dotProduct_mulVec Y i]; push_cast; ring
  rw [Complex.ofReal_mul, hnorm_eq, hquad]
  have hcardY_ne : (Y.ncard : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by exact_mod_cast hcardY_pos.ne')
  push_cast
  field_simp [hcardX_ne, hcardY_ne]

/-- Every entry of the MacWilliams transform $(a(Y) Q)_j$ is purely real. -/
lemma im_macWilliamsTransform_eq_zero (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    (Y : Set X) (j : J) : (macWilliamsTransform A E Y j).im = 0 := by
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · simp
  · rw [hE.macWilliamsTransform_eq_norm_sq hY j, Complex.ofReal_im]

/-- **Delsarte--MacWilliams positivity**: $\mathrm{Re}((a(Y) Q)_j) \ge 0$ for every subset
$Y \subseteq X$ and every $j \in J$. -/
theorem re_macWilliamsTransform_nonneg (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    (Y : Set X) (j : J) : 0 ≤ (macWilliamsTransform A E Y j).re := by
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · simp
  · rw [hE.macWilliamsTransform_eq_norm_sq hY j, Complex.ofReal_re]
    positivity

/-- **Delsarte linear programming bound**: if $C \subseteq X$ is an $M$-code and
$\alpha : J \to \mathbb{R}_{\ge 0}$ satisfies $\alpha_{j_0} = 1$ and
$\mathrm{Re}\bigl(\sum_{j \in J} \alpha_j Q_{i, j}\bigr) \le 0$ for all $i \in M$, then
$|C| \le \sum_{j \in J} \alpha_j m_j$. -/
theorem delsarte_lp_bound (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    {M : Set I} {C : Set X} (hC : IsSchemeCode i₀ A M C)
    {α : J → ℝ} (hα_nonneg : ∀ j, 0 ≤ α j) (hα₀ : α j₀ = 1)
    (hα_le : ∀ i ∈ M, (∑ j, (α j : ℂ) * secondEigenmatrix A E i j).re ≤ 0) :
    (C.ncard : ℝ) ≤ ∑ j, α j * (AssociationScheme.multiplicity (E j) : ℝ) := by
  classical
  have h1 : (C.ncard : ℝ) ≤ ∑ j, α j * (macWilliamsTransform A E C j).re := by
    have hle := Finset.single_le_sum
      (f := fun j ↦ α j * (macWilliamsTransform A E C j).re)
      (fun j _ ↦ mul_nonneg (hα_nonneg j) (hE.re_macWilliamsTransform_nonneg C j))
      (Finset.mem_univ j₀)
    simpa [hα₀, hE.macWilliamsTransform_j₀] using hle
  have h2 : ∑ j, α j * (macWilliamsTransform A E C j).re =
      ∑ i, innerDist A C i * (∑ j, (α j : ℂ) * secondEigenmatrix A E i j).re := by
    simp only [macWilliamsTransform_def, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h3 : ∑ i, innerDist A C i * (∑ j, (α j : ℂ) * secondEigenmatrix A E i j).re ≤
      innerDist A C i₀ * (∑ j, (α j : ℂ) * secondEigenmatrix A E i₀ j).re := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrest : ∑ i ∈ Finset.univ.erase i₀,
        innerDist A C i * (∑ j, (α j : ℂ) * secondEigenmatrix A E i j).re ≤ 0 := by
      refine Finset.sum_nonpos fun i hi ↦ ?_
      have hi₀ : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      by_cases hiM : i ∈ M
      · exact mul_nonpos_of_nonneg_of_nonpos (innerDist_nonneg A C i) (hα_le i hiM)
      · rw [hC.innerDist_eq_zero hi₀ hiM, zero_mul]
    linarith
  have hi₀_eval : innerDist A C i₀ * (∑ j, (α j : ℂ) * secondEigenmatrix A E i₀ j).re =
      ∑ j, α j * (AssociationScheme.multiplicity (E j) : ℝ) := by
    rw [hA.innerDist_i₀ hC.1, one_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hE.secondEigenmatrix_i₀ j]
    simp
  linarith

/-- Fundamental clique--coclique identity: if $C$ is an $M$-code and $D$ is an
$(I \setminus (\{i_0\} \cup M))$-code, then
$|C| \cdot |D| + \sum_{j \ne j_0} m_j^{-1} (a(C) Q)_j (a(D) Q)_j = |X|$. -/
private lemma clique_coclique_identity (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    {M : Set I} {C D : Set X} (hC : IsSchemeCode i₀ A M C)
    (hD : IsSchemeCode i₀ A ({i : I | i ≠ i₀ ∧ i ∉ M}) D) :
    (C.ncard : ℝ) * (D.ncard : ℝ) +
      ∑ j ∈ Finset.univ.erase j₀,
        ((AssociationScheme.multiplicity (E j) : ℝ)⁻¹) *
          (macWilliamsTransform A E C j).re * (macWilliamsTransform A E D j).re =
      (Fintype.card X : ℝ) := by
  classical
  have hsum_C : ∑ j, ((AssociationScheme.multiplicity (E j) : ℂ)⁻¹) *
      macWilliamsTransform A E C j * star (macWilliamsTransform A E D j) =
      (Fintype.card X : ℂ) := by
    have hexpand : ∑ j, ((AssociationScheme.multiplicity (E j) : ℂ)⁻¹) *
        macWilliamsTransform A E C j * star (macWilliamsTransform A E D j) =
        ∑ i, ∑ r, (innerDist A C i : ℂ) * (innerDist A D r : ℂ) *
          ∑ j, ((AssociationScheme.multiplicity (E j) : ℂ)⁻¹) * secondEigenmatrix A E i j *
            star (secondEigenmatrix A E r j) := by
      have hstep : ∀ j : J, ((AssociationScheme.multiplicity (E j) : ℂ)⁻¹) *
          macWilliamsTransform A E C j * star (macWilliamsTransform A E D j) =
          ∑ i, ∑ r, (innerDist A C i : ℂ) * (innerDist A D r : ℂ) *
            (((AssociationScheme.multiplicity (E j) : ℂ)⁻¹) * secondEigenmatrix A E i j *
              star (secondEigenmatrix A E r j)) := fun j ↦ by
        simp only [macWilliamsTransform_def, star_sum, star_mul', Complex.star_def,
          Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
      simp_rw [hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.mul_sum]
    rw [hexpand]
    simp_rw [hE.secondEigenmatrix_orthogonality]
    have hdiag : ∀ i, ∑ r, (innerDist A C i : ℂ) * (innerDist A D r : ℂ) *
        (if i = r then (Fintype.card X : ℂ) * ((valency A i : ℂ)⁻¹) else 0) =
        (innerDist A C i : ℂ) * (innerDist A D i : ℂ) *
          ((Fintype.card X : ℂ) * ((valency A i : ℂ)⁻¹)) := fun i ↦ by
      rw [Finset.sum_eq_single i (fun r _ hr ↦ by simp [Ne.symm hr]) (by simp)]
      simp
    simp_rw [hdiag]
    rw [Finset.sum_eq_single i₀]
    · rw [hA.innerDist_i₀ hC.1, hA.innerDist_i₀ hD.1, hA.valency_i₀]; simp
    · intro i _ hi₀
      by_cases hiM : i ∈ M
      · have h0 : innerDist A D i = 0 := hD.innerDist_eq_zero hi₀ (fun h ↦ h.2 hiM)
        simp [h0]
      · have h0 : innerDist A C i = 0 := hC.innerDist_eq_zero hi₀ hiM
        simp [h0]
    · simp
  have hreal_term : ∀ j, ((AssociationScheme.multiplicity (E j) : ℂ)⁻¹) *
      macWilliamsTransform A E C j * star (macWilliamsTransform A E D j) =
      ((((AssociationScheme.multiplicity (E j) : ℝ)⁻¹) *
        (macWilliamsTransform A E C j).re * (macWilliamsTransform A E D j).re : ℝ) : ℂ) :=
    fun j ↦ by
    have hCj : macWilliamsTransform A E C j = ((macWilliamsTransform A E C j).re : ℂ) :=
      Complex.ext rfl (hE.im_macWilliamsTransform_eq_zero C j)
    have hDj : macWilliamsTransform A E D j = ((macWilliamsTransform A E D j).re : ℂ) :=
      Complex.ext rfl (hE.im_macWilliamsTransform_eq_zero D j)
    rw [hCj, hDj]; simp
  simp_rw [hreal_term, ← Complex.ofReal_sum] at hsum_C
  have hreal : ∑ j, ((AssociationScheme.multiplicity (E j) : ℝ)⁻¹) *
      (macWilliamsTransform A E C j).re * (macWilliamsTransform A E D j).re =
      (Fintype.card X : ℝ) := by exact_mod_cast hsum_C
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hreal
  simpa [hE.multiplicity_j₀, hE.macWilliamsTransform_j₀] using hreal

/-- **Delsarte clique--coclique bound**: if $C \subseteq X$ is an $M$-code and $D \subseteq X$ is
an $(I \setminus (\{i_0\} \cup M))$-code, then $|C| \cdot |D| \le |X|$. -/
theorem clique_coclique_bound (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    {M : Set I} {C D : Set X} (hC : IsSchemeCode i₀ A M C)
    (hD : IsSchemeCode i₀ A ({i : I | i ≠ i₀ ∧ i ∉ M}) D) :
    C.ncard * D.ncard ≤ Fintype.card X := by
  classical
  have hid := hE.clique_coclique_identity hC hD
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase j₀,
      ((AssociationScheme.multiplicity (E j) : ℝ)⁻¹) *
        (macWilliamsTransform A E C j).re * (macWilliamsTransform A E D j).re :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (by positivity) (hE.re_macWilliamsTransform_nonneg C j))
        (hE.re_macWilliamsTransform_nonneg D j)
  have hle : ((C.ncard * D.ncard : ℕ) : ℝ) ≤ (Fintype.card X : ℝ) := by
    push_cast; linarith
  exact Nat.cast_le.mp hle

/-- **Clique--coclique equality characterization**: $|C| \cdot |D| = |X|$ holds if and only if
$(a(C) Q)_j (a(D) Q)_j = 0$ for all $j \ne j_0$. -/
theorem clique_coclique_eq_iff (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    {M : Set I} {C D : Set X} (hC : IsSchemeCode i₀ A M C)
    (hD : IsSchemeCode i₀ A ({i : I | i ≠ i₀ ∧ i ∉ M}) D) :
    C.ncard * D.ncard = Fintype.card X ↔
      ∀ j ≠ j₀, macWilliamsTransform A E C j * macWilliamsTransform A E D j = 0 := by
  classical
  have hid := hE.clique_coclique_identity hC hD
  have hnonneg : ∀ j ∈ Finset.univ.erase j₀,
      0 ≤ ((AssociationScheme.multiplicity (E j) : ℝ)⁻¹) *
        (macWilliamsTransform A E C j).re * (macWilliamsTransform A E D j).re := fun j _ ↦
    mul_nonneg (mul_nonneg (by positivity) (hE.re_macWilliamsTransform_nonneg C j))
      (hE.re_macWilliamsTransform_nonneg D j)
  constructor
  · intro heq j hj
    have hsum0 : ∑ l ∈ Finset.univ.erase j₀,
        ((AssociationScheme.multiplicity (E l) : ℝ)⁻¹) *
          (macWilliamsTransform A E C l).re * (macWilliamsTransform A E D l).re = 0 := by
      have hcast : (C.ncard : ℝ) * (D.ncard : ℝ) = (Fintype.card X : ℝ) := by exact_mod_cast heq
      linarith
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 j
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    have hm_pos : (0 : ℝ) < ((AssociationScheme.multiplicity (E j) : ℝ)⁻¹) :=
      inv_pos.mpr (Nat.cast_pos.mpr (hE.multiplicity_pos j))
    have hprod_re : (macWilliamsTransform A E C j).re * (macWilliamsTransform A E D j).re = 0 := by
      have h' : ((AssociationScheme.multiplicity (E j) : ℝ)⁻¹) *
          ((macWilliamsTransform A E C j).re * (macWilliamsTransform A E D j).re) = 0 := by
        linarith
      exact (_root_.mul_eq_zero.mp h').resolve_left hm_pos.ne'
    have hCj : macWilliamsTransform A E C j = ((macWilliamsTransform A E C j).re : ℂ) :=
      Complex.ext rfl (hE.im_macWilliamsTransform_eq_zero C j)
    have hDj : macWilliamsTransform A E D j = ((macWilliamsTransform A E D j).re : ℂ) :=
      Complex.ext rfl (hE.im_macWilliamsTransform_eq_zero D j)
    rw [hCj, hDj, ← Complex.ofReal_mul, hprod_re, Complex.ofReal_zero]
  · intro hzero
    have hsum0 : ∑ j ∈ Finset.univ.erase j₀,
        ((AssociationScheme.multiplicity (E j) : ℝ)⁻¹) *
          (macWilliamsTransform A E C j).re * (macWilliamsTransform A E D j).re = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj0 := hzero j (Finset.mem_erase.mp hj).1
      have hre0 : (macWilliamsTransform A E C j).re * (macWilliamsTransform A E D j).re = 0 := by
        have h := congr_arg Complex.re hj0
        simp only [Complex.mul_re, hE.im_macWilliamsTransform_eq_zero, mul_zero, sub_zero,
          Complex.zero_re] at h
        exact h
      rw [mul_assoc, hre0, mul_zero]
    rw [hsum0, add_zero] at hid
    exact Nat.cast_injective (R := ℝ) (by push_cast; exact hid)

end IsPrimitiveIdempotentBasis
end IsAssociationScheme

end MacWilliamsAndLP

section SelfDualAndOneTwoRelBounds

variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I] [Fintype J] [DecidableEq J]
  {i₀ : I} {A : I → Matrix X X ℂ} {hA : IsAssociationScheme i₀ A} {j₀ : J} {E : J → Matrix X X ℂ}

namespace IsAssociationScheme.IsPrimitiveIdempotentBasis

/-- A primitive idempotent basis $(E_i)_{i \in I}$ (indexed by the same set $I$ with distinguished
index $i_0$) is *formally self-dual* if its first and second eigenmatrices coincide: $P = Q$. -/
def IsFormallySelfDual [DecidableEq I] {E : I → Matrix X X ℂ}
    (_hE : hA.IsPrimitiveIdempotentBasis i₀ E) : Prop :=
  firstEigenmatrix A E = secondEigenmatrix A E

/-- Unfolding characterization of `IsFormallySelfDual`. -/
@[simp, grind =] lemma isFormallySelfDual_iff [DecidableEq I] {E : I → Matrix X X ℂ}
    (hE : hA.IsPrimitiveIdempotentBasis i₀ E) :
    hE.IsFormallySelfDual ↔ firstEigenmatrix A E = secondEigenmatrix A E := Iff.rfl

namespace IsFormallySelfDual

variable [DecidableEq I] {E : I → Matrix X X ℂ} {hE : hA.IsPrimitiveIdempotentBasis i₀ E}

/-- In a formally self-dual scheme, $P^2 = |X| I_I$. -/
lemma sq_firstEigenmatrix (hsd : hE.IsFormallySelfDual) :
    firstEigenmatrix A E * firstEigenmatrix A E = (Fintype.card X : ℂ) • (1 : Matrix I I ℂ) := by
  conv_lhs => rhs; rw [hsd]
  exact hE.firstEigenmatrix_mul_secondEigenmatrix

/-- In a formally self-dual scheme, every multiplicity equals the corresponding valency:
$m_i = k_i$. -/
lemma multiplicity_eq_valency (hsd : hE.IsFormallySelfDual) (i : I) :
    AssociationScheme.multiplicity (E i) = valency A i := by
  have h := congr_fun (congr_fun hsd i₀) i
  rw [hE.firstEigenmatrix_j₀ i, hE.secondEigenmatrix_i₀ i] at h
  exact (Nat.cast_injective h).symm

/-- Self-dual complex reciprocity: $\overline{P_{j, i}} k_j = k_i P_{i, j}$. -/
theorem reciprocity_complex (hsd : hE.IsFormallySelfDual) (i j : I) :
    star (firstEigenmatrix A E j i) * (valency A j : ℂ) =
      (valency A i : ℂ) * firstEigenmatrix A E i j := by
  have h := hE.reciprocity i j
  rwa [hsd.multiplicity_eq_valency j, ← hsd] at h

/-- Self-dual real reciprocity: $k_j \mathrm{Re}(P_{j, i}) = k_i \mathrm{Re}(P_{i, j})$. -/
theorem reciprocity_real (hsd : hE.IsFormallySelfDual) (i j : I) :
    (valency A j : ℝ) * (firstEigenmatrix A E j i).re =
      (valency A i : ℝ) * (firstEigenmatrix A E i j).re := by
  have hc := hsd.reciprocity_complex i j
  have h := congr_arg Complex.re hc
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.natCast_re,
    Complex.natCast_im, mul_zero, sub_zero] at h
  linarith

/-- Self-dual ratio symmetry: $\mathrm{Re}(P_{j, i}) / k_i = \mathrm{Re}(P_{i, j}) / k_j$. -/
theorem div_valency_symm (hsd : hE.IsFormallySelfDual) (i j : I) :
    (firstEigenmatrix A E j i).re / (valency A i : ℝ) =
      (firstEigenmatrix A E i j).re / (valency A j : ℝ) := by
  have hki : (valency A i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hA.valency_pos i).ne'
  have hkj : (valency A j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hA.valency_pos j).ne'
  rw [div_eq_div_iff hki hkj]
  have h := hsd.reciprocity_real i j
  linarith

end IsFormallySelfDual

/-- **Constant-relation (one-distance) Delsarte bound** (valid for ALL subsets $Y \subseteq X$,
including $Y = \emptyset$): if every distinct pair $(x, y) \in Y \times Y$ lies in relation $k$
($k \ne i_0$) and $\mathrm{Re}(Q_{k, j}) < 0$, then
$|Y| \le 1 - m_j / \mathrm{Re}(Q_{k, j})$. -/
theorem ncard_le_one_sub_div_of_constant_rel (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    {k : I} (hk : k ≠ i₀) {Y : Set X} (hconst : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → A k x y = 1)
    {j : J} (hneg : (secondEigenmatrix A E k j).re < 0) :
    (Y.ncard : ℝ) ≤
      1 - (AssociationScheme.multiplicity (E j) : ℝ) / (secondEigenmatrix A E k j).re := by
  classical
  have hm_pos : (0 : ℝ) < (AssociationScheme.multiplicity (E j) : ℝ) :=
    Nat.cast_pos.mpr (hE.multiplicity_pos j)
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · simp only [Set.ncard_empty, Nat.cast_zero]
    have hdiv_neg :
        (AssociationScheme.multiplicity (E j) : ℝ) / (secondEigenmatrix A E k j).re < 0 :=
      div_neg_of_pos_of_neg hm_pos hneg
    linarith
  · have hcode : IsSchemeCode i₀ A {k} Y := by
      refine ⟨hY, fun r hr₀ hrk x hx y hy hr1 ↦ ?_⟩
      by_cases hxy : x = y
      · subst hxy
        have hdiag := hA.diag_apply_eq r x
        simp only [hr₀, ↓reduceIte] at hdiag
        exact one_ne_zero (hr1.symm.trans hdiag)
      · have hk1 := hconst x hx y hy hxy
        have h0 := apply_eq_zero_of_ne_of_sum_allOnes hA.isZeroOneMatrix hA.sum_eq_allOnes
          hk1 hrk
        exact one_ne_zero (hr1.symm.trans h0)
    have hak : innerDist A Y k = (Y.ncard : ℝ) - 1 := by
      have hsum := hA.sum_innerDist Y
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hA.innerDist_i₀ hY,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)] at hsum
      have hrest : ∑ r ∈ (Finset.univ.erase i₀).erase k, innerDist A Y r = 0 :=
        Finset.sum_eq_zero fun r hr ↦
          hcode.innerDist_eq_zero (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            (Finset.mem_erase.mp hr).1
      linarith
    have hmw : 0 ≤ (macWilliamsTransform A E Y j).re := hE.re_macWilliamsTransform_nonneg Y j
    rw [macWilliamsTransform_def, Complex.re_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)] at hmw
    have hrest : ∑ r ∈ (Finset.univ.erase i₀).erase k,
        ((innerDist A Y r : ℂ) * secondEigenmatrix A E r j).re = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have h0 := hcode.innerDist_eq_zero (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        (Finset.mem_erase.mp hr).1
      simp [h0]
    rw [hrest, add_zero, hA.innerDist_i₀ hY, hE.secondEigenmatrix_i₀ j, hak] at hmw
    simp only [Complex.ofReal_one, one_mul, Complex.natCast_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hmw
    have hpos_neg : 0 < -(secondEigenmatrix A E k j).re := neg_pos.mpr hneg
    have hstep : ((Y.ncard : ℝ) - 1) * (-(secondEigenmatrix A E k j).re) ≤
        (AssociationScheme.multiplicity (E j) : ℝ) := by linarith
    have hdiv := (le_div_iff₀ hpos_neg).mpr hstep
    rw [div_neg] at hdiv
    linarith

/-- Self-dual constant-relation bound (unconditional, no `Y.Nonempty` hypothesis):
$|Y| \le 1 - k_i / \mathrm{Re}(P_{k, i})$ whenever $\mathrm{Re}(P_{k, i}) < 0$. -/
theorem IsFormallySelfDual.ncard_le_one_sub_div [DecidableEq I] {E : I → Matrix X X ℂ}
    {hE : hA.IsPrimitiveIdempotentBasis i₀ E} (hsd : hE.IsFormallySelfDual)
    {k : I} (hk : k ≠ i₀) {Y : Set X} (hconst : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → A k x y = 1)
    {i : I} (hneg : (firstEigenmatrix A E k i).re < 0) :
    (Y.ncard : ℝ) ≤ 1 - (valency A i : ℝ) / (firstEigenmatrix A E k i).re := by
  have hQ : secondEigenmatrix A E k i = firstEigenmatrix A E k i :=
    (congr_fun (congr_fun hsd k) i).symm
  have hb := hE.ncard_le_one_sub_div_of_constant_rel hk hconst (hQ ▸ hneg)
  rwa [hsd.multiplicity_eq_valency i, hQ] at hb

/-- Self-dual swapped constant-relation bound (unconditional, no `Y.Nonempty` hypothesis):
$|Y| \le 1 - k_k / \mathrm{Re}(P_{i, k})$ whenever $\mathrm{Re}(P_{i, k}) < 0$. -/
theorem IsFormallySelfDual.ncard_le_one_sub_div_swap [DecidableEq I] {E : I → Matrix X X ℂ}
    {hE : hA.IsPrimitiveIdempotentBasis i₀ E} (hsd : hE.IsFormallySelfDual)
    {k : I} (hk : k ≠ i₀) {Y : Set X} (hconst : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → A k x y = 1)
    {i : I} (hneg : (firstEigenmatrix A E i k).re < 0) :
    (Y.ncard : ℝ) ≤ 1 - (valency A k : ℝ) / (firstEigenmatrix A E i k).re := by
  have hki_pos : (0 : ℝ) < (valency A i : ℝ) := Nat.cast_pos.mpr (hA.valency_pos i)
  have hkk_pos : (0 : ℝ) < (valency A k : ℝ) := Nat.cast_pos.mpr (hA.valency_pos k)
  have hrec := hsd.reciprocity_real i k
  have hneg' : (firstEigenmatrix A E k i).re < 0 := by nlinarith
  have hratio : (valency A i : ℝ) / (firstEigenmatrix A E k i).re =
      (valency A k : ℝ) / (firstEigenmatrix A E i k).re := by
    rw [div_eq_div_iff hneg'.ne hneg.ne]; linarith
  rw [← hratio]
  exact hsd.ncard_le_one_sub_div hk hconst hneg'

/-- **Quantitative two-relation Delsarte bound** (valid for ALL subsets $Y \subseteq X$, including
$Y = \emptyset$): if every distinct pair $(x, y) \in Y \times Y$ lies in relation $k_1$ or $k_2$
($k_1, k_2 \ne i_0$, $k_1 \ne k_2$) and $q_2 < 0$ where $q_r = \mathrm{Re}(Q_{k_r, j})$, then
$|Y| \le 1 - m_j / q_2 - ((q_2 - q_1) / (-q_2)) a_{k_1}(Y)$. -/
theorem ncard_le_two_rel_sub (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    {k₁ k₂ : I} (hk₁ : k₁ ≠ i₀) (hk₂ : k₂ ≠ i₀) (hk₁₂ : k₁ ≠ k₂)
    {Y : Set X} (htwo : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → A k₁ x y = 1 ∨ A k₂ x y = 1)
    {j : J} (hneg : (secondEigenmatrix A E k₂ j).re < 0) :
    (Y.ncard : ℝ) ≤
      1 - (AssociationScheme.multiplicity (E j) : ℝ) / (secondEigenmatrix A E k₂ j).re -
        (((secondEigenmatrix A E k₂ j).re - (secondEigenmatrix A E k₁ j).re) /
          (-(secondEigenmatrix A E k₂ j).re)) * innerDist A Y k₁ := by
  classical
  have hm_pos : (0 : ℝ) < (AssociationScheme.multiplicity (E j) : ℝ) :=
    Nat.cast_pos.mpr (hE.multiplicity_pos j)
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · simp only [Set.ncard_empty, Nat.cast_zero, innerDist_empty, mul_zero, sub_zero]
    have hdiv_neg :
        (AssociationScheme.multiplicity (E j) : ℝ) / (secondEigenmatrix A E k₂ j).re < 0 :=
      div_neg_of_pos_of_neg hm_pos hneg
    linarith
  · have hcode : IsSchemeCode i₀ A {k₁, k₂} Y := by
      refine ⟨hY, fun r hr₀ hr12 x hx y hy hr1 ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hr12
      by_cases hxy : x = y
      · subst hxy
        have hdiag := hA.diag_apply_eq r x
        simp only [hr₀, ↓reduceIte] at hdiag
        exact one_ne_zero (hr1.symm.trans hdiag)
      · rcases htwo x hx y hy hxy with hk | hk
        · exact one_ne_zero (hr1.symm.trans
            (apply_eq_zero_of_ne_of_sum_allOnes hA.isZeroOneMatrix hA.sum_eq_allOnes hk hr12.1))
        · exact one_ne_zero (hr1.symm.trans
            (apply_eq_zero_of_ne_of_sum_allOnes hA.isZeroOneMatrix hA.sum_eq_allOnes hk hr12.2))
    have hsum_two : innerDist A Y k₂ = (Y.ncard : ℝ) - 1 - innerDist A Y k₁ := by
      have hsum := hA.sum_innerDist Y
      have hk₁_mem : k₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hk₁, Finset.mem_univ k₁⟩
      have hk₂_mem : k₂ ∈ (Finset.univ.erase i₀).erase k₁ :=
        Finset.mem_erase.mpr ⟨hk₁₂.symm, Finset.mem_erase.mpr ⟨hk₂, Finset.mem_univ k₂⟩⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hA.innerDist_i₀ hY,
        ← Finset.add_sum_erase _ _ hk₁_mem, ← Finset.add_sum_erase _ _ hk₂_mem] at hsum
      have hrest : ∑ r ∈ ((Finset.univ.erase i₀).erase k₁).erase k₂, innerDist A Y r = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have h2 := Finset.mem_erase.mp hr
        have h1 := Finset.mem_erase.mp h2.2
        have h0 := Finset.mem_erase.mp h1.2
        exact hcode.innerDist_eq_zero h0.1 (by simp [h1.1, h2.1])
      linarith
    have hmw : 0 ≤ (macWilliamsTransform A E Y j).re := hE.re_macWilliamsTransform_nonneg Y j
    have hk₁_mem : k₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hk₁, Finset.mem_univ k₁⟩
    have hk₂_mem : k₂ ∈ (Finset.univ.erase i₀).erase k₁ :=
      Finset.mem_erase.mpr ⟨hk₁₂.symm, Finset.mem_erase.mpr ⟨hk₂, Finset.mem_univ k₂⟩⟩
    rw [macWilliamsTransform_def, Complex.re_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ hk₁_mem, ← Finset.add_sum_erase _ _ hk₂_mem] at hmw
    have hrest : ∑ r ∈ ((Finset.univ.erase i₀).erase k₁).erase k₂,
        ((innerDist A Y r : ℂ) * secondEigenmatrix A E r j).re = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have h2 := Finset.mem_erase.mp hr
      have h1 := Finset.mem_erase.mp h2.2
      have h0 := Finset.mem_erase.mp h1.2
      simp [hcode.innerDist_eq_zero h0.1 (by simp [h1.1, h2.1])]
    rw [hrest, add_zero, hA.innerDist_i₀ hY, hE.secondEigenmatrix_i₀ j, hsum_two] at hmw
    simp only [Complex.ofReal_one, one_mul, Complex.natCast_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hmw
    have hpos_neg : 0 < -(secondEigenmatrix A E k₂ j).re := neg_pos.mpr hneg
    have hstep : ((Y.ncard : ℝ) - 1) * (-(secondEigenmatrix A E k₂ j).re) ≤
        (AssociationScheme.multiplicity (E j) : ℝ) -
          ((secondEigenmatrix A E k₂ j).re - (secondEigenmatrix A E k₁ j).re) *
            innerDist A Y k₁ := by linarith
    have hdiv := (le_div_iff₀ hpos_neg).mpr hstep
    rw [sub_div, div_neg, mul_div_right_comm] at hdiv
    linarith

/-- **Two-relation Delsarte bound** (valid for ALL subsets $Y \subseteq X$, including
$Y = \emptyset$): $|Y| \le 1 - m_j / \mathrm{Re}(Q_{k_2, j})$. -/
theorem ncard_le_two_rel (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    {k₁ k₂ : I} (hk₁ : k₁ ≠ i₀) (hk₂ : k₂ ≠ i₀) (hk₁₂ : k₁ ≠ k₂)
    {Y : Set X} (htwo : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → A k₁ x y = 1 ∨ A k₂ x y = 1)
    {j : J} (hle : (secondEigenmatrix A E k₁ j).re ≤ (secondEigenmatrix A E k₂ j).re)
    (hneg : (secondEigenmatrix A E k₂ j).re < 0) :
    (Y.ncard : ℝ) ≤
      1 - (AssociationScheme.multiplicity (E j) : ℝ) / (secondEigenmatrix A E k₂ j).re := by
  have hb := hE.ncard_le_two_rel_sub hk₁ hk₂ hk₁₂ htwo hneg
  have hslack : 0 ≤ (((secondEigenmatrix A E k₂ j).re - (secondEigenmatrix A E k₁ j).re) /
      (-(secondEigenmatrix A E k₂ j).re)) * innerDist A Y k₁ :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hle) (neg_pos.mpr hneg).le) (innerDist_nonneg A Y k₁)
  linarith

/-- **Two-relation equality forces $a_{k_1}(Y) = 0$**: if $q_1 < q_2 < 0$ and
$|Y| = 1 - m_j / q_2$, then $a_{k_1}(Y) = 0$. -/
theorem innerDist_eq_zero_of_two_rel_eq (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    {k₁ k₂ : I} (hk₁ : k₁ ≠ i₀) (hk₂ : k₂ ≠ i₀) (hk₁₂ : k₁ ≠ k₂)
    {Y : Set X} (htwo : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → A k₁ x y = 1 ∨ A k₂ x y = 1)
    {j : J} (hlt : (secondEigenmatrix A E k₁ j).re < (secondEigenmatrix A E k₂ j).re)
    (hneg : (secondEigenmatrix A E k₂ j).re < 0)
    (heq : (Y.ncard : ℝ) =
      1 - (AssociationScheme.multiplicity (E j) : ℝ) / (secondEigenmatrix A E k₂ j).re) :
    innerDist A Y k₁ = 0 := by
  have hb := hE.ncard_le_two_rel_sub hk₁ hk₂ hk₁₂ htwo hneg
  have hc_pos : 0 < ((secondEigenmatrix A E k₂ j).re - (secondEigenmatrix A E k₁ j).re) /
      (-(secondEigenmatrix A E k₂ j).re) :=
    div_pos (sub_pos.mpr hlt) (neg_pos.mpr hneg)
  have hprod_le : (((secondEigenmatrix A E k₂ j).re - (secondEigenmatrix A E k₁ j).re) /
      (-(secondEigenmatrix A E k₂ j).re)) * innerDist A Y k₁ ≤ 0 := by linarith
  have ha_le : innerDist A Y k₁ ≤ 0 := nonpos_of_mul_nonpos_right hprod_le hc_pos
  exact le_antisymm ha_le (innerDist_nonneg A Y k₁)

/-- **Two-relation equality forces constant relation $k_2$**: if $q_1 < q_2 < 0$ and
$|Y| = 1 - m_j / q_2$, then every distinct pair $(x, y) \in Y \times Y$ satisfies
$A_{k_2}(x, y) = 1$. -/
theorem rel_second_of_two_rel_eq (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    {k₁ k₂ : I} (hk₁ : k₁ ≠ i₀) (hk₂ : k₂ ≠ i₀) (hk₁₂ : k₁ ≠ k₂)
    {Y : Set X} (htwo : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → A k₁ x y = 1 ∨ A k₂ x y = 1)
    {j : J} (hlt : (secondEigenmatrix A E k₁ j).re < (secondEigenmatrix A E k₂ j).re)
    (hneg : (secondEigenmatrix A E k₂ j).re < 0)
    (heq : (Y.ncard : ℝ) =
      1 - (AssociationScheme.multiplicity (E j) : ℝ) / (secondEigenmatrix A E k₂ j).re) :
    ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → A k₂ x y = 1 := by
  intro x hx y hy hxy
  have h0 := hE.innerDist_eq_zero_of_two_rel_eq hk₁ hk₂ hk₁₂ htwo hlt hneg heq
  exact (htwo x hx y hy hxy).resolve_left
    (apply_ne_one_of_innerDist_eq_zero ⟨x, hx⟩ h0 hx hy)

end IsAssociationScheme.IsPrimitiveIdempotentBasis

end SelfDualAndOneTwoRelBounds

section TranslationSchemes

namespace AssociationScheme

/-- Adjacency matrices of a translation family on an additive abelian group `G` partitioned by a
class map `c : G → I`: $(A_i)_{x, y} = 1$ iff $c(y - x) = i$. -/
noncomputable def translationSchemeAdj {G I : Type*} [AddCommGroup G] (c : G → I) (i : I) :
    Matrix G G ℂ :=
  relAdjMatrix ℂ {p : G × G | c (p.2 - p.1) = i}

/-- Definitional unfolding of `AssociationScheme.translationSchemeAdj`. -/
lemma translationSchemeAdj_def {G I : Type*} [AddCommGroup G] (c : G → I) (i : I) :
    translationSchemeAdj c i = relAdjMatrix ℂ {p : G × G | c (p.2 - p.1) = i} := rfl

/-- Entrywise evaluation of `AssociationScheme.translationSchemeAdj`. -/
@[simp, grind =] lemma translationSchemeAdj_apply {G I : Type*} [AddCommGroup G] [DecidableEq I]
    (c : G → I) (i : I) (x y : G) :
    translationSchemeAdj c i x y = if c (y - x) = i then 1 else 0 := by
  rw [translationSchemeAdj_def]
  by_cases h : c (y - x) = i <;> simp [h]

/-- Candidate spectral idempotents of a translation scheme equipped with a bicharacter
$\chi : G \times G \to \mathbb{C}$: $(E_j)_{x, y} = |G|^{-1} \sum_{g : c(g) = j} \chi(g, x - y)$. -/
noncomputable def translationSchemeIdempotent {G I : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq I] (c : G → I) (χ : G → G → ℂ) (j : I) : Matrix G G ℂ :=
  ((Fintype.card G : ℂ)⁻¹) • Matrix.of fun x y ↦ ∑ g ∈ Finset.univ.filter (fun g ↦ c g = j),
    χ g (x - y)

/-- Definitional unfolding of `AssociationScheme.translationSchemeIdempotent`. -/
lemma translationSchemeIdempotent_def {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq I]
    (c : G → I) (χ : G → G → ℂ) (j : I) :
    translationSchemeIdempotent c χ j = ((Fintype.card G : ℂ)⁻¹) •
      Matrix.of fun x y ↦ ∑ g ∈ Finset.univ.filter (fun g ↦ c g = j), χ g (x - y) := rfl

/-- Entrywise evaluation of `AssociationScheme.translationSchemeIdempotent`. -/
@[simp, grind =] lemma translationSchemeIdempotent_apply {G I : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq I] (c : G → I) (χ : G → G → ℂ) (j : I) (x y : G) :
    translationSchemeIdempotent c χ j x y =
      ((Fintype.card G : ℂ)⁻¹) * ∑ g ∈ Finset.univ.filter (fun g ↦ c g = j), χ g (x - y) := rfl

variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]

/-- Character orthogonality for a symmetric nondegenerate unitary bicharacter
$\chi : G \times G \to \mathbb{C}$ ($\chi(a + b, y) = \chi(a, y)\chi(b, y)$, $\chi(0, y) = 1$,
$\chi(a, b) = \chi(b, a)$, nondegenerate): $\sum_{z \in G} \chi(g, z) = \delta_{g, 0} |G|$. -/
private lemma sum_bichar_eq_ite {χ : G → G → ℂ}
    (hzero : ∀ y, χ 0 y = 1)
    (hadd : ∀ a b y, χ (a + b) y = χ a y * χ b y)
    (hsym : ∀ a b, χ a b = χ b a)
    (hnondeg : ∀ a, (∀ y, χ a y = 1) → a = 0) (g : G) :
    ∑ z : G, χ g z = if g = 0 then (Fintype.card G : ℂ) else 0 := by
  by_cases hg : g = 0
  · subst hg; simp [hzero]
  · simp only [hg, ↓reduceIte]
    have hex : ∃ y, χ g y ≠ 1 := by
      by_contra! hall; exact hg (hnondeg g hall)
    obtain ⟨y, hy⟩ := hex
    have hshift : χ g y * ∑ z : G, χ g z = ∑ z : G, χ g z := by
      rw [Finset.mul_sum]
      calc ∑ z : G, χ g y * χ g z
          = ∑ z : G, χ g (y + z) := Finset.sum_congr rfl fun z _ ↦ by
            rw [hsym g y, hsym g z, ← hadd, hsym]
        _ = ∑ z : G, χ g z := Equiv.sum_comp (Equiv.addLeft y) (fun z ↦ χ g z)
    exact (_root_.mul_eq_zero.mp
      (by linear_combination hshift : (χ g y - 1) * ∑ z : G, χ g z = 0)).resolve_left
      (sub_ne_zero.mpr hy)

/-- **Self-dual translation scheme primitive idempotents**: let $G$ be a finite additive abelian
group partitioned by a surjective symmetric class map $c : G \to I$ ($c(g) = i_0 \iff g = 0$,
$c(-g) = c(g)$) such that `translationSchemeAdj c` is a symmetric association scheme, and let
$\chi : G \times G \to \mathbb{C}$ be a symmetric nondegenerate bicharacter whose class sums
$P_{j, i} = \sum_{h : c(h) = i} \chi(g, h)$ depend only on $c(g) = j$ and are invariant under
$g \mapsto -g$. Then `translationSchemeIdempotent c χ` is a formally self-dual primitive idempotent
basis of `translationSchemeAdj c` whose first (and second) eigenmatrix is $P_{j, i}$. -/
theorem isPrimitiveIdempotentBasis_translationScheme {c : G → I} {i₀ : I}
    (hsymScheme : IsSymmAssociationScheme i₀ (translationSchemeAdj c))
    (hc₀ : ∀ g : G, c g = i₀ ↔ g = 0)
    (hcneg : ∀ g : G, c (-g) = c g)
    (hcsurj : Function.Surjective c)
    {χ : G → G → ℂ}
    (hzero : ∀ y, χ 0 y = 1)
    (hadd : ∀ a b y, χ (a + b) y = χ a y * χ b y)
    (hsym : ∀ a b, χ a b = χ b a)
    (hconj : ∀ a b, star (χ a b) = χ (-a) b)
    (hnondeg : ∀ a, (∀ y, χ a y = 1) → a = 0)
    (P : I → I → ℂ)
    (hP : ∀ g : G, ∀ i : I,
      ∑ h ∈ Finset.univ.filter (fun h : G ↦ c h = i), χ g h = P (c g) i) :
    hsymScheme.1.IsPrimitiveIdempotentBasis i₀ (translationSchemeIdempotent c χ) ∧
    (∀ j i, firstEigenmatrix (translationSchemeAdj c)
        (translationSchemeIdempotent c χ) j i = P j i) ∧
    (∀ j i, secondEigenmatrix (translationSchemeAdj c)
        (translationSchemeIdempotent c χ) i j = P i j) := by
  have hA := hsymScheme.1
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨0⟩).ne'
  have hsub : ∀ a b c' : G, χ a (b - c') = χ a b * χ (-a) c' := fun a b c' ↦ by
    have hneg : χ a (-c') = χ (-a) c' := by
      have h1 : χ a c' * χ a (-c') = 1 := by
        rw [hsym a c', hsym a (-c'), ← hadd, add_neg_cancel, hzero]
      have h2 : χ a c' * χ (-a) c' = 1 := by
        rw [← hadd, add_neg_cancel, hzero]
      have hne : χ a c' ≠ 0 := left_ne_zero_of_mul_eq_one h1
      exact mul_left_cancel₀ hne (h1.trans h2.symm)
    rw [sub_eq_add_neg, hsym a (b + -c'), hadd, hsym b a, hsym (-c') a, hneg]
  have hadd_right : ∀ a b c' : G, χ a (b + c') = χ a b * χ a c' := fun a b c' ↦ by
    rw [hsym a (b + c'), hadd, hsym b a, hsym c' a]
  have hflip : ∀ a b : G, χ a b = χ (-a) (-b) := fun a b ↦ by
    have hneg : χ (-a) (-b) = χ a b := by
      have h1 : χ (-a) b * χ (-a) (-b) = 1 := by
        rw [hsym (-a) b, hsym (-a) (-b), ← hadd, add_neg_cancel, hzero]
      have h2 : χ (-a) b * χ a b = 1 := by
        rw [← hadd, neg_add_cancel, hzero]
      have hne : χ (-a) b ≠ 0 := left_ne_zero_of_mul_eq_one h1
      exact mul_left_cancel₀ hne (h1.trans h2.symm)
    exact hneg.symm
  have hE_i₀ : translationSchemeIdempotent c χ i₀ = ((Fintype.card G : ℂ)⁻¹) • allOnes G ℂ := by
    ext x y
    simp only [translationSchemeIdempotent_apply, Matrix.smul_apply, allOnes_apply, smul_eq_mul,
      mul_one]
    have hfilt : Finset.univ.filter (fun g : G ↦ c g = i₀) = {0} := by
      ext g; simp [hc₀]
    rw [hfilt, Finset.sum_singleton, hzero, mul_one]
  have hE_sum : ∑ j : I, translationSchemeIdempotent c χ j = 1 := by
    ext x y
    simp only [Matrix.sum_apply, translationSchemeIdempotent_apply, ← Finset.mul_sum]
    have hpart : ∑ j : I, ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j), χ g (x - y) =
        ∑ g : G, χ g (x - y) :=
      Finset.sum_fiberwise_of_maps_to (g := c) (fun _ _ ↦ Finset.mem_univ _) _
    rw [hpart]
    have hsym_sum : ∑ g : G, χ g (x - y) = ∑ g : G, χ (x - y) g :=
      Finset.sum_congr rfl fun g _ ↦ hsym g (x - y)
    rw [hsym_sum, sum_bichar_eq_ite hzero hadd hsym hnondeg]
    by_cases hxy : x = y
    · subst hxy; simp [hcard_ne]
    · simp [hxy, sub_ne_zero.mpr hxy]
  have hE_herm : ∀ j : I, (translationSchemeIdempotent c χ j).IsHermitian := fun j ↦ by
    ext x y
    simp only [Matrix.conjTranspose_apply, translationSchemeIdempotent_apply, star_mul',
      star_inv₀, star_natCast, star_sum]
    congr 1
    calc ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j), star (χ g (y - x))
        = ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j), χ (-g) (y - x) :=
          Finset.sum_congr rfl fun g _ ↦ hconj g (y - x)
      _ = ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j), χ g (x - y) :=
          Finset.sum_congr rfl fun g _ ↦ by rw [hflip (-g) (y - x), neg_neg, neg_sub]
  have hE_mul : ∀ j l : I,
      translationSchemeIdempotent c χ j * translationSchemeIdempotent c χ l =
        if j = l then translationSchemeIdempotent c χ j else 0 := fun j l ↦ by
    ext x y
    simp only [Matrix.mul_apply, translationSchemeIdempotent_apply]
    have hcalc : ∑ z : G,
        (((Fintype.card G : ℂ)⁻¹) *
          ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j), χ g (x - z)) *
        (((Fintype.card G : ℂ)⁻¹) *
          ∑ h ∈ Finset.univ.filter (fun h : G ↦ c h = l), χ h (z - y)) =
        ((Fintype.card G : ℂ)⁻¹) * ((Fintype.card G : ℂ)⁻¹) *
          ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j),
            ∑ h ∈ Finset.univ.filter (fun h : G ↦ c h = l),
              χ g x * χ (-h) y * ∑ z : G, χ (h - g) z := by
      have hinner : ∀ z : G,
          (((Fintype.card G : ℂ)⁻¹) *
            ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j), χ g (x - z)) *
          (((Fintype.card G : ℂ)⁻¹) *
            ∑ h ∈ Finset.univ.filter (fun h : G ↦ c h = l), χ h (z - y)) =
          ((Fintype.card G : ℂ)⁻¹) * ((Fintype.card G : ℂ)⁻¹) *
            ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j),
              ∑ h ∈ Finset.univ.filter (fun h : G ↦ c h = l),
                χ g x * χ (-h) y * χ (h - g) z := fun z ↦ by
        have hmul4 : ∀ a b d e : ℂ, (a * b) * (d * e) = a * d * (b * e) :=
          fun _ _ _ _ ↦ by ring
        rw [hmul4]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [hsub g x z, hsub h z y, sub_eq_add_neg, hadd h (-g) z]
        ring
      simp_rw [hinner, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hcalc]
    simp_rw [sum_bichar_eq_ite hzero hadd hsym hnondeg]
    by_cases hjl : j = l
    · subst hjl
      simp only [↓reduceIte, translationSchemeIdempotent_apply]
      have hinner : ∀ g ∈ Finset.univ.filter (fun g : G ↦ c g = j),
          ∑ h ∈ Finset.univ.filter (fun h : G ↦ c h = j),
            χ g x * χ (-h) y * (if h - g = 0 then (Fintype.card G : ℂ) else 0) =
          χ g (x - y) * (Fintype.card G : ℂ) := fun g hg ↦ by
        rw [Finset.sum_eq_single g]
        · simp only [sub_self, ↓reduceIte, hsub g x y]
        · intro h _ hne
          simp only [sub_ne_zero.mpr hne, ↓reduceIte, mul_zero]
        · intro hng; exact absurd hg hng
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
      field_simp [hcard_ne]
    · simp only [hjl, ↓reduceIte, Matrix.zero_apply]
      have hzero_sum : ∀ g ∈ Finset.univ.filter (fun g : G ↦ c g = j),
          ∑ h ∈ Finset.univ.filter (fun h : G ↦ c h = l),
            χ g x * χ (-h) y * (if h - g = 0 then (Fintype.card G : ℂ) else 0) = 0 := fun g hg ↦ by
        refine Finset.sum_eq_zero fun h hh ↦ ?_
        have hne : h - g ≠ 0 := by
          intro heq
          have hgh : h = g := sub_eq_zero.mp heq
          exact hjl ((Finset.mem_filter.mp hg).2.symm.trans (hgh ▸ (Finset.mem_filter.mp hh).2))
        simp only [hne, ↓reduceIte, mul_zero]
      rw [Finset.sum_eq_zero hzero_sum, mul_zero]
  have hE_ne : ∀ j : I, translationSchemeIdempotent c χ j ≠ 0 := fun j h0 ↦ by
    obtain ⟨g₀, hg₀⟩ := hcsurj j
    have hdiag := congr_fun (congr_fun h0 0) 0
    simp only [translationSchemeIdempotent_apply, sub_self, Matrix.zero_apply] at hdiag
    have hval : ∀ g : G, χ g 0 = 1 := fun g ↦ by rw [hsym, hzero]
    simp_rw [hval, Finset.sum_const, nsmul_eq_mul, mul_one] at hdiag
    have hpos : 0 < (Finset.univ.filter (fun g : G ↦ c g = j)).card :=
      Finset.card_pos.mpr ⟨g₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₀⟩⟩
    rcases _root_.mul_eq_zero.mp hdiag with hinv | hcnt
    · exact inv_ne_zero hcard_ne hinv
    · exact Nat.cast_ne_zero.mpr hpos.ne' hcnt
  have hE_mem : ∀ j : I, translationSchemeIdempotent c χ j ∈ hA.boseMesnerSubmodule := fun j ↦ by
    rw [hA.mem_boseMesnerSubmodule_iff]
    refine ⟨fun i ↦ ((Fintype.card G : ℂ)⁻¹) * P i j, ?_⟩
    ext x y
    simp only [translationSchemeIdempotent_apply, Matrix.sum_apply, Matrix.smul_apply,
      translationSchemeAdj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (c (y - x)) (fun i _ hi ↦ by simp [Ne.symm hi]) (by simp)]
    simp only [↓reduceIte, mul_one]
    congr 1
    have hxy : ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j), χ g (x - y) =
        ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j), χ (y - x) g := by
      refine Finset.sum_nbij (fun g ↦ -g) ?_ ?_ ?_ ?_
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        rw [hcneg, hg]
      · intro g₁ _ g₂ _ h; exact neg_injective h
      · intro g hg
        refine ⟨-g, ?_, neg_neg g⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        rw [hcneg, hg]
      · intro g _
        rw [hflip g (x - y), neg_sub, hsym]
    rw [hxy, hP (y - x) j]
  have hA_mul_E : ∀ i j : I,
      translationSchemeAdj c i * translationSchemeIdempotent c χ j =
        P j i • translationSchemeIdempotent c χ j := fun i j ↦ by
    ext x y
    simp only [Matrix.mul_apply, translationSchemeAdj_apply, translationSchemeIdempotent_apply,
      Matrix.smul_apply, smul_eq_mul]
    have hlhs : ∑ z : G, (if c (z - x) = i then (1 : ℂ) else 0) *
        (((Fintype.card G : ℂ)⁻¹) *
          ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j), χ g (z - y)) =
        ((Fintype.card G : ℂ)⁻¹) *
          ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j),
            χ g (x - y) * ∑ h ∈ Finset.univ.filter (fun h : G ↦ c h = i), χ g h := by
      have h1 : ∑ z : G, (if c (z - x) = i then (1 : ℂ) else 0) *
          (((Fintype.card G : ℂ)⁻¹) *
            ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j), χ g (z - y)) =
          ((Fintype.card G : ℂ)⁻¹) *
            ∑ h ∈ Finset.univ.filter (fun h : G ↦ c h = i),
              ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j), χ g (h + (x - y)) := by
        rw [Finset.mul_sum]
        calc ∑ z : G, (if c (z - x) = i then (1 : ℂ) else 0) *
              (((Fintype.card G : ℂ)⁻¹) *
                ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j), χ g (z - y))
            = ∑ z ∈ Finset.univ.filter (fun z : G ↦ c (z - x) = i),
                ((Fintype.card G : ℂ)⁻¹) *
                  ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j), χ g (z - y) := by
              rw [Finset.sum_filter]
              exact Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> simp
          _ = ∑ h ∈ Finset.univ.filter (fun h : G ↦ c h = i),
                ((Fintype.card G : ℂ)⁻¹) *
                  ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j), χ g (h + (x - y)) := by
              refine Finset.sum_nbij (fun z ↦ z - x) ?_ ?_ ?_ ?_
              · intro z hz
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hz
              · intro z₁ _ z₂ _ h; exact sub_left_inj.mp h
              · intro h hh
                refine ⟨h + x, ?_, add_sub_cancel_right h x⟩
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
                rw [add_sub_cancel_right]; exact hh
              · intro z _; congr 2; ext g; congr 1; abel
      rw [h1]; congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [hadd_right g h (x - y), mul_comm]
    rw [hlhs]
    have hinner : ∀ g ∈ Finset.univ.filter (fun g : G ↦ c g = j),
        χ g (x - y) * ∑ h ∈ Finset.univ.filter (fun h : G ↦ c h = i), χ g h =
          P j i * χ g (x - y) := fun g hg ↦ by
      rw [hP g i, (Finset.mem_filter.mp hg).2, mul_comm]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]; ring
  have hE_span : Submodule.span ℂ (Set.range (translationSchemeIdempotent c χ)) =
      hA.boseMesnerSubmodule := by
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ hE_mem j)
      (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ ?_)
    rw [← hi]
    have hAi : translationSchemeAdj c i = ∑ j : I, P j i • translationSchemeIdempotent c χ j := by
      rw [← Matrix.mul_one (translationSchemeAdj c i), ← hE_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hA_mul_E i j
    rw [hAi]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hBasis : hA.IsPrimitiveIdempotentBasis i₀ (translationSchemeIdempotent c χ) :=
    ⟨hE_mem, hE_span, hE_ne, hE_herm, hE_mul, hE_sum, hE_i₀⟩
  have hP_eq : ∀ j i, firstEigenmatrix (translationSchemeAdj c)
      (translationSchemeIdempotent c χ) j i = P j i := fun j i ↦ by
    have hdiff : (firstEigenmatrix (translationSchemeAdj c)
        (translationSchemeIdempotent c χ) j i - P j i) •
        translationSchemeIdempotent c χ j = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact (hBasis.adj_mul_idempotent i j).symm.trans (hA_mul_E i j)
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right (hE_ne j))
  have hQ_eq : ∀ i j, secondEigenmatrix (translationSchemeAdj c)
      (translationSchemeIdempotent c χ) i j = P i j := fun i j ↦ by
    have hEj1 := hBasis.idempotent_eq_sum_secondEigenmatrix j
    have hEj2 : translationSchemeIdempotent c χ j =
        ((Fintype.card G : ℂ)⁻¹) • ∑ r : I, P r j • translationSchemeAdj c r := by
      ext x y
      simp only [translationSchemeIdempotent_apply, Matrix.smul_apply, Matrix.sum_apply,
        translationSchemeAdj_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (c (y - x)) (fun r _ hr ↦ by simp [Ne.symm hr]) (by simp)]
      simp only [↓reduceIte, mul_one]
      congr 1
      have hxy : ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j), χ g (x - y) =
          ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j), χ (y - x) g := by
        refine Finset.sum_nbij (fun g ↦ -g) ?_ ?_ ?_ ?_
        · intro g hg
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
          rw [hcneg, hg]
        · intro g₁ _ g₂ _ h; exact neg_injective h
        · intro g hg
          refine ⟨-g, ?_, neg_neg g⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
          rw [hcneg, hg]
        · intro g _
          rw [hflip g (x - y), neg_sub, hsym]
      rw [hxy, hP (y - x) j]
    have hsum_eq : ∑ r : I, secondEigenmatrix (translationSchemeAdj c)
        (translationSchemeIdempotent c χ) r j • translationSchemeAdj c r =
        ∑ r : I, P r j • translationSchemeAdj c r :=
      smul_right_injective (Matrix G G ℂ) (inv_ne_zero hcard_ne) (hEj1.symm.trans hEj2)
    have hdiff : ∑ r : I, (secondEigenmatrix (translationSchemeAdj c)
        (translationSchemeIdempotent c χ) r j - P r j) • translationSchemeAdj c r = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]; exact hsum_eq
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hA.linearIndependent _ hdiff i)
  exact ⟨hBasis, hP_eq, fun j i ↦ hQ_eq i j⟩

/-- A symmetric translation scheme with class-constant symmetric nondegenerate bicharacter sums is
**formally self-dual** ($P = Q$). -/
theorem isFormallySelfDual_translationScheme {c : G → I} {i₀ : I}
    (hsymScheme : IsSymmAssociationScheme i₀ (translationSchemeAdj c))
    (hc₀ : ∀ g : G, c g = i₀ ↔ g = 0)
    (hcneg : ∀ g : G, c (-g) = c g)
    (hcsurj : Function.Surjective c)
    {χ : G → G → ℂ}
    (hzero : ∀ y, χ 0 y = 1)
    (hadd : ∀ a b y, χ (a + b) y = χ a y * χ b y)
    (hsym : ∀ a b, χ a b = χ b a)
    (hconj : ∀ a b, star (χ a b) = χ (-a) b)
    (hnondeg : ∀ a, (∀ y, χ a y = 1) → a = 0)
    (P : I → I → ℂ)
    (hP : ∀ g : G, ∀ i : I,
      ∑ h ∈ Finset.univ.filter (fun h : G ↦ c h = i), χ g h = P (c g) i) :
    (isPrimitiveIdempotentBasis_translationScheme hsymScheme hc₀ hcneg hcsurj hzero hadd hsym
      hconj hnondeg P hP).1.IsFormallySelfDual := by
  obtain ⟨_, hP_eq, hQ_eq⟩ := isPrimitiveIdempotentBasis_translationScheme hsymScheme hc₀ hcneg
    hcsurj hzero hadd hsym hconj hnondeg P hP
  ext j i
  rw [hP_eq j i, hQ_eq i j]

end AssociationScheme

end TranslationSchemes

section ConcreteWitnesses

namespace AssociationScheme

/-- `completeSchemeIdempotent X` is formally self-dual ($P = Q$) on any nontrivial finite $X$. -/
theorem isFormallySelfDual_completeScheme (X : Type*) [Fintype X] [DecidableEq X] [Nontrivial X] :
    (isPrimitiveIdempotentBasis_completeSchemeIdempotent X).IsFormallySelfDual :=
  (secondEigenmatrix_completeScheme X).symm

/-- Explicit first eigenmatrix of `cycleFourSchemeAdj` with `cycleFourSchemeIdempotent`:
$P = \begin{psmallmatrix} 1 & 2 & 1 \\ 1 & 0 & -1 \\ 1 & -2 & 1 \end{psmallmatrix}$. -/
theorem firstEigenmatrix_cycleFourScheme :
    firstEigenmatrix cycleFourSchemeAdj cycleFourSchemeIdempotent 0 0 = 1 ∧
    firstEigenmatrix cycleFourSchemeAdj cycleFourSchemeIdempotent 0 1 = 2 ∧
    firstEigenmatrix cycleFourSchemeAdj cycleFourSchemeIdempotent 0 2 = 1 ∧
    firstEigenmatrix cycleFourSchemeAdj cycleFourSchemeIdempotent 1 0 = 1 ∧
    firstEigenmatrix cycleFourSchemeAdj cycleFourSchemeIdempotent 1 1 = 0 ∧
    firstEigenmatrix cycleFourSchemeAdj cycleFourSchemeIdempotent 1 2 = -1 ∧
    firstEigenmatrix cycleFourSchemeAdj cycleFourSchemeIdempotent 2 0 = 1 ∧
    firstEigenmatrix cycleFourSchemeAdj cycleFourSchemeIdempotent 2 1 = -2 ∧
    firstEigenmatrix cycleFourSchemeAdj cycleFourSchemeIdempotent 2 2 = 1 := by
  have hE := isPrimitiveIdempotentBasis_cycleFourSchemeIdempotent
  have hP_of : ∀ (j i : Fin 3) (c : ℂ),
      cycleFourSchemeAdj i * cycleFourSchemeIdempotent j = c • cycleFourSchemeIdempotent j →
      firstEigenmatrix cycleFourSchemeAdj cycleFourSchemeIdempotent j i = c := fun j i c hc ↦ by
    have h := (hE.adj_mul_idempotent i j).symm.trans hc
    have h0 : (firstEigenmatrix cycleFourSchemeAdj cycleFourSchemeIdempotent j i - c) •
        cycleFourSchemeIdempotent j = 0 := by rw [sub_smul, sub_eq_zero]; exact h
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right (hE.ne_zero j))
  have hval : ∀ i x y, cycleFourSchemeAdj i x y = if cycleFourClass x y = i then 1 else 0 :=
    fun i x y ↦ by rw [cycleFourSchemeAdj_def]; by_cases h : cycleFourClass x y = i <;> simp [h]
  have hcls : ∀ p q : Bool × Bool, ∀ i : Fin 3,
      (if cycleFourClass p q = i then (1 : ℂ) else 0) =
        if (if p.1 = q.1 then 0 else 1) + (if p.2 = q.2 then 0 else 1) = i.val then 1 else 0 := by
    intro p q i
    have hiff : cycleFourClass p q = i ↔
        (if p.1 = q.1 then 0 else 1) + (if p.2 = q.2 then 0 else 1) = i.val := by
      revert p q i; decide
    by_cases h : cycleFourClass p q = i
    · simp only [h, ↓reduceIte, hiff.mp h]
    · simp only [h, ↓reduceIte, mt hiff.mpr h]
  refine ⟨hE.firstEigenmatrix_i₀ 0, ?_, ?_, hE.firstEigenmatrix_i₀ 1, ?_, ?_,
    hE.firstEigenmatrix_i₀ 2, ?_, ?_⟩ <;>
  · apply hP_of
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [cycleFourSchemeIdempotent_zero, cycleFourSchemeIdempotent_one,
      cycleFourSchemeIdempotent_two, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, hval, hcls, Fintype.sum_prod_type, Fintype.sum_bool]
    cases a <;> cases b <;> cases c <;> cases d <;> norm_num

/-- `cycleFourSchemeIdempotent` is formally self-dual ($P = Q$). -/
theorem isFormallySelfDual_cycleFourScheme :
    isPrimitiveIdempotentBasis_cycleFourSchemeIdempotent.IsFormallySelfDual := by
  have hE := isPrimitiveIdempotentBasis_cycleFourSchemeIdempotent
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := firstEigenmatrix_cycleFourScheme
  have hcard : (Fintype.card (Bool × Bool) : ℂ) = 4 := by norm_num
  have hPQ := hE.firstEigenmatrix_mul_secondEigenmatrix
  have hP2 : firstEigenmatrix cycleFourSchemeAdj cycleFourSchemeIdempotent *
      firstEigenmatrix cycleFourSchemeAdj cycleFourSchemeIdempotent =
      (4 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h00, h01, h02, h10, h11, h12, h20,
        h21, h22, Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> norm_num
  have hQ_eq : firstEigenmatrix cycleFourSchemeAdj cycleFourSchemeIdempotent *
      secondEigenmatrix cycleFourSchemeAdj cycleFourSchemeIdempotent =
      firstEigenmatrix cycleFourSchemeAdj cycleFourSchemeIdempotent *
      firstEigenmatrix cycleFourSchemeAdj cycleFourSchemeIdempotent := by
    rw [hPQ, hcard, hP2]
  have hmul := congr_arg (secondEigenmatrix cycleFourSchemeAdj cycleFourSchemeIdempotent * ·) hQ_eq
  simp only [← Matrix.mul_assoc, hE.secondEigenmatrix_mul_firstEigenmatrix, hcard, Matrix.smul_mul,
    Matrix.one_mul] at hmul
  exact (smul_right_injective (Matrix (Fin 3) (Fin 3) ℂ) (by norm_num : (4 : ℂ) ≠ 0) hmul).symm

/-- Positive witness for `IsSchemeCode`: on `cycleFourSchemeAdj`, the antipodal pair
`{(false, false), (true, true)}` is a `{2}`-code attaining the constant-relation bound `2`. -/
theorem exists_isSchemeCode_cycleFourScheme :
    ∃ C : Set (Bool × Bool),
      IsSchemeCode (0 : Fin 3) cycleFourSchemeAdj ({2} : Set (Fin 3)) C ∧ C.ncard = 2 := by
  refine ⟨{(false, false), (true, true)},
    ⟨⟨(false, false), by simp⟩, fun i hi0 hi2 x hx y hy h1 ↦ ?_⟩,
    by rw [Set.ncard_pair (by decide)]⟩
  have hval : ∀ j a b, cycleFourSchemeAdj j a b = if cycleFourClass a b = j then 1 else 0 :=
    fun j a b ↦ by rw [cycleFourSchemeAdj_def]; by_cases h : cycleFourClass a b = j <;> simp [h]
  have hne1 : ∀ p q : Bool × Bool, (p = (false, false) ∨ p = (true, true)) →
      (q = (false, false) ∨ q = (true, true)) → cycleFourClass p q ≠ 1 := by decide
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  fin_cases i
  · exact hi0 rfl
  · rw [Fin.mk_one, hval] at h1
    simp only [hne1 x y hx hy, ↓reduceIte] at h1
    exact zero_ne_one h1
  · exact hi2 rfl

/-- Negative witness for `IsSchemeCode`: on `cycleFourSchemeAdj`, the pair
`{(false, false), (false, true)}` (at Hamming distance `1`) is not a `{2}`-code. -/
theorem exists_not_isSchemeCode_cycleFourScheme :
    ¬ IsSchemeCode (0 : Fin 3) cycleFourSchemeAdj ({2} : Set (Fin 3))
      {(false, false), (false, true)} := fun hC ↦ by
  have hne := hC.2 1 (by decide) (by simp) (false, false) (by simp) (false, true) (by simp)
  have h1 : cycleFourSchemeAdj 1 (false, false) (false, true) = 1 := by
    rw [cycleFourSchemeAdj_def]; exact relAdjMatrix_apply_of_mem (by decide)
  exact hne h1

end AssociationScheme

end ConcreteWitnesses
