module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic

/-!
# Skew-Symmetrizable Exchange Matrices and Quiver Mutation

This module develops the foundational theory of skew-symmetrizable integer exchange matrices,
Fomin-Zelevinsky matrix mutation, mutation equivalence classes, the Cartan companion matrix,
and the 2-finite condition.

## Main Definitions

- `IsSkewSymmetrizer`: a positive integer diagonal symmetrizer `d` for an integer matrix `B`.
- `IsSkewSymmetrizable`: existence of a positive integer diagonal symmetrizer.
- `mutate`: Fomin-Zelevinsky matrix mutation `μ_k(B)` at an index `k`.
- `mutateSeq` and `MutationEquiv`: iterated mutation along a sequence of indices and the
  resulting equivalence relation on integer matrices.
- `cartanCompanion`: the generalized Cartan matrix `A(B)` associated to an exchange matrix `B`.
- `IsSinkOrSource`: vertices whose incident column entries all have the same sign.
- `IsTwoFinite`: the condition `|B'_{ij} B'_{ji}| ≤ 3` across all matrices `B'` in the
  mutation equivalence class of `B`.

## Main Results

- `mutate_involutive`: matrix mutation is an involution (`μ_k(μ_k(B)) = B`).
- `IsSkewSymmetrizer.mutate`: mutation preserves skew-symmetrizability with the same symmetrizer.
- `det_mutate` and `det_eq_of_mutationEquiv`: mutation preserves the determinant.
- `mutationEquiv_equivalence`: mutation equivalence is an equivalence relation.
- `cartanCompanion_isSymmetrizableCartan`: the Cartan companion of a skew-symmetrizable matrix
  is a symmetrizable generalized Cartan matrix with the same symmetrizer.
- `cartanCompanion_mutate_of_isSinkOrSource`: mutating at a sink or source preserves `A(B)`.
- `isTwoFinite_principal_submatrix`: every principal submatrix of a 2-finite matrix is 2-finite.
- `finite_mutationClass_of_isTwoFinite`: every 2-finite skew-symmetrizable matrix on a finite
  index type has a finite mutation equivalence class.
- `isTwoFinite_rank_two_iff`: a `2 × 2` skew-symmetrizable matrix is 2-finite iff
  `|B 0 1 * B 1 0| ≤ 3`.
- `no_transitive_triangle_of_isTwoFinite`: a 2-finite skew-symmetrizable matrix contains no
  non-cyclic (transitive) oriented triangle.
-/

@[expose] public section

namespace PaperLib.Algebra.ClusterAlgebra.FiniteTypeClusterFdn.ExchangeMatrixMutation

universe u v

variable {ι : Type u} {κ : Type v}

/-! ### Skew-Symmetrizable Exchange Matrices -/

/-- A positive integer vector `d` is a left skew-symmetrizer of an integer matrix `B` if
`d i > 0` for all `i` and `d i * B i j = -(d j * B j i)` for all `i, j`. -/
def IsSkewSymmetrizer (B : Matrix ι ι ℤ) (d : ι → ℤ) : Prop :=
  (∀ i, 0 < d i) ∧ ∀ i j, d i * B i j = -(d j * B j i)

/-- An integer matrix `B` is skew-symmetrizable if it admits a positive integer left
skew-symmetrizer. -/
def IsSkewSymmetrizable (B : Matrix ι ι ℤ) : Prop :=
  ∃ d : ι → ℤ, IsSkewSymmetrizer B d

/-- Every skew-symmetrizable integer matrix has zero diagonal entries. -/
lemma IsSkewSymmetrizable.diag_zero {B : Matrix ι ι ℤ} (hB : IsSkewSymmetrizable B) (i : ι) :
    B i i = 0 := by
  rcases hB with ⟨d, hd_pos, hd_skew⟩
  have h1 : d i * B i i = -(d i * B i i) := hd_skew i i
  have h2 : d i * B i i = 0 := by linarith
  exact (mul_eq_zero.mp h2).resolve_left (ne_of_gt (hd_pos i))

/-- A skew-symmetrizable integer matrix is sign-skew-symmetric: opposite entries vanish
simultaneously, have opposite strict signs, and have nonpositive product. -/
lemma IsSkewSymmetrizable.sign_skew {B : Matrix ι ι ℤ} (hB : IsSkewSymmetrizable B) (i j : ι) :
    (B i j = 0 ↔ B j i = 0) ∧ (0 < B i j ↔ B j i < 0) ∧ B i j * B j i ≤ 0 := by
  rcases hB with ⟨d, hd_pos, hd_skew⟩
  have hdi : 0 < d i := hd_pos i
  have hdj : 0 < d j := hd_pos j
  have hskew : d i * B i j = -(d j * B j i) := hd_skew i j
  refine ⟨⟨fun h => by nlinarith, fun h => by nlinarith⟩,
    ⟨fun h => by nlinarith, fun h => by nlinarith⟩, ?_⟩
  rcases lt_trichotomy (B i j) 0 with h | h | h
  · have : 0 < B j i := by nlinarith
    nlinarith
  · rw [h, zero_mul]
  · have : B j i < 0 := by nlinarith
    nlinarith

/-- Every skew-symmetric integer matrix (`B.transpose = -B`) is skew-symmetrizable with constant
symmetrizer `1`. -/
lemma isSkewSymmetrizable_of_skewSymmetric (B : Matrix ι ι ℤ) (hB : B.transpose = -B) :
    IsSkewSymmetrizable B := by
  refine ⟨fun _ => 1, fun _ => by norm_num, fun i j => ?_⟩
  have hij : B j i = -B i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hB i) j
  linarith

/-! ### Fomin-Zelevinsky Matrix Mutation -/

/-- Fomin-Zelevinsky matrix mutation `μ_k(B)` at index `k`: row `k` and column `k` are negated,
and every other entry `(i, j)` is updated by
`max (B i k) 0 * max (B k j) 0 - max (-B i k) 0 * max (-B k j) 0`. -/
def mutate [DecidableEq ι] (B : Matrix ι ι ℤ) (k : ι) : Matrix ι ι ℤ :=
  Matrix.of fun i j =>
    if i = k ∨ j = k then -B i j
    else B i j + max (B i k) 0 * max (B k j) 0 - max (-B i k) 0 * max (-B k j) 0

/-- For `i ≠ k` and `j ≠ k`, matrix mutation agrees with the classical formula
`B i j + (|B i k| * B k j + B i k * |B k j|) / 2`. -/
lemma mutate_apply_eq_half_abs [DecidableEq ι] (B : Matrix ι ι ℤ) (k i j : ι)
    (hi : i ≠ k) (hj : j ≠ k) :
    mutate B k i j = B i j + (|B i k| * B k j + B i k * |B k j|) / 2 := by
  simp only [mutate, Matrix.of_apply, hi, hj, or_self, ↓reduceIte]
  rcases le_total 0 (B i k) with h1 | h1 <;> rcases le_total 0 (B k j) with h2 | h2
  · simp only [max_eq_left h1, max_eq_left h2, max_eq_right (neg_nonpos.mpr h1),
      max_eq_right (neg_nonpos.mpr h2), abs_of_nonneg h1, abs_of_nonneg h2,
      mul_zero, sub_zero]
    omega
  · simp only [max_eq_left h1, max_eq_right h2, max_eq_right (neg_nonpos.mpr h1),
      max_eq_left (neg_nonneg.mpr h2), abs_of_nonneg h1, abs_of_nonpos h2,
      mul_zero, zero_mul, mul_neg, add_zero]
    omega
  · simp only [max_eq_right h1, max_eq_left h2, max_eq_left (neg_nonneg.mpr h1),
      max_eq_right (neg_nonpos.mpr h2), abs_of_nonpos h1, abs_of_nonneg h2,
      mul_zero, zero_mul, neg_mul, add_zero, sub_zero]
    omega
  · simp only [max_eq_right h1, max_eq_right h2, max_eq_left (neg_nonneg.mpr h1),
      max_eq_left (neg_nonneg.mpr h2), abs_of_nonpos h1, abs_of_nonpos h2,
      mul_zero, neg_mul, mul_neg, neg_neg, add_zero]
    omega

/-- Matrix mutation is an involution: `μ_k(μ_k(B)) = B` for every integer matrix `B`. -/
theorem mutate_involutive [DecidableEq ι] (B : Matrix ι ι ℤ) (k : ι) :
    mutate (mutate B k) k = B := by
  ext i j
  by_cases h : i = k ∨ j = k
  · simp [mutate, h]
  · simp only [mutate, Matrix.of_apply, h, ↓reduceIte, or_true, true_or, neg_neg]
    ring

/-- Matrix mutation preserves any left skew-symmetrizer `d`. -/
theorem IsSkewSymmetrizer.mutate [DecidableEq ι] {B : Matrix ι ι ℤ} {d : ι → ℤ}
    (h : IsSkewSymmetrizer B d) (k : ι) :
    IsSkewSymmetrizer (mutate B k) d := by
  rcases h with ⟨hd_pos, hd_skew⟩
  refine ⟨hd_pos, fun i j => ?_⟩
  simp only [ExchangeMatrixMutation.mutate, Matrix.of_apply]
  by_cases hijk : i = k ∨ j = k
  · have hjik : j = k ∨ i = k := hijk.symm
    simp only [hijk, hjik, ↓reduceIte]
    have hij := hd_skew i j
    linarith
  · have hjik : ¬(j = k ∨ i = k) := fun h' => hijk h'.symm
    simp only [hijk, hjik, ↓reduceIte]
    have hmax : ∀ (a x : ℤ), 0 ≤ a → a * max x 0 = max (a * x) 0 := by
      intro a x ha
      rcases le_total x 0 with hx | hx
      · rw [max_eq_right hx, mul_zero, max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha hx)]
      · rw [max_eq_left hx, max_eq_left (mul_nonneg ha hx)]
    have hik' : d i * B i k = d k * (-B k i) := by linarith [hd_skew i k]
    have hkj' : d k * B k j = d j * (-B j k) := by linarith [hd_skew k j]
    have hik'' : d i * (-B i k) = d k * B k i := by linarith [hd_skew i k]
    have hkj'' : d k * (-B k j) = d j * B j k := by linarith [hd_skew k j]
    have h1 : d k * (d i * (max (B i k) 0 * max (B k j) 0)) =
        d k * (d j * (max (-B j k) 0 * max (-B k i) 0)) := by
      calc
        d k * (d i * (max (B i k) 0 * max (B k j) 0))
            = (d i * max (B i k) 0) * (d k * max (B k j) 0) := by ring
        _ = max (d i * B i k) 0 * max (d k * B k j) 0 := by
              rw [hmax (d i) (B i k) (le_of_lt (hd_pos i)),
                  hmax (d k) (B k j) (le_of_lt (hd_pos k))]
        _ = max (d k * (-B k i)) 0 * max (d j * (-B j k)) 0 := by
              rw [hik', hkj']
        _ = (d k * max (-B k i) 0) * (d j * max (-B j k) 0) := by
              rw [← hmax (d k) (-B k i) (le_of_lt (hd_pos k)),
                  ← hmax (d j) (-B j k) (le_of_lt (hd_pos j))]
        _ = d k * (d j * (max (-B j k) 0 * max (-B k i) 0)) := by ring
    have h2 : d k * (d i * (max (-B i k) 0 * max (-B k j) 0)) =
        d k * (d j * (max (B j k) 0 * max (B k i) 0)) := by
      calc
        d k * (d i * (max (-B i k) 0 * max (-B k j) 0))
            = (d i * max (-B i k) 0) * (d k * max (-B k j) 0) := by ring
        _ = max (d i * (-B i k)) 0 * max (d k * (-B k j)) 0 := by
              rw [hmax (d i) (-B i k) (le_of_lt (hd_pos i)),
                  hmax (d k) (-B k j) (le_of_lt (hd_pos k))]
        _ = max (d k * B k i) 0 * max (d j * B j k) 0 := by
              rw [hik'', hkj'']
        _ = (d k * max (B k i) 0) * (d j * max (B j k) 0) := by
              rw [← hmax (d k) (B k i) (le_of_lt (hd_pos k)),
                  ← hmax (d j) (B j k) (le_of_lt (hd_pos j))]
        _ = d k * (d j * (max (B j k) 0 * max (B k i) 0)) := by ring
    have h1' : d i * (max (B i k) 0 * max (B k j) 0) =
        d j * (max (-B j k) 0 * max (-B k i) 0) :=
      mul_left_cancel₀ (ne_of_gt (hd_pos k)) h1
    have h2' : d i * (max (-B i k) 0 * max (-B k j) 0) =
        d j * (max (B j k) 0 * max (B k i) 0) :=
      mul_left_cancel₀ (ne_of_gt (hd_pos k)) h2
    have hij := hd_skew i j
    simp only [mul_add, mul_sub]
    linarith

/-- Matrix mutation preserves skew-symmetrizability. -/
theorem IsSkewSymmetrizable.mutate [DecidableEq ι] {B : Matrix ι ι ℤ}
    (h : IsSkewSymmetrizable B) (k : ι) :
    IsSkewSymmetrizable (mutate B k) :=
  let ⟨d, hd⟩ := h
  ⟨d, hd.mutate k⟩

/-- Mutating at an index in the image of an injection `f` commutes with taking the principal
submatrix indexed by `f`. -/
lemma mutate_submatrix [DecidableEq ι] [DecidableEq κ] (B : Matrix ι ι ℤ) (f : κ → ι)
    (hf : Function.Injective f) (k : κ) :
    (mutate B (f k)).submatrix f f = mutate (B.submatrix f f) k := by
  ext i j
  simp only [Matrix.submatrix_apply, mutate, Matrix.of_apply, hf.eq_iff]

/-- Mutations at two indices `k, l` with `B k l = 0` and `B l k = 0` commute. -/
lemma mutate_comm [DecidableEq ι] (B : Matrix ι ι ℤ) (k l : ι)
    (hkl : B k l = 0) (hlk : B l k = 0) :
    mutate (mutate B k) l = mutate (mutate B l) k := by
  by_cases h : k = l
  · subst h; rfl
  have h1 : ∀ i, mutate B k i l = B i l := by
    intro i
    simp only [mutate, Matrix.of_apply]
    split_ifs with hi
    · rcases hi with rfl | rfl
      · simp [hkl]
      · exact absurd rfl h
    · simp [hkl]
  have h2 : ∀ j, mutate B k l j = B l j := by
    intro j
    simp only [mutate, Matrix.of_apply]
    split_ifs with hj
    · rcases hj with rfl | rfl
      · exact absurd rfl h
      · simp [hlk]
    · simp [hlk]
  have h3 : ∀ i, mutate B l i k = B i k := by
    intro i
    simp only [mutate, Matrix.of_apply]
    split_ifs with hi
    · rcases hi with rfl | rfl
      · simp [hlk]
      · exact absurd rfl h
    · simp [hlk]
  have h4 : ∀ j, mutate B l k j = B k j := by
    intro j
    simp only [mutate, Matrix.of_apply]
    split_ifs with hj
    · rcases hj with rfl | rfl
      · exact absurd rfl h
      · simp [hkl]
    · simp [hkl]
  ext i j
  conv_lhs => rw [mutate, Matrix.of_apply]
  conv_rhs => rw [mutate, Matrix.of_apply]
  rw [h1, h2, h3, h4]
  by_cases hl : i = l ∨ j = l <;> by_cases hk : i = k ∨ j = k
  · simp [hl, hk, mutate, Matrix.of_apply]
  · simp only [hl, hk, ↓reduceIte]
    rcases hl with rfl | rfl
    · rw [h2]; simp [mutate, Matrix.of_apply, hlk]
    · rw [h1]; simp [mutate, Matrix.of_apply, hkl]
  · simp only [hl, hk, ↓reduceIte]
    rcases hk with rfl | rfl
    · rw [h4]; simp [mutate, Matrix.of_apply, hkl]
    · rw [h3]; simp [mutate, Matrix.of_apply, hlk]
  · simp only [hl, hk, ↓reduceIte, mutate, Matrix.of_apply]
    ring

private def mutateLeftFactor [DecidableEq ι] (B : Matrix ι ι ℤ) (k : ι) : Matrix ι ι ℤ :=
  Matrix.of fun i j =>
    if j = k then (if i = k then -1 else max (B i k) 0) else (if i = j then 1 else 0)

private def mutateRightFactor [DecidableEq ι] (B : Matrix ι ι ℤ) (k : ι) : Matrix ι ι ℤ :=
  Matrix.of fun i j =>
    if i = k then (if j = k then -1 else max (-B k j) 0) else (if i = j then 1 else 0)

private lemma mutate_eq_mul_factors [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℤ) (k : ι)
    (hk : B k k = 0) :
    mutate B k = mutateLeftFactor B k * B * mutateRightFactor B k := by
  have hmax (a b : ℤ) :
      max a 0 * max b 0 - max (-a) 0 * max (-b) 0 = max a 0 * b + a * max (-b) 0 := by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_left ha, max_eq_left hb, max_eq_right (neg_nonpos.mpr ha),
        max_eq_right (neg_nonpos.mpr hb)]; ring
    · rw [max_eq_left ha, max_eq_right hb, max_eq_right (neg_nonpos.mpr ha),
        max_eq_left (neg_nonneg.mpr hb)]; ring
    · rw [max_eq_right ha, max_eq_left hb, max_eq_left (neg_nonneg.mpr ha),
        max_eq_right (neg_nonpos.mpr hb)]; ring
    · rw [max_eq_right ha, max_eq_right hb, max_eq_left (neg_nonneg.mpr ha),
        max_eq_left (neg_nonneg.mpr hb)]; ring
  have hLB (i l : ι) : (mutateLeftFactor B k * B) i l =
      if i = k then -B k l else B i l + max (B i k) 0 * B k l := by
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    by_cases hik : i = k
    · subst hik
      have h0 : ∑ x ∈ Finset.univ.erase i, mutateLeftFactor B i i x * B x l = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
        simp [mutateLeftFactor, hxi, hxi.symm]
      rw [h0]
      simp [mutateLeftFactor]
    · have h1 : ∑ x ∈ Finset.univ.erase k, mutateLeftFactor B k i x * B x l = B i l := by
        rw [Finset.sum_eq_single i]
        · simp [mutateLeftFactor, hik]
        · intro x hx hxi
          have hxk : x ≠ k := (Finset.mem_erase.mp hx).1
          simp [mutateLeftFactor, hxk, Ne.symm hxi]
        · intro hi
          exact absurd (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩) hi
      rw [h1]
      simp [mutateLeftFactor, hik, add_comm]
  ext i j
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  by_cases hjk : j = k
  · subst hjk
    have h0 : ∑ x ∈ Finset.univ.erase j,
        (mutateLeftFactor B j * B) i x * mutateRightFactor B j x j = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
      simp [mutateRightFactor, hxj]
    rw [h0, add_zero, hLB]
    by_cases hij : i = j
    · subst hij
      simp [mutate, mutateRightFactor, hk]
    · simp [mutate, mutateRightFactor, hij, hk]
  · have h1 : ∑ x ∈ Finset.univ.erase k,
        (mutateLeftFactor B k * B) i x * mutateRightFactor B k x j =
        (mutateLeftFactor B k * B) i j := by
      rw [Finset.sum_eq_single j]
      · simp [mutateRightFactor, hjk]
      · intro x hx hxj
        have hxk : x ≠ k := (Finset.mem_erase.mp hx).1
        simp [mutateRightFactor, hxk, hxj]
      · intro hj
        exact absurd (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩) hj
    rw [h1, hLB, hLB]
    by_cases hik : i = k
    · subst hik
      simp [mutate, mutateRightFactor, hjk, hk]
    · simp only [mutate, mutateRightFactor, Matrix.of_apply, hik, hjk, or_self, ↓reduceIte, hk,
        mul_zero, add_zero]
      have := hmax (B i k) (B k j)
      linarith

private lemma det_mutateLeftFactor [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℤ) (k : ι) :
    (mutateLeftFactor B k).det = -1 := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp only [Equiv.Perm.sign_one, one_smul, Matrix.transpose_apply, Equiv.Perm.coe_one, id_eq]
    rw [Finset.prod_eq_single k]
    · simp [mutateLeftFactor]
    · intro i _ hik
      simp [mutateLeftFactor, hik]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  · intro σ _ hσ
    suffices h : ∏ i : ι, (mutateLeftFactor B k).transpose (σ i) i = 0 by
      rw [h, smul_zero]
    by_cases hk : σ k = k
    · have hne : ∃ i, σ i ≠ i := by
        by_contra hall
        push Not at hall
        exact hσ (Equiv.ext hall)
      rcases hne with ⟨i, hi⟩
      have hik : i ≠ k := fun h => hi (by rw [h, hk])
      have hσik : σ i ≠ k := fun h => hik (σ.injective (h.trans hk.symm))
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [mutateLeftFactor, hσik, hi.symm])
    · exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [mutateLeftFactor, hk, Ne.symm hk])
  · intro h1
    exact absurd (Finset.mem_univ 1) h1

private lemma det_mutateRightFactor [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℤ) (k : ι) :
    (mutateRightFactor B k).det = -1 := by
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq]
    rw [Finset.prod_eq_single k]
    · simp [mutateRightFactor]
    · intro i _ hik
      simp [mutateRightFactor, hik]
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  · intro σ _ hσ
    suffices hprod : ∏ i : ι, mutateRightFactor B k (σ i) i = 0 by
      simp [hprod]
    by_cases hk : σ k = k
    · have ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
        by_contra h
        push Not at h
        exact hσ (Equiv.ext h)
      have hσi : σ i ≠ k := by
        intro h
        have hik : i = k := σ.injective (h.trans hk.symm)
        exact hi (by simp [hik, hk])
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [mutateRightFactor, hσi, hi])
    · exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [mutateRightFactor, hk])
  · intro h
    exact (h (Finset.mem_univ 1)).elim

/-- Matrix mutation at an index `k` with `B k k = 0` preserves the determinant. -/
theorem det_mutate [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℤ) (k : ι) (hk : B k k = 0) :
    (mutate B k).det = B.det := by
  rw [mutate_eq_mul_factors B k hk, Matrix.det_mul, Matrix.det_mul,
    det_mutateLeftFactor, det_mutateRightFactor]
  ring

/-! ### Mutation Sequences and Mutation Equivalence -/

/-- Iterated matrix mutation along a finite list of indices `ks`. -/
def mutateSeq [DecidableEq ι] (B : Matrix ι ι ℤ) (ks : List ι) : Matrix ι ι ℤ :=
  ks.foldl mutate B

/-- Two integer matrices `B` and `B'` are mutation-equivalent if `B'` is obtained from `B`
by a finite sequence of mutations. -/
def MutationEquiv [DecidableEq ι] (B B' : Matrix ι ι ℤ) : Prop :=
  ∃ ks : List ι, mutateSeq B ks = B'

/-- Applying a mutation sequence followed by its reversal recovers the original matrix. -/
theorem mutateSeq_reverse [DecidableEq ι] (B : Matrix ι ι ℤ) (ks : List ι) :
    mutateSeq (mutateSeq B ks) ks.reverse = B := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih =>
    simp only [mutateSeq, List.foldl_cons, List.reverse_cons, List.foldl_append,
      List.foldl_nil] at ih ⊢
    rw [ih (mutate B k), mutate_involutive]

/-- Mutation equivalence is an equivalence relation on integer matrices. -/
theorem mutationEquiv_equivalence [DecidableEq ι] :
    Equivalence (MutationEquiv (ι := ι)) := by
  refine ⟨fun B => ⟨[], rfl⟩, ?_, ?_⟩
  · rintro B B' ⟨ks, rfl⟩
    exact ⟨ks.reverse, mutateSeq_reverse B ks⟩
  · rintro B₁ B₂ B₃ ⟨ks₁, rfl⟩ ⟨ks₂, rfl⟩
    exact ⟨ks₁ ++ ks₂, by simp only [mutateSeq, List.foldl_append]⟩

/-- Every matrix mutation-equivalent to `B` shares any left skew-symmetrizer `d` of `B`. -/
theorem isSkewSymmetrizer_of_mutationEquiv [DecidableEq ι] (B B' : Matrix ι ι ℤ) (d : ι → ℤ)
    (h : MutationEquiv B B') (hd : IsSkewSymmetrizer B d) :
    IsSkewSymmetrizer B' d := by
  rcases h with ⟨ks, rfl⟩
  induction ks generalizing B with
  | nil => exact hd
  | cons k ks ih => exact ih (mutate B k) (hd.mutate k)

/-- Mutation-equivalent skew-symmetrizable matrices have the same determinant. -/
theorem det_eq_of_mutationEquiv [Fintype ι] [DecidableEq ι] (B B' : Matrix ι ι ℤ)
    (hB : IsSkewSymmetrizable B) (h : MutationEquiv B B') :
    B'.det = B.det := by
  rcases h with ⟨ks, rfl⟩
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih =>
    exact (ih (mutate B k) (hB.mutate k)).trans (det_mutate B k (hB.diag_zero k))

/-! ### Cartan Companion Matrix and Sink/Source Mutations -/

/-- The Cartan companion `A(B)` of an integer matrix `B`, defined by `A(B)_{ii} = 2` and
`A(B)_{ij} = -|B_{ij}|` for `i ≠ j`. -/
def cartanCompanion [DecidableEq ι] (B : Matrix ι ι ℤ) : Matrix ι ι ℤ :=
  Matrix.of fun i j => if i = j then 2 else -|B i j|

/-- A generalized Cartan matrix is an integer matrix with diagonal entries `2`, nonpositive
off-diagonal entries, and symmetric zero pattern. -/
def IsGeneralizedCartanMatrix (A : Matrix ι ι ℤ) : Prop :=
  (∀ i, A i i = 2) ∧ (∀ i j, i ≠ j → A i j ≤ 0) ∧ (∀ i j, A i j = 0 ↔ A j i = 0)

/-- The Cartan companion of a skew-symmetrizable matrix is a symmetrizable generalized Cartan
matrix with the same positive diagonal symmetrizer `d`. -/
theorem cartanCompanion_isSymmetrizableCartan [DecidableEq ι] (B : Matrix ι ι ℤ) (d : ι → ℤ)
    (h : IsSkewSymmetrizer B d) :
    IsGeneralizedCartanMatrix (cartanCompanion B) ∧
      ∀ i j, d i * cartanCompanion B i j = d j * cartanCompanion B j i := by
  rcases h with ⟨hd_pos, hd_skew⟩
  have hB : IsSkewSymmetrizable B := ⟨d, hd_pos, hd_skew⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    simp [cartanCompanion]
  · intro i j hij
    simp only [cartanCompanion, Matrix.of_apply, hij, ↓reduceIte]
    linarith [abs_nonneg (B i j)]
  · intro i j
    by_cases hij : i = j
    · subst hij
      rfl
    · have hji : j ≠ i := Ne.symm hij
      simp [cartanCompanion, hij, hji, (hB.sign_skew i j).1]
  · intro i j
    by_cases hij : i = j
    · subst hij
      rfl
    · have hji : j ≠ i := Ne.symm hij
      simp only [cartanCompanion, Matrix.of_apply, hij, hji, ↓reduceIte]
      have habs : d i * |B i j| = d j * |B j i| := by
        calc d i * |B i j|
            = |d i| * |B i j| := by rw [abs_of_pos (hd_pos i)]
          _ = |d i * B i j| := (abs_mul _ _).symm
          _ = |-(d j * B j i)| := by rw [hd_skew i j]
          _ = |d j * B j i| := abs_neg _
          _ = |d j| * |B j i| := abs_mul _ _
          _ = d j * |B j i| := by rw [abs_of_pos (hd_pos j)]
      linarith

/-- An index `k` is a sink or source of `B` if all entries in column `k` have the same sign
(all nonnegative or all nonpositive). -/
def IsSinkOrSource (B : Matrix ι ι ℤ) (k : ι) : Prop :=
  (∀ i, 0 ≤ B i k) ∨ (∀ i, B i k ≤ 0)

/-- Mutating a skew-symmetrizable matrix at a sink or source leaves its Cartan companion
invariant. -/
theorem cartanCompanion_mutate_of_isSinkOrSource [DecidableEq ι] (B : Matrix ι ι ℤ) (k : ι)
    (hB : IsSkewSymmetrizable B) (hk : IsSinkOrSource B k) :
    cartanCompanion (mutate B k) = cartanCompanion B := by
  ext i j
  simp only [cartanCompanion, Matrix.of_apply]
  split_ifs with hij
  · rfl
  · simp only [mutate, Matrix.of_apply]
    split_ifs with h
    · rw [abs_neg]
    · rcases hk with hpos | hneg
      · have hik : -B i k ≤ 0 := by linarith [hpos i]
        have hkj : B k j ≤ 0 := by
          by_contra hlt
          push Not at hlt
          have hjk : B j k < 0 := (hB.sign_skew k j).2.1.mp hlt
          linarith [hpos j]
        rw [max_eq_right hkj, max_eq_right hik]
        simp
      · have hik : B i k ≤ 0 := hneg i
        have hkj : -B k j ≤ 0 := by
          by_contra hlt
          push Not at hlt
          have hjk : 0 < B j k := (hB.sign_skew j k).2.1.mpr (by linarith)
          linarith [hneg j]
        rw [max_eq_right hik, max_eq_right hkj]
        simp

/-! ### The 2-Finite Condition -/

/-- An integer matrix `B` is 2-finite if every matrix `B'` in its mutation equivalence class
satisfies `|B'_{ij} B'_{ji}| ≤ 3` for all `i, j`. -/
def IsTwoFinite [DecidableEq ι] (B : Matrix ι ι ℤ) : Prop :=
  ∀ B', MutationEquiv B B' → ∀ i j, |B' i j * B' j i| ≤ 3

/-- The 2-finite condition is invariant under mutation equivalence. -/
theorem isTwoFinite_iff_of_mutationEquiv [DecidableEq ι] (B B' : Matrix ι ι ℤ)
    (h : MutationEquiv B B') :
    IsTwoFinite B ↔ IsTwoFinite B' := by
  constructor
  · intro hB B'' hB''
    exact hB B'' (mutationEquiv_equivalence.trans h hB'')
  · intro hB' B'' hB''
    exact hB' B'' (mutationEquiv_equivalence.trans (mutationEquiv_equivalence.symm h) hB'')

/-- Every principal submatrix of a 2-finite matrix is 2-finite. -/
theorem isTwoFinite_principal_submatrix [DecidableEq ι] [DecidableEq κ] (B : Matrix ι ι ℤ)
    (hB : IsTwoFinite B) (f : κ → ι) (hf : Function.Injective f) :
    IsTwoFinite (B.submatrix f f) := by
  intro B' ⟨ks, hks⟩ i j
  have hsub : ∀ (ks : List κ) (M : Matrix ι ι ℤ),
      mutateSeq (M.submatrix f f) ks = (mutateSeq M (ks.map f)).submatrix f f := by
    intro ks
    induction ks with
    | nil => intro M; rfl
    | cons k ks ih =>
      intro M
      simp only [mutateSeq, List.foldl_cons, List.map_cons]
      rw [← mutate_submatrix M f hf k]
      exact ih (mutate M (f k))
  rw [← hks, hsub ks B]
  exact hB (mutateSeq B (ks.map f)) ⟨ks.map f, rfl⟩ (f i) (f j)

private lemma abs_entry_le_three_of_twoFinite [DecidableEq ι] {B : Matrix ι ι ℤ}
    (hskew : IsSkewSymmetrizable B) (h2 : IsTwoFinite B) (i j : ι) :
    |B i j| ≤ 3 := by
  by_cases h0 : B i j = 0
  · simp [h0]
  · have hji : B j i ≠ 0 := fun h => h0 ((hskew.sign_skew i j).1.mpr h)
    have h1 : 1 ≤ |B j i| := Int.one_le_abs hji
    have hmul : |B i j| * |B j i| ≤ 3 := by
      rw [← abs_mul]
      exact h2 B ⟨[], rfl⟩ i j
    nlinarith [abs_nonneg (B i j)]

/-- Every 2-finite skew-symmetrizable matrix on a finite index type has a finite mutation
equivalence class. -/
theorem finite_mutationClass_of_isTwoFinite [Finite ι] [DecidableEq ι] (B : Matrix ι ι ℤ)
    (hskew : IsSkewSymmetrizable B) (h2 : IsTwoFinite B) :
    Set.Finite {B' : Matrix ι ι ℤ | MutationEquiv B B'} := by
  rcases hskew with ⟨d, hd⟩
  let f : {B' : Matrix ι ι ℤ | MutationEquiv B B'} → (ι → ι → Finset.Icc (-3 : ℤ) 3) :=
    fun B' i j => ⟨B'.1 i j, Finset.mem_Icc.mpr (abs_le.mp (abs_entry_le_three_of_twoFinite
      ⟨d, isSkewSymmetrizer_of_mutationEquiv B B'.1 d B'.2 hd⟩
      ((isTwoFinite_iff_of_mutationEquiv B B'.1 B'.2).mp h2) i j))⟩
  have hf : Function.Injective f := fun B₁ B₂ h =>
    Subtype.ext (Matrix.ext fun i j => congrArg Subtype.val (congrFun (congrFun h i) j))
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf)

/-- A `2 × 2` skew-symmetrizable matrix is 2-finite if and only if `|B 0 1 * B 1 0| ≤ 3`. -/
theorem isTwoFinite_rank_two_iff (B : Matrix (Fin 2) (Fin 2) ℤ) (hskew : IsSkewSymmetrizable B) :
    IsTwoFinite B ↔ |B 0 1 * B 1 0| ≤ 3 := by
  have hprod : ∀ a b : ℤ, a * b ≤ 0 →
      max a 0 * max b 0 - max (-a) 0 * max (-b) 0 = 0 := by
    intro a b hab
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · have hb : 0 ≤ b := by nlinarith
      simp [max_eq_right (le_of_lt ha), max_eq_right (neg_nonpos.mpr hb)]
    · simp
    · have hb : b ≤ 0 := by nlinarith
      simp [max_eq_right hb, max_eq_right (neg_nonpos.mpr (le_of_lt ha))]
  have hmutB : ∀ k : Fin 2, mutate B k = -B := by
    intro k
    ext i j
    have h00 : B 0 0 = 0 := hskew.diag_zero 0
    have h11 : B 1 1 = 0 := hskew.diag_zero 1
    have h01 : B 0 1 * B 1 0 ≤ 0 := (hskew.sign_skew 0 1).2.2
    have h10 : B 1 0 * B 0 1 ≤ 0 := (hskew.sign_skew 1 0).2.2
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [mutate, h00, h11, hprod _ _ h01, hprod _ _ h10]
  have hseq : ∀ (ks : List (Fin 2)) (M : Matrix (Fin 2) (Fin 2) ℤ),
      (M = B ∨ M = -B) → mutateSeq M ks = B ∨ mutateSeq M ks = -B := by
    intro ks
    induction ks with
    | nil =>
      intro M hM
      simpa [mutateSeq] using hM
    | cons k ks ih =>
      intro M hM
      change mutateSeq (mutate M k) ks = B ∨ mutateSeq (mutate M k) ks = -B
      apply ih
      rcases hM with rfl | rfl
      · exact Or.inr (hmutB k)
      · left
        rw [← hmutB k, mutate_involutive]
  constructor
  · intro h2
    exact h2 B (mutationEquiv_equivalence.refl B) 0 1
  · intro hle B' hB' i j
    rcases hB' with ⟨ks, rfl⟩
    have hstep : |B i j * B j i| ≤ 3 := by
      fin_cases i <;> fin_cases j
      · simp [hskew.diag_zero 0]
      · exact hle
      · simpa [mul_comm] using hle
      · simp [hskew.diag_zero 1]
    rcases hseq ks B (Or.inl rfl) with h | h <;> rw [h]
    · exact hstep
    · simpa using hstep

/-- A 2-finite skew-symmetrizable matrix contains no transitive oriented triangle:
if `B i k > 0` and `B k j > 0`, then `B i j ≤ 0`. -/
theorem no_transitive_triangle_of_isTwoFinite [DecidableEq ι] (B : Matrix ι ι ℤ)
    (hskew : IsSkewSymmetrizable B) (h2 : IsTwoFinite B) (i j k : ι)
    (hik : 0 < B i k) (hkj : 0 < B k j) :
    B i j ≤ 0 := by
  by_contra hij
  push Not at hij
  have hik_ne : i ≠ k := fun h => by subst h; linarith [hskew.diag_zero i]
  have hjk_ne : j ≠ k := fun h => by subst h; linarith [hskew.diag_zero j]
  have hki : B k i < 0 := (hskew.sign_skew i k).2.1.mp hik
  have hjk : B j k < 0 := (hskew.sign_skew k j).2.1.mp hkj
  have hji : B j i < 0 := (hskew.sign_skew i j).2.1.mp hij
  have hmij : mutate B k i j = B i j + B i k * B k j := by
    simp only [mutate, Matrix.of_apply, hik_ne, hjk_ne, or_self, ↓reduceIte]
    rw [max_eq_left (le_of_lt hik), max_eq_left (le_of_lt hkj),
      max_eq_right (by linarith : -B i k ≤ 0), max_eq_right (by linarith : -B k j ≤ 0)]
    ring
  have hmji : mutate B k j i = B j i - (-B j k) * (-B k i) := by
    simp only [mutate, Matrix.of_apply, hjk_ne, hik_ne, or_self, ↓reduceIte]
    rw [max_eq_right (le_of_lt hjk), max_eq_right (le_of_lt hki),
      max_eq_left (by linarith : 0 ≤ -B j k), max_eq_left (by linarith : 0 ≤ -B k i)]
    ring
  have hle : |mutate B k i j * mutate B k j i| ≤ 3 :=
    h2 (mutate B k) ⟨[k], rfl⟩ i j
  have h1 : 2 ≤ mutate B k i j := by nlinarith
  have h2' : mutate B k j i ≤ -2 := by nlinarith
  have hprod : mutate B k i j * mutate B k j i ≤ -4 := by nlinarith
  linarith [abs_le.mp hle]

end PaperLib.Algebra.ClusterAlgebra.FiniteTypeClusterFdn.ExchangeMatrixMutation
